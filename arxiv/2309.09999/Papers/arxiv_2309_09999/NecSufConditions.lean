module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.EDiamond
public import Papers.arxiv_2309_09999.SecondFundamentalV2

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Papers.arxiv_2309_09999.CycleSeparation

/-!
# Necessary and Sufficient Conditions on $e$-Diamonds (`thm:R0suf`, `RGB2_nolineno.tex:677-732`)

Formalizes Subsection 12.1 (`thm:R0suf`, Remark `RGB2_nolineno.tex:691`, and Remark
`RGB2_nolineno.tex:728-731`) of `arXiv:2309.09999v1`:

1. **The Second Fundamental Theorem v3 (`thm:R0suf`)**: necessary and sufficient conditions `(i)`,
   `(ii)`, and `(ii')` for `M ∈ eMPGN4` (in fixed-dart, existential, and universal forms), plus
   `even_length_of_typeB_walk` (Remark `RGB2_nolineno.tex:691`).
2. **Absence of $K_r|_S^N$ and forced $K_r|_a^b$ (`RGB2_nolineno.tex:728-731`)**:
   `exists_gt2gDir_east_of_fourBlue_reachable_NS`,
   `exists_gt2gDir_slash_of_north_reachable_NS`, and
   `empty_east_slash_implies_not_reachable_NS_and_reachable_ab`.

## Main declarations

* `Papers.arxiv_2309_09999.even_length_of_typeB_walk`
* `Papers.arxiv_2309_09999.isExtremumNon4ColorableMPG_iff_necsuf_i_dart`,
  `Papers.arxiv_2309_09999.isExtremumNon4ColorableMPG_iff_necsuf_i_exists`,
  `Papers.arxiv_2309_09999.isExtremumNon4ColorableMPG_iff_necsuf_i_forall`
* `Papers.arxiv_2309_09999.isExtremumNon4ColorableMPG_iff_necsuf_ii_dart`,
  `Papers.arxiv_2309_09999.isExtremumNon4ColorableMPG_iff_necsuf_ii_exists`,
  `Papers.arxiv_2309_09999.isExtremumNon4ColorableMPG_iff_necsuf_ii_forall`
* `Papers.arxiv_2309_09999.isExtremumNon4ColorableMPG_iff_necsuf_ii'_dart`,
  `Papers.arxiv_2309_09999.isExtremumNon4ColorableMPG_iff_necsuf_ii'_exists`,
  `Papers.arxiv_2309_09999.isExtremumNon4ColorableMPG_iff_necsuf_ii'_forall`
* `Papers.arxiv_2309_09999.empty_east_slash_implies_not_reachable_NS_and_reachable_ab`

## Formalization notes

* The `thm:R0suf` characterizations (`isExtremumNon4ColorableMPG_iff_necsuf_*`) take
  `4 ≤ Nat.card V` (implicitly assumed in `RGB2_nolineno.tex:681-688` so `Q = M - {e}` is a
  `4`-semi-MPG, excluding `K₃`) and an explicit witness `M₀ : PlanarMap G₀` with
  `IsExtremumNon4ColorableMPG M₀` to parameterize `ω = Nat.card V₀` (matching
  `RGB2_nolineno.tex:721-722` without assuming the Four Color Theorem fails).
* For `thm:R0_OneOddCycle`(b), see `Papers/arxiv_2309_09999/OddCycleR0Thm.lean`.
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

section NecSufConditions

variable {V : Type*}

private lemma nontrivial_of_four_le [Finite V] (h4 : 4 ≤ Nat.card V) : Nontrivial V := by
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at h4
  exact Fintype.one_lt_card_iff_nontrivial.mp (by omega)

private lemma exists_dart_of_isMPG [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (h4 : 4 ≤ Nat.card V) : Nonempty G.Dart := by
  have _ : Nontrivial V := nontrivial_of_four_le h4
  have hconn := hM.2.1.connected (by decide)
  obtain ⟨v⟩ := hconn.nonempty
  obtain ⟨w, hvw⟩ := no_isolated_of_connected hconn v
  exact ⟨⟨(v, w), hvw⟩⟩

private lemma deleteEdge_quad_adjs {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (d₀ : G.Dart) :
    let G_del := G.deleteEdges {s(d₀.fst, d₀.snd)}
    G_del.Adj d₀.fst (M.facePerm d₀.symm).snd ∧
      G_del.Adj (M.facePerm d₀.symm).snd d₀.snd ∧
      G_del.Adj d₀.snd (M.facePerm d₀).snd ∧
      G_del.Adj (M.facePerm d₀).snd d₀.fst := by
  obtain ⟨_, haS, hSb, hbN, hNa⟩ := ediamond_outer_adjs hM d₀
  have hneS := ne_edge_of_adj_third haS hSb.symm
  have hneN := ne_edge_of_adj_third hNa.symm hbN
  exact ⟨deleteEdge_adj_of_ne d₀ haS hneS.1, deleteEdge_adj_of_ne d₀ hSb hneS.2,
    deleteEdge_adj_of_ne d₀ hbN (by simpa [Sym2.eq_swap] using hneN.2),
    deleteEdge_adj_of_ne d₀ hNa (by simpa [Sym2.eq_swap] using hneN.1)⟩

/-- **Remark `RGB2_nolineno.tex:691`**: in any Type B `RGBTiling` on `(Q, d_out)` (where the two
North edges `bN, Na` share a common color `c_N`), every `c`-colored walk (`c ≠ c_N`) between `a`
and `b` automatically has even positive length `≥ 2`. -/
lemma even_length_of_typeB_walk [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart)
    (T_rgb : RGBTiling (deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
      (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd))
      (deleteEdgeOuterDart hM d₀))
    {c_N c : EdgeColor} (h_ne : c ≠ c_N)
    (h2N : T_rgb.color (outerQuadEdge (deleteEdge hM.2.1 M d₀
      (isVertexConnected_two_deleteEdge_of_three (isVertexConnected_three_of_isMPG hM hcard4)
        d₀.fst d₀.snd)) (deleteEdgeOuterDart hM d₀) 2) = c_N)
    (h3N : T_rgb.color (outerQuadEdge (deleteEdge hM.2.1 M d₀
      (isVertexConnected_two_deleteEdge_of_three (isVertexConnected_three_of_isMPG hM hcard4)
        d₀.fst d₀.snd)) (deleteEdgeOuterDart hM d₀) 3) = c_N)
    (P : (T_rgb.colorGraph c).Walk d₀.fst d₀.snd) :
    Even P.length ∧ 2 ≤ P.length := by
  have hQ := (isSemiMPG_deleteEdge hM hcard4 d₀).1
  have hquad := deleteEdge_outerQuadEdge_eq hM hcard4 d₀
  obtain ⟨_, _, hQbN, hQNa⟩ := deleteEdge_quad_adjs hM d₀
  let Q := deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
    (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd)
  let d_out := deleteEdgeOuterDart hM d₀
  let N := (M.facePerm d₀).snd
  have hwalk2 : (T_rgb.colorGraph c_N).Walk d₀.fst d₀.snd := by
    have h1 : (T_rgb.colorGraph c_N).Adj d₀.fst N := (T_rgb.colorGraph_adj c_N _ _).mpr
      ⟨hQNa.symm, by
        rw [show s(d₀.fst, N) = outerQuadEdge Q d_out 3 from
          Sym2.eq_swap.trans hquad.2.2.2.symm]
        exact h3N⟩
    have h2 : (T_rgb.colorGraph c_N).Adj N d₀.snd := (T_rgb.colorGraph_adj c_N _ _).mpr
      ⟨hQbN.symm, by
        rw [show s(N, d₀.snd) = outerQuadEdge Q d_out 2 from
          Sym2.eq_swap.trans hquad.2.2.1.symm]
        exact h2N⟩
    exact Walk.cons h1 (Walk.cons h2 .nil)
  obtain ⟨hev, _⟩ := two_chains_even_length hQ T_rgb h_ne P hwalk2
  refine ⟨hev, ?_⟩
  have h2_len : ∀ {u v : V} (q : (T_rgb.colorGraph c).Walk u v),
      u ≠ v → Even q.length → 2 ≤ q.length := by
    intro u v q huv hq
    cases q with
    | nil => exact (huv rfl).elim
    | cons _ rest =>
      obtain ⟨k, hk⟩ := hq
      cases rest with
      | nil => simp only [Walk.length_cons, Walk.length_nil] at hk; omega
      | cons _ _ => simp only [Walk.length_cons]; omega
  exact h2_len P d₀.fst_ne_snd hev

private lemma empty_or_mem_klein_red_color_of_col4 [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart)
    (C₀ : G.Coloring (Fin 4)) :
    let h3 := isVertexConnected_three_of_isMPG hM hcard4
    let h2_del := isVertexConnected_two_deleteEdge_of_three h3 d₀.fst d₀.snd
    let Q := deleteEdge hM.2.1 M d₀ h2_del
    let d_out := deleteEdgeOuterDart hM d₀
    ∃ (T_rgb : RGBTiling Q d_out) (φ : V → ZMod 2 × ZMod 2),
      (∀ ⦃u v : V⦄, (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj u v →
        φ v - φ u = (T_rgb.color s(u, v)).toKlein) ∧
      φ d₀.fst = 0 ∧ φ d₀.snd = EdgeColor.red.toKlein ∧
      (∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) = .green ∨
        T_rgb.color (outerQuadEdge Q d_out k) = .blue) := by
  intro h3 h2_del Q d_out
  have hQ : IsSemiMPG Q d_out 4 := (isSemiMPG_deleteEdge hM hcard4 d₀).1
  have hquad := deleteEdge_outerQuadEdge_eq hM hcard4 d₀
  obtain ⟨hab, haS, hSb, hbN, hNa⟩ := ediamond_outer_adjs hM d₀
  obtain ⟨C_G, hCa, hCb⟩ := exists_klein_recolor_two C₀ (C₀.valid hab) .red
  let C : (G.deleteEdges {s(d₀.fst, d₀.snd)}).Coloring (Fin 4) :=
    C_G.comap (Hom.ofLE (deleteEdges_le _))
  let T_rgb := hQ.rgbTilingOfColoringFour C
  let φ : V → ZMod 2 × ZMod 2 := fun v ↦ fin4EquivKlein (C v)
  have hφ : ∀ ⦃u v : V⦄, (G.deleteEdges {s(d₀.fst, d₀.snd)}).Adj u v →
      φ v - φ u = (T_rgb.color s(u, v)).toKlein := fun {u v} huv ↦
    (hQ.rgbTilingOfColoringFour_toKlein C huv).symm
  have hka : φ d₀.fst = 0 := hCa _ rfl
  have hkb : φ d₀.snd = EdgeColor.red.toKlein := hCb _ rfl
  have hedge_gb : ∀ {v : V} (hv1 : G.Adj d₀.fst v) (hv2 : G.Adj d₀.snd v),
      T_rgb.color s(d₀.fst, v) ≠ .red ∧ T_rgb.color s(d₀.snd, v) ≠ .red := by
    intro v hv1 hv2
    have h1v : φ v ≠ 0 := fun h ↦
      C_G.valid hv1 (fin4EquivKlein.injective (h.trans hka.symm)).symm
    have h2v : φ v ≠ EdgeColor.red.toKlein := fun h ↦
      C_G.valid hv2 (fin4EquivKlein.injective (h.trans hkb.symm)).symm
    have hadj1 := deleteEdge_adj_of_ne d₀ hv1 (ne_edge_of_adj_third hv1 hv2).1
    have hadj2 := deleteEdge_adj_of_ne d₀ hv2
      (by simpa [Sym2.eq_swap] using (ne_edge_of_adj_third hv1 hv2).2)
    refine ⟨fun hc ↦ h2v ?_, fun hc ↦ h1v ?_⟩
    · have h := hφ hadj1; rw [hc, hka, sub_zero] at h; exact h
    · have h := hφ hadj2; rw [hc, hkb, klein_sub_comm, sub_eq_add_neg, klein_neg_self] at h
      have h' := congrArg (EdgeColor.red.toKlein + ·) h
      rwa [← add_assoc, klein_add_self_zero, zero_add] at h'
  have hS_gb := hedge_gb haS hSb.symm
  have hN_gb := hedge_gb hNa.symm hbN
  refine ⟨T_rgb, φ, hφ, hka, hkb, fun k ↦ ?_⟩
  have hne_red : T_rgb.color (outerQuadEdge Q d_out k) ≠ .red := by
    rcases k with ⟨_ | _ | _ | _ | k, hk⟩
    · rw [show (⟨0, hk⟩ : Fin 4) = 0 from rfl, hquad.1]; exact hS_gb.1
    · rw [show (⟨1, hk⟩ : Fin 4) = 1 from rfl,
        show outerQuadEdge Q d_out 1 = s(d₀.snd, (M.facePerm d₀.symm).snd) from
          hquad.2.1.trans Sym2.eq_swap]
      exact hS_gb.2
    · rw [show (⟨2, hk⟩ : Fin 4) = 2 from rfl, hquad.2.2.1]; exact hN_gb.2
    · rw [show (⟨3, hk⟩ : Fin 4) = 3 from rfl,
        show outerQuadEdge Q d_out 3 = s(d₀.fst, (M.facePerm d₀).snd) from
          hquad.2.2.2.trans Sym2.eq_swap]
      exact hN_gb.1
    · omega
  cases hc : T_rgb.color (outerQuadEdge Q d_out k)
  · exact (hne_red hc).elim
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma false_of_even_color_walk_klein {G : SimpleGraph V} {Q : PlanarMap G}
    {d_out : G.Dart} (T_rgb : RGBTiling Q d_out) {φ : V → ZMod 2 × ZMod 2}
    (hφ : ∀ ⦃u v : V⦄, G.Adj u v → φ v - φ u = (T_rgb.color s(u, v)).toKlein)
    (c : EdgeColor) {a b : V} (hdiff : φ b - φ a = c.toKlein)
    (P : (T_rgb.colorGraph c).Walk a b) (hev : Even P.length) : False := by
  let C₂ : (T_rgb.colorGraph c).Coloring (ZMod 2) :=
    Coloring.mk (fun v ↦ c.bipartiteProj (φ v)) fun {u v} huv heq ↦ by
      rw [T_rgb.colorGraph_adj] at huv
      have hd : c.bipartiteProj (φ v - φ u) = 0 := by rw [map_sub, heq, sub_self]
      rw [hφ huv.1, huv.2, EdgeColor.bipartiteProj_toKlein] at hd
      exact absurd hd (by decide)
  have hwalk := zmod2_coloring_walk_end C₂ P
  change c.bipartiteProj (φ b) = c.bipartiteProj (φ a) + (P.length : ZMod 2) at hwalk
  have hsub : c.bipartiteProj (φ b - φ a) = (P.length : ZMod 2) := by
    rw [map_sub, hwalk, add_sub_cancel_left]
  rw [hdiff, EdgeColor.bipartiteProj_toKlein, ZMod.natCast_eq_zero_iff_even.mpr hev] at hsub
  exact absurd hsub (by decide)

/-- **Theorem `thm:R0suf` (i), single-dart form (`RGB2_nolineno.tex:684`)**: an MPG `M` with
`4 ≤ |V| ≤ |V₀|` (`M₀ ∈ eMPGN4`) lies in `eMPGN4` iff for the given edge `e` (`d₀`), every
`T_r ∈ RT0r (M - {e})` contains an even simple `a`-`b` path of length `≥ 2`. -/
theorem isExtremumNon4ColorableMPG_iff_necsuf_i_dart [Finite V] {V₀ : Type*}
    {G₀ : SimpleGraph V₀} {M₀ : PlanarMap G₀} (hEP₀ : IsExtremumNon4ColorableMPG M₀)
    {G : SimpleGraph V} {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V)
    (hle : Nat.card V ≤ Nat.card V₀) (d₀ : G.Dart) :
    let Q := deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
      (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd)
    let d_out := deleteEdgeOuterDart hM d₀
    IsExtremumNon4ColorableMPG M ↔
      ∀ T_r ∈ RT0r Q d_out,
        ∃ P : (edgeSubgraph (G.deleteEdges {s(d₀.fst, d₀.snd)}) T_r).Walk d₀.fst d₀.snd,
          P.IsPath ∧ Even P.length ∧ 2 ≤ P.length := by
  intro Q d_out
  have hiff₁ := isExtremumNon4ColorableMPG_iff_gt2g_east_slash_empty hEP₀ hM hcard4 hle d₀
  have hiff₂ := colorable_four_iff_gt2g_east_or_slash_nonempty hM hcard4 d₀
  dsimp only at hiff₁ hiff₂
  rw [hiff₁, ← Set.not_nonempty_iff_eq_empty, ← hiff₂]
  constructor
  · intro hnot4
    have heq : Nat.card V = Nat.card V₀ := by
      by_contra hne
      exact hnot4 (hEP₀.colorable_four_of_lt M hM (by omega))
    have hEP : IsExtremumNon4ColorableMPG M := by
      refine ⟨hM, hnot4, fun n H MH hMH hlt ↦ ?_⟩
      rw [heq] at hlt
      exact hEP₀.colorable_four_of_lt MH hMH (by simpa [Nat.card_fin] using hlt)
    exact (second_fundamental_v2 hEP d₀).2.1
  · intro hcond ⟨C₀⟩
    obtain ⟨T_rgb, φ, hφ, ha, hb, hgb⟩ := empty_or_mem_klein_red_color_of_col4 hM hcard4 d₀ C₀
    have hQ : IsSemiMPG Q d_out 4 := (isSemiMPG_deleteEdge hM hcard4 d₀).1
    have hTr_mem : T_rgb.colorSet .red ∈ RT0r Q d_out := by
      rw [mem_rt0r_iff]
      refine ⟨hQ.isRTilingStar_colorSet T_rgb .red, fun k hk ↦ ?_⟩
      have hc := ((RGBTiling.mem_colorSet T_rgb .red _).mp hk).2
      rcases hgb k with hg | hb' <;> [rw [hg] at hc; rw [hb'] at hc] <;> cases hc
    obtain ⟨P, _, hev, _⟩ := hcond (T_rgb.colorSet .red) hTr_mem
    let hom : edgeSubgraph (G.deleteEdges {s(d₀.fst, d₀.snd)}) (T_rgb.colorSet .red) →g
        T_rgb.colorGraph .red :=
      ⟨id, fun h ↦ by
        have h' := (edgeSubgraph_adj).mp h
        exact (T_rgb.colorGraph_adj .red _ _).mpr
          ⟨h'.1, ((RGBTiling.mem_colorSet T_rgb .red _).mp h'.2).2⟩⟩
    exact false_of_even_color_walk_klein T_rgb hφ .red
      (by change φ d₀.snd - φ d₀.fst = EdgeColor.red.toKlein; rw [ha, hb, sub_zero])
      (P.map hom) (by rw [Walk.length_map]; exact hev)

/-- **Theorem `thm:R0suf` (ii), single-dart form (`RGB2_nolineno.tex:685`)**: an MPG `M` with
`4 ≤ |V| ≤ |V₀|` lies in `eMPGN4` iff for `Q := M - {e}`, every `T_g ∈ GT2g Q` extended to an
`RGBTiling` with `2` green and `2` blue outer edges has an even simple red `a`-`b` path. -/
theorem isExtremumNon4ColorableMPG_iff_necsuf_ii_dart [Finite V] {V₀ : Type*}
    {G₀ : SimpleGraph V₀} {M₀ : PlanarMap G₀} (hEP₀ : IsExtremumNon4ColorableMPG M₀)
    {G : SimpleGraph V} {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V)
    (hle : Nat.card V ≤ Nat.card V₀) (d₀ : G.Dart) :
    let Q := deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
      (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd)
    let d_out := deleteEdgeOuterDart hM d₀
    IsExtremumNon4ColorableMPG M ↔
      ∀ T_g ∈ GT2g Q d_out, ∀ T_rgb : RGBTiling Q d_out,
        T_rgb.colorSet .green = T_g →
        (∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) = .green ∨
          T_rgb.color (outerQuadEdge Q d_out k) = .blue) →
        ∃ P : (T_rgb.colorGraph .red).Walk d₀.fst d₀.snd,
          P.IsPath ∧ Even P.length ∧ 2 ≤ P.length := by
  intro Q d_out
  have hiff₁ := isExtremumNon4ColorableMPG_iff_gt2g_east_slash_empty hEP₀ hM hcard4 hle d₀
  have hiff₂ := colorable_four_iff_gt2g_east_or_slash_nonempty hM hcard4 d₀
  dsimp only at hiff₁ hiff₂
  rw [hiff₁, ← Set.not_nonempty_iff_eq_empty, ← hiff₂]
  constructor
  · intro hnot4
    have heq : Nat.card V = Nat.card V₀ := by
      by_contra hne
      exact hnot4 (hEP₀.colorable_four_of_lt M hM (by omega))
    have hEP : IsExtremumNon4ColorableMPG M := by
      refine ⟨hM, hnot4, fun n H MH hMH hlt ↦ ?_⟩
      rw [heq] at hlt
      exact hEP₀.colorable_four_of_lt MH hMH (by simpa [Nat.card_fin] using hlt)
    intro T_g _ T_rgb _ hgb
    exact rgb_path_deleteEdge_of_ep hEP d₀ T_rgb .red fun k hc ↦ by
      rcases hgb k with hg | hb <;> [rw [hg] at hc; rw [hb] at hc] <;> cases hc
  · intro hcond ⟨C₀⟩
    obtain ⟨T_rgb, φ, hφ, ha, hb, hgb⟩ := empty_or_mem_klein_red_color_of_col4 hM hcard4 d₀ C₀
    have hQ : IsSemiMPG Q d_out 4 := (isSemiMPG_deleteEdge hM hcard4 d₀).1
    have hcount0 : outerQuadColorCount T_rgb .red = 0 := by
      rw [outerQuadColorCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro k _ hc
      rcases hgb k with hg | hb' <;> [rw [hg] at hc; rw [hb'] at hc] <;> cases hc
    have hcount_g_even := even_outerQuadColorCount hQ T_rgb .green
    have hsum := sum_outerQuadColorCount T_rgb
    have hcount_g_cases : outerQuadColorCount T_rgb .green = 0 ∨
        outerQuadColorCount T_rgb .green = 2 ∨ outerQuadColorCount T_rgb .green = 4 := by
      obtain ⟨kg, hkg⟩ := hcount_g_even; omega
    have hc2 : outerQuadColorCount T_rgb .green = 2 := by
      rcases hcount_g_cases with h0 | h2 | h4
      · exfalso
        have hblue4 : outerQuadColorCount T_rgb .blue = 4 := by omega
        rw [outerQuadColorCount_def] at hblue4
        have hall := Finset.eq_univ_of_card _ (hblue4.trans (Fintype.card_fin 4).symm)
        have h0b : T_rgb.color (outerQuadEdge Q d_out 0) = .blue := by
          have hm := Finset.mem_univ (0 : Fin 4)
          rw [← hall, Finset.mem_filter] at hm
          exact hm.2
        have h1b : T_rgb.color (outerQuadEdge Q d_out 1) = .blue := by
          have hm := Finset.mem_univ (1 : Fin 4)
          rw [← hall, Finset.mem_filter] at hm
          exact hm.2
        obtain ⟨_, haS, hSb, _, _⟩ := ediamond_outer_adjs hM d₀
        have hneS := ne_edge_of_adj_third haS hSb.symm
        have hquad := deleteEdge_outerQuadEdge_eq hM hcard4 d₀
        have h0k := hφ (deleteEdge_adj_of_ne d₀ haS hneS.1)
        have h1k := hφ (deleteEdge_adj_of_ne d₀ hSb hneS.2)
        rw [← hquad.1, h0b] at h0k
        rw [← hquad.2.1, h1b] at h1k
        have hdiff_ab : φ d₀.snd - φ d₀.fst = EdgeColor.blue.toKlein + EdgeColor.blue.toKlein := by
          calc φ d₀.snd - φ d₀.fst
            _ = (φ (M.facePerm d₀.symm).snd - φ d₀.fst) +
                (φ d₀.snd - φ (M.facePerm d₀.symm).snd) := by abel
            _ = _ := congrArg₂ (· + ·) h0k h1k
        rw [ha, hb, sub_zero, klein_add_self_zero] at hdiff_ab
        exact EdgeColor.toKlein_ne_zero .red hdiff_ab
      · exact h2
      · exfalso
        rw [outerQuadColorCount_def] at h4
        have hall := Finset.eq_univ_of_card _ (h4.trans (Fintype.card_fin 4).symm)
        have h0g : T_rgb.color (outerQuadEdge Q d_out 0) = .green := by
          have hm := Finset.mem_univ (0 : Fin 4)
          rw [← hall, Finset.mem_filter] at hm
          exact hm.2
        have h1g : T_rgb.color (outerQuadEdge Q d_out 1) = .green := by
          have hm := Finset.mem_univ (1 : Fin 4)
          rw [← hall, Finset.mem_filter] at hm
          exact hm.2
        obtain ⟨_, haS, hSb, _, _⟩ := ediamond_outer_adjs hM d₀
        have hneS := ne_edge_of_adj_third haS hSb.symm
        have hquad := deleteEdge_outerQuadEdge_eq hM hcard4 d₀
        have h0k := hφ (deleteEdge_adj_of_ne d₀ haS hneS.1)
        have h1k := hφ (deleteEdge_adj_of_ne d₀ hSb hneS.2)
        rw [← hquad.1, h0g] at h0k
        rw [← hquad.2.1, h1g] at h1k
        have hdiff_ab :
            φ d₀.snd - φ d₀.fst = EdgeColor.green.toKlein + EdgeColor.green.toKlein := by
          calc φ d₀.snd - φ d₀.fst
            _ = (φ (M.facePerm d₀.symm).snd - φ d₀.fst) +
                (φ d₀.snd - φ (M.facePerm d₀.symm).snd) := by abel
            _ = _ := congrArg₂ (· + ·) h0k h1k
        rw [ha, hb, sub_zero, klein_add_self_zero] at hdiff_ab
        exact EdgeColor.toKlein_ne_zero .red hdiff_ab
    have hTg_mem : T_rgb.colorSet .green ∈ GT2g Q d_out := by
      rw [mem_gt2g_iff]
      refine ⟨hQ.isRTilingStar_colorSet T_rgb .green, ?_⟩
      rw [← hc2, outerQuadColorCount_def]
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, RGBTiling.mem_colorSet]
      have hadj : outerQuadEdge Q d_out k ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet := by
        rw [outerQuadEdge_def]; exact ((Q.facePerm ^ k.1) d_out).adj
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hadj, h⟩⟩
    obtain ⟨P, _, hev, _⟩ := hcond (T_rgb.colorSet .green) hTg_mem T_rgb rfl hgb
    exact false_of_even_color_walk_klein T_rgb hφ .red (by rw [ha, hb, sub_zero]) P hev

/-- **Theorem `thm:R0suf` (ii'), single-dart form (`RGB2_nolineno.tex:686`)**: an MPG `M` with
`4 ≤ |V| ≤ |V₀|` lies in `eMPGN4` iff for `Q := M - {e}`, every extension `T_rgb` of every
`T_g ∈ GT2g Q` is of Type B and admits a simple Kempe path between `a` and `b` in the third
color avoiding the `4`-gon boundary (which automatically has even positive length). -/
theorem isExtremumNon4ColorableMPG_iff_necsuf_ii'_dart [Finite V] {V₀ : Type*}
    {G₀ : SimpleGraph V₀} {M₀ : PlanarMap G₀} (hEP₀ : IsExtremumNon4ColorableMPG M₀)
    {G : SimpleGraph V} {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V)
    (hle : Nat.card V ≤ Nat.card V₀) (d₀ : G.Dart) :
    let Q := deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
      (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd)
    let d_out := deleteEdgeOuterDart hM d₀
    IsExtremumNon4ColorableMPG M ↔
      ∀ T_g ∈ GT2g Q d_out, ∀ T_rgb : RGBTiling Q d_out,
        T_rgb.colorSet .green = T_g →
        T_rgb.IsTypeB ∧ ∃ c_rem : EdgeColor, c_rem ≠ .green ∧
          (∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) ≠ c_rem) ∧
          ∃ P : (T_rgb.colorGraph c_rem).Walk d₀.fst d₀.snd,
            P.IsPath ∧ Even P.length ∧ 2 ≤ P.length := by
  intro Q d_out
  have hQ : IsSemiMPG Q d_out 4 := (isSemiMPG_deleteEdge hM hcard4 d₀).1
  have hiff := isExtremumNon4ColorableMPG_iff_necsuf_ii_dart hEP₀ hM hcard4 hle d₀
  dsimp only at hiff
  rw [hiff]
  constructor
  · intro h_ii T_g hTg T_rgb hTg_eq
    have hcount_g : outerQuadColorCount T_rgb .green = 2 := by
      rw [mem_gt2g_iff] at hTg
      rw [outerQuadColorCount_def, ← hTg.2]
      congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hTg_eq, RGBTiling.mem_colorSet]
      have hadj : outerQuadEdge Q d_out k ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet := by
        rw [outerQuadEdge_def]; exact ((Q.facePerm ^ k.1) d_out).adj
      exact ⟨fun h ↦ ⟨hadj, h⟩, fun h ↦ h.2⟩
    have hex_2g : ∃ i j : Fin 4, i ≠ j ∧
        T_rgb.color (outerQuadEdge Q d_out i) = .green ∧
        T_rgb.color (outerQuadEdge Q d_out j) = .green := by
      have hcard1 : 1 < (Finset.univ.filter fun k : Fin 4 ↦
          T_rgb.color (outerQuadEdge Q d_out k) = .green).card := by
        rw [← outerQuadColorCount_def, hcount_g]; decide
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hcard1
      exact ⟨i, j, hij, (Finset.mem_filter.mp hi).2, (Finset.mem_filter.mp hj).2⟩
    obtain ⟨i, j, hij, hgi, hgj⟩ := hex_2g
    have hne_g_pair : ∃ k₀ k₁ : Fin 4, k₀ ≠ k₁ ∧ k₀ ≠ i ∧ k₀ ≠ j ∧ k₁ ≠ i ∧ k₁ ≠ j := by
      fin_cases i <;> fin_cases j
      all_goals try exact absurd rfl hij
      · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨2, 3, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨1, 3, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 3, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨1, 2, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 2, by decide, by decide, by decide, by decide, by decide⟩
      · exact ⟨0, 1, by decide, by decide, by decide, by decide, by decide⟩
    obtain ⟨k₀, k₁, hk01, hk0i, hk0j, hk1i, hk1j⟩ := hne_g_pair
    have heq_other := outerQuad_eq_of_other_two_eq hQ T_rgb
      ⟨hk01, hk0i, hk0j, hk1i, hk1j, hij⟩ (hgi.trans hgj.symm)
    let c_other := T_rgb.color (outerQuadEdge Q d_out k₀)
    have hc_other_ne : c_other ≠ .green := fun hg ↦ by
      have hcard3 : 3 ≤ (Finset.univ.filter fun k : Fin 4 ↦
          T_rgb.color (outerQuadEdge Q d_out k) = .green).card := by
        have hsub : ({i, j, k₀} : Finset (Fin 4)) ⊆ Finset.univ.filter fun k : Fin 4 ↦
            T_rgb.color (outerQuadEdge Q d_out k) = .green := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rcases hx with rfl | rfl | rfl <;> assumption
        have h3 : ({i, j, k₀} : Finset (Fin 4)).card = 3 := by
          rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · simpa using hk0j.symm
          · simp [hij, hk0i.symm]
        exact h3 ▸ Finset.card_le_card hsub
      rw [← outerQuadColorCount_def, hcount_g] at hcard3; omega
    let perm := Equiv.swap c_other EdgeColor.blue
    have hperm_g : perm .green = .green := Equiv.swap_apply_of_ne_of_ne hc_other_ne.symm (by decide)
    let T_gb := T_rgb.permute perm
    have hTgb_eq : T_gb.colorSet .green = T_g := by
      rw [← hTg_eq]; ext e
      simp only [RGBTiling.mem_colorSet]
      refine ⟨fun ⟨he, hc⟩ ↦ ⟨he, perm.injective ?_⟩, fun ⟨he, hc⟩ ↦ ⟨he, ?_⟩⟩
      · rw [RGBTiling.permute_color_of_mem _ _ he] at hc; exact hc.trans hperm_g.symm
      · rw [RGBTiling.permute_color_of_mem _ _ he, hc, hperm_g]
    have h_only_gb : ∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) = .green ∨
        T_rgb.color (outerQuadEdge Q d_out k) = c_other := fun k ↦ by
      by_cases hki : k = i
      · subst hki; exact Or.inl hgi
      · by_cases hkj : k = j
        · subst hkj; exact Or.inl hgj
        · by_cases hkk0 : k = k₀
          · subst hkk0; exact Or.inr rfl
          · have huniv : ({i, j, k₀, k₁} : Finset (Fin 4)) = Finset.univ := by
              apply Finset.eq_univ_of_card
              rw [Finset.card_insert_of_notMem (by simp [hij, hk0i.symm, hk1i.symm]),
                Finset.card_insert_of_notMem (by simp [hk0j.symm, hk1j.symm]),
                Finset.card_insert_of_notMem (by simp [hk01]), Finset.card_singleton]
              decide
            have hmem : k ∈ ({i, j, k₀, k₁} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ k
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
            rcases hmem with rfl | rfl | rfl | rfl
            · exact (hki rfl).elim
            · exact (hkj rfl).elim
            · exact (hkk0 rfl).elim
            · exact Or.inr heq_other.symm
    have hgb_cond : ∀ k : Fin 4, T_gb.color (outerQuadEdge Q d_out k) = .green ∨
        T_gb.color (outerQuadEdge Q d_out k) = .blue := fun k ↦ by
      have hadj : outerQuadEdge Q d_out k ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet := by
        rw [outerQuadEdge_def]; exact ((Q.facePerm ^ k.1) d_out).adj
      rw [RGBTiling.permute_color_of_mem _ _ hadj]
      rcases h_only_gb k with hg | ho
      · rw [hg, hperm_g]; exact Or.inl rfl
      · rw [ho]; exact Or.inr (Equiv.swap_apply_left _ _)
    obtain ⟨P, hP_path, hP_even, hP_len⟩ := h_ii T_g hTg T_gb hTgb_eq hgb_cond
    have h_col_eq : ∀ u v : V, (T_gb.colorGraph .red).Adj u v ↔
        (T_rgb.colorGraph (perm .red)).Adj u v := fun u v ↦ by
      simp only [RGBTiling.colorGraph_adj]
      refine and_congr_right fun huv ↦ ?_
      rw [RGBTiling.permute_color_of_mem _ _ huv, (Equiv.eq_symm_apply perm).symm]
      dsimp only [perm]; rw [Equiv.symm_swap]
    let hom : T_gb.colorGraph .red →g T_rgb.colorGraph (perm .red) :=
      ⟨id, fun h ↦ (h_col_eq _ _).mp h⟩
    let P_orig : (T_rgb.colorGraph (perm .red)).Walk d₀.fst d₀.snd := P.map hom
    have hP_orig_path : P_orig.IsPath := hP_path.map (fun _ _ h ↦ h)
    have hP_orig_even : Even P_orig.length := by simpa only [P_orig, Walk.length_map] using hP_even
    have hP_orig_len : 2 ≤ P_orig.length := by simpa only [P_orig, Walk.length_map] using hP_len
    let c_rem := perm .red
    have hperm_red_ne_g : c_rem ≠ .green := fun h ↦ by
      have h' : EdgeColor.red = perm .green := by
        dsimp only [c_rem] at h
        rw [← h]; exact (Equiv.swap_apply_self _ _ _).symm
      rw [hperm_g] at h'; cases h'
    have hperm_red_ne_o : c_rem ≠ c_other := fun h ↦ by
      have h' : EdgeColor.red = perm c_other := by
        dsimp only [c_rem] at h
        rw [← h]; exact (Equiv.swap_apply_self _ _ _).symm
      rw [Equiv.swap_apply_left] at h'; cases h'
    have h_not_rem : ∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) ≠ c_rem := fun k hk ↦ by
      rcases h_only_gb k with hg | ho
      · exact hperm_red_ne_g (hg.symm.trans hk).symm
      · exact hperm_red_ne_o (ho.symm.trans hk).symm
    obtain ⟨φ, hφ⟩ := hQ.exists_klein_coloring_of_rgbTiling T_rgb
    have hquad := deleteEdge_outerQuadEdge_eq hM hcard4 d₀
    obtain ⟨_, _, _, hbN, hNa⟩ := ediamond_outer_adjs hM d₀
    have hneN := ne_edge_of_adj_third hNa.symm hbN
    have hQbN := deleteEdge_adj_of_ne d₀ hbN (by simpa [Sym2.eq_swap] using hneN.2)
    have hQNa := deleteEdge_adj_of_ne d₀ hNa (by simpa [Sym2.eq_swap] using hneN.1)
    have hdiff_N : φ d₀.snd - φ d₀.fst =
        (T_rgb.color (outerQuadEdge Q d_out 3)).toKlein +
        (T_rgb.color (outerQuadEdge Q d_out 2)).toKlein := by
      have h3k := hφ hQNa
      have h2k := hφ hQbN
      rw [← hquad.2.2.2, klein_sub_comm] at h3k
      rw [← hquad.2.2.1, klein_sub_comm] at h2k
      calc φ d₀.snd - φ d₀.fst
        _ = (φ (M.facePerm d₀).snd - φ d₀.fst) + (φ d₀.snd - φ (M.facePerm d₀).snd) := by abel
        _ = _ := congrArg₂ (· + ·) h3k h2k
    have h23_eq : T_rgb.color (outerQuadEdge Q d_out 2) =
        T_rgb.color (outerQuadEdge Q d_out 3) := by
      by_contra hne23
      have hsum_rem : (T_rgb.color (outerQuadEdge Q d_out 3)).toKlein +
          (T_rgb.color (outerQuadEdge Q d_out 2)).toKlein = c_rem.toKlein := by
        have h3ne := h_not_rem 3
        have h2ne := h_not_rem 2
        have h3cov := h_only_gb 3
        have h2cov := h_only_gb 2
        have hne_go : EdgeColor.green ≠ c_other := hc_other_ne.symm
        rcases h3cov with h3g | h3o <;> rcases h2cov with h2g | h2o
        · exact (hne23 (h2g.trans h3g.symm)).elim
        · rw [h3g, h2o]
          have h3_sum := (EdgeColor.toKlein_add_three_eq_zero_iff .green c_other c_rem).mpr
            ⟨hne_go, hperm_red_ne_o.symm, hperm_red_ne_g.symm⟩
          have h := congrArg (· + c_rem.toKlein) h3_sum
          rwa [add_assoc, klein_add_self_zero, add_zero, zero_add] at h
        · rw [h3o, h2g, add_comm]
          have h3_sum := (EdgeColor.toKlein_add_three_eq_zero_iff .green c_other c_rem).mpr
            ⟨hne_go, hperm_red_ne_o.symm, hperm_red_ne_g.symm⟩
          have h := congrArg (· + c_rem.toKlein) h3_sum
          rwa [add_assoc, klein_add_self_zero, add_zero, zero_add] at h
        · exact (hne23 (h2o.trans h3o.symm)).elim
      rw [hsum_rem] at hdiff_N
      exact false_of_even_color_walk_klein T_rgb hφ c_rem hdiff_N P_orig hP_orig_even
    have h01_eq : T_rgb.color (outerQuadEdge Q d_out 0) =
        T_rgb.color (outerQuadEdge Q d_out 1) :=
      outerQuad_eq_of_other_two_eq hQ T_rgb (i₀ := 0) (i₁ := 1) (j₀ := 2) (j₁ := 3)
        (by decide) h23_eq
    have h02_ne : T_rgb.color (outerQuadEdge Q d_out 2) ≠
        T_rgb.color (outerQuadEdge Q d_out 0) := by
      intro heq02
      have hall : ∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) =
          T_rgb.color (outerQuadEdge Q d_out 2) := fun k ↦ by
        fin_cases k
        · exact heq02.symm
        · exact h01_eq.symm.trans heq02.symm
        · rfl
        · exact h23_eq.symm
      cases hc2 : T_rgb.color (outerQuadEdge Q d_out 2)
      · have : outerQuadColorCount T_rgb .green = 0 := by
          rw [outerQuadColorCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k _ hk; rw [hall k, hc2] at hk; cases hk
        rw [hcount_g] at this; cases this
      · have : outerQuadColorCount T_rgb .green = 4 := by
          rw [outerQuadColorCount_def]
          have hu : (Finset.univ.filter fun k : Fin 4 ↦
              T_rgb.color (outerQuadEdge Q d_out k) = .green) = Finset.univ := by
            rw [Finset.filter_eq_self]; intro k _; rw [hall k, hc2]
          rw [hu, Finset.card_fin]
        rw [hcount_g] at this; cases this
      · have : outerQuadColorCount T_rgb .green = 0 := by
          rw [outerQuadColorCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro k _ hk; rw [hall k, hc2] at hk; cases hk
        rw [hcount_g] at this; cases this
    have ho0 : outerEdge Q d_out 0 = outerQuadEdge Q d_out 0 := by
      rw [outerEdge_def, outerQuadEdge_def]; rfl
    have ho1 : outerEdge Q d_out 1 = outerQuadEdge Q d_out 1 := by
      rw [outerEdge_def, outerQuadEdge_def]; rfl
    have ho2 : outerEdge Q d_out 2 = outerQuadEdge Q d_out 2 := by
      rw [outerEdge_def, outerQuadEdge_def]; rfl
    have ho3 : outerEdge Q d_out 3 = outerQuadEdge Q d_out 3 := by
      rw [outerEdge_def, outerQuadEdge_def]; rfl
    have hTypeB : T_rgb.IsTypeB := by
      rw [RGBTiling.isTypeB_iff]
      refine ⟨T_rgb.color (outerQuadEdge Q d_out 2), T_rgb.color (outerQuadEdge Q d_out 0),
        h02_ne, ?_, ?_, ?_, ?_⟩
      · rw [ho2]
      · rw [ho3, h23_eq]
      · rw [ho0]
      · rw [ho1, h01_eq]
    exact ⟨hTypeB, c_rem, hperm_red_ne_g, h_not_rem, P_orig, hP_orig_path, hP_orig_even,
      hP_orig_len⟩
  · intro h_ii' T_g hTg T_rgb hTg_eq hgb
    obtain ⟨hB, c_rem, hne_g, h_not_rem, P, hP_path, hP_even, hP_len⟩ :=
      h_ii' T_g hTg T_rgb hTg_eq
    rw [RGBTiling.isTypeB_iff] at hB
    obtain ⟨c_N, c_S, hNS_ne, h2, h3, h0, h1⟩ := hB
    have ho0 : outerEdge Q d_out 0 = outerQuadEdge Q d_out 0 := by
      rw [outerEdge_def, outerQuadEdge_def]; rfl
    have ho2 : outerEdge Q d_out 2 = outerQuadEdge Q d_out 2 := by
      rw [outerEdge_def, outerQuadEdge_def]; rfl
    rw [ho2] at h2
    rw [ho0] at h0
    have hne_b : c_rem ≠ .blue := by
      have h0b := hgb 0
      have h2b := hgb 2
      rcases h0b with h0g | h0b <;> rcases h2b with h2g | h2b
      · exact (hNS_ne ((h2.symm.trans h2g).trans (h0.symm.trans h0g).symm)).elim
      · exact fun h ↦ h_not_rem 2 (h2b.trans h.symm)
      · exact fun h ↦ h_not_rem 0 (h0b.trans h.symm)
      · exact fun h ↦ h_not_rem 0 (h0b.trans h.symm)
    have hcrem_eq : c_rem = .red := by
      cases hc : c_rem
      · rfl
      · exact (hne_g hc).elim
      · exact (hne_b hc).elim
    subst hcrem_eq
    exact ⟨P, hP_path, hP_even, hP_len⟩

/-- **Theorem `thm:R0suf` (i), existential sufficient form (`RGB2_nolineno.tex:684`)**. -/
theorem isExtremumNon4ColorableMPG_iff_necsuf_i_exists [Finite V] {V₀ : Type*}
    {G₀ : SimpleGraph V₀} {M₀ : PlanarMap G₀} (hEP₀ : IsExtremumNon4ColorableMPG M₀)
    {G : SimpleGraph V} {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V)
    (hle : Nat.card V ≤ Nat.card V₀) :
    IsExtremumNon4ColorableMPG M ↔
      ∃ d₀ : G.Dart,
        let Q := deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
          (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd)
        let d_out := deleteEdgeOuterDart hM d₀
        ∀ T_r ∈ RT0r Q d_out,
          ∃ P : (edgeSubgraph (G.deleteEdges {s(d₀.fst, d₀.snd)}) T_r).Walk d₀.fst d₀.snd,
            P.IsPath ∧ Even P.length ∧ 2 ≤ P.length := by
  obtain ⟨d_any⟩ := exists_dart_of_isMPG hM hcard4
  exact ⟨fun hEP ↦
      ⟨d_any, (isExtremumNon4ColorableMPG_iff_necsuf_i_dart hEP₀ hM hcard4 hle d_any).mp hEP⟩,
    fun ⟨d₀, hd₀⟩ ↦ (isExtremumNon4ColorableMPG_iff_necsuf_i_dart hEP₀ hM hcard4 hle d₀).mpr hd₀⟩

/-- **Theorem `thm:R0suf` (i), universal necessary form (`RGB2_nolineno.tex:684`)**. -/
theorem isExtremumNon4ColorableMPG_iff_necsuf_i_forall [Finite V] {V₀ : Type*}
    {G₀ : SimpleGraph V₀} {M₀ : PlanarMap G₀} (hEP₀ : IsExtremumNon4ColorableMPG M₀)
    {G : SimpleGraph V} {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V)
    (hle : Nat.card V ≤ Nat.card V₀) :
    IsExtremumNon4ColorableMPG M ↔
      ∀ d₀ : G.Dart,
        let Q := deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
          (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd)
        let d_out := deleteEdgeOuterDart hM d₀
        ∀ T_r ∈ RT0r Q d_out,
          ∃ P : (edgeSubgraph (G.deleteEdges {s(d₀.fst, d₀.snd)}) T_r).Walk d₀.fst d₀.snd,
            P.IsPath ∧ Even P.length ∧ 2 ≤ P.length := by
  obtain ⟨d_any⟩ := exists_dart_of_isMPG hM hcard4
  exact ⟨fun hEP d₀ ↦ (isExtremumNon4ColorableMPG_iff_necsuf_i_dart hEP₀ hM hcard4 hle d₀).mp hEP,
    fun hall ↦
      (isExtremumNon4ColorableMPG_iff_necsuf_i_dart hEP₀ hM hcard4 hle d_any).mpr (hall d_any)⟩

/-- **Theorem `thm:R0suf` (ii), existential sufficient form (`RGB2_nolineno.tex:685`)**. -/
theorem isExtremumNon4ColorableMPG_iff_necsuf_ii_exists [Finite V] {V₀ : Type*}
    {G₀ : SimpleGraph V₀} {M₀ : PlanarMap G₀} (hEP₀ : IsExtremumNon4ColorableMPG M₀)
    {G : SimpleGraph V} {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V)
    (hle : Nat.card V ≤ Nat.card V₀) :
    IsExtremumNon4ColorableMPG M ↔
      ∃ d₀ : G.Dart,
        let Q := deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
          (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd)
        let d_out := deleteEdgeOuterDart hM d₀
        ∀ T_g ∈ GT2g Q d_out, ∀ T_rgb : RGBTiling Q d_out, T_rgb.colorSet .green = T_g →
          (∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) = .green ∨
            T_rgb.color (outerQuadEdge Q d_out k) = .blue) →
          ∃ P : (T_rgb.colorGraph .red).Walk d₀.fst d₀.snd,
            P.IsPath ∧ Even P.length ∧ 2 ≤ P.length := by
  obtain ⟨d_any⟩ := exists_dart_of_isMPG hM hcard4
  exact ⟨fun hEP ↦
      ⟨d_any, (isExtremumNon4ColorableMPG_iff_necsuf_ii_dart hEP₀ hM hcard4 hle d_any).mp hEP⟩,
    fun ⟨d₀, hd₀⟩ ↦ (isExtremumNon4ColorableMPG_iff_necsuf_ii_dart hEP₀ hM hcard4 hle d₀).mpr hd₀⟩

/-- **Theorem `thm:R0suf` (ii), universal necessary form (`RGB2_nolineno.tex:685`)**. -/
theorem isExtremumNon4ColorableMPG_iff_necsuf_ii_forall [Finite V] {V₀ : Type*}
    {G₀ : SimpleGraph V₀} {M₀ : PlanarMap G₀} (hEP₀ : IsExtremumNon4ColorableMPG M₀)
    {G : SimpleGraph V} {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V)
    (hle : Nat.card V ≤ Nat.card V₀) :
    IsExtremumNon4ColorableMPG M ↔
      ∀ d₀ : G.Dart,
        let Q := deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
          (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd)
        let d_out := deleteEdgeOuterDart hM d₀
        ∀ T_g ∈ GT2g Q d_out, ∀ T_rgb : RGBTiling Q d_out, T_rgb.colorSet .green = T_g →
          (∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) = .green ∨
            T_rgb.color (outerQuadEdge Q d_out k) = .blue) →
          ∃ P : (T_rgb.colorGraph .red).Walk d₀.fst d₀.snd,
            P.IsPath ∧ Even P.length ∧ 2 ≤ P.length := by
  obtain ⟨d_any⟩ := exists_dart_of_isMPG hM hcard4
  exact ⟨fun hEP d₀ ↦ (isExtremumNon4ColorableMPG_iff_necsuf_ii_dart hEP₀ hM hcard4 hle d₀).mp hEP,
    fun hall ↦
      (isExtremumNon4ColorableMPG_iff_necsuf_ii_dart hEP₀ hM hcard4 hle d_any).mpr (hall d_any)⟩

/-- **Theorem `thm:R0suf` (ii'), existential sufficient form (`RGB2_nolineno.tex:686`)**. -/
theorem isExtremumNon4ColorableMPG_iff_necsuf_ii'_exists [Finite V] {V₀ : Type*}
    {G₀ : SimpleGraph V₀} {M₀ : PlanarMap G₀} (hEP₀ : IsExtremumNon4ColorableMPG M₀)
    {G : SimpleGraph V} {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V)
    (hle : Nat.card V ≤ Nat.card V₀) :
    IsExtremumNon4ColorableMPG M ↔
      ∃ d₀ : G.Dart,
        let Q := deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
          (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd)
        let d_out := deleteEdgeOuterDart hM d₀
        ∀ T_g ∈ GT2g Q d_out, ∀ T_rgb : RGBTiling Q d_out, T_rgb.colorSet .green = T_g →
          T_rgb.IsTypeB ∧ ∃ c_rem : EdgeColor, c_rem ≠ .green ∧
            (∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) ≠ c_rem) ∧
            ∃ P : (T_rgb.colorGraph c_rem).Walk d₀.fst d₀.snd,
              P.IsPath ∧ Even P.length ∧ 2 ≤ P.length := by
  obtain ⟨d_any⟩ := exists_dart_of_isMPG hM hcard4
  exact ⟨fun hEP ↦
      ⟨d_any, (isExtremumNon4ColorableMPG_iff_necsuf_ii'_dart hEP₀ hM hcard4 hle d_any).mp hEP⟩,
    fun ⟨d₀, hd₀⟩ ↦ (isExtremumNon4ColorableMPG_iff_necsuf_ii'_dart hEP₀ hM hcard4 hle d₀).mpr hd₀⟩

/-- **Theorem `thm:R0suf` (ii'), universal necessary form (`RGB2_nolineno.tex:686`)**. -/
theorem isExtremumNon4ColorableMPG_iff_necsuf_ii'_forall [Finite V] {V₀ : Type*}
    {G₀ : SimpleGraph V₀} {M₀ : PlanarMap G₀} (hEP₀ : IsExtremumNon4ColorableMPG M₀)
    {G : SimpleGraph V} {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V)
    (hle : Nat.card V ≤ Nat.card V₀) :
    IsExtremumNon4ColorableMPG M ↔
      ∀ d₀ : G.Dart,
        let Q := deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
          (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd)
        let d_out := deleteEdgeOuterDart hM d₀
        ∀ T_g ∈ GT2g Q d_out, ∀ T_rgb : RGBTiling Q d_out, T_rgb.colorSet .green = T_g →
          T_rgb.IsTypeB ∧ ∃ c_rem : EdgeColor, c_rem ≠ .green ∧
            (∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) ≠ c_rem) ∧
            ∃ P : (T_rgb.colorGraph c_rem).Walk d₀.fst d₀.snd,
              P.IsPath ∧ Even P.length ∧ 2 ≤ P.length := by
  obtain ⟨d_any⟩ := exists_dart_of_isMPG hM hcard4
  exact ⟨fun hEP d₀ ↦ (isExtremumNon4ColorableMPG_iff_necsuf_ii'_dart hEP₀ hM hcard4 hle d₀).mp hEP,
    fun hall ↦
      (isExtremumNon4ColorableMPG_iff_necsuf_ii'_dart hEP₀ hM hcard4 hle d_any).mpr (hall d_any)⟩

private lemma not_reachable_ab_of_reachable_NS [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart)
    (T_rgb : RGBTiling (deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
      (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd))
      (deleteEdgeOuterDart hM d₀))
    (h_nored3 : T_rgb.color (outerQuadEdge (deleteEdge hM.2.1 M d₀
      (isVertexConnected_two_deleteEdge_of_three (isVertexConnected_three_of_isMPG hM hcard4)
        d₀.fst d₀.snd)) (deleteEdgeOuterDart hM d₀) 3) ≠ .red)
    (hreach_NS : (T_rgb.colorGraph .red).Reachable
      (M.facePerm d₀).snd (M.facePerm d₀.symm).snd) :
    ¬ (T_rgb.colorGraph .red).Reachable d₀.fst d₀.snd := by
  classical
  let h2_del := isVertexConnected_two_deleteEdge_of_three
    (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd
  let Q := deleteEdge hM.2.1 M d₀ h2_del
  let d_out := deleteEdgeOuterDart hM d₀
  obtain ⟨_, _, _, hQNa⟩ := deleteEdge_quad_adjs hM d₀
  have hQ : IsSemiMPG Q d_out 4 := (isSemiMPG_deleteEdge hM hcard4 d₀).1
  have hquad := deleteEdge_outerQuadEdge_eq hM hcard4 d₀
  obtain ⟨φ, hφ⟩ := hQ.exists_klein_coloring_of_rgbTiling T_rgb
  let N := (M.facePerm d₀).snd
  have hnot_aN : ¬ (T_rgb.colorGraph .red).Reachable d₀.fst N := fun ⟨p⟩ ↦ by
    have hwalk : ∀ {u w : V}, (T_rgb.colorGraph .red).Walk u w →
        EdgeColor.red.grandProj (φ w) = EdgeColor.red.grandProj (φ u) := by
      intro u w q
      induction q with
      | nil => rfl
      | @cons x y _ hxy _ ih =>
        have hxy' := (T_rgb.colorGraph_adj .red x y).mp hxy
        have hd : EdgeColor.red.grandProj (φ y - φ x) = 0 := by
          rw [hφ hxy'.1, hxy'.2, (EdgeColor.grandProj_eq_zero_iff .red .red).mpr rfl]
        rw [map_sub, sub_eq_zero] at hd; exact ih.trans hd
    have h0 : EdgeColor.red.grandProj (φ d₀.fst - φ N) = 0 := by
      rw [map_sub, hwalk p, sub_self]
    rw [hφ hQNa, ← hquad.2.2.2] at h0
    exact h_nored3 ((EdgeColor.grandProj_eq_zero_iff .red _).mp h0)
  rintro ⟨Pab⟩
  obtain ⟨pSN⟩ := hreach_NS.symm
  let hom : T_rgb.colorGraph .red →g G.deleteEdges {s(d₀.fst, d₀.snd)} :=
    ⟨id, fun h ↦ ((T_rgb.colorGraph_adj .red _ _).mp h).1⟩
  have ha_eq : d₀.fst = ((Q.facePerm ^ 0) d_out).fst := by
    rw [pow_zero, Perm.one_apply, ← dartInclDeleteEdge_fst d₀ d_out,
      (deleteEdge_step0 hM hcard4 d₀).1, M.facePerm_fst d₀.symm]; rfl
  have hb_eq : d₀.snd = ((Q.facePerm ^ 2) d_out).fst :=
    ((isSemiMPG_deleteEdge hM hcard4 d₀).2.2.1).symm
  have hS_eq : (M.facePerm d₀.symm).snd = ((Q.facePerm ^ 1) d_out).fst := by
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
  exact hnot_aN ((Pab.takeUntil x hxP).reachable.trans (pSN.dropUntil x hxQ).reachable)

private lemma switch_red_at_a_of_nored [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart)
    (T_rgb : RGBTiling (deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
      (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd))
      (deleteEdgeOuterDart hM d₀))
    (h_nored : ∀ k : Fin 4, T_rgb.color (outerQuadEdge (deleteEdge hM.2.1 M d₀
      (isVertexConnected_two_deleteEdge_of_three (isVertexConnected_three_of_isMPG hM hcard4)
        d₀.fst d₀.snd)) (deleteEdgeOuterDart hM d₀) k) ≠ .red)
    (hnot_ab : ¬ (T_rgb.colorGraph .red).Reachable d₀.fst d₀.snd) :
    let h3 := isVertexConnected_three_of_isMPG hM hcard4
    let h2_del := isVertexConnected_two_deleteEdge_of_three h3 d₀.fst d₀.snd
    let Q := deleteEdge hM.2.1 M d₀ h2_del
    let d_out := deleteEdgeOuterDart hM d₀
    ∃ T₁ : RGBTiling Q d_out,
      (T₁.color (outerQuadEdge Q d_out 0)).toKlein =
        (T_rgb.color (outerQuadEdge Q d_out 0)).toKlein + EdgeColor.red.toKlein ∧
      T₁.color (outerQuadEdge Q d_out 1) = T_rgb.color (outerQuadEdge Q d_out 1) ∧
      T₁.color (outerQuadEdge Q d_out 2) = T_rgb.color (outerQuadEdge Q d_out 2) ∧
      (T₁.color (outerQuadEdge Q d_out 3)).toKlein =
        (T_rgb.color (outerQuadEdge Q d_out 3)).toKlein + EdgeColor.red.toKlein := by
  classical
  obtain ⟨hQaS, hQSb, hQbN, hQNa⟩ := deleteEdge_quad_adjs hM d₀
  have hQ := (isSemiMPG_deleteEdge hM hcard4 d₀).1
  have hquad := deleteEdge_outerQuadEdge_eq hM hcard4 d₀
  let Q := deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
    (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd)
  let d_out := deleteEdgeOuterDart hM d₀
  obtain ⟨φ, hφ⟩ := hQ.exists_klein_coloring_of_rgbTiling T_rgb
  let N := (M.facePerm d₀).snd
  let S := (M.facePerm d₀.symm).snd
  have hwalk_const : ∀ {u w : V}, (T_rgb.colorGraph .red).Walk u w →
      EdgeColor.red.grandProj (φ w) = EdgeColor.red.grandProj (φ u) := by
    intro u w q
    induction q with
    | nil => rfl
    | @cons x y _ hxy _ ih =>
      have hxy' := (T_rgb.colorGraph_adj .red x y).mp hxy
      have hd : EdgeColor.red.grandProj (φ y - φ x) = 0 := by
        rw [hφ hxy'.1, hxy'.2, (EdgeColor.grandProj_eq_zero_iff .red .red).mpr rfl]
      rw [map_sub, sub_eq_zero] at hd; exact ih.trans hd
  have hnot_aS : ¬ (T_rgb.colorGraph .red).Reachable d₀.fst S := fun ⟨p⟩ ↦ by
    have hp := hwalk_const p
    have h0 : EdgeColor.red.grandProj (φ S - φ d₀.fst) = 0 := by rw [map_sub, hp, sub_self]
    rw [hφ hQaS, ← hquad.1] at h0
    exact h_nored 0 ((EdgeColor.grandProj_eq_zero_iff .red _).mp h0)
  have hnot_aN : ¬ (T_rgb.colorGraph .red).Reachable d₀.fst N := fun ⟨p⟩ ↦ by
    have hp := hwalk_const p
    have h0 : EdgeColor.red.grandProj (φ d₀.fst - φ N) = 0 := by rw [map_sub, hp, sub_self]
    rw [hφ hQNa, ← hquad.2.2.2] at h0
    exact h_nored 3 ((EdgeColor.grandProj_eq_zero_iff .red _).mp h0)
  obtain ⟨T₁, φ', hφ'_spec, hT₁, _⟩ := switch_color_eq hQ T_rgb d₀.fst .red hφ
  have haa : (T_rgb.colorGraph .red).Reachable d₀.fst d₀.fst := .refl _
  refine ⟨T₁, ?_, ?_, ?_, ?_⟩
  · rw [hquad.1, ← hT₁ hQaS, (hφ'_spec S).2 hnot_aS, (hφ'_spec d₀.fst).1 haa, ← hφ hQaS]
    rw [sub_eq_add_neg, sub_eq_add_neg, klein_neg_self, klein_neg_self]; abel
  · apply EdgeColor.toKlein_injective
    rw [hquad.2.1, ← hT₁ hQSb, (hφ'_spec d₀.snd).2 hnot_ab, (hφ'_spec S).2 hnot_aS, hφ hQSb]
  · apply EdgeColor.toKlein_injective
    rw [hquad.2.2.1, ← hT₁ hQbN, (hφ'_spec N).2 hnot_aN, (hφ'_spec d₀.snd).2 hnot_ab, hφ hQbN]
  · rw [hquad.2.2.2, ← hT₁ hQNa, (hφ'_spec d₀.fst).1 haa, (hφ'_spec N).2 hnot_aN, ← hφ hQNa]
    abel

/-- **Remark `RGB2_nolineno.tex:730` (`4b` + $K_r|_S^N$ ⇒ $\mathcal{GT}^{<}_{2g}$)**: if a `4b`
`RGBTiling` on `M - {e}` contains a red path between `N` and `S`, switching at `a` yields an
`RGBTiling` in `GT2gDir .east`. -/
theorem exists_gt2gDir_east_of_fourBlue_reachable_NS [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart)
    {T_rgb : RGBTiling (deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
      (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd))
      (deleteEdgeOuterDart hM d₀)}
    (h4b : T_rgb ∈ RGBT4 _ _ .blue)
    (hreach_NS : (T_rgb.colorGraph .red).Reachable
      (M.facePerm d₀).snd (M.facePerm d₀.symm).snd) :
    (GT2gDir (deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
      (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd))
      (deleteEdgeOuterDart hM d₀) .east).Nonempty := by
  rw [mem_rgbT4_iff, outerQuadColorCount_def] at h4b
  have hall := Finset.eq_univ_of_card _ (h4b.trans (Fintype.card_fin 4).symm)
  let Q := deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
    (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd)
  let d_out := deleteEdgeOuterDart hM d₀
  have hQ := (isSemiMPG_deleteEdge hM hcard4 d₀).1
  have hblue : ∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) = .blue := fun k ↦ by
    have hm := Finset.mem_univ k
    rw [← hall, Finset.mem_filter] at hm
    exact hm.2
  obtain ⟨T₁, h10, h11, h12, h13⟩ := switch_red_at_a_of_nored hM hcard4 d₀ T_rgb
    (fun k hc ↦ by rw [hblue k] at hc; cases hc)
    (not_reachable_ab_of_reachable_NS hM hcard4 d₀ T_rgb
      (fun hc ↦ by rw [hblue 3] at hc; cases hc) hreach_NS)
  have hc0 : T₁.color (outerQuadEdge Q d_out 0) = .green := EdgeColor.toKlein_injective <| by
    rw [h10, hblue 0]; exact klein_add_colors.2.2
  have hc1 : T₁.color (outerQuadEdge Q d_out 1) = .blue := h11.trans (hblue 1)
  have hc2 : T₁.color (outerQuadEdge Q d_out 2) = .blue := h12.trans (hblue 2)
  have hc3 : T₁.color (outerQuadEdge Q d_out 3) = .green := EdgeColor.toKlein_injective <| by
    rw [h13, hblue 3]; exact klein_add_colors.2.2
  refine ⟨T₁.colorSet .green, (mem_gt2gDir_iff_exists_rgbT2Dir hQ .east _).mpr
    ⟨T₁, mem_rgbT2Dir_iff.mpr fun k ↦ ?_, rfl⟩⟩
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  · rw [show (⟨0, hk⟩ : Fin 4) = 0 from rfl, hc0, PairDir.memIndex_east]
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
  · rw [show (⟨1, hk⟩ : Fin 4) = 1 from rfl, hc1, PairDir.memIndex_east]
    constructor
    · intro h; cases h
    · intro h; rcases h with h | h <;> cases h
  · rw [show (⟨2, hk⟩ : Fin 4) = 2 from rfl, hc2, PairDir.memIndex_east]
    constructor
    · intro h; cases h
    · intro h; rcases h with h | h <;> cases h
  · rw [show (⟨3, hk⟩ : Fin 4) = 3 from rfl, hc3, PairDir.memIndex_east]
    exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ rfl⟩
  · omega

/-- **Remark `RGB2_nolineno.tex:730` ($T_{rgb}^\wedge(Q)_{2g2b}$ + $K_r|_S^N$ ⇒
$\mathcal{GT}^{//}_{2g}$)**: if a North-`2g`/South-`2b` `RGBTiling` on `M - {e}` contains a red
path between `N` and `S`, switching at `a` yields `GT2gDir .backslash` and permuting
`.green ↔ .blue` yields `GT2gDir .slash`. -/
theorem exists_gt2gDir_slash_of_north_reachable_NS [Finite V] {G : SimpleGraph V}
    {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart)
    {T_rgb : RGBTiling (deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
      (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd))
      (deleteEdgeOuterDart hM d₀)}
    (hN : T_rgb ∈ RGBT2Dir (deleteEdge hM.2.1 M d₀
      (isVertexConnected_two_deleteEdge_of_three (isVertexConnected_three_of_isMPG hM hcard4)
        d₀.fst d₀.snd)) (deleteEdgeOuterDart hM d₀) .green .north)
    (hS : ∀ k : Fin 4, PairDir.south.memIndex k → T_rgb.color (outerQuadEdge (deleteEdge hM.2.1 M d₀
      (isVertexConnected_two_deleteEdge_of_three (isVertexConnected_three_of_isMPG hM hcard4)
        d₀.fst d₀.snd)) (deleteEdgeOuterDart hM d₀) k) = .blue)
    (hreach_NS : (T_rgb.colorGraph .red).Reachable
      (M.facePerm d₀).snd (M.facePerm d₀.symm).snd) :
    (GT2gDir (deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
      (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd))
      (deleteEdgeOuterDart hM d₀) .slash).Nonempty := by
  rw [mem_rgbT2Dir_iff] at hN
  let Q := deleteEdge hM.2.1 M d₀ (isVertexConnected_two_deleteEdge_of_three
    (isVertexConnected_three_of_isMPG hM hcard4) d₀.fst d₀.snd)
  let d_out := deleteEdgeOuterDart hM d₀
  have hQ := (isSemiMPG_deleteEdge hM hcard4 d₀).1
  have hc0 : T_rgb.color (outerQuadEdge Q d_out 0) = .blue :=
    hS 0 ((PairDir.memIndex_south _).mpr (Or.inl rfl))
  have hc1 : T_rgb.color (outerQuadEdge Q d_out 1) = .blue :=
    hS 1 ((PairDir.memIndex_south _).mpr (Or.inr rfl))
  have hc2 : T_rgb.color (outerQuadEdge Q d_out 2) = .green :=
    (hN 2).mpr ((PairDir.memIndex_north _).mpr (Or.inl rfl))
  have hc3 : T_rgb.color (outerQuadEdge Q d_out 3) = .green :=
    (hN 3).mpr ((PairDir.memIndex_north _).mpr (Or.inr rfl))
  have h_nored : ∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) ≠ .red := by
    intro k hc
    rcases k with ⟨_ | _ | _ | _ | k, hk⟩
    · rw [show (⟨0, hk⟩ : Fin 4) = 0 from rfl, hc0] at hc; cases hc
    · rw [show (⟨1, hk⟩ : Fin 4) = 1 from rfl, hc1] at hc; cases hc
    · rw [show (⟨2, hk⟩ : Fin 4) = 2 from rfl, hc2] at hc; cases hc
    · rw [show (⟨3, hk⟩ : Fin 4) = 3 from rfl, hc3] at hc; cases hc
    · omega
  obtain ⟨T₁, h10, h11, h12, h13⟩ := switch_red_at_a_of_nored hM hcard4 d₀ T_rgb h_nored
    (not_reachable_ab_of_reachable_NS hM hcard4 d₀ T_rgb (h_nored 3) hreach_NS)
  have hd0 : T₁.color (outerQuadEdge Q d_out 0) = .green := EdgeColor.toKlein_injective <| by
    rw [h10, hc0]; exact klein_add_colors.2.2
  have hd1 : T₁.color (outerQuadEdge Q d_out 1) = .blue := h11.trans hc1
  have hd2 : T₁.color (outerQuadEdge Q d_out 2) = .green := h12.trans hc2
  have hd3 : T₁.color (outerQuadEdge Q d_out 3) = .blue := EdgeColor.toKlein_injective <| by
    rw [h13, hc3, add_comm]; exact klein_add_colors.1
  let T₂ := T₁.permute (Equiv.swap EdgeColor.green EdgeColor.blue)
  refine ⟨T₂.colorSet .green, (mem_gt2gDir_iff_exists_rgbT2Dir hQ .slash _).mpr
    ⟨T₂, mem_rgbT2Dir_iff.mpr fun k ↦ ?_, rfl⟩⟩
  have hadj : outerQuadEdge Q d_out k ∈ (G.deleteEdges {s(d₀.fst, d₀.snd)}).edgeSet := by
    rw [outerQuadEdge_def]; exact ((Q.facePerm ^ k.1) d_out).adj
  rw [RGBTiling.permute_color_of_mem _ _ hadj]
  rcases k with ⟨_ | _ | _ | _ | k, hk⟩
  · rw [show (⟨0, hk⟩ : Fin 4) = 0 from rfl, hd0, Equiv.swap_apply_left, PairDir.memIndex_slash]
    constructor
    · intro h; cases h
    · intro h; rcases h with h | h <;> cases h
  · rw [show (⟨1, hk⟩ : Fin 4) = 1 from rfl, hd1, Equiv.swap_apply_right, PairDir.memIndex_slash]
    exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
  · rw [show (⟨2, hk⟩ : Fin 4) = 2 from rfl, hd2, Equiv.swap_apply_left, PairDir.memIndex_slash]
    constructor
    · intro h; cases h
    · intro h; rcases h with h | h <;> cases h
  · rw [show (⟨3, hk⟩ : Fin 4) = 3 from rfl, hd3, Equiv.swap_apply_right, PairDir.memIndex_slash]
    exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ rfl⟩
  · omega

/-- **Remark `RGB2_nolineno.tex:728-731`**: whenever $\mathcal{GT}^{<}_{2g}(M - \{e\}) =
\mathcal{GT}^{//}_{2g}(M - \{e\}) = \emptyset$:
1. No `T_rgb ∈ RGBT0 (M - {e}) .red` (covering `4b`, `4g`, and `2g2b`) admits a red Kempe path
   between `N` and `S`;
2. Every `T_rgb : RGBTiling (M - {e})` admits a `c`-colored Kempe path between `a` and `b` for
   every color `c` absent from the four surrounding edges of `Ω` (in particular, `K_r|_a^b` for
   every `T_rgb ∈ RGBT0 (M - {e}) .red`). -/
theorem empty_east_slash_implies_not_reachable_NS_and_reachable_ab [Finite V]
    {G : SimpleGraph V} {M : PlanarMap G} (hM : IsMPG M) (hcard4 : 4 ≤ Nat.card V) (d₀ : G.Dart)
    (h_empty :
      let h3 := isVertexConnected_three_of_isMPG hM hcard4
      let h2_del := isVertexConnected_two_deleteEdge_of_three h3 d₀.fst d₀.snd
      let Q := deleteEdge hM.2.1 M d₀ h2_del
      let d_out := deleteEdgeOuterDart hM d₀
      GT2gDir Q d_out .east = ∅ ∧ GT2gDir Q d_out .slash = ∅) :
    let h3 := isVertexConnected_three_of_isMPG hM hcard4
    let h2_del := isVertexConnected_two_deleteEdge_of_three h3 d₀.fst d₀.snd
    let Q := deleteEdge hM.2.1 M d₀ h2_del
    let d_out := deleteEdgeOuterDart hM d₀
    (∀ T_rgb ∈ RGBT0 Q d_out .red,
      ¬ (T_rgb.colorGraph .red).Reachable (M.facePerm d₀).snd (M.facePerm d₀.symm).snd) ∧
    (∀ T_rgb : RGBTiling Q d_out, ∀ c : EdgeColor,
      (∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) ≠ c) →
      (T_rgb.colorGraph c).Reachable d₀.fst d₀.snd) := by
  classical
  intro h3 h2_del Q d_out
  have hQ : IsSemiMPG Q d_out 4 := (isSemiMPG_deleteEdge hM hcard4 d₀).1
  have hnot4 : ¬ G.Colorable 4 := by
    have hiff := colorable_four_iff_gt2g_east_or_slash_nonempty hM hcard4 d₀
    dsimp only at h_empty hiff ⊢
    rw [hiff, h_empty.1, h_empty.2, Set.union_self, Set.not_nonempty_iff_eq_empty]
  have hreach_ab : ∀ (T_rgb : RGBTiling Q d_out) (c : EdgeColor),
      (∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) ≠ c) →
      (T_rgb.colorGraph c).Reachable d₀.fst d₀.snd := by
    intro T_rgb c _
    by_contra hnot_ab
    obtain ⟨φ, hφ⟩ := hQ.exists_klein_coloring_of_rgbTiling T_rgb
    have hφ_ab : φ d₀.fst = φ d₀.snd := by
      by_contra hne_ab
      refine hnot4 ⟨Coloring.mk (fun v ↦ fin4EquivKlein.symm (φ v)) fun {u v} huv heq ↦ ?_⟩
      have hφ_eq : φ u = φ v := fin4EquivKlein.symm.injective heq
      by_cases hed : s(u, v) = s(d₀.fst, d₀.snd)
      · rcases Sym2.eq_iff.mp hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hne_ab hφ_eq
        · exact hne_ab hφ_eq.symm
      · have hdiff := hφ (deleteEdge_adj_of_ne d₀ huv hed)
        rw [hφ_eq, sub_self] at hdiff
        exact EdgeColor.toKlein_ne_zero _ hdiff.symm
    obtain ⟨T₁, φ', hφ'_spec, hT₁, _⟩ := switch_color_eq hQ T_rgb d₀.fst c hφ
    refine hnot4 ⟨Coloring.mk (fun v ↦ fin4EquivKlein.symm (φ' v)) fun {u v} huv heq ↦ ?_⟩
    have hφ'_eq : φ' u = φ' v := fin4EquivKlein.symm.injective heq
    by_cases hed : s(u, v) = s(d₀.fst, d₀.snd)
    · have hne'_ab : φ' d₀.fst ≠ φ' d₀.snd := by
        rw [(hφ'_spec d₀.fst).1 (.refl _), (hφ'_spec d₀.snd).2 hnot_ab, hφ_ab]
        intro h
        have h0 : c.toKlein = 0 := by
          calc c.toKlein = (φ d₀.snd + c.toKlein) - φ d₀.snd := by abel
            _ = φ d₀.snd - φ d₀.snd := by rw [h]
            _ = 0 := sub_self _
        exact EdgeColor.toKlein_ne_zero c h0
      rcases Sym2.eq_iff.mp hed with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne'_ab hφ'_eq
      · exact hne'_ab hφ'_eq.symm
    · have hdiff := hT₁ (deleteEdge_adj_of_ne d₀ huv hed)
      rw [hφ'_eq, sub_self] at hdiff
      exact EdgeColor.toKlein_ne_zero _ hdiff.symm
  refine ⟨fun T_rgb hT0 hNS ↦ ?_, hreach_ab⟩
  have h_nored : ∀ k : Fin 4, T_rgb.color (outerQuadEdge Q d_out k) ≠ .red := by
    rw [mem_rgbT0_iff, outerQuadColorCount_def, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff] at hT0
    intro k hk
    exact hT0 (Finset.mem_univ k) hk
  have hnot_ab := not_reachable_ab_of_reachable_NS hM hcard4 d₀ T_rgb (h_nored 3) hNS
  exact hnot_ab (hreach_ab T_rgb .red h_nored)

end NecSufConditions

end Papers.arxiv_2309_09999
