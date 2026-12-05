module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shu-Chung Liu, "A renewal approach to prove the Four Color Theorem unplugged, Part II: R/G/B
Kempe chains in an extremum non-4-colorable MPG", arXiv:2309.09999 (v1),
https://arxiv.org/abs/2309.09999. Original paper copyright (c) 2023 Shu-Chung Liu, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2309_09999.ExtremumMPG

import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapSurgery
import Papers.arxiv_2309_09999.CycleSeparation
import Papers.arxiv_2309_09999.FourCycleSplit

/-!
# Triviality of `4`-Cycles in $EP$ (`thm:trivial4cycle`)

Formalizes Section 14 (*"4-cycles in $EP$"*, `RGB2_nolineno.tex:863-890`) of `arXiv:2309.09999v1`:

1. **Diagonal Exclusion and Diamond Bound (`four_cycle_diamond_of_adj_diag`)**: if `a-b-c-d-a`
   is a `4`-cycle in an extremum non-`4`-colorable MPG `EP` and `ac` is an edge, then `bd` is not
   an edge and `{a, b, c, d}` bounds a single $e$-diamond along `ac`.
2. **Kempe-Chain Gluing Contradiction and Main Theorem (`trivial_four_cycle_of_ep`)**: proves
   Theorem `thm:trivial4cycle`, showing that every `4`-cycle `a-b-c-d-a` in `EP` has **exactly one**
   diagonal (`ac` or `bd`) as an edge of `EP` and induces a single diamond in `M`.

## Main declarations

* `Papers.«arxiv-2309.09999».four_cycle_diamond_of_adj_diag`
* `Papers.«arxiv-2309.09999».trivial_four_cycle_of_ep`
-/

public section

namespace Papers.arxiv_2309_09999

open Equiv Equiv.Perm SimpleGraph

/-! ### 1. Diagonal Case (`G.Adj a c`) -/

section DiagonalCase

variable {V : Type*}

/-- If `a-b-c-d-a` is a `4`-cycle of pairwise distinct vertices in `EP` and `G.Adj a c`, then
`¬ G.Adj b d` and `{a, b, c, d}` bounds the `ac`-diamond in `M`. -/
theorem four_cycle_diamond_of_adj_diag [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) {a b c d : V} (hbd_ne : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hac : G.Adj a c) :
    ¬ G.Adj b d ∧
      ({(M.facePerm ⟨(a, c), hac⟩).snd, (M.facePerm ⟨(c, a), hac.symm⟩).snd} : Set V) =
        {b, d} := by
  let dac : G.Dart := ⟨(a, c), hac⟩
  have htri_b := no_separating_triangle_of_ep hEP hac hbc.symm hab.symm
  have htri_d := no_separating_triangle_of_ep hEP hac hcd hda
  have hpair : ({(M.facePerm dac).snd, (M.facePerm dac.symm).snd} : Set V) = {b, d} := by
    rcases htri_b with hb1 | hb2 <;> rcases htri_d with hd1 | hd2
    · exact (hbd_ne (hb1.symm.trans hd1)).elim
    · rw [show (M.facePerm dac).snd = b from hb1, show (M.facePerm dac.symm).snd = d from hd2]
    · rw [show (M.facePerm dac).snd = d from hd1, show (M.facePerm dac.symm).snd = b from hb2,
        Set.pair_comm]
    · exact (hbd_ne (hb2.symm.trans hd2)).elim
  have hnot_opp := not_adj_ediamond_opposite_of_ep hEP dac
  have hnot_bd : ¬ G.Adj b d := by
    intro hbd
    rcases htri_b with hb1 | hb2 <;> rcases htri_d with hd1 | hd2
    · exact hbd_ne (hb1.symm.trans hd1)
    · rw [show (M.facePerm dac).snd = b from hb1,
        show (M.facePerm dac.symm).snd = d from hd2] at hnot_opp
      exact hnot_opp hbd
    · rw [show (M.facePerm dac).snd = d from hd1,
        show (M.facePerm dac.symm).snd = b from hb2] at hnot_opp
      exact hnot_opp hbd.symm
    · exact hbd_ne (hb2.symm.trans hd2)
  exact ⟨hnot_bd, hpair⟩

end DiagonalCase

/-! ### 3. Kempe Switching on `4`-Semi-MPGs and Gluing Contradiction (`thm:trivial4cycle`) -/

section FourCycleProof

variable {V : Type*}

private lemma kempe_switch_coloring {G : SimpleGraph V} (C : G.Coloring (Fin 4))
    (c₁ c₂ : Fin 4) (v₀ : V) :
    let sub : SimpleGraph V :=
      (G.induce {x : V | C x = c₁ ∨ C x = c₂}).map (Function.Embedding.subtype _)
    ∃ C_new : G.Coloring (Fin 4),
      ∀ x, (sub.Reachable v₀ x → C_new x = Equiv.swap c₁ c₂ (C x)) ∧
           (¬ sub.Reachable v₀ x → C_new x = C x) := by
  classical
  intro sub
  have hsub_adj : ∀ {x y : V}, sub.Adj x y ↔
      G.Adj x y ∧ (C x = c₁ ∨ C x = c₂) ∧ (C y = c₁ ∨ C y = c₂) := by
    intro x y; constructor
    · rintro ⟨_, ⟨a, ha⟩, ⟨b, hb⟩, hab, rfl, rfl⟩; exact ⟨hab, ha, hb⟩
    · rintro ⟨hab, ha, hb⟩; exact ⟨hab.ne, ⟨x, ha⟩, ⟨y, hb⟩, hab, rfl, rfl⟩
  let C' : V → Fin 4 := fun x ↦ if sub.Reachable v₀ x then Equiv.swap c₁ c₂ (C x) else C x
  refine ⟨Coloring.mk C' fun {x y} hxy ↦ ?_,
    fun x ↦ ⟨fun h ↦ by change C' x = _; simp only [C', h, ↓reduceIte],
             fun h ↦ by change C' x = _; simp only [C', h, ↓reduceIte]⟩⟩
  dsimp only [C']
  by_cases hx : sub.Reachable v₀ x <;> by_cases hy : sub.Reachable v₀ y
  · simp only [hx, hy, ↓reduceIte]
    exact fun h ↦ C.valid hxy ((Equiv.swap c₁ c₂).injective h)
  · simp only [hx, hy, ↓reduceIte]; intro heq
    by_cases hx12 : C x = c₁ ∨ C x = c₂
    · have hy12 : C y = c₁ ∨ C y = c₂ := by
        rw [← heq]; rcases hx12 with h | h
        · rw [h, Equiv.swap_apply_left]; exact Or.inr rfl
        · rw [h, Equiv.swap_apply_right]; exact Or.inl rfl
      exact hy (hx.trans ((hsub_adj.mpr ⟨hxy, hx12, hy12⟩).reachable))
    · push Not at hx12; rw [Equiv.swap_apply_of_ne_of_ne hx12.1 hx12.2] at heq
      exact C.valid hxy heq
  · simp only [hx, hy, ↓reduceIte]; intro heq
    by_cases hy12 : C y = c₁ ∨ C y = c₂
    · have hx12 : C x = c₁ ∨ C x = c₂ := by
        rw [heq]; rcases hy12 with h | h
        · rw [h, Equiv.swap_apply_left]; exact Or.inr rfl
        · rw [h, Equiv.swap_apply_right]; exact Or.inl rfl
      exact hx (hy.trans ((hsub_adj.mpr ⟨hxy.symm, hy12, hx12⟩).reachable))
    · push Not at hy12; rw [Equiv.swap_apply_of_ne_of_ne hy12.1 hy12.2] at heq
      exact C.valid hxy heq
  · simp only [hx, hy, ↓reduceIte]; exact C.valid hxy

private lemma isVertexConnected_two_of_le [Finite V] {G H : SimpleGraph V}
    (hle : G ≤ H) (h2 : G.IsVertexConnected 2) : H.IsVertexConnected 2 := by
  let _ := Fintype.ofFinite V
  obtain ⟨hcard3, hconn⟩ := (isVertexConnected_two_iff_card G).mp h2
  rw [isVertexConnected_two_iff_card]
  refine ⟨hcard3, fun v ↦ ?_⟩
  have hv := hconn v
  obtain ⟨u₀⟩ := hv.nonempty
  rw [connected_iff]
  refine ⟨fun x y ↦ ?_, ⟨u₀⟩⟩
  obtain ⟨p⟩ := hv.preconnected x y
  let hom : G.induce ({v}ᶜ : Set V) →g H.induce ({v}ᶜ : Set V) := ⟨id, fun h ↦ hle h⟩
  exact ⟨p.map hom⟩

private lemma four_cycle_addChord_colorable [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) {S : Set V} (h2_S : (G.induce S).IsVertexConnected 2)
    (M_S : PlanarMap (G.induce S)) (d_out : (G.induce S).Dart)
    (hlt : Nat.card S < Nat.card V) {x₀ x₂ : S} (hx0 : d_out.fst = x₀)
    (hx2 : ((M_S.facePerm ^ 2) d_out).fst = x₂) (hne : x₀ ≠ x₂) (hnadj : ¬ G.Adj x₀.1 x₂.1) :
    ∃ C : (G.induce S).Coloring (Fin 4), C x₀ ≠ C x₂ := by
  let GS := G.induce S
  let d₂ := (M_S.facePerm ^ 2) d_out
  have hface : M_S.SameFace d_out d₂ := ⟨(2 : ℕ), by rw [zpow_natCast]⟩
  have hne_d : d_out.fst ≠ d₂.fst := by rw [hx0, hx2]; exact hne
  have hnadj_d : ¬ GS.Adj d_out.fst d₂.fst := fun h ↦ hnadj (hx0 ▸ hx2 ▸ h)
  let M' := M_S.addChord hface hne_d hnadj_d
  have h2' : (addEdgeGraph GS d_out.fst d₂.fst).IsVertexConnected 2 :=
    isVertexConnected_two_of_le (le_addEdgeGraph GS d_out.fst d₂.fst) h2_S
  obtain ⟨C'⟩ := hEP.colorable_four_of_planarMap_lt h2' M' hlt
  refine ⟨C'.comap (Hom.ofLE (le_addEdgeGraph GS d_out.fst d₂.fst)), ?_⟩
  have hadj : (addEdgeGraph GS d_out.fst d₂.fst).Adj x₀ x₂ := by
    rw [← hx0, ← hx2]; exact addEdgeGraph_adj_of_ne GS hne_d
  exact C'.valid hadj

private lemma alternating_kempe_not_both_of_quad [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart) (hmin : IsSemiMPG M d_out 4)
    (C : G.Coloring (Fin 4)) {x₀ x₁ x₂ x₃ : V}
    (hx0 : d_out.fst = x₀) (hx1 : (M.facePerm d_out).fst = x₁)
    (hx2 : ((M.facePerm ^ 2) d_out).fst = x₂) (hx3 : ((M.facePerm ^ 3) d_out).fst = x₃)
    {c₀ c₁ c₂ c₃ : Fin 4}
    (hc0 : C x₀ = c₀ ∨ C x₀ = c₂) (hc1 : C x₁ = c₁ ∨ C x₁ = c₃)
    (hdisj : c₀ ≠ c₁ ∧ c₀ ≠ c₃ ∧ c₂ ≠ c₁ ∧ c₂ ≠ c₃) :
    ¬ (((G.induce {x : V | C x = c₀ ∨ C x = c₂}).map
          (Function.Embedding.subtype _)).Reachable x₀ x₂ ∧
       ((G.induce {x : V | C x = c₁ ∨ C x = c₃}).map
          (Function.Embedding.subtype _)).Reachable x₁ x₃) := by
  rintro ⟨hr02, hr13⟩
  let sub02 := (G.induce {x : V | C x = c₀ ∨ C x = c₂}).map (Function.Embedding.subtype _)
  let sub13 := (G.induce {x : V | C x = c₁ ∨ C x = c₃}).map (Function.Embedding.subtype _)
  obtain ⟨p⟩ := hr02; obtain ⟨q⟩ := hr13
  let hom02 : sub02 →g G := ⟨id, fun {u v} h ↦ by rcases h with ⟨_, _, _, hG, rfl, rfl⟩; exact hG⟩
  let hom13 : sub13 →g G := ⟨id, fun {u v} h ↦ by rcases h with ⟨_, _, _, hG, rfl, rfl⟩; exact hG⟩
  have hcol : ∀ (a b : Fin 4) {r s : V}
      (w : ((G.induce {x : V | C x = a ∨ C x = b}).map (Function.Embedding.subtype _)).Walk r s),
      (C r = a ∨ C r = b) → ∀ z ∈ w.support, C z = a ∨ C z = b := by
    intro a b r s w; induction w with
    | nil => intro hr z hz; simpa [List.mem_singleton.mp hz] using hr
    | @cons r₁ r₂ _ h12 _ ih =>
      intro hr₁ z hz; rcases List.mem_cons.mp hz with rfl | hz'
      · exact hr₁
      · rcases h12 with ⟨_, _, b', _, _, hb⟩; exact ih (hb ▸ b'.2) z hz'
  have hdisjS : Disjoint
      (Set.range fun y : {v // v ∈ ((p.map hom02).copy hx0.symm hx2.symm).support} ↦ y.1)
      (Set.range fun y : {v // v ∈ ((q.map hom13).copy hx1.symm hx3.symm).support} ↦ y.1) := by
    rw [Set.disjoint_left]; rintro z ⟨⟨u, hu⟩, rfl⟩ ⟨⟨w, hw⟩, hwu⟩
    rw [Walk.support_copy, Walk.support_map, List.mem_map] at hu hw
    rcases hu with ⟨u', hu', rfl⟩; rcases hw with ⟨w', hw', hww'⟩
    have hcu := hcol c₀ c₂ p hc0 u' hu'
    have hcw := hcol c₁ c₃ q hc1 w' hw'
    change w = hom02 u' at hwu
    have hcw' : C w = c₁ ∨ C w = c₃ := hww' ▸ hcw
    rw [hwu] at hcw'
    change C u' = c₁ ∨ C u' = c₃ at hcw'
    rcases hcu with hc | hc <;> rcases hcw' with hd | hd
    · exact hdisj.1 (hc.symm.trans hd)
    · exact hdisj.2.1 (hc.symm.trans hd)
    · exact hdisj.2.2.1 (hc.symm.trans hd)
    · exact hdisj.2.2.2 (hc.symm.trans hd)
  exact not_disjoint_alternating_face_quad h2 M d_out (k₀ := 0) (k₁ := 1) (k₂ := 2) (k₃ := 3)
    (by decide) (by decide) (by decide) (by rw [hmin.2.2.1]; decide)
    ((p.map hom02).copy hx0.symm hx2.symm) ((q.map hom13).copy hx1.symm hx3.symm) hdisjS

private lemma exists_kempe_le_three_colors_on_quad [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart) (hmin : IsSemiMPG M d_out 4)
    (C : G.Coloring (Fin 4)) {x₀ x₁ x₂ x₃ : V}
    (hx0 : d_out.fst = x₀) (hx1 : (M.facePerm d_out).fst = x₁)
    (hx2 : ((M.facePerm ^ 2) d_out).fst = x₂) (hx3 : ((M.facePerm ^ 3) d_out).fst = x₃)
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h30 : G.Adj x₃ x₀) :
    ∃ C' : G.Coloring (Fin 4), C' x₀ = C' x₂ ∨ C' x₁ = C' x₃ := by
  by_cases h02 : C x₀ = C x₂
  · exact ⟨C, Or.inl h02⟩
  · by_cases h13 : C x₁ = C x₃
    · exact ⟨C, Or.inr h13⟩
    · let sub02 := (G.induce {x : V | C x = C x₀ ∨ C x = C x₂}).map (Function.Embedding.subtype _)
      let sub13 := (G.induce {x : V | C x = C x₁ ∨ C x = C x₃}).map (Function.Embedding.subtype _)
      by_cases hr02 : sub02.Reachable x₀ x₂
      · by_cases hr13 : sub13.Reachable x₁ x₃
        · exact (alternating_kempe_not_both_of_quad h2 M d_out hmin C hx0 hx1 hx2 hx3
            (Or.inl rfl) (Or.inl rfl)
            ⟨C.valid h01, (C.valid h30).symm, (C.valid h12).symm, C.valid h23⟩
            ⟨hr02, hr13⟩).elim
        · obtain ⟨C', hC'⟩ := kempe_switch_coloring C (C x₁) (C x₃) x₁
          refine ⟨C', Or.inr ?_⟩
          rw [(hC' x₁).1 (.refl _), Equiv.swap_apply_left, (hC' x₃).2 hr13]
      · obtain ⟨C', hC'⟩ := kempe_switch_coloring C (C x₀) (C x₂) x₀
        refine ⟨C', Or.inl ?_⟩
        rw [(hC' x₀).1 (.refl _), Equiv.swap_apply_left, (hC' x₂).2 hr02]

private lemma exists_other_color_of_three (a b c : Fin 4) :
    ∃ d : Fin 4, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> first
    | exact ⟨0, by decide, by decide, by decide⟩
    | exact ⟨1, by decide, by decide, by decide⟩
    | exact ⟨2, by decide, by decide, by decide⟩
    | exact ⟨3, by decide, by decide, by decide⟩

private lemma kempe_reach_pair_in_colors {G : SimpleGraph V} (C : G.Coloring (Fin 4))
    (c₁ c₂ : Fin 4) (v₀ x : V)
    (hr : ((G.induce {z : V | C z = c₁ ∨ C z = c₂}).map
      (Function.Embedding.subtype _)).Reachable v₀ x)
    (hv₀ : C v₀ = c₁ ∨ C v₀ = c₂) : C x = c₁ ∨ C x = c₂ := by
  obtain ⟨p⟩ := hr
  have hwalk : ∀ {r s : V}
      (q : ((G.induce {z : V | C z = c₁ ∨ C z = c₂}).map (Function.Embedding.subtype _)).Walk r s),
      (C r = c₁ ∨ C r = c₂) → C s = c₁ ∨ C s = c₂ := by
    intro r s q; induction q with
    | nil => exact id
    | @cons r₁ r₂ _ h12 _ ih =>
      intro _; rcases h12 with ⟨_, _, b, _, _, hb⟩; exact ih (hb ▸ b.2)
  exact hwalk p hv₀

private lemma fin4_quad_perm (u₁ v₁ w₁ z₁ u₂ v₂ w₂ z₂ : Fin 4)
    (h12 : u₁ ≠ v₁) (h23 : v₁ ≠ w₁) (h34 : w₁ ≠ z₁) (h41 : z₁ ≠ u₁)
    (k12 : u₂ ≠ v₂) (k23 : v₂ ≠ w₂) (k34 : w₂ ≠ z₂) (k41 : z₂ ≠ u₂)
    (he13 : u₁ = w₁ ↔ u₂ = w₂) (he24 : v₁ = z₁ ↔ v₂ = z₂) :
    ∃ σ : Equiv.Perm (Fin 4), σ u₂ = u₁ ∧ σ v₂ = v₁ ∧ σ w₂ = w₁ ∧ σ z₂ = z₁ := by
  have hcanon : ∀ (a b c d : Fin 4), a ≠ b → b ≠ c → c ≠ d → d ≠ a →
      ∃ τ : Equiv.Perm (Fin 4), τ a = 0 ∧ τ b = 1 ∧
        τ c = (if a = c then 0 else 2) ∧
        τ d = (if b = d then 1 else 3) := by
    intro a b c d hab hbc hcd hda
    let τ₁ : Equiv.Perm (Fin 4) := Equiv.swap 0 a
    let τ₂ : Equiv.Perm (Fin 4) := Equiv.swap 1 (τ₁ b) * τ₁
    have hτ₁_a : τ₁ a = 0 := Equiv.swap_apply_right 0 a
    have hτ₁_b0 : τ₁ b ≠ 0 := fun h ↦ hab (τ₁.injective (hτ₁_a.trans h.symm))
    have hτ₂_a : τ₂ a = 0 := by
      simp only [τ₂, Perm.mul_apply, hτ₁_a]
      exact Equiv.swap_apply_of_ne_of_ne (by decide) hτ₁_b0.symm
    have hτ₂_b : τ₂ b = 1 := by
      simp only [τ₂, Perm.mul_apply]; exact Equiv.swap_apply_right 1 (τ₁ b)
    have hfin4_ne01 : ∀ x : Fin 4, x ≠ 0 → x ≠ 1 → x = 2 ∨ x = 3 := by decide
    have hfin4_ne012 : ∀ x : Fin 4, x ≠ 0 → x ≠ 1 → x ≠ 2 → x = 3 := by decide
    by_cases hac : a = c
    · have hτ₂_c : τ₂ c = 0 := by rw [← hac, hτ₂_a]
      by_cases hbd : b = d
      · refine ⟨τ₂, hτ₂_a, hτ₂_b, ?_, ?_⟩
        · simp only [hac, ↓reduceIte, hτ₂_c]
        · simp only [hbd, ↓reduceIte]; rw [← hbd, hτ₂_b]
      · have hd0 : τ₂ d ≠ 0 := fun h ↦ hda (τ₂.injective (h.trans hτ₂_a.symm))
        have hd1 : τ₂ d ≠ 1 := fun h ↦ hbd (τ₂.injective (hτ₂_b.trans h.symm))
        let adj : Equiv.Perm (Fin 4) := if τ₂ d = 3 then 1 else Equiv.swap (2 : Fin 4) 3
        refine ⟨adj * τ₂, ?_, ?_, ?_, ?_⟩
        · dsimp only [Perm.mul_apply, adj]; split_ifs
          · exact hτ₂_a
          · rw [hτ₂_a]; decide
        · dsimp only [Perm.mul_apply, adj]; split_ifs
          · exact hτ₂_b
          · rw [hτ₂_b]; decide
        · dsimp only [Perm.mul_apply, adj]; simp only [hac, ↓reduceIte]; split_ifs
          · exact hτ₂_c
          · rw [hτ₂_c]; decide
        · dsimp only [Perm.mul_apply, adj]; simp only [hbd, ↓reduceIte]; split_ifs with h3
          · exact h3
          · rcases hfin4_ne01 (τ₂ d) hd0 hd1 with h2 | h3'
            · rw [h2]; decide
            · exact (h3 h3').elim
    · have hc0 : τ₂ c ≠ 0 := fun h ↦ hac (τ₂.injective (hτ₂_a.trans h.symm))
      have hc1 : τ₂ c ≠ 1 := fun h ↦ hbc (τ₂.injective (hτ₂_b.trans h.symm))
      let adj : Equiv.Perm (Fin 4) := if τ₂ c = 2 then 1 else Equiv.swap (2 : Fin 4) 3
      let τ : Equiv.Perm (Fin 4) := adj * τ₂
      have hτ_a : τ a = 0 := by
        dsimp only [τ, adj, Perm.mul_apply]
        split_ifs
        · exact hτ₂_a
        · rw [hτ₂_a]; decide
      have hτ_b : τ b = 1 := by
        dsimp only [τ, adj, Perm.mul_apply]
        split_ifs
        · exact hτ₂_b
        · rw [hτ₂_b]; decide
      have hτ_c : τ c = 2 := by
        dsimp only [τ, adj, Perm.mul_apply]
        split_ifs with h2
        · exact h2
        · rcases hfin4_ne01 (τ₂ c) hc0 hc1 with h2' | h3'
          · exact (h2 h2').elim
          · rw [h3']; decide
      refine ⟨τ, hτ_a, hτ_b, ?_, ?_⟩
      · simp only [hac, ↓reduceIte, hτ_c]
      · by_cases hbd : b = d
        · simp only [hbd, ↓reduceIte]; rw [← hbd, hτ_b]
        · simp only [hbd, ↓reduceIte]
          exact hfin4_ne012 (τ d)
            (fun h ↦ hda (τ.injective (h.trans hτ_a.symm)))
            (fun h ↦ hbd (τ.injective (hτ_b.trans h.symm)))
            (fun h ↦ hcd (τ.injective (hτ_c.trans h.symm)))
  obtain ⟨τ₁, ha1, hb1, hc1, hd1⟩ := hcanon u₁ v₁ w₁ z₁ h12 h23 h34 h41
  obtain ⟨τ₂, ha2, hb2, hc2, hd2⟩ := hcanon u₂ v₂ w₂ z₂ k12 k23 k34 k41
  refine ⟨τ₁⁻¹ * τ₂, ?_, ?_, ?_, ?_⟩ <;> simp only [Perm.mul_apply]
  · change τ₁.symm (τ₂ u₂) = u₁; rw [ha2, ← ha1, Equiv.symm_apply_apply]
  · change τ₁.symm (τ₂ v₂) = v₁; rw [hb2, ← hb1, Equiv.symm_apply_apply]
  · change τ₁.symm (τ₂ w₂) = w₁
    rw [hc2]; by_cases h1 : u₁ = w₁
    · have h2 : u₂ = w₂ := he13.mp h1
      simp only [h2, ↓reduceIte]; rw [← ha1, h1, Equiv.symm_apply_apply]
    · have h2 : u₂ ≠ w₂ := mt he13.mpr h1
      simp only [h2, ↓reduceIte]
      have h1' : τ₁ w₁ = 2 := by simpa only [h1, ↓reduceIte] using hc1
      rw [← h1', Equiv.symm_apply_apply]
  · change τ₁.symm (τ₂ z₂) = z₁
    rw [hd2]; by_cases h2 : v₁ = z₁
    · have h2' : v₂ = z₂ := he24.mp h2
      simp only [h2', ↓reduceIte]; rw [← hb1, h2, Equiv.symm_apply_apply]
    · have h2' : v₂ ≠ z₂ := mt he24.mpr h2
      simp only [h2', ↓reduceIte]
      have h2'' : τ₁ z₁ = 3 := by simpa only [h2, ↓reduceIte] using hd1
      rw [← h2'', Equiv.symm_apply_apply]

private lemma colorable_four_of_four_cycle_cut {G : SimpleGraph V} {V₁ V₂ : Set V} {a b c d : V}
    (hunion : V₁ ∪ V₂ = Set.univ) (hinter : V₁ ∩ V₂ = {a, b, c, d})
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (ha₁ : a ∈ V₁) (hb₁ : b ∈ V₁) (hc₁ : c ∈ V₁) (hd₁ : d ∈ V₁)
    (ha₂ : a ∈ V₂) (hb₂ : b ∈ V₂) (hc₂ : c ∈ V₂) (hd₂ : d ∈ V₂)
    (hadj_sub : ∀ ⦃x y : V⦄, G.Adj x y → (x ∈ V₁ ∧ y ∈ V₁) ∨ (x ∈ V₂ ∧ y ∈ V₂))
    (C₁ : (G.induce V₁).Coloring (Fin 4)) (C₂ : (G.induce V₂).Coloring (Fin 4))
    (hac_eq : C₁ ⟨a, ha₁⟩ = C₁ ⟨c, hc₁⟩ ↔ C₂ ⟨a, ha₂⟩ = C₂ ⟨c, hc₂⟩)
    (hbd_eq : C₁ ⟨b, hb₁⟩ = C₁ ⟨d, hd₁⟩ ↔ C₂ ⟨b, hb₂⟩ = C₂ ⟨d, hd₂⟩) :
    G.Colorable 4 := by
  classical
  let a₁ : V₁ := ⟨a, ha₁⟩; let b₁ : V₁ := ⟨b, hb₁⟩
  let c₁ : V₁ := ⟨c, hc₁⟩; let d₁ : V₁ := ⟨d, hd₁⟩
  let a₂ : V₂ := ⟨a, ha₂⟩; let b₂ : V₂ := ⟨b, hb₂⟩
  let c₂ : V₂ := ⟨c, hc₂⟩; let d₂ : V₂ := ⟨d, hd₂⟩
  obtain ⟨σ, hσa, hσb, hσc, hσd⟩ := fin4_quad_perm (C₁ a₁) (C₁ b₁) (C₁ c₁) (C₁ d₁)
    (C₂ a₂) (C₂ b₂) (C₂ c₂) (C₂ d₂)
    (C₁.valid hab) (C₁.valid hbc) (C₁.valid hcd) (C₁.valid hda)
    (C₂.valid hab) (C₂.valid hbc) (C₂.valid hcd) (C₂.valid hda) hac_eq hbd_eq
  let C₂' : (G.induce V₂).Coloring (Fin 4) := Coloring.mk (fun x ↦ σ (C₂ x)) fun hxy heq ↦
    C₂.valid hxy (σ.injective heq)
  let C : V → Fin 4 := fun x ↦ if hx : x ∈ V₁ then C₁ ⟨x, hx⟩ else C₂' ⟨x, by
    have hxU : x ∈ V₁ ∪ V₂ := hunion ▸ Set.mem_univ x
    exact hxU.resolve_left hx⟩
  have hagree : ∀ (x : V) (hx1 : x ∈ V₁) (hx2 : x ∈ V₂), C₁ ⟨x, hx1⟩ = C₂' ⟨x, hx2⟩ := by
    intro x hx1 hx2
    have hmem : x ∈ ({a, b, c, d} : Set V) := hinter ▸ ⟨hx1, hx2⟩
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hσa.symm
    · exact hσb.symm
    · exact hσc.symm
    · exact hσd.symm
  refine ⟨Coloring.mk C fun {x y} hxy ↦ ?_⟩
  rcases hadj_sub hxy with ⟨hx1, hy1⟩ | ⟨hx2, hy2⟩
  · have hCx : C x = C₁ ⟨x, hx1⟩ := by simp only [C, hx1, ↓reduceDIte]
    have hCy : C y = C₁ ⟨y, hy1⟩ := by simp only [C, hy1, ↓reduceDIte]
    rw [hCx, hCy]; exact C₁.valid hxy
  · have hCx : C x = C₂' ⟨x, hx2⟩ := by
      by_cases hx1 : x ∈ V₁
      · rw [show C x = C₁ ⟨x, hx1⟩ by simp only [C, hx1, ↓reduceDIte]]; exact hagree x hx1 hx2
      · simp only [C, hx1, ↓reduceDIte]
    have hCy : C y = C₂' ⟨y, hy2⟩ := by
      by_cases hy1 : y ∈ V₁
      · rw [show C y = C₁ ⟨y, hy1⟩ by simp only [C, hy1, ↓reduceDIte]]; exact hagree y hy1 hy2
      · simp only [C, hy1, ↓reduceDIte]
    rw [hCx, hCy]; exact C₂'.valid hxy

private lemma kempe_pair_or_four_of_semiMPG [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d_out : G.Dart) (hmin : IsSemiMPG M d_out 4)
    {x₀ x₁ x₂ x₃ : V} (hx0 : d_out.fst = x₀) (hx1 : (M.facePerm d_out).fst = x₁)
    (hx2 : ((M.facePerm ^ 2) d_out).fst = x₂) (hx3 : ((M.facePerm ^ 3) d_out).fst = x₃)
    (h01 : G.Adj x₀ x₁) (h12 : G.Adj x₁ x₂) (h23 : G.Adj x₂ x₃) (h30 : G.Adj x₃ x₀)
    (C : G.Coloring (Fin 4)) :
    (∃ C2 : G.Coloring (Fin 4), C2 x₀ = C2 x₂ ∧ C2 x₁ = C2 x₃) ∨
    ((∃ C13 : G.Coloring (Fin 4), C13 x₀ = C13 x₂ ∧ C13 x₁ ≠ C13 x₃) ∧
     (∃ C4 : G.Coloring (Fin 4), C4 x₀ ≠ C4 x₂ ∧ C4 x₁ ≠ C4 x₃)) ∨
    ((∃ C02 : G.Coloring (Fin 4), C02 x₀ ≠ C02 x₂ ∧ C02 x₁ = C02 x₃) ∧
     (∃ C4 : G.Coloring (Fin 4), C4 x₀ ≠ C4 x₂ ∧ C4 x₁ ≠ C4 x₃)) := by
  let subOf (B : G.Coloring (Fin 4)) (c₁ c₂ : Fin 4) : SimpleGraph V :=
    (G.induce {x : V | B x = c₁ ∨ B x = c₂}).map (Function.Embedding.subtype _)
  have hstep_02 : ∀ (A : G.Coloring (Fin 4)), A x₀ = A x₂ → A x₁ ≠ A x₃ →
      (∃ C2 : G.Coloring (Fin 4), C2 x₀ = C2 x₂ ∧ C2 x₁ = C2 x₃) ∨
      ((∃ C13 : G.Coloring (Fin 4), C13 x₀ = C13 x₂ ∧ C13 x₁ ≠ C13 x₃) ∧
       (∃ C4 : G.Coloring (Fin 4), C4 x₀ ≠ C4 x₂ ∧ C4 x₁ ≠ C4 x₃)) := by
    intro A h02 h13
    by_cases hr13 : (subOf A (A x₁) (A x₃)).Reachable x₁ x₃
    · obtain ⟨c4, hc4_0, hc4_1, hc4_3⟩ := exists_other_color_of_three (A x₀) (A x₁) (A x₃)
      have hnot04 : ¬ (subOf A (A x₀) c4).Reachable x₀ x₂ := fun hr04 ↦
        alternating_kempe_not_both_of_quad h2 M d_out hmin A hx0 hx1 hx2 hx3
          (Or.inl rfl) (Or.inl rfl)
          ⟨A.valid h01, (A.valid h30).symm, hc4_1, hc4_3⟩
          ⟨hr04, hr13⟩
      obtain ⟨C4, hC4⟩ := kempe_switch_coloring A (A x₀) c4 x₀
      have h1not : ¬ (subOf A (A x₀) c4).Reachable x₀ x₁ := fun hr ↦
        (kempe_reach_pair_in_colors A (A x₀) c4 x₀ x₁ hr (Or.inl rfl)).elim
          (A.valid h01).symm hc4_1.symm
      have h3not : ¬ (subOf A (A x₀) c4).Reachable x₀ x₃ := fun hr ↦
        (kempe_reach_pair_in_colors A (A x₀) c4 x₀ x₃ hr (Or.inl rfl)).elim
          (A.valid h30) hc4_3.symm
      exact Or.inr ⟨⟨A, h02, h13⟩, ⟨C4, by
        rw [(hC4 x₀).1 (.refl _), Equiv.swap_apply_left, (hC4 x₂).2 hnot04, ← h02]; exact hc4_0,
        by rw [(hC4 x₁).2 h1not, (hC4 x₃).2 h3not]; exact h13⟩⟩
    · obtain ⟨C2, hC2⟩ := kempe_switch_coloring A (A x₁) (A x₃) x₁
      have h10 : ¬ (subOf A (A x₁) (A x₃)).Reachable x₁ x₀ := fun hr ↦
        (kempe_reach_pair_in_colors A (A x₁) (A x₃) x₁ x₀ hr (Or.inl rfl)).elim
          (A.valid h01) (A.valid h30).symm
      have h12' : ¬ (subOf A (A x₁) (A x₃)).Reachable x₁ x₂ := fun hr ↦
        (kempe_reach_pair_in_colors A (A x₁) (A x₃) x₁ x₂ hr (Or.inl rfl)).elim
          (A.valid h12).symm (A.valid h23)
      exact Or.inl ⟨C2, by rw [(hC2 x₀).2 h10, (hC2 x₂).2 h12', h02],
        by rw [(hC2 x₁).1 (.refl _), Equiv.swap_apply_left, (hC2 x₃).2 hr13]⟩
  obtain ⟨C₀, hC₀⟩ := exists_kempe_le_three_colors_on_quad h2 M d_out hmin C hx0 hx1 hx2 hx3
    h01 h12 h23 h30
  rcases hC₀ with h02 | h13
  · by_cases h13 : C₀ x₁ = C₀ x₃
    · exact Or.inl ⟨C₀, h02, h13⟩
    · rcases hstep_02 C₀ h02 h13 with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  · by_cases h02 : C₀ x₀ = C₀ x₂
    · exact Or.inl ⟨C₀, h02, h13⟩
    · by_cases hr02 : (subOf C₀ (C₀ x₀) (C₀ x₂)).Reachable x₀ x₂
      · obtain ⟨c4, hc4_1, hc4_0, hc4_2⟩ := exists_other_color_of_three (C₀ x₁) (C₀ x₀) (C₀ x₂)
        have hnot14 : ¬ (subOf C₀ (C₀ x₁) c4).Reachable x₁ x₃ := fun hr14 ↦
          alternating_kempe_not_both_of_quad h2 M d_out hmin C₀ hx0 hx1 hx2 hx3
            (Or.inl rfl) (Or.inl rfl)
            ⟨C₀.valid h01, hc4_0.symm, (C₀.valid h12).symm, hc4_2.symm⟩
            ⟨hr02, hr14⟩
        obtain ⟨C4, hC4⟩ := kempe_switch_coloring C₀ (C₀ x₁) c4 x₁
        have h0not : ¬ (subOf C₀ (C₀ x₁) c4).Reachable x₁ x₀ := fun hr ↦
          (kempe_reach_pair_in_colors C₀ (C₀ x₁) c4 x₁ x₀ hr (Or.inl rfl)).elim
            (C₀.valid h01) hc4_0.symm
        have h2not : ¬ (subOf C₀ (C₀ x₁) c4).Reachable x₁ x₂ := fun hr ↦
          (kempe_reach_pair_in_colors C₀ (C₀ x₁) c4 x₁ x₂ hr (Or.inl rfl)).elim
            (C₀.valid h12).symm hc4_2.symm
        exact Or.inr (Or.inr ⟨⟨C₀, h02, h13⟩, ⟨C4,
          by rw [(hC4 x₀).2 h0not, (hC4 x₂).2 h2not]; exact h02,
          by rw [(hC4 x₁).1 (.refl _), Equiv.swap_apply_left, (hC4 x₃).2 hnot14, ← h13]
             exact hc4_1⟩⟩)
      · obtain ⟨C2, hC2⟩ := kempe_switch_coloring C₀ (C₀ x₀) (C₀ x₂) x₀
        have h01' : ¬ (subOf C₀ (C₀ x₀) (C₀ x₂)).Reachable x₀ x₁ := fun hr ↦
          (kempe_reach_pair_in_colors C₀ (C₀ x₀) (C₀ x₂) x₀ x₁ hr (Or.inl rfl)).elim
            (C₀.valid h01).symm (C₀.valid h12)
        have h03' : ¬ (subOf C₀ (C₀ x₀) (C₀ x₂)).Reachable x₀ x₃ := fun hr ↦
          (kempe_reach_pair_in_colors C₀ (C₀ x₀) (C₀ x₂) x₀ x₃ hr (Or.inl rfl)).elim
            (C₀.valid h30) (C₀.valid h23).symm
        exact Or.inl ⟨C2, by rw [(hC2 x₀).1 (.refl _), Equiv.swap_apply_left, (hC2 x₂).2 hr02],
          by rw [(hC2 x₁).2 h01', (hC2 x₃).2 h03', h13]⟩

private lemma chordless_four_cycle_false [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) {a b c d : V}
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d) : False := by
  obtain ⟨S⟩ := build_four_cycle_sides hEP hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne
    hab hbc hcd hda hnac hnbd
  let a₁ : S.V₁ := ⟨a, S.ha₁⟩; let b₁ : S.V₁ := ⟨b, S.hb₁⟩
  let c₁ : S.V₁ := ⟨c, S.hc₁⟩; let d₁ : S.V₁ := ⟨d, S.hd₁⟩
  let a₂ : S.V₂ := ⟨a, S.ha₂⟩; let b₂ : S.V₂ := ⟨b, S.hb₂⟩
  let c₂ : S.V₂ := ⟨c, S.hc₂⟩; let d₂ : S.V₂ := ⟨d, S.hd₂⟩
  obtain ⟨C₁, _⟩ := four_cycle_addChord_colorable hEP S.conn₁ S.M₁ S.d₁ S.hlt₁
    S.d₁_fst S.fp₁_2 (fun h ↦ hac_ne (congrArg Subtype.val h)) hnac
  obtain ⟨C₂, _⟩ := four_cycle_addChord_colorable hEP S.conn₂ S.M₂ S.d₂ S.hlt₂
    S.d₂_fst S.fp₂_2 (fun h ↦ hac_ne (congrArg Subtype.val h)) hnac
  have h1_cases := kempe_pair_or_four_of_semiMPG S.conn₁ S.M₁ S.d₁ S.semi₁
    S.d₁_fst S.fp₁_1 S.fp₁_2 S.fp₁_3 hab hbc hcd hda C₁
  have h2_cases := kempe_pair_or_four_of_semiMPG S.conn₂ S.M₂ S.d₂ S.semi₂
    S.d₂_fst S.fp₂_1 S.fp₂_2 S.fp₂_3 hda.symm hcd.symm hbc.symm hab.symm C₂
  have hfp1_23 : ((S.M₁.facePerm ^ 2) (S.M₁.facePerm S.d₁)).fst = d₁ := by
    rw [← Perm.mul_apply, ← pow_succ]; exact S.fp₁_3
  have hfp2_23 : ((S.M₂.facePerm ^ 2) (S.M₂.facePerm S.d₂)).fst = b₂ := by
    rw [← Perm.mul_apply, ← pow_succ]; exact S.fp₂_3
  have hno_2col : ∀ (Ca : (G.induce S.V₁).Coloring (Fin 4))
      (Cb : (G.induce S.V₂).Coloring (Fin 4)),
      Ca a₁ = Ca c₁ → Ca b₁ = Ca d₁ → Cb a₂ = Cb c₂ → Cb b₂ = Cb d₂ → False :=
    fun Ca Cb h1a h1b h2a h2b ↦ hEP.not_colorable_four
      (colorable_four_of_four_cycle_cut S.hunion S.hinter hab hbc hcd hda
        S.ha₁ S.hb₁ S.hc₁ S.hd₁ S.ha₂ S.hb₂ S.hc₂ S.hd₂ S.hadj_sub Ca Cb
        ⟨fun _ ↦ h2a, fun _ ↦ h1a⟩ ⟨fun _ ↦ h2b, fun _ ↦ h1b⟩)
  have hglue_side₁_13 : ∀ (C13 : (G.induce S.V₁).Coloring (Fin 4))
      (C4 : (G.induce S.V₁).Coloring (Fin 4)),
      C13 a₁ = C13 c₁ → C13 b₁ ≠ C13 d₁ → C4 a₁ ≠ C4 c₁ → C4 b₁ ≠ C4 d₁ → False := by
    intro C13 C4 h13_ac h13_bd h4_ac h4_bd
    obtain ⟨C2_bd, h2_bd⟩ := four_cycle_addChord_colorable hEP S.conn₂ S.M₂ (S.M₂.facePerm S.d₂)
      S.hlt₂ S.fp₂_1 hfp2_23 (fun h ↦ hbd_ne (congrArg Subtype.val h).symm) (fun h ↦ hnbd h.symm)
    by_cases h2_ac : C2_bd a₂ = C2_bd c₂
    · exact hEP.not_colorable_four
        (colorable_four_of_four_cycle_cut S.hunion S.hinter hab hbc hcd hda
          S.ha₁ S.hb₁ S.hc₁ S.hd₁ S.ha₂ S.hb₂ S.hc₂ S.hd₂ S.hadj_sub C13 C2_bd
          ⟨fun _ ↦ h2_ac, fun _ ↦ h13_ac⟩
          ⟨fun h ↦ (h13_bd h).elim, fun h ↦ (h2_bd h.symm).elim⟩)
    · exact hEP.not_colorable_four
        (colorable_four_of_four_cycle_cut S.hunion S.hinter hab hbc hcd hda
          S.ha₁ S.hb₁ S.hc₁ S.hd₁ S.ha₂ S.hb₂ S.hc₂ S.hd₂ S.hadj_sub C4 C2_bd
          ⟨fun h ↦ (h4_ac h).elim, fun h ↦ (h2_ac h).elim⟩
          ⟨fun h ↦ (h4_bd h).elim, fun h ↦ (h2_bd h.symm).elim⟩)
  have hglue_side₁_02 : ∀ (C02 : (G.induce S.V₁).Coloring (Fin 4))
      (C4 : (G.induce S.V₁).Coloring (Fin 4)),
      C02 a₁ ≠ C02 c₁ → C02 b₁ = C02 d₁ → C4 a₁ ≠ C4 c₁ → C4 b₁ ≠ C4 d₁ → False := by
    intro C02 C4 h02_ac h02_bd h4_ac h4_bd
    obtain ⟨C2_ac, h2_ac⟩ := four_cycle_addChord_colorable hEP S.conn₂ S.M₂ S.d₂ S.hlt₂
      S.d₂_fst S.fp₂_2 (fun h ↦ hac_ne (congrArg Subtype.val h)) hnac
    by_cases h2_bd : C2_ac b₂ = C2_ac d₂
    · exact hEP.not_colorable_four
        (colorable_four_of_four_cycle_cut S.hunion S.hinter hab hbc hcd hda
          S.ha₁ S.hb₁ S.hc₁ S.hd₁ S.ha₂ S.hb₂ S.hc₂ S.hd₂ S.hadj_sub C02 C2_ac
          ⟨fun h ↦ (h02_ac h).elim, fun h ↦ (h2_ac h).elim⟩ ⟨fun _ ↦ h2_bd, fun _ ↦ h02_bd⟩)
    · exact hEP.not_colorable_four
        (colorable_four_of_four_cycle_cut S.hunion S.hinter hab hbc hcd hda
          S.ha₁ S.hb₁ S.hc₁ S.hd₁ S.ha₂ S.hb₂ S.hc₂ S.hd₂ S.hadj_sub C4 C2_ac
          ⟨fun h ↦ (h4_ac h).elim, fun h ↦ (h2_ac h).elim⟩
          ⟨fun h ↦ (h4_bd h).elim, fun h ↦ (h2_bd h).elim⟩)
  rcases h1_cases with ⟨C1_2, h1a, h1b⟩ |
      (⟨⟨C1_13, h1_ac, h1_bd⟩, ⟨C1_4, h14_ac, h14_bd⟩⟩ |
       ⟨⟨C1_02, h1_ac, h1_bd⟩, ⟨C1_4, h14_ac, h14_bd⟩⟩)
  · rcases h2_cases with ⟨C2_2, h2a, h2b⟩ |
        (⟨⟨C2_13, h2_ac, h2_bd⟩, ⟨C2_4, h24_ac, h24_bd⟩⟩ |
         ⟨⟨C2_02, h2_ac, h2_bd⟩, ⟨C2_4, h24_ac, h24_bd⟩⟩)
    · exact hno_2col C1_2 C2_2 h1a h1b h2a h2b.symm
    · obtain ⟨C1_bd, h1_bd_ne⟩ :=
        four_cycle_addChord_colorable hEP S.conn₁ S.M₁ (S.M₁.facePerm S.d₁)
          S.hlt₁ S.fp₁_1 hfp1_23 (fun h ↦ hbd_ne (congrArg Subtype.val h)) hnbd
      by_cases h1_ac' : C1_bd a₁ = C1_bd c₁
      · exact hEP.not_colorable_four
          (colorable_four_of_four_cycle_cut S.hunion S.hinter hab hbc hcd
            hda S.ha₁ S.hb₁ S.hc₁ S.hd₁ S.ha₂ S.hb₂ S.hc₂ S.hd₂ S.hadj_sub C1_bd C2_13
            ⟨fun _ ↦ h2_ac, fun _ ↦ h1_ac'⟩
            ⟨fun h ↦ (h1_bd_ne h).elim, fun h ↦ (h2_bd h.symm).elim⟩)
      · exact hEP.not_colorable_four
          (colorable_four_of_four_cycle_cut S.hunion S.hinter hab hbc hcd
            hda S.ha₁ S.hb₁ S.hc₁ S.hd₁ S.ha₂ S.hb₂ S.hc₂ S.hd₂ S.hadj_sub C1_bd C2_4
            ⟨fun h ↦ (h1_ac' h).elim, fun h ↦ (h24_ac h).elim⟩
            ⟨fun h ↦ (h1_bd_ne h).elim, fun h ↦ (h24_bd h.symm).elim⟩)
    · obtain ⟨C1_ac, h1_ac_ne⟩ := four_cycle_addChord_colorable hEP S.conn₁ S.M₁ S.d₁ S.hlt₁
        S.d₁_fst S.fp₁_2 (fun h ↦ hac_ne (congrArg Subtype.val h)) hnac
      by_cases h1_bd' : C1_ac b₁ = C1_ac d₁
      · exact hEP.not_colorable_four
          (colorable_four_of_four_cycle_cut S.hunion S.hinter hab hbc hcd
            hda S.ha₁ S.hb₁ S.hc₁ S.hd₁ S.ha₂ S.hb₂ S.hc₂ S.hd₂ S.hadj_sub C1_ac C2_02
            ⟨fun h ↦ (h1_ac_ne h).elim, fun h ↦ (h2_ac h).elim⟩
            ⟨fun _ ↦ h2_bd.symm, fun _ ↦ h1_bd'⟩)
      · exact hEP.not_colorable_four
          (colorable_four_of_four_cycle_cut S.hunion S.hinter hab hbc hcd
            hda S.ha₁ S.hb₁ S.hc₁ S.hd₁ S.ha₂ S.hb₂ S.hc₂ S.hd₂ S.hadj_sub C1_ac C2_4
            ⟨fun h ↦ (h1_ac_ne h).elim, fun h ↦ (h24_ac h).elim⟩
            ⟨fun h ↦ (h1_bd' h).elim, fun h ↦ (h24_bd h.symm).elim⟩)
  · exact hglue_side₁_13 C1_13 C1_4 h1_ac h1_bd h14_ac h14_bd
  · exact hglue_side₁_02 C1_02 C1_4 h1_ac h1_bd h14_ac h14_bd

/-- **Triviality of `4`-Cycles in $EP$ (`thm:trivial4cycle`, `RGB2_nolineno.tex:874-888`)**:
for any extremum non-`4`-colorable MPG `EP` and any `4`-cycle `a-b-c-d-a` of four pairwise distinct
vertices in `EP`, **exactly one** of the two diagonals `ac` or `bd` is an edge of `EP`, and the
`4`-cycle bounds the corresponding single diamond in `M`. -/
theorem trivial_four_cycle_of_ep [Finite V] {G : SimpleGraph V} {M : PlanarMap G}
    (hEP : IsExtremumNon4ColorableMPG M) {a b c d : V}
    (hab_ne : a ≠ b) (hac_ne : a ≠ c) (had_ne : a ≠ d)
    (hbc_ne : b ≠ c) (hbd_ne : b ≠ d) (hcd_ne : c ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a) :
    (∃ hac : G.Adj a c, ¬ G.Adj b d ∧
      ({(M.facePerm ⟨(a, c), hac⟩).snd,
        (M.facePerm ⟨(c, a), hac.symm⟩).snd} : Set V) = {b, d}) ∨
    (∃ hbd : G.Adj b d, ¬ G.Adj a c ∧
      ({(M.facePerm ⟨(b, d), hbd⟩).snd,
        (M.facePerm ⟨(d, b), hbd.symm⟩).snd} : Set V) = {a, c}) := by
  by_cases hac : G.Adj a c
  · obtain ⟨hnbd, hpair⟩ := four_cycle_diamond_of_adj_diag hEP hbd_ne hab hbc hcd hda hac
    exact Or.inl ⟨hac, hnbd, hpair⟩
  · by_cases hbd : G.Adj b d
    · obtain ⟨hnac, hpair⟩ :=
        four_cycle_diamond_of_adj_diag hEP hac_ne.symm hbc hcd hda hab hbd
      exact Or.inr ⟨hbd, fun h ↦ hnac h.symm, Set.pair_comm c a ▸ hpair⟩
    · exact (chordless_four_cycle_false hEP hab_ne hac_ne had_ne hbc_ne hbd_ne hcd_ne
        hab hbc hcd hda hac hbd).elim

end FourCycleProof

end Papers.arxiv_2309_09999
