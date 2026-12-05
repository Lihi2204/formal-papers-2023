module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tuomas Laakkonen, Konstantinos
   Meichanetzidis, John van de Wetering, "Picturing Counting Reductions with the ZH-Calculus",
   arXiv:2304.02524, https://arxiv.org/abs/2304.02524, DOI: https://doi.org/10.4204/EPTCS.384.6.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02524.CNFNormalize

import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Polygonal
import CslibFrontier.Foundations.Data.List.ConsecutivePairs
import Mathlib.Analysis.Convex.Segment

/-!
# Straight-Line Planarity of Orthogonal-Route Subdivision (`routeSubdivideCNF`)

This module proves straight-line planarity (`routeSubdivideCNF_isStraightLinePlanar`) and the
exact segment-count identity (`totalSegs_eq_drawingSegmentCount`) for `routeSubdivideCNF` when
applied to a planar orthogonal incidence drawing (`arXiv:2304.02524`, Section 2.1).
-/

public section

namespace Papers.arxiv_2304_02524

open Cslib.Complexity Cslib.Logic.PL PaperLib PaperLib.Complexity PaperLib.SimpleGraph
  Turing.MultiTapeTM
open scoped BigOperators

/-! ### 1. Straight-Line Planarity of `routeSubdivideCNF` -/

private lemma mem_openSegment_route_eval (p : Cslib.Polygonal.Route) (k : Fin p.segments)
    {a b : ℝ} (hab : a < b) {z : ℂ}
    (hz : z ∈ openSegment ℝ (p.eval k a) (p.eval k b)) :
    ∃ t : ℝ, a < t ∧ t < b ∧ p.eval k t = z := by
  rcases hz with ⟨r₁, r₂, hr₁, hr₂, hr12, rfl⟩
  have hlo : a < r₁ * a + r₂ * b := by
    have h1 : a = r₁ * a + r₂ * a := by
      calc a = (r₁ + r₂) * a := by rw [hr12, one_mul]
        _ = r₁ * a + r₂ * a := add_mul r₁ r₂ a
    have h2 : r₂ * a < r₂ * b := mul_lt_mul_of_pos_left hab hr₂
    linarith
  have hhi : r₁ * a + r₂ * b < b := by
    have h1 : b = r₁ * b + r₂ * b := by
      calc b = (r₁ + r₂) * b := by rw [hr12, one_mul]
        _ = r₁ * b + r₂ * b := add_mul r₁ r₂ b
    have h2 : r₁ * a < r₁ * b := mul_lt_mul_of_pos_left hab hr₁
    linarith
  refine ⟨r₁ * a + r₂ * b, hlo, hhi, ?_⟩
  rw [show r₁ = 1 - r₂ by linarith]
  simp only [Cslib.Polygonal.Route.eval, AffineMap.lineMap_apply_module, Complex.real_smul,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_one]
  ring

private lemma complexPoint_re_nonneg {p : Cslib.Orthogonal.Point} (hp : 0 ≤ p.1) :
    0 ≤ (Cslib.Orthogonal.complexPoint p).re := by
  have heq := Cslib.Orthogonal.equivRealProd_complexPoint p
  have h1 := congrArg Prod.fst heq
  change (Cslib.Orthogonal.complexPoint p).re = (p.1 : ℝ) at h1
  rw [h1]
  exact_mod_cast hp

private def addParallelLinkPairsGraph {W : Type*} (G : _root_.SimpleGraph W)
    (links : List (W × W)) : _root_.SimpleGraph (W ⊕ Fin (2 * links.length)) where
  Adj a b := match a, b with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | Sum.inl x, Sum.inr r =>
      let p := links[r.1 / 2]'(by have := r.2; omega)
      x = p.1 ∨ x = p.2
    | Sum.inr r, Sum.inl y =>
      let p := links[r.1 / 2]'(by have := r.2; omega)
      y = p.1 ∨ y = p.2
    | Sum.inr _, Sum.inr _ => False
  symm := ⟨by rintro (x | r) (y | s) h; exacts [h.symm, h, h, h]⟩
  loopless := ⟨by rintro (x | r) h; exacts [G.loopless.irrefl x h, h]⟩

private lemma addParallelLinkPairs_planar {W : Type*} [Finite W] {G : _root_.SimpleGraph W}
    (hG : HasStraightLineDrawing G) (links : List (W × W))
    (hadj : ∀ p ∈ links, G.Adj p.1 p.2) :
    HasStraightLineDrawing (addParallelLinkPairsGraph G links) := by
  induction links with
  | nil =>
    let iso : G ≃g addParallelLinkPairsGraph G [] :=
      { toFun := Sum.inl
        invFun := Sum.elim id (fun r ↦ Fin.elim0 (by simpa using r))
        left_inv := fun _ ↦ rfl
        right_inv := by rintro (x | r); exacts [rfl, Fin.elim0 (by simpa using r)]
        map_rel_iff' := Iff.rfl }
    exact (isStraightLinePlanar_iff_of_iso iso).mp hG
  | cons hd tl ih =>
    have htl : HasStraightLineDrawing (addParallelLinkPairsGraph G tl) :=
      ih (fun p hp ↦ hadj p (List.mem_cons_of_mem _ hp))
    have hadj_hd : (addParallelLinkPairsGraph G tl).Adj (Sum.inl hd.1) (Sum.inl hd.2) :=
      hadj hd (List.mem_cons_self ..)
    have hstep := isStraightLinePlanar_addParallelTwoPaths htl hadj_hd 2
    let iso : addParallelTwoPathsGraph (addParallelLinkPairsGraph G tl)
        (Sum.inl hd.1) (Sum.inl hd.2) 2 ≃g addParallelLinkPairsGraph G (hd :: tl) :=
      { toFun := fun
          | Sum.inl (Sum.inl x) => Sum.inl x
          | Sum.inl (Sum.inr r) => Sum.inr ⟨r.1 + 2, by simp; omega⟩
          | Sum.inr b => Sum.inr ⟨b.1, by simp; omega⟩
        invFun := fun
          | Sum.inl x => Sum.inl (Sum.inl x)
          | Sum.inr r =>
            if hr : r.1 < 2 then Sum.inr ⟨r.1, hr⟩
            else Sum.inl (Sum.inr ⟨r.1 - 2, by
              have hr2 := r.2; simp only [List.length_cons] at hr2; omega⟩)
        left_inv := by
          rintro ((x | r) | b)
          · rfl
          · have hnot : ¬ (r.1 + 2 < 2) := by omega
            simp [hnot]
          · simp [b.2]
        right_inv := by
          rintro (x | r)
          · rfl
          · by_cases hr : r.1 < 2
            · simp [hr]
            · simp only [hr, ↓reduceDIte]; congr 1; ext; dsimp only; omega
        map_rel_iff' := by
          rintro ((x | r) | b) ((y | s) | c)
          · simp [addParallelLinkPairsGraph]
          · have hdiv : (s.1 + 2) / 2 = s.1 / 2 + 1 := by omega
            simp [addParallelLinkPairsGraph, hdiv]
          · have hdiv : c.1 / 2 = 0 := Nat.div_eq_of_lt c.2
            simp [addParallelLinkPairsGraph, hdiv]
          · have hdiv : (r.1 + 2) / 2 = r.1 / 2 + 1 := by omega
            simp [addParallelLinkPairsGraph, hdiv]
          · simp [addParallelLinkPairsGraph]
          · simp [addParallelLinkPairsGraph]
          · have hdiv : b.1 / 2 = 0 := Nat.div_eq_of_lt b.2
            simp [addParallelLinkPairsGraph, hdiv]
          · simp [addParallelLinkPairsGraph]
          · simp [addParallelLinkPairsGraph] }
    exact (isStraightLinePlanar_iff_of_iso iso).mp hstep

private lemma step_position_lt_of_lt {S st₁ st₂ : ℕ} (hS : 1 ≤ S)
    (hst₂ : st₂ ≤ S) (hlt : st₁ < st₂) {t₁ t₂ : ℝ}
    (hhi₁ : t₁ < if st₁ < S then (if st₁ + 1 < S then 1 else 1 / 2) else 1)
    (hlo₂ : (if st₂ < S then (0 : ℝ) else 1 / 2) < t₂) :
    ((if st₁ < S then st₁ else S - 1 : ℕ) : ℝ) + t₁ <
      ((if st₂ < S then st₂ else S - 1 : ℕ) : ℝ) + t₂ := by
  have hst1_lt : st₁ < S := lt_of_lt_of_le hlt hst₂
  rw [ite_eq_left hst1_lt] at hhi₁ ⊢
  by_cases hst2_lt : st₂ < S
  · rw [ite_eq_left hst2_lt] at hlo₂ ⊢
    have h12 : (st₁ : ℝ) + 1 ≤ st₂ := by exact_mod_cast hlt
    split_ifs at hhi₁ <;> linarith
  · rw [ite_eq_right hst2_lt] at hlo₂ ⊢
    have hst2_eq : st₂ = S := by omega
    by_cases hst1_last : st₁ + 1 < S
    · rw [ite_eq_left hst1_last] at hhi₁
      have hle : (st₁ : ℝ) + 1 ≤ ((S - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show st₁ + 1 ≤ S - 1 by omega)
      linarith
    · rw [ite_eq_right hst1_last] at hhi₁
      have h1_eq : st₁ = S - 1 := by omega
      rw [h1_eq]
      linarith

private def routeStepEndpoints (U : ℕ) (F : CNF ℕ) (routes : List Cslib.Orthogonal.Route)
    (e : Fin (occurrences F).length) (step : Fin (segCount routes e.1 + 1)) :
    (Fin (F.distinctVars.length + segOffset routes (occurrences F).length + U) ⊕ Fin F.length) ×
    (Fin (F.distinctVars.length + segOffset routes (occurrences F).length + U) ⊕ Fin F.length) :=
  let dvars := F.distinctVars
  let V₀ := dvars.length
  let occs := occurrences F
  let E₀ := occs.length
  let totalSegs := segOffset routes E₀
  let N' := V₀ + totalSegs + U
  let V_back := Fin N' ⊕ Fin F.length
  if hlt : step.1 < segCount routes e.1 then
    let vEnd : V_back := Sum.inl ⟨V₀ + segOffset routes e.1 + step.1, by
      have := segOffset_add_lt routes e.2 hlt; dsimp only [N', totalSegs, E₀, occs]; omega⟩
    let uStart : V_back :=
      if step.1 = 0 then
        have hx : dvars.idxOf occs[e.1].lit.1 < V₀ :=
          List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr
            (variable_mem_of_mem_occurrences (List.getElem_mem e.2)))
        Sum.inl ⟨dvars.idxOf occs[e.1].lit.1, by dsimp only [N', V₀]; omega⟩
      else
        have hi_prev : step.1 - 1 < segCount routes e.1 := by omega
        Sum.inl ⟨V₀ + segOffset routes e.1 + (step.1 - 1), by
          have := segOffset_add_lt routes e.2 hi_prev; dsimp only [N', totalSegs, E₀, occs]; omega⟩
    (uStart, vEnd)
  else
    have hpos_S : 1 ≤ segCount routes e.1 := segCount_pos routes e.1
    have hlast_sc : segCount routes e.1 - 1 < segCount routes e.1 := by omega
    let wLast : V_back := Sum.inl ⟨V₀ + segOffset routes e.1 + (segCount routes e.1 - 1), by
      have := segOffset_add_lt routes e.2 hlast_sc; dsimp only [N', totalSegs, E₀, occs]; omega⟩
    have hj_lt : occs[e.1].clause < F.length := (mem_occurrences.mp (List.getElem_mem e.2)).1
    (wLast, Sum.inr ⟨occs[e.1].clause, hj_lt⟩)

private lemma routeBackbone_isStraightLinePlanar (U : ℕ) (F : CNF ℕ)
    (d : Graph.OrthogonalDrawing) {width height : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph F) d)
    (hfits : Graph.drawingFits d width height) :
    ∃ G_back : _root_.SimpleGraph
        (Fin (F.distinctVars.length + segOffset d.2 (occurrences F).length + U) ⊕ Fin F.length),
      HasStraightLineDrawing G_back ∧
      ∀ (e : Fin (occurrences F).length) (step : Fin (segCount d.2 e.1 + 1)),
        G_back.Adj (routeStepEndpoints U F d.2 e step).1
          (routeStepEndpoints U F d.2 e step).2 := by
  classical
  let G₀ := SAT.incidenceGraph F
  let D := hd.polygonalDrawing
  have hEmb := hd.isEmbedding_polygonalDrawing
  let dvars := F.distinctVars
  let V₀ := dvars.length
  let M₀ := F.length
  let occs := occurrences F
  let E₀ := occs.length
  let routes := d.2
  let totalSegs := segOffset routes E₀
  let N' := V₀ + totalSegs + U
  let V_back := Fin N' ⊕ Fin M₀
  have hG₀_edges : G₀.edges.length = E₀ := by
    simp [G₀, E₀, occs, SAT.length_edges_incidenceGraph, length_occurrences]
  have hseg_pos : ∀ e : Fin G₀.edges.length, 1 ≤ (D.route e).segments := fun _ ↦ Nat.succ_pos _
  have hseg_eq : ∀ e : Fin G₀.edges.length,
      (D.route e).segments = segCount routes e.1 := by
    intro e
    have hlen2 : 2 ≤ (d.2.getD e.1 []).length := by
      have hsr := Graph.OrthogonalDrawing.sourceRoute_length_ge_two hd e.isLt
      rwa [Graph.OrthogonalDrawing.length_sourceRoute] at hsr
    change ((Graph.OrthogonalDrawing.sourceRoute G₀ d e.1).reverse.length - 2) + 1 =
      max 1 ((d.2.getD e.1 []).length - 1)
    rw [List.length_reverse, Graph.OrthogonalDrawing.length_sourceRoute]
    omega
  have hexists_ei := exists_segOffset_decomp routes E₀
  let routeVarPos (e : Fin G₀.edges.length) (i : Fin (D.route e).segments) : ℂ :=
    if i.1 + 1 < (D.route e).segments then (D.route e).eval i 1
    else (D.route e).eval i (1 / 2)
  let ν : V_back → ℂ
    | Sum.inr j => D.vertex (V₀ + j.1)
    | Sum.inl w =>
      if hw0 : w.1 < V₀ then D.vertex w.1
      else if hws : w.1 < V₀ + totalSegs then
        let s := w.1 - V₀
        have hs : s < totalSegs := by omega
        let e_nat := (hexists_ei s hs).choose
        have he_lt : e_nat < G₀.edges.length := by
          rw [hG₀_edges]; exact (hexists_ei s hs).choose_spec.1
        let i_nat := (hexists_ei s hs).choose_spec.2.choose
        have hi_lt : i_nat < (D.route ⟨e_nat, he_lt⟩).segments := by
          rw [hseg_eq]; exact (hexists_ei s hs).choose_spec.2.choose_spec.1
        routeVarPos ⟨e_nat, he_lt⟩ ⟨i_nat, hi_lt⟩
      else -(((w.1 - (V₀ + totalSegs) + 1 : ℕ) : ℝ) : ℂ)
  have hν_wIdx : ∀ (e : Fin G₀.edges.length) (i : Fin (D.route e).segments),
      have he_E0 : e.1 < E₀ := by omega
      have hi_sc : i.1 < segCount routes e.1 := by rw [← hseg_eq e]; exact i.2
      have hw : V₀ + segOffset routes e.1 + i.1 < N' := by
        have := segOffset_add_lt routes he_E0 hi_sc; dsimp only [N', totalSegs]; omega
      ν (Sum.inl ⟨V₀ + segOffset routes e.1 + i.1, hw⟩) = routeVarPos e i := by
    have hrv : ∀ (e₁ e₂ : Fin G₀.edges.length) (i₁ : Fin (D.route e₁).segments)
        (i₂ : Fin (D.route e₂).segments), e₁.1 = e₂.1 → i₁.1 = i₂.1 →
        routeVarPos e₁ i₁ = routeVarPos e₂ i₂ := by
      rintro ⟨a, ha⟩ ⟨_, ha'⟩ ⟨b, hb⟩ ⟨_, hb'⟩ rfl rfl; rfl
    intro e i he_E0 hi_sc hw
    have hnot0 : ¬ (V₀ + segOffset routes e.1 + i.1 < V₀) := by omega
    have hltS : V₀ + segOffset routes e.1 + i.1 < V₀ + totalSegs := by
      have := segOffset_add_lt routes he_E0 hi_sc; dsimp only [totalSegs]; omega
    dsimp only [ν]
    rw [dite_eq_right hnot0, dite_eq_left hltS]
    set s := V₀ + segOffset routes e.1 + i.1 - V₀
    have hs_eq : s = segOffset routes e.1 + i.1 := by omega
    have hs : s < totalSegs := by omega
    have hpair := segOffset_inj routes
      (hexists_ei s hs).choose_spec.2.choose_spec.1 hi_sc
      ((hexists_ei s hs).choose_spec.2.choose_spec.2.symm.trans hs_eq)
    exact hrv _ e _ i hpair.1 hpair.2
  have hneg_nat_re : ∀ n : ℕ, (-(((n + 1 : ℕ) : ℝ) : ℂ)).re < 0 := fun n ↦ by
    simp only [Complex.neg_re, Complex.ofReal_re]
    have : (0 : ℝ) < (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    linarith
  have hre_vertex : ∀ v : ℕ, 0 ≤ (D.vertex v).re := by
    intro v
    change 0 ≤ (Cslib.Orthogonal.complexPoint (Graph.drawingPosition G₀ d v)).re
    apply complexPoint_re_nonneg
    unfold Graph.drawingPosition
    rw [List.getD_eq_getElem?_getD]
    cases hget : d.1[G₀.vertices.idxOf v]? with
    | none => simp
    | some p => exact (hfits.1 p (List.mem_of_getElem? hget)).1
  have hre_point : ∀ (e : Fin G₀.edges.length) (k : Fin ((D.route e).bends + 2)),
      0 ≤ ((D.route e).point k).re := by
    intro e k
    let sr := (Graph.OrthogonalDrawing.sourceRoute G₀ d e.1).reverse
    have hk_sr : k.1 < sr.length := by
      have hsr2 : 2 ≤ sr.length := by
        dsimp only [sr]
        rw [List.length_reverse]
        exact Graph.OrthogonalDrawing.sourceRoute_length_ge_two hd e.isLt
      have hbend : (D.route e).bends = sr.length - 2 := rfl
      omega
    change 0 ≤ (Cslib.Orthogonal.complexPoint (sr[k.1]'hk_sr)).re
    apply complexPoint_re_nonneg
    have hmem_sr : sr[k.1]'hk_sr ∈ Graph.OrthogonalDrawing.sourceRoute G₀ d e.1 :=
      List.mem_reverse.mp (List.getElem_mem hk_sr)
    have hmem_r : sr[k.1]'hk_sr ∈ routes.getD e.1 [] := by
      unfold Graph.OrthogonalDrawing.sourceRoute at hmem_sr
      split_ifs at hmem_sr
      · exact hmem_sr
      · exact List.mem_reverse.mp hmem_sr
    have he_d2 : e.1 < d.2.length := by rw [hd.edgeCount]; exact e.2
    rw [List.getD_eq_getElem _ _ he_d2] at hmem_r
    exact (hfits.2 d.2[e.1] (List.getElem_mem he_d2) _ hmem_r).1
  have hre_eval : ∀ (e : Fin G₀.edges.length) (k : Fin (D.route e).segments) {t : ℝ},
      t ∈ Set.Icc 0 1 → 0 ≤ ((D.route e).eval k t).re := by
    intro e k t ⟨ht0, ht1⟩
    simp only [Cslib.Polygonal.Route.eval, AffineMap.lineMap_apply_module, Complex.add_re,
      Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    nlinarith [hre_point e k.castSucc, hre_point e k.succ]
  let routeVarParam (S : ℕ) (i : Fin S) : ℝ :=
    if i.1 + 1 < S then 1 else 1 / 2
  have hrouteVarPos_eq : ∀ (e : Fin G₀.edges.length) (i : Fin (D.route e).segments),
      routeVarPos e i = (D.route e).eval i (routeVarParam (D.route e).segments i) :=
    fun _ _ ↦ by dsimp only [routeVarPos, routeVarParam]; split_ifs <;> rfl
  have hrouteVarParam_mem : ∀ (S : ℕ) (i : Fin S), routeVarParam S i ∈ Set.Icc 0 1 := by
    intro S i; dsimp only [routeVarParam]; split_ifs <;> constructor <;> norm_num
  have hrouteVar_pos_interior : ∀ (e : Fin G₀.edges.length) (i : Fin (D.route e).segments),
      0 < (D.route e).position i (routeVarParam (D.route e).segments i) ∧
        (D.route e).position i (routeVarParam (D.route e).segments i) < (D.route e).segments := by
    intro e i
    dsimp only [Cslib.Polygonal.Route.position, routeVarParam]
    split_ifs with hlt
    · have hi : (i.1 : ℝ) + 1 < (D.route e).segments := by exact_mod_cast hlt
      have h0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
      constructor <;> linarith
    · have hi : (i.1 : ℝ) + 1 ≤ (D.route e).segments := by exact_mod_cast i.2
      have h0 : (0 : ℝ) ≤ i.1 := Nat.cast_nonneg _
      constructor <;> linarith
  have hnot_atEnd_of_interior : ∀ (e : Fin G₀.edges.length) (k : Fin (D.route e).segments)
      {t : ℝ}, 0 < (D.route e).position k t →
      (D.route e).position k t < (D.route e).segments →
      ∀ b : Bool, ¬ (D.route e).AtEnd k t b := by
    intro e k t hpos hlt b hend
    cases b <;>
      (dsimp only [Cslib.Polygonal.Route.AtEnd] at hend;
       simp only [Bool.false_eq_true, ↓reduceIte] at hend;
       linarith)
  have hν_inj : Function.Injective ν := by
    have hclass : ∀ u : V_back,
        (∃ v < V₀ + M₀, ν u = D.vertex v ∧
          ((∃ x : Fin V₀, u = Sum.inl ⟨x.1, by have := x.2; dsimp only [N']; omega⟩ ∧ v = x.1) ∨
           (∃ j : Fin M₀, u = Sum.inr j ∧ v = V₀ + j.1))) ∨
        (∃ (e : Fin G₀.edges.length) (i : Fin (D.route e).segments),
          have he_E0 : e.1 < E₀ := hG₀_edges ▸ e.2
          have hi_sc : i.1 < segCount routes e.1 := hseg_eq e ▸ i.2
          u = Sum.inl ⟨V₀ + segOffset routes e.1 + i.1, by
            have := segOffset_add_lt routes he_E0 hi_sc; dsimp only [N', totalSegs]; omega⟩ ∧
          ν u = routeVarPos e i) ∨
        (∃ r : Fin U, u = Sum.inl ⟨V₀ + totalSegs + r.1, by
            have := r.2; dsimp only [N']; omega⟩ ∧
          ν u = -(((r.1 + 1 : ℕ) : ℝ) : ℂ)) := by
      rintro (w | j)
      · by_cases hw0 : w.1 < V₀
        · refine Or.inl ⟨w.1, by omega, by simp [ν, hw0], Or.inl ⟨⟨w.1, hw0⟩, rfl, rfl⟩⟩
        · by_cases hws : w.1 < V₀ + totalSegs
          · right; left
            set s := w.1 - V₀
            have hs : s < totalSegs := by omega
            let e_nat := (hexists_ei s hs).choose
            have he_E0 : e_nat < E₀ := (hexists_ei s hs).choose_spec.1
            have he_lt : e_nat < G₀.edges.length := hG₀_edges.symm ▸ he_E0
            let i_nat := (hexists_ei s hs).choose_spec.2.choose
            have hi_sc : i_nat < segCount routes e_nat :=
              (hexists_ei s hs).choose_spec.2.choose_spec.1
            have hi_lt : i_nat < (D.route ⟨e_nat, he_lt⟩).segments :=
              (hseg_eq ⟨e_nat, he_lt⟩).symm ▸ hi_sc
            have hs_eq : s = segOffset routes e_nat + i_nat :=
              (hexists_ei s hs).choose_spec.2.choose_spec.2
            have hw_eq : w = ⟨V₀ + segOffset routes e_nat + i_nat, by
                have := segOffset_add_lt routes he_E0 hi_sc
                dsimp only [N', totalSegs]; omega⟩ := by
              ext; dsimp only; omega
            refine ⟨⟨e_nat, he_lt⟩, ⟨i_nat, hi_lt⟩, congrArg Sum.inl hw_eq, ?_⟩
            rw [hw_eq, hν_wIdx ⟨e_nat, he_lt⟩ ⟨i_nat, hi_lt⟩]
          · right; right
            refine ⟨⟨w.1 - (V₀ + totalSegs), by have := w.2; dsimp only [N'] at this; omega⟩,
              ?_, ?_⟩
            · congr 1; ext; dsimp only; omega
            · simp [ν, hw0, hws]
      · exact Or.inl ⟨V₀ + j.1, by omega, rfl, Or.inr ⟨j, rfl, rfl⟩⟩
    have hv_mem_G0 : ∀ v < V₀ + M₀, v ∈ G₀.vertices := by
      intro v hv; simp [G₀, SAT.incidenceGraph, V₀, M₀, dvars, hv]
    have hre_routeVar : ∀ (e : Fin G₀.edges.length) (i : Fin (D.route e).segments),
        0 ≤ (routeVarPos e i).re := fun e i ↦ by
      rw [hrouteVarPos_eq]; exact hre_eval e i (hrouteVarParam_mem _ i)
    have hrouteVar_ne_vertex : ∀ (e : Fin G₀.edges.length) (i : Fin (D.route e).segments)
        (v : ℕ), v < V₀ + M₀ → routeVarPos e i ≠ D.vertex v := by
      intro e i v hv heq
      rw [hrouteVarPos_eq] at heq
      obtain ⟨b, hb, _⟩ := hEmb.vertex_contacts e i _ (hrouteVarParam_mem _ i) v
        (hv_mem_G0 v hv) heq
      have hint := hrouteVar_pos_interior e i
      exact hnot_atEnd_of_interior e i hint.1 hint.2 b hb
    intro u₁ u₂ heq
    rcases hclass u₁ with ⟨v₁, hv₁, hν₁, hu₁⟩ | ⟨e₁, i₁, hu₁, hν₁⟩ | ⟨r₁, hu₁, hν₁⟩ <;>
      rcases hclass u₂ with ⟨v₂, hv₂, hν₂, hu₂⟩ | ⟨e₂, i₂, hu₂, hν₂⟩ | ⟨r₂, hu₂, hν₂⟩
    · rw [hν₁, hν₂] at heq
      have hv_eq : v₁ = v₂ := hEmb.vertices_injective (hv_mem_G0 v₁ hv₁) (hv_mem_G0 v₂ hv₂) heq
      rcases hu₁ with ⟨x₁, rfl, rfl⟩ | ⟨j₁, rfl, rfl⟩ <;>
        rcases hu₂ with ⟨x₂, rfl, hv2⟩ | ⟨j₂, rfl, hv2⟩
      · exact congrArg Sum.inl (Fin.ext (by simp_all))
      · exfalso; have := x₁.2; omega
      · exfalso; have := x₂.2; omega
      · exact congrArg Sum.inr (Fin.ext (by omega))
    · exact (hrouteVar_ne_vertex e₂ i₂ v₁ hv₁ (hν₂.symm.trans (heq.symm.trans hν₁))).elim
    · exfalso
      have hre1 : 0 ≤ (ν u₁).re := hν₁ ▸ hre_vertex v₁
      have hre2 : (ν u₂).re < 0 := hν₂ ▸ hneg_nat_re r₂.1
      linarith [congrArg Complex.re heq]
    · exact (hrouteVar_ne_vertex e₁ i₁ v₂ hv₂ (hν₁.symm.trans (heq.trans hν₂))).elim
    · rw [hν₁, hν₂, hrouteVarPos_eq, hrouteVarPos_eq] at heq
      by_cases hee : e₂ = e₁
      · subst e₂
        have hint₁ := hrouteVar_pos_interior e₁ i₁
        have hint₂ := hrouteVar_pos_interior e₁ i₂
        rcases hEmb.simple e₁ i₁ i₂ _ _ (hrouteVarParam_mem _ i₁) (hrouteVarParam_mem _ i₂) heq
          with hpos_eq | ⟨hend, _⟩ | ⟨_, hend⟩
        · have hi_eq : i₁ = i₂ := by
            dsimp only [Cslib.Polygonal.Route.position, routeVarParam] at hpos_eq
            by_contra hne
            have hval_ne : i₁.1 ≠ i₂.1 := fun h ↦ hne (Fin.ext h)
            rcases lt_or_gt_of_ne hval_ne with hlt | hgt
            · have hle : (i₁.1 : ℝ) + 1 ≤ i₂.1 := by exact_mod_cast hlt
              have hi2_lt := i₂.2
              split_ifs at hpos_eq <;> linarith
            · have hle : (i₂.1 : ℝ) + 1 ≤ i₁.1 := by exact_mod_cast hgt
              have hi1_lt := i₁.2
              split_ifs at hpos_eq <;> linarith
          subst hi_eq
          exact hu₁.trans hu₂.symm
        · exact (hnot_atEnd_of_interior e₁ i₁ hint₁.1 hint₁.2 false hend).elim
        · exact (hnot_atEnd_of_interior e₁ i₂ hint₂.1 hint₂.2 false hend).elim
      · obtain ⟨b, _, hb, _, _⟩ := hEmb.edge_contacts e₁ e₂ (Ne.symm hee) i₁ i₂ _ _
          (hrouteVarParam_mem _ i₁) (hrouteVarParam_mem _ i₂) heq
        have hint₁ := hrouteVar_pos_interior e₁ i₁
        exact (hnot_atEnd_of_interior e₁ i₁ hint₁.1 hint₁.2 b hb).elim
    · exfalso
      have hre1 : 0 ≤ (ν u₁).re := hν₁ ▸ hre_routeVar e₁ i₁
      have hre2 : (ν u₂).re < 0 := hν₂ ▸ hneg_nat_re r₂.1
      linarith [congrArg Complex.re heq]
    · exfalso
      have hre1 : (ν u₁).re < 0 := hν₁ ▸ hneg_nat_re r₁.1
      have hre2 : 0 ≤ (ν u₂).re := hν₂ ▸ hre_vertex v₂
      linarith [congrArg Complex.re heq]
    · exfalso
      have hre1 : (ν u₁).re < 0 := hν₁ ▸ hneg_nat_re r₁.1
      have hre2 : 0 ≤ (ν u₂).re := hν₂ ▸ hre_routeVar e₂ i₂
      linarith [congrArg Complex.re heq]
    · rw [hν₁, hν₂] at heq
      have hre := congrArg Complex.re heq
      simp only [Complex.neg_re, Complex.ofReal_re, neg_inj, Nat.cast_inj] at hre
      have hr_eq : r₁ = r₂ := Fin.ext (by omega)
      subst hr_eq
      exact hu₁.trans hu₂.symm
  have he_occ_lt : ∀ e : Fin G₀.edges.length, e.1 < (occurrences F).length := fun e ↦ by
    have h := hG₀_edges; dsimp only [occs, E₀] at h; omega
  have hstep_sc_lt : ∀ (e : Fin G₀.edges.length) (step : Fin ((D.route e).segments + 1)),
      step.1 < segCount routes e.1 + 1 := fun e step ↦ by
    rw [← hseg_eq e]; exact step.2
  let edgeEndpoints (e : Fin G₀.edges.length) (step : Fin ((D.route e).segments + 1)) :=
    routeStepEndpoints U F routes ⟨e.1, he_occ_lt e⟩ ⟨step.1, hstep_sc_lt e step⟩
  let stepSegIdx (e : Fin G₀.edges.length) (step : Fin ((D.route e).segments + 1)) :
      Fin (D.route e).segments :=
    if hlt : step.1 < (D.route e).segments then ⟨step.1, hlt⟩
    else ⟨(D.route e).segments - 1, by have := hseg_pos e; omega⟩
  let stepLo (e : Fin G₀.edges.length) (step : Fin ((D.route e).segments + 1)) : ℝ :=
    if step.1 < (D.route e).segments then 0 else 1 / 2
  let stepHi (e : Fin G₀.edges.length) (step : Fin ((D.route e).segments + 1)) : ℝ :=
    if step.1 < (D.route e).segments then
      if step.1 + 1 < (D.route e).segments then 1 else 1 / 2
    else 1
  have hstep_lo_lt_hi : ∀ e step, stepLo e step < stepHi e step := by
    intro e step; dsimp only [stepLo, stepHi]; split_ifs <;> norm_num
  have hstep_endpoints_eval : ∀ (e : Fin G₀.edges.length)
      (step : Fin ((D.route e).segments + 1)),
      ν (edgeEndpoints e step).1 = (D.route e).eval (stepSegIdx e step) (stepLo e step) ∧
        ν (edgeEndpoints e step).2 = (D.route e).eval (stepSegIdx e step) (stepHi e step) := by
    intro e step
    have he_E0 : e.1 < E₀ := by omega
    have hG₀_edge_eq : G₀.edges[e.1] = (dvars.idxOf occs[e.1].lit.1, V₀ + occs[e.1].clause) := by
      simp [G₀, SAT.incidenceGraph, dvars, V₀, occs]
    by_cases hlt : step.1 < (D.route e).segments
    · have hlt_sc : step.1 < segCount routes e.1 := by rw [← hseg_eq e]; exact hlt
      simp only [edgeEndpoints, routeStepEndpoints, stepSegIdx, stepLo, stepHi, hlt, hlt_sc,
        ↓reduceDIte, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · by_cases hs0 : step.1 = 0
        · have hx : F.distinctVars.idxOf (occurrences F)[e.1].lit.1 < V₀ :=
            List.idxOf_lt_length_of_mem (CNF.mem_distinctVars.mpr
              (variable_mem_of_mem_occurrences (List.getElem_mem he_E0)))
          have h0 : (⟨step.1, hlt⟩ : Fin (D.route e).segments) = 0 := Fin.ext hs0
          simp only [hs0, ↓reduceIte, ν]
          rw [dite_eq_left hx]
          have hend0 := D.endpoint_eq e false
          dsimp only [Cslib.Polygonal.Route.endpoint, Cslib.Polygonal.Route.start,
            Graph.Dart.vertex, Graph.edgeEndpoint] at hend0
          simp only [Bool.false_eq_true, ↓reduceIte] at hend0
          rw [List.getD_eq_getElem _ _ e.2, hG₀_edge_eq] at hend0
          simp only [Cslib.Polygonal.Route.eval, AffineMap.lineMap_apply_zero]
          exact hend0.symm
        · simp only [hs0, ↓reduceIte]
          have hprev := hν_wIdx e ⟨step.1 - 1, by omega⟩
          rw [hprev]
          have hlt2 : (step.1 - 1) + 1 < (D.route e).segments := by omega
          simp only [routeVarPos, hlt2, ↓reduceIte, Cslib.Polygonal.Route.eval,
            AffineMap.lineMap_apply_one, AffineMap.lineMap_apply_zero]
          congr 1; ext; simp only [Fin.val_castSucc, Fin.val_succ]; omega
      · rw [hν_wIdx e ⟨step.1, hlt⟩]
        by_cases h2 : step.1 + 1 < (D.route e).segments <;> simp only [routeVarPos, h2, ↓reduceIte]
    · have hlt_sc : ¬ (step.1 < segCount routes e.1) := by rw [← hseg_eq e]; exact hlt
      simp only [edgeEndpoints, routeStepEndpoints, stepSegIdx, stepLo, stepHi, hlt, hlt_sc,
        ↓reduceDIte, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · have hpos_e := hseg_pos e
        have hprev := hν_wIdx e ⟨(D.route e).segments - 1, by omega⟩
        simp only [← hseg_eq e]
        rw [hprev]
        simp [routeVarPos]
      · dsimp only [ν]
        have hend1 := D.endpoint_eq e true
        dsimp only [Cslib.Polygonal.Route.endpoint,
          Cslib.Polygonal.Route.finish, Graph.Dart.vertex, Graph.edgeEndpoint] at hend1
        simp only [↓reduceIte] at hend1
        rw [List.getD_eq_getElem _ _ e.2, hG₀_edge_eq] at hend1
        simp only [Cslib.Polygonal.Route.eval, AffineMap.lineMap_apply_one]
        dsimp only [occs] at hend1
        rw [← hend1]
        congr 1
  let G_back : _root_.SimpleGraph V_back :=
    { Adj := fun a b ↦ ∃ (e : Fin G₀.edges.length) (step : Fin ((D.route e).segments + 1)),
        s(a, b) = s((edgeEndpoints e step).1, (edgeEndpoints e step).2)
      symm := ⟨fun a b hab ↦
        Exists.elim hab fun e h1 ↦ Exists.elim h1 fun st h ↦ ⟨e, st, Sym2.eq_swap.trans h⟩⟩
      loopless := ⟨fun a ha ↦ by
        rcases ha with ⟨e, st, h⟩
        have h1 : (edgeEndpoints e st).1 = a ∧ (edgeEndpoints e st).2 = a := by
          rcases Sym2.eq_iff.mp h.symm with ⟨hA, hB⟩ | ⟨hA, hB⟩ <;> exact ⟨hA, hB⟩
        have hev := hstep_endpoints_eval e st
        rw [h1.1, h1.2] at hev
        have hne : stepLo e st ≠ stepHi e st := (hstep_lo_lt_hi e st).ne
        have hlo_mem : stepLo e st ∈ Set.Icc 0 1 := by
          dsimp only [stepLo]; split_ifs <;> constructor <;> norm_num
        have hhi_mem : stepHi e st ∈ Set.Icc 0 1 := by
          dsimp only [stepHi]; split_ifs <;> constructor <;> norm_num
        rcases hEmb.simple e (stepSegIdx e st) (stepSegIdx e st) _ _ hlo_mem hhi_mem
          (hev.1.symm.trans hev.2) with hpos | ⟨hA, hB⟩ | ⟨hA, hB⟩
        · dsimp only [Cslib.Polygonal.Route.position] at hpos; exact hne (by linarith)
        · dsimp only [Cslib.Polygonal.Route.AtEnd, Cslib.Polygonal.Route.position,
            stepSegIdx, stepLo, stepHi] at hA hB
          simp only [Bool.false_eq_true, ↓reduceIte] at hA hB
          have hge : (1 : ℝ) ≤ (D.route e).segments := by exact_mod_cast hseg_pos e
          split_ifs at hA hB
          · have hst_lt : (st.1 : ℝ) + 1 < (D.route e).segments := by exact_mod_cast ‹_›
            linarith
          · linarith
          · have hpos_S := hseg_pos e
            have hS : (((D.route e).segments - 1 : ℕ) : ℝ) + 1 = (D.route e).segments := by
              exact_mod_cast Nat.sub_add_cancel hpos_S
            linarith [Nat.cast_nonneg (α := ℝ) ((D.route e).segments - 1)]
        · dsimp only [Cslib.Polygonal.Route.AtEnd, Cslib.Polygonal.Route.position,
            stepSegIdx, stepLo, stepHi] at hA hB
          simp only [Bool.false_eq_true, ↓reduceIte] at hA hB
          have hge : (1 : ℝ) ≤ (D.route e).segments := by exact_mod_cast hseg_pos e
          split_ifs at hA hB
          · linarith [Nat.cast_nonneg (α := ℝ) st.1]
          · linarith [Nat.cast_nonneg (α := ℝ) st.1]
          · have hpos_S := hseg_pos e
            have hS : (((D.route e).segments - 1 : ℕ) : ℝ) + 1 = (D.route e).segments := by
              exact_mod_cast Nat.sub_add_cancel hpos_S
            linarith⟩ }
  refine ⟨G_back, ?_, fun e st ↦ ⟨⟨e.1, hG₀_edges.symm ▸ e.2⟩,
    ⟨st.1, by rw [hseg_eq]; exact st.2⟩, rfl⟩⟩
  have hopen_param : ∀ {a b : V_back} {e : Fin G₀.edges.length}
      {st : Fin ((D.route e).segments + 1)},
      s(a, b) = s((edgeEndpoints e st).1, (edgeEndpoints e st).2) →
      ∀ {z : ℂ}, z ∈ openSegment ℝ (ν a) (ν b) →
        ∃ t : ℝ, stepLo e st < t ∧ t < stepHi e st ∧
          (D.route e).eval (stepSegIdx e st) t = z := by
    intro a b e st hs z hz
    have hseg_eq' : openSegment ℝ (ν a) (ν b) =
        openSegment ℝ (ν (edgeEndpoints e st).1) (ν (edgeEndpoints e st).2) := by
      rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact openSegment_symm ℝ _ _
    rw [hseg_eq', (hstep_endpoints_eval e st).1, (hstep_endpoints_eval e st).2] at hz
    exact mem_openSegment_route_eval (D.route e) (stepSegIdx e st) (hstep_lo_lt_hi e st) hz
  have hparam_bounds : ∀ e st {t : ℝ}, stepLo e st < t → t < stepHi e st →
      t ∈ Set.Icc 0 1 ∧
        0 < (D.route e).position (stepSegIdx e st) t ∧
        (D.route e).position (stepSegIdx e st) t < (D.route e).segments := by
    intro e st t hlo hhi
    dsimp only [stepLo, stepHi, stepSegIdx, Cslib.Polygonal.Route.position] at hlo hhi ⊢
    split_ifs at hlo hhi ⊢ with h1 h2
    · have hseg : (st.1 : ℝ) + 1 ≤ (D.route e).segments := by exact_mod_cast h1
      have h0 : (0 : ℝ) ≤ st.1 := Nat.cast_nonneg _
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · have hseg : (st.1 : ℝ) + 1 ≤ (D.route e).segments := by exact_mod_cast h1
      have h0 : (0 : ℝ) ≤ st.1 := Nat.cast_nonneg _
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · have hpos_S : 1 ≤ (D.route e).segments := hseg_pos e
      have hS : (((D.route e).segments - 1 : ℕ) : ℝ) + 1 = (D.route e).segments := by
        exact_mod_cast Nat.sub_add_cancel hpos_S
      have h0 : (0 : ℝ) ≤ ((D.route e).segments - 1 : ℕ) := Nat.cast_nonneg _
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  refine isStraightLinePlanar_of_openSegment ν hν_inj ?_ ?_
  · intro a b hab w _ _ hz
    rcases hab with ⟨e, st, hs⟩
    obtain ⟨t, ht_lo, ht_hi, heval_t⟩ := hopen_param hs hz
    obtain ⟨ht_icc, ht_pos0, ht_posS⟩ := hparam_bounds e st ht_lo ht_hi
    rcases w with w | j
    · by_cases hw0 : w.1 < V₀
      · have hνw : ν (Sum.inl w) = D.vertex w.1 := by simp [ν, hw0]
        rw [hνw] at heval_t
        obtain ⟨b_end, hb_end, _⟩ := hEmb.vertex_contacts e (stepSegIdx e st) t ht_icc w.1
          (by dsimp only [V₀, dvars] at hw0; dsimp only [G₀, SAT.incidenceGraph];
              simp only [List.mem_range]; omega)
          heval_t
        exact hnot_atEnd_of_interior e _ ht_pos0 ht_posS b_end hb_end
      · by_cases hws : w.1 < V₀ + totalSegs
        · set s := w.1 - V₀
          have hs_lt : s < totalSegs := by omega
          let e' : Fin G₀.edges.length := ⟨(hexists_ei s hs_lt).choose,
            hG₀_edges.symm ▸ (hexists_ei s hs_lt).choose_spec.1⟩
          let i' : Fin (D.route e').segments := ⟨(hexists_ei s hs_lt).choose_spec.2.choose,
            (hseg_eq e').symm ▸ (hexists_ei s hs_lt).choose_spec.2.choose_spec.1⟩
          have hνw : ν (Sum.inl w) = routeVarPos e' i' := by
            simp [ν, hw0, hws, e', i']
          by_cases hee : e' = e
          · let i_e : Fin (D.route e).segments := ⟨i'.1, hee ▸ i'.2⟩
            have hrv_eq : routeVarPos e' i' = routeVarPos e i_e := by
              have hrv : ∀ (e₁ e₂ : Fin G₀.edges.length) (k₁ : Fin (D.route e₁).segments)
                  (k₂ : Fin (D.route e₂).segments), e₁ = e₂ → k₁.1 = k₂.1 →
                  routeVarPos e₁ k₁ = routeVarPos e₂ k₂ := by
                rintro ⟨a, ha⟩ ⟨_, ha'⟩ ⟨b, hb⟩ ⟨_, hb'⟩ he1 hk1
                cases he1; dsimp only at hk1; subst hk1; rfl
              exact hrv e' e i' i_e hee rfl
            rw [hνw, hrv_eq, hrouteVarPos_eq] at heval_t
            generalize i_e = ie at heval_t
            have hint' := hrouteVar_pos_interior e ie
            rcases hEmb.simple e (stepSegIdx e st) ie t _ ht_icc (hrouteVarParam_mem _ ie)
              heval_t with hpos_eq | ⟨hA, _⟩ | ⟨_, hB⟩
            · dsimp only [Cslib.Polygonal.Route.position, stepSegIdx, stepLo, stepHi,
                routeVarParam] at hpos_eq ht_lo ht_hi
              have hi'_lt := ie.2
              have hpos_S := hseg_pos e
              split_ifs at hpos_eq ht_lo ht_hi with h1 h2 h3 <;>
                dsimp only at hpos_eq ht_lo ht_hi
              · by_cases hcmp : st.1 ≤ ie.1
                · have : (st.1 : ℝ) + 1 ≤ (ie.1 : ℝ) + 1 := by
                    exact_mod_cast Nat.succ_le_succ hcmp
                  linarith
                · have : (ie.1 : ℝ) + 1 ≤ st.1 := by exact_mod_cast Nat.lt_of_not_ge hcmp
                  linarith
              · have : (ie.1 : ℝ) + 1 ≤ st.1 := by
                  exact_mod_cast (show ie.1 + 1 ≤ st.1 by omega)
                linarith
              · have hst_le : st.1 + 1 ≤ ie.1 := by omega
                have : (st.1 : ℝ) + 1 ≤ ie.1 := by exact_mod_cast hst_le
                linarith
              · have : st.1 = ie.1 := by omega
                rw [this] at hpos_eq; linarith
              · have : (ie.1 : ℝ) + 1 ≤ ((D.route e).segments - 1 : ℕ) := by
                  exact_mod_cast (show ie.1 + 1 ≤ (D.route e).segments - 1 by omega)
                linarith
              · have hi_eq : ie.1 = (D.route e).segments - 1 := by omega
                rw [hi_eq] at hpos_eq; linarith
            · exact hnot_atEnd_of_interior e _ ht_pos0 ht_posS false hA
            · exact hnot_atEnd_of_interior e _ hint'.1 hint'.2 false hB
          · rw [hνw, hrouteVarPos_eq] at heval_t
            obtain ⟨b_end, _, hb_end, _, _⟩ := hEmb.edge_contacts e e' (Ne.symm hee)
              (stepSegIdx e st) i' t _ ht_icc (hrouteVarParam_mem _ i') heval_t
            exact hnot_atEnd_of_interior e _ ht_pos0 ht_posS b_end hb_end
        · have hre_z : 0 ≤ (ν (Sum.inl w)).re := heval_t ▸ hre_eval e (stepSegIdx e st) ht_icc
          have hre_w : (ν (Sum.inl w)).re < 0 := by
            simp only [ν, hw0, hws, ↓reduceDIte]
            exact hneg_nat_re _
          linarith
    · have hνj : ν (Sum.inr j) = D.vertex (V₀ + j.1) := rfl
      rw [hνj] at heval_t
      obtain ⟨b_end, hb_end, _⟩ := hEmb.vertex_contacts e (stepSegIdx e st) t ht_icc (V₀ + j.1)
        (by dsimp only [V₀, M₀, dvars, G₀, SAT.incidenceGraph]; simp only [List.mem_range];
            have := j.2; omega) heval_t
      exact hnot_atEnd_of_interior e _ ht_pos0 ht_posS b_end hb_end
  · intro a₁ b₁ a₂ b₂ hab₁ hab₂ hne_edge
    rcases hab₁ with ⟨e₁, st₁, hs₁⟩
    rcases hab₂ with ⟨e₂, st₂, hs₂⟩
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    obtain ⟨t₁, ht1_lo, ht1_hi, heval₁⟩ := hopen_param hs₁ hz₁
    obtain ⟨t₂, ht2_lo, ht2_hi, heval₂⟩ := hopen_param hs₂ hz₂
    obtain ⟨ht1_icc, ht1_pos0, ht1_posS⟩ := hparam_bounds e₁ st₁ ht1_lo ht1_hi
    obtain ⟨ht2_icc, ht2_pos0, ht2_posS⟩ := hparam_bounds e₂ st₂ ht2_lo ht2_hi
    have heq_eval : (D.route e₁).eval (stepSegIdx e₁ st₁) t₁ =
        (D.route e₂).eval (stepSegIdx e₂ st₂) t₂ := heval₁.trans heval₂.symm
    by_cases hee : e₂ = e₁
    · subst e₂
      rcases hEmb.simple e₁ (stepSegIdx e₁ st₁) (stepSegIdx e₁ st₂) t₁ t₂ ht1_icc ht2_icc
        heq_eval with hpos_eq | ⟨hA, _⟩ | ⟨_, hB⟩
      · have hst_eq : st₁ = st₂ := by
          by_contra hst_ne
          have hval_ne : st₁.1 ≠ st₂.1 := fun h ↦ hst_ne (Fin.ext h)
          have hpos_val : ∀ (st : Fin ((D.route e₁).segments + 1)) (t : ℝ),
              (D.route e₁).position (stepSegIdx e₁ st) t =
                ((if st.1 < (D.route e₁).segments then st.1
                  else (D.route e₁).segments - 1 : ℕ) : ℝ) + t := by
            intro st t
            dsimp only [Cslib.Polygonal.Route.position, stepSegIdx]
            split_ifs <;> rfl
          rw [hpos_val st₁ t₁, hpos_val st₂ t₂] at hpos_eq
          rcases lt_or_gt_of_ne hval_ne with hlt | hgt
          · have hlt_pos := step_position_lt_of_lt (hseg_pos e₁) (Nat.le_of_lt_succ st₂.2)
              hlt ht1_hi ht2_lo
            linarith
          · have hlt_pos := step_position_lt_of_lt (hseg_pos e₁) (Nat.le_of_lt_succ st₁.2)
              hgt ht2_hi ht1_lo
            linarith
        subst hst_eq
        exact hne_edge (hs₁.trans hs₂.symm)
      · exact hnot_atEnd_of_interior e₁ _ ht1_pos0 ht1_posS false hA
      · exact hnot_atEnd_of_interior e₁ _ ht2_pos0 ht2_posS false hB
    · obtain ⟨b_end, _, hb_end, _, _⟩ := hEmb.edge_contacts e₁ e₂ (Ne.symm hee)
        (stepSegIdx e₁ st₁) (stepSegIdx e₂ st₂) t₁ t₂ ht1_icc ht2_icc heq_eval
      exact hnot_atEnd_of_interior e₁ _ ht1_pos0 ht1_posS b_end hb_end

theorem routeSubdivideCNF_isStraightLinePlanar (U : ℕ) (F : CNF ℕ)
    (d : Graph.OrthogonalDrawing) {width height : ℕ}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph F) d)
    (hfits : Graph.drawingFits d width height) :
    IsStraightLinePlanarCNF (routeSubdivideCNF U F d.2) := by
  classical
  refine ⟨routeSubdivideCNF_wellFormed U F d.2, ?_⟩
  obtain ⟨G_back, hG_back_planar, hadj_back⟩ :=
    routeBackbone_isStraightLinePlanar U F d hd hfits
  let dvars := F.distinctVars
  let V₀ := dvars.length
  let M₀ := F.length
  let occs := occurrences F
  let E₀ := occs.length
  let routes := d.2
  let totalSegs := segOffset routes E₀
  let N' := V₀ + totalSegs + U
  let φ' := routeSubdivideCNF U F routes
  let V_back := Fin N' ⊕ Fin M₀
  let linkPairs : List (V_back × V_back) :=
    (List.finRange E₀).flatMap fun e_idx ↦
      (List.finRange (segCount routes e_idx.1)).map fun i_idx ↦
        routeStepEndpoints U F routes e_idx ⟨i_idx.1, Nat.lt_succ_of_lt i_idx.2⟩
  have hlinkPairs_adj : ∀ p ∈ linkPairs, G_back.Adj p.1 p.2 := by
    intro p hp
    obtain ⟨e_idx, _, hp'⟩ := List.mem_flatMap.mp hp
    obtain ⟨i_idx, _, rfl⟩ := List.mem_map.mp hp'
    exact hadj_back e_idx ⟨i_idx.1, Nat.lt_succ_of_lt i_idx.2⟩
  have hG_ext_planar : HasStraightLineDrawing (addParallelLinkPairsGraph G_back linkPairs) :=
    addParallelLinkPairs_planar hG_back_planar linkPairs hlinkPairs_adj
  let rawLinks : List (ℕ × ℕ) :=
    (List.range E₀).flatMap fun e ↦
      (List.range (segCount routes e)).map fun i ↦
        (if decide (i = 0) then dvars.idxOf (occs.getD e dummyOcc).lit.1
         else V₀ + segOffset routes e + (i - 1),
         V₀ + segOffset routes e + i)
  have hrawLinks_map : linkPairs.map (fun q ↦
      match q.1, q.2 with
      | Sum.inl u, Sum.inl v => (u.1, v.1)
      | _, _ => (0, 0)) = rawLinks := by
    let projPair : V_back × V_back → ℕ × ℕ := fun q ↦
      match q.1, q.2 with
      | Sum.inl u, Sum.inl v => (u.1, v.1)
      | _, _ => (0, 0)
    change linkPairs.map projPair = rawLinks
    dsimp only [linkPairs, rawLinks]
    have hflat_eq : ∀ (m : ℕ) (hm : m ≤ E₀),
        (((List.finRange m).flatMap fun e_idx ↦
          (List.finRange (segCount routes e_idx.1)).map fun i_idx ↦
            (routeStepEndpoints U F routes ⟨e_idx.1, lt_of_lt_of_le e_idx.2 hm⟩
              ⟨i_idx.1, Nat.lt_succ_of_lt i_idx.2⟩ : V_back × V_back)).map projPair) =
        ((List.range m).flatMap fun e ↦
          (List.range (segCount routes e)).map fun i ↦
            (if decide (i = 0) then dvars.idxOf (occs.getD e dummyOcc).lit.1
             else V₀ + segOffset routes e + (i - 1),
             V₀ + segOffset routes e + i)) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [List.finRange_succ_last, List.flatMap_append, List.map_append, List.range_succ,
          List.flatMap_append]
        congr 1
        · rw [List.flatMap_map]
          exact ih (Nat.le_of_succ_le hm)
        · rw [List.flatMap_singleton, List.flatMap_singleton, List.map_map]
          refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
          simp only [List.length_map, List.length_finRange, Fin.val_last] at h1
          have hm_E0 : m < E₀ := hm
          have h1' : i < segCount routes m := h1
          simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, List.getElem_range,
            Function.comp_apply, Fin.val_last, projPair]
          dsimp only [routeStepEndpoints]
          rw [dite_eq_left h1', List.getD_eq_getElem _ _ hm_E0]
          by_cases hi0 : i = 0 <;> simp [hi0, dvars, occs, V₀, routes]
    refine (congrArg (List.map projPair) ?_).trans (hflat_eq E₀ le_rfl)
    exact List.flatMap_congr fun e_idx _ ↦ List.map_congr_left fun i_idx _ ↦ rfl
  have hrawLinks_len : rawLinks.length = linkPairs.length := by
    rw [← hrawLinks_map, List.length_map]
  have hφ'_len : φ'.formula.length = M₀ + 2 * linkPairs.length := by
    dsimp only [φ', M₀]; rw [routeSubdivideCNF_formula]; dsimp only
    rw [List.length_append, List.length_map, List.length_range]
    congr 1
    have h2 : ∀ l : List (ℕ × ℕ),
        (l.flatMap fun p ↦ [[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]]).length =
          2 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons _ tl ih => simp [ih]; omega
    rw [h2, hrawLinks_len]
  let vertEquiv : (Fin φ'.numVars ⊕ Fin φ'.formula.length) ≃
      (V_back ⊕ Fin (2 * linkPairs.length)) :=
    { toFun := fun
        | Sum.inl w => Sum.inl (Sum.inl ⟨w.1, w.2⟩)
        | Sum.inr c =>
          if hc : c.1 < M₀ then Sum.inl (Sum.inr ⟨c.1, hc⟩)
          else Sum.inr ⟨c.1 - M₀, by
            have hc_lt : c.1 < M₀ + 2 * linkPairs.length := hφ'_len ▸ c.2
            omega⟩
      invFun := fun
        | Sum.inl (Sum.inl w) => Sum.inl ⟨w.1, w.2⟩
        | Sum.inl (Sum.inr j) => Sum.inr ⟨j.1, by rw [hφ'_len]; omega⟩
        | Sum.inr r => Sum.inr ⟨M₀ + r.1, by rw [hφ'_len]; omega⟩
      left_inv := by
        rintro (w | c)
        · rfl
        · by_cases hc : c.1 < M₀
          · dsimp only; rw [dite_eq_left hc]
          · dsimp only; rw [dite_eq_right hc]; dsimp only; congr 1; ext; dsimp only; omega
      right_inv := by
        rintro ((w | j) | r)
        · rfl
        · dsimp only
          rw [dite_eq_left j.2]
        · dsimp only
          have hnot : ¬ (M₀ + r.1 < M₀) := by omega
          rw [dite_eq_right hnot]
          congr 1; ext; dsimp only; omega }
  let G_pull : _root_.SimpleGraph (Fin φ'.numVars ⊕ Fin φ'.formula.length) :=
    (addParallelLinkPairsGraph G_back linkPairs).comap vertEquiv
  have hG_pull_planar : HasStraightLineDrawing G_pull :=
    isStraightLinePlanar_comap_injective hG_ext_planar vertEquiv.injective
  refine hG_pull_planar.mono fun a b hab ↦ ?_
  have hcheck : ∀ (i : Fin φ'.numVars) (c : Fin φ'.formula.length),
      i.1 ∈ clauseVars (φ'.formula[c.1]) → G_pull.Adj (Sum.inl i) (Sum.inr c) := by
    intro i c hmem
    have hi_N : i.1 < N' := i.2
    by_cases hc : c.1 < M₀
    · have hve : vertEquiv (Sum.inr c) = Sum.inl (Sum.inr ⟨c.1, hc⟩) := by
        dsimp only [vertEquiv]; exact dite_eq_left hc
      change (addParallelLinkPairsGraph G_back linkPairs).Adj
        (vertEquiv (Sum.inl i)) (vertEquiv (Sum.inr c))
      rw [hve]
      change (addParallelLinkPairsGraph G_back linkPairs).Adj
        (Sum.inl (Sum.inl ⟨i.1, hi_N⟩)) (Sum.inl (Sum.inr ⟨c.1, hc⟩))
      let c_nat : ℕ := c.1
      have hc_nat_lt : c_nat < φ'.formula.length := c.2
      have hcl_eq : φ'.formula[c.1] =
          ((List.range E₀).filter fun e ↦ decide ((occs.getD e dummyOcc).clause = c.1)).map
            fun e ↦ (V₀ + segOffset routes e + (segCount routes e - 1),
              (occs.getD e dummyOcc).lit.2) := by
        have hget : φ'.formula[c_nat]? =
            some (((List.range E₀).filter fun e ↦
              decide ((occs.getD e dummyOcc).clause = c_nat)).map fun e ↦
                (V₀ + segOffset routes e + (segCount routes e - 1),
                  (occs.getD e dummyOcc).lit.2)) := by
          have hf_def : φ'.formula =
              ((List.range F.length).map fun j ↦
                ((List.range E₀).filter fun e ↦
                  decide ((occs.getD e dummyOcc).clause = j)).map fun e ↦
                    (V₀ + segOffset routes e + (segCount routes e - 1),
                      (occs.getD e dummyOcc).lit.2)) ++
              (rawLinks.flatMap fun p ↦
                [[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]]) := rfl
          have hc_F : c_nat < F.length := hc
          rw [hf_def, List.getElem?_append_left (by simp [hc_F]),
            List.getElem?_eq_getElem (by simp [hc_F]), List.getElem_map, List.getElem_range]
        exact Option.some.inj ((List.getElem?_eq_getElem hc_nat_lt).symm.trans hget)
      rw [hcl_eq, clauseVars_eq_map, List.map_map] at hmem
      obtain ⟨e_nat, he_f, hi_eq⟩ := List.mem_map.mp hmem
      have he_E0 : e_nat < E₀ := List.mem_range.mp (List.mem_filter.mp he_f).1
      have hcl_c : occs[e_nat].clause = c.1 := by
        have h1 := of_decide_eq_true (List.mem_filter.mp he_f).2
        rwa [List.getD_eq_getElem _ _ he_E0] at h1
      have hadj_e := hadj_back ⟨e_nat, he_E0⟩ ⟨segCount routes e_nat, Nat.lt_succ_self _⟩
      have hnot_e : ¬ ((⟨segCount routes e_nat, Nat.lt_succ_self _⟩ :
          Fin (segCount d.2 e_nat + 1)).1 <
          segCount d.2 (⟨e_nat, he_E0⟩ : Fin (occurrences F).length).1) := lt_irrefl _
      dsimp only [routeStepEndpoints] at hadj_e
      rw [dite_eq_right hnot_e] at hadj_e
      dsimp only at hadj_e
      change G_back.Adj (Sum.inl ⟨i.1, hi_N⟩) (Sum.inr ⟨c.1, hc⟩)
      exact (congrArg₂ G_back.Adj (congrArg Sum.inl (Fin.ext hi_eq))
        (congrArg Sum.inr (Fin.ext hcl_c))).mp hadj_e
    · have hsub_lt : c.1 - M₀ < 2 * linkPairs.length := by
        have hc_lt : c.1 < M₀ + 2 * linkPairs.length := hφ'_len ▸ c.2
        omega
      have hve : vertEquiv (Sum.inr c) = Sum.inr ⟨c.1 - M₀, hsub_lt⟩ := by
        dsimp only [vertEquiv]; exact dite_eq_right hc
      change (addParallelLinkPairsGraph G_back linkPairs).Adj
        (vertEquiv (Sum.inl i)) (vertEquiv (Sum.inr c))
      rw [hve]
      change (addParallelLinkPairsGraph G_back linkPairs).Adj
        (Sum.inl (Sum.inl ⟨i.1, hi_N⟩)) (Sum.inr ⟨c.1 - M₀, hsub_lt⟩)
      set r := c.1 - M₀
      have hr : r < 2 * linkPairs.length := by
        have hc_lt : c.1 < M₀ + 2 * linkPairs.length := hφ'_len ▸ c.2
        omega
      have hk : r / 2 < rawLinks.length := by rw [hrawLinks_len]; omega
      let c_nat : ℕ := c.1
      have hc_nat_lt : c_nat < φ'.formula.length := c.2
      have hcl_eq : φ'.formula[c.1] =
          if r % 2 = 0 then [(rawLinks[r / 2].1, false), (rawLinks[r / 2].2, true)]
          else [(rawLinks[r / 2].1, true), (rawLinks[r / 2].2, false)] := by
        have hget : φ'.formula[c_nat]? =
            some (if r % 2 = 0 then [(rawLinks[r / 2].1, false), (rawLinks[r / 2].2, true)]
                  else [(rawLinks[r / 2].1, true), (rawLinks[r / 2].2, false)]) := by
          have hf_def : φ'.formula =
              ((List.range F.length).map fun j ↦
                ((List.range E₀).filter fun e ↦
                  decide ((occs.getD e dummyOcc).clause = j)).map fun e ↦
                    (V₀ + segOffset routes e + (segCount routes e - 1),
                      (occs.getD e dummyOcc).lit.2)) ++
              (rawLinks.flatMap fun p ↦
                [[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]]) := rfl
          rw [hf_def, List.getElem?_append_right
            (by dsimp only [c_nat, M₀] at hc ⊢; simp only [List.length_map,
              List.length_range]; omega)]
          simp only [List.length_map, List.length_range]
          have h2 : ∀ (l : List (ℕ × ℕ)) (idx : ℕ) (hidx : idx < 2 * l.length),
              (l.flatMap fun p ↦
                [[(p.1, false), (p.2, true)], [(p.1, true), (p.2, false)]])[idx]? =
              some (if idx % 2 = 0 then [(l[idx / 2].1, false), (l[idx / 2].2, true)]
                    else [(l[idx / 2].1, true), (l[idx / 2].2, false)]) := by
            intro l
            induction l with
            | nil => intro idx hidx; simp at hidx
            | cons p tl ih =>
              intro idx hidx
              rcases idx with _ | _ | idx'
              · simp
              · simp
              · simp only [List.flatMap_cons, List.cons_append, List.nil_append,
                  List.getElem?_cons_succ]
                rw [ih idx' (by simp at hidx; omega)]
                have hm : (idx' + 2) % 2 = idx' % 2 := Nat.add_mod_right idx' 2
                have hd : (idx' + 2) / 2 = idx' / 2 + 1 := by omega
                simp [hm, hd]
          exact h2 rawLinks r (by rw [hrawLinks_len]; exact hr)
        exact Option.some.inj ((List.getElem?_eq_getElem hc_nat_lt).symm.trans hget)
      have hi_mem : i.1 = rawLinks[r / 2].1 ∨ i.1 = rawLinks[r / 2].2 := by
        rw [hcl_eq] at hmem
        split_ifs at hmem <;> simpa using hmem
      have hpair_inl : ∃ u v : Fin φ'.numVars,
          linkPairs[r / 2]'(by omega) = (Sum.inl u, Sum.inl v) := by
        have hmem_lp : linkPairs[r / 2]'(by omega) ∈ linkPairs := List.getElem_mem _
        obtain ⟨e_idx, _, hp'⟩ := List.mem_flatMap.mp hmem_lp
        obtain ⟨i_idx, _, heq⟩ := List.mem_map.mp hp'
        rw [← heq]
        simp only [routeStepEndpoints, i_idx.2, ↓reduceDIte]
        by_cases hi0 : i_idx.1 = 0 <;> simp only [hi0, ↓reduceIte] <;> exact ⟨_, _, rfl⟩
      obtain ⟨u, v, huv⟩ := hpair_inl
      have hraw_uv : rawLinks[r / 2] = (u.1, v.1) := by
        have hget := congrArg (fun l : List (ℕ × ℕ) ↦ l[r / 2]?) hrawLinks_map
        rw [List.getElem?_map, List.getElem?_eq_getElem (by omega),
          List.getElem?_eq_getElem hk, huv] at hget
        exact (Option.some.inj hget).symm
      rw [hraw_uv] at hi_mem
      change (Sum.inl i = (linkPairs[r / 2]'(by omega)).1 ∨
        Sum.inl i = (linkPairs[r / 2]'(by omega)).2)
      rw [huv]
      rcases hi_mem with h1 | h2
      · left; exact congrArg Sum.inl (Fin.ext h1)
      · right; exact congrArg Sum.inl (Fin.ext h2)
  rcases a with i | c <;> rcases b with i' | c'
  · rw [incidenceSimpleGraph_adj_inl_inl] at hab; exact hab.elim
  · rw [incidenceSimpleGraph_adj_inl_inr] at hab; exact hcheck i c' hab
  · rw [incidenceSimpleGraph_adj_inr_inl] at hab; exact (hcheck i' c hab).symm
  · rw [incidenceSimpleGraph_adj_inr_inr] at hab; exact hab.elim

/-! ### 2. Total Segment Count Identity -/

private lemma consecutivePairs_len_eq_sub_one (r : Cslib.Orthogonal.Route) :
    r.consecutivePairs.length = r.length - 1 := by
  induction r with
  | nil => rfl
  | cons a tl ih =>
    cases tl with
    | nil => rfl
    | cons b rest =>
      simp only [List.consecutivePairs_cons_cons, List.length_cons] at ih ⊢
      omega

theorem totalSegs_eq_drawingSegmentCount {F : CNF ℕ} {d : Graph.OrthogonalDrawing}
    (hd : Graph.IsPlanarOrthogonalDrawing (SAT.incidenceGraph F) d) :
    segOffset d.2 (occurrences F).length = Graph.drawingSegmentCount d := by
  have hed : d.2.length = (occurrences F).length := by
    rw [hd.edgeCount, SAT.length_edges_incidenceGraph, length_occurrences]
  rw [segOffset_eq_sum]; unfold Graph.drawingSegmentCount
  congr 1
  refine List.ext_getElem (by simp [hed]) fun e h1 h2 ↦ ?_
  simp only [List.length_map, List.length_range] at h1
  have he_edges : e < (SAT.incidenceGraph F).edges.length := by
    rw [SAT.length_edges_incidenceGraph, ← length_occurrences]; exact h1
  have hlen2 : 2 ≤ (d.2.getD e []).length := by
    have hsr := Graph.OrthogonalDrawing.sourceRoute_length_ge_two hd he_edges
    rwa [Graph.OrthogonalDrawing.length_sourceRoute] at hsr
  simp only [List.getElem_map, List.getElem_range, segCount_eq_max,
    List.getD_eq_getElem _ _ (hed ▸ h1), consecutivePairs_len_eq_sub_one]
  rw [List.getD_eq_getElem _ _ (hed ▸ h1)] at hlen2
  omega

end Papers.arxiv_2304_02524

end
