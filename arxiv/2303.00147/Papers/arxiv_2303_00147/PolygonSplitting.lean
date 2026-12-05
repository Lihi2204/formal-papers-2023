module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Eppstein, "Non-crossing Hamiltonian
   Paths and Cycles in Output-Polynomial Time", arXiv:2303.00147,
   https://arxiv.org/abs/2303.00147, DOI: https://doi.org/10.1007/s00453-024-01255-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00147.Defs
public import Papers.arxiv_2303_00147.PolygonGeometry

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Decomposition
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Geometry.Polygon.Basic

/-!
# Simple Polygon Splitting Along Internal Diagonals

Uses `TauCeti`'s Jordan-curve crosscut decomposition (`Path.IsCrosscut`) together with
`Polygon.boundaryParam` to split any simple planar polygon along an internal diagonal into two
strictly smaller simple polygons whose filled hulls cover the original filled hull and meet
precisely along the diagonal, and whose open interiors are disjoint.

## Main results

* `splitSimplePolygon_of_diagonal_zero`: splits `l` along diagonal `(0, j)` into `l.take (j + 1)`
  and `l[0] :: l.drop j`.
* `splitSimplePolygon_of_diagonal`: splits `l` along any non-adjacent internal diagonal `(i, j)`.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-- Splitting a simple polygon list `l` along an internal diagonal from vertex `0` to vertex `j`
(`2 ≤ j`, `j + 1 < l.length`, `openSegment ℝ l[0] l[j] ⊆ polygonInterior l`) produces two
strictly smaller simple polygon lists `l₁ = l.take (j + 1)` and `l₂ = l[0] :: l.drop j` whose
filled hulls cover `polygonFilledHull l` and meet exactly along `segment ℝ l[0] l[j]`, and whose
open interiors are disjoint and partition `polygonInterior l \ segment ℝ l[0] l[j]`. -/
theorem splitSimplePolygon_of_diagonal_zero {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSimplePolygonList l) {j : ℕ} (hj2 : 2 ≤ j) (hjlt : j + 1 < l.length)
    (hdiag : openSegment ℝ (l[0]'(by omega)) (l[j]'(by omega)) ⊆ polygonInterior l) :
    let l₁ := l.take (j + 1)
    let l₂ := (l[0]'(by omega)) :: l.drop j
    IsSimplePolygonList l₁ ∧ IsSimplePolygonList l₂ ∧
    l₁.length = j + 1 ∧ l₂.length = l.length - j + 1 ∧
    polygonFilledHull l₁ ∪ polygonFilledHull l₂ = polygonFilledHull l ∧
    polygonFilledHull l₁ ∩ polygonFilledHull l₂ =
      segment ℝ (l[0]'(by omega)) (l[j]'(by omega)) ∧
    Disjoint (polygonInterior l₁) (polygonInterior l₂) ∧
    polygonInterior l₁ ∪ polygonInterior l₂ =
      polygonInterior l \ segment ℝ (l[0]'(by omega)) (l[j]'(by omega)) := by
  rcases isSimplePolygonList_iff.mp hl with ⟨hlen_l, hnd_l, hsimp_l⟩
  have hnpos : 0 < l.length := by omega
  have : NeZero l.length := ⟨by omega⟩
  set p₀ := l[0]'hnpos
  set pj := l[j]'(by omega)
  set l₁ := l.take (j + 1)
  set l₂ := p₀ :: l.drop j
  have hlen1 : l₁.length = j + 1 := by simp [l₁, Nat.min_eq_left (by omega : j + 1 ≤ l.length)]
  have hlen2 : l₂.length = l.length - j + 1 := by simp [l₂]
  have hp0_ne_pj : p₀ ≠ pj := fun h ↦
    (by omega : 0 ≠ j) ((List.Nodup.getElem_inj_iff hnd_l).mp h)
  have hdiag_disj : Disjoint (openSegment ℝ p₀ pj) ((polyOfList l).boundary ℝ) :=
    Set.disjoint_of_subset_left hdiag (disjoint_polygonInterior_boundary l)
  have hdiag_nc : ∀ k : Fin l.length,
      SegmentsNoncrossing p₀ pj (polyOfList l k) (polyOfList l (finRotate l.length k)) := by
    intro k
    rw [segmentsNoncrossing_iff]
    intro x ⟨hx1, hx2⟩
    have hx_not_open : x ∉ openSegment ℝ p₀ pj := fun hopen ↦
      Set.disjoint_left.mp hdiag_disj hopen
        (by simp only [Polygon.boundary, Set.mem_iUnion, polyOfList_edgeSet_eq_segment]; exact ⟨k,
          hx2⟩)
    have hx_end : x = p₀ ∨ x = pj := (mem_segment_iff_open_or_end.mp hx1).resolve_left hx_not_open
    refine ⟨hx_end, ?_⟩
    rw [← polyOfList_edgeSet_eq_segment] at hx2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rcases hx_end with rfl | rfl
    · by_contra hnot
      push Not at hnot
      have hk0 : (⟨0, hnpos⟩ : Fin l.length) ≠ k := fun h ↦ hnot.1 (by rw [← h, polyOfList_apply])
      have hk1 : (⟨0, hnpos⟩ : Fin l.length) ≠ finRotate l.length k :=
        fun h ↦ hnot.2 (by rw [← h, polyOfList_apply])
      exact hsimp_l.apply_notMem_edgeSet hk0 hk1 (by rw [polyOfList_apply]; exact hx2)
    · by_contra hnot
      push Not at hnot
      have hkj : (⟨j, by omega⟩ : Fin l.length) ≠ k :=
        fun h ↦ hnot.1 (by rw [← h, polyOfList_apply])
      have hkj1 : (⟨j, by omega⟩ : Fin l.length) ≠ finRotate l.length k :=
        fun h ↦ hnot.2 (by rw [← h, polyOfList_apply])
      exact hsimp_l.apply_notMem_edgeSet hkj hkj1 (by rw [polyOfList_apply]; exact hx2)
  have hnd1 : l₁.Nodup := hnd_l.sublist (List.take_sublist (j + 1) l)
  have hnd2 : l₂.Nodup := by
    rw [List.nodup_cons]
    refine ⟨?_, hnd_l.sublist (List.drop_sublist j l)⟩
    intro hmem
    obtain ⟨m, hm, hm_eq⟩ := List.getElem_of_mem hmem
    rw [List.getElem_drop] at hm_eq
    have := (List.Nodup.getElem_inj_iff hnd_l).mp hm_eq
    omega
  have hl1_edge : ∀ a : Fin l₁.length,
      (a.1 < j ∧
        polyOfList l₁ a = polyOfList l ⟨a.1, by have h1 := a.isLt; have h2 := hlen1; omega⟩ ∧
        polyOfList l₁ (finRotate l₁.length a) =
          polyOfList l
            (finRotate l.length ⟨a.1, by have h1 := a.isLt; have h2 := hlen1; omega⟩)) ∨
      (a.1 = j ∧ polyOfList l₁ a = pj ∧
        polyOfList l₁ (finRotate l₁.length a) = p₀) := by
    intro a
    have ha_lt : a.1 < j + 1 := by have h1 := a.isLt; have h2 := hlen1; omega
    by_cases ha : a.1 < j
    · refine Or.inl ⟨ha, ?_, ?_⟩
      · rw [polyOfList_apply, polyOfList_apply]; simp [l₁]
      · have hrot1 : (finRotate l₁.length a).1 = a.1 + 1 := by
          rw [finRotate_val_eq]; exact Nat.mod_eq_of_lt (by omega)
        have hrot : (finRotate l.length ⟨a.1, by omega⟩).1 = a.1 + 1 := by
          rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
        rw [polyOfList_apply, polyOfList_apply]
        have hget1 : l₁[(finRotate l₁.length a).1] = l[(finRotate l₁.length a).1]'(by omega) := by
          simp only [l₁, List.getElem_take]
        rw [hget1]; congr 1; omega
    · have haj : a.1 = j := by omega
      refine Or.inr ⟨haj, ?_, ?_⟩
      · rw [polyOfList_apply]; simp [l₁, pj, haj]
      · have hrot1 : (finRotate l₁.length a).1 = 0 := by
          rw [finRotate_val_eq, haj, ← hlen1, Nat.mod_self]
        rw [polyOfList_apply]
        simp only [l₁, List.getElem_take]
        congr 1
  have hcons_getElem : ∀ (k : ℕ) (hk : 0 < k) (hk' : k < l₂.length),
      l₂[k]'hk' = l[j + k - 1]'(by have h2 := hlen2; omega) := by
    intro k hk hk'
    cases k with
    | zero => omega
    | succ m =>
      change (l.drop j)[m]'(by rw [List.length_drop]; have h2 := hlen2; omega) =
        l[j + (m + 1) - 1]'(by have h2 := hlen2; omega)
      rw [List.getElem_drop]; congr 1
  have hl2_edge : ∀ a : Fin l₂.length,
      (a.1 = 0 ∧ polyOfList l₂ a = p₀ ∧
        polyOfList l₂ (finRotate l₂.length a) = pj) ∨
      (0 < a.1 ∧
        polyOfList l₂ a =
          polyOfList l ⟨j + a.1 - 1, by have h1 := a.isLt; have h2 := hlen2; omega⟩ ∧
        polyOfList l₂ (finRotate l₂.length a) =
          polyOfList l
            (finRotate l.length
              ⟨j + a.1 - 1, by have h1 := a.isLt; have h2 := hlen2; omega⟩)) := by
    intro a
    have ha_lt : a.1 < l.length - j + 1 := hlen2 ▸ a.isLt
    by_cases ha : a.1 = 0
    · refine Or.inl ⟨ha, ?_, ?_⟩
      · rw [polyOfList_apply]; simp [l₂, ha]
      · have hrot2 : (finRotate l₂.length a).1 = 1 := by
          rw [finRotate_val_eq, ha]; exact Nat.mod_eq_of_lt (by omega)
        rw [polyOfList_apply]
        simp only [l₂, hrot2, List.getElem_cons_succ, List.getElem_drop, add_zero, pj]
    · have hapos : 0 < a.1 := Nat.pos_of_ne_zero ha
      refine Or.inr ⟨hapos, ?_, ?_⟩
      · rw [polyOfList_apply, polyOfList_apply]
        exact hcons_getElem a.1 hapos a.isLt
      · by_cases halast : a.1 = l₂.length - 1
        · have hrot2 : (finRotate l₂.length a).1 = 0 := by
            rw [finRotate_val_eq, halast, Nat.sub_add_cancel (by omega), Nat.mod_self]
          have hrot : (finRotate l.length ⟨j + a.1 - 1, by omega⟩).1 = 0 := by
            rw [finRotate_val_eq]
            simp only [show j + a.1 - 1 + 1 = l.length by omega, Nat.mod_self]
          rw [polyOfList_apply, polyOfList_apply]
          simp only [l₂, hrot2, hrot, List.getElem_cons_zero, p₀]
        · have hrot2 : (finRotate l₂.length a).1 = a.1 + 1 := by
            rw [finRotate_val_eq]; exact Nat.mod_eq_of_lt (by omega)
          have hrot : (finRotate l.length ⟨j + a.1 - 1, by omega⟩).1 = j + a.1 := by
            rw [finRotate_val_eq]
            simp only [show j + a.1 - 1 + 1 = j + a.1 by omega]
            exact Nat.mod_eq_of_lt (by omega)
          rw [polyOfList_apply, polyOfList_apply]
          rw [hcons_getElem (finRotate l₂.length a).1 (by omega) (finRotate l₂.length a).isLt]
          congr 1; omega
  have hsimp1 : IsSimplePolygonList l₁ := by
    refine isSimplePolygonList_of_segmentsNoncrossing (by omega) hnd1 ?_
    intro a b hab
    rcases hl1_edge a with ⟨ha, ha1, ha2⟩ | ⟨ha, ha1, ha2⟩ <;>
    rcases hl1_edge b with ⟨hb, hb1, hb2⟩ | ⟨hb, hb1, hb2⟩
    · rw [ha1, ha2, hb1, hb2]
      exact hl.segmentsNoncrossing (by intro h; apply hab; ext; simpa using congrArg Fin.val h)
    · rw [ha1, ha2, hb1, hb2]
      exact (hdiag_nc ⟨a.1, by omega⟩).symm.swap_right
    · rw [ha1, ha2, hb1, hb2]
      exact (hdiag_nc ⟨b.1, by omega⟩).swap_left
    · exact False.elim (hab (Fin.ext (by omega)))
  have hsimp2 : IsSimplePolygonList l₂ := by
    refine isSimplePolygonList_of_segmentsNoncrossing (by omega) hnd2 ?_
    intro a b hab
    rcases hl2_edge a with ⟨ha, ha1, ha2⟩ | ⟨ha, ha1, ha2⟩ <;>
    rcases hl2_edge b with ⟨hb, hb1, hb2⟩ | ⟨hb, hb1, hb2⟩
    · exact False.elim (hab (Fin.ext (by omega)))
    · rw [ha1, ha2, hb1, hb2]
      exact hdiag_nc ⟨j + b.1 - 1, by omega⟩
    · rw [ha1, ha2, hb1, hb2]
      exact (hdiag_nc ⟨j + a.1 - 1, by omega⟩).symm
    · rw [ha1, ha2, hb1, hb2]
      exact hl.segmentsNoncrossing (by
        intro h; apply hab; ext; have := congrArg Fin.val h; dsimp at this; omega)
  -- Apply `TauCeti`'s `Path.IsCrosscut` decomposition on `U = toComplex '' polygonInterior l`.
  set U : Set ℂ := toComplex '' polygonInterior l
  have hJ : TauCeti.IsJordanCurve (toComplex '' (polyOfList l).boundary ℝ) :=
    hl.isJordanCurve_boundary
  have hUo : IsOpen U := by
    dsimp only [U]; rw [image_toComplex_polygonInterior]; exact hJ.isClosed.isOpen_filledHull_sdiff
  have hUb : Bornology.IsBounded U := by
    dsimp only [U]; rw [image_toComplex_polygonInterior]
    exact (TauCeti.isBounded_filledHull.mpr hJ.isCompact.isBounded).subset Set.sdiff_subset
  have hUfr : frontier U = toComplex '' (polyOfList l).boundary ℝ := by
    dsimp only [U]; rw [image_toComplex_polygonInterior]; exact hJ.frontier_filledHull_sdiff
  have hUcl : closure U = toComplex '' polygonFilledHull l := by
    dsimp only [U]; rw [image_toComplex_polygonInterior, image_toComplex_polygonFilledHull]
    exact hJ.closure_filledHull_sdiff
  let τ : Path (toComplex p₀) (toComplex pj) := Path.segment (toComplex p₀) (toComplex pj)
  have hτ : τ.IsCrosscut U := by
    rw [Path.isCrosscut_def]
    refine ⟨Path.segment_injective_of_ne (toComplex.injective.ne hp0_ne_pj), ?_, ?_, ?_⟩
    · rw [hUfr]
      refine ⟨p₀, ?_, rfl⟩
      rw [show p₀ = polyOfList l ⟨0, hnpos⟩ from (polyOfList_apply l ⟨0, hnpos⟩).symm]
      exact Polygon.apply_mem_boundary ℝ (polyOfList l) ⟨0, hnpos⟩
    · rw [hUfr]
      refine ⟨pj, ?_, rfl⟩
      rw [show pj = polyOfList l ⟨j, by omega⟩ from (polyOfList_apply l ⟨j, by omega⟩).symm]
      exact Polygon.apply_mem_boundary ℝ (polyOfList l) ⟨j, by omega⟩
    · intro t ht
      have hval : τ t = toComplex (AffineMap.lineMap p₀ pj (t : ℝ)) := by
        change AffineMap.lineMap (toComplex p₀) (toComplex pj) (t : ℝ) = _
        simp only [AffineMap.lineMap_apply_module, map_add, map_smul]
      rw [hval]
      refine ⟨AffineMap.lineMap p₀ pj (t : ℝ), hdiag ?_, rfl⟩
      rw [openSegment_eq_image_lineMap]
      exact ⟨(t : ℝ), ⟨ht.1, ht.2⟩, rfl⟩
  let poly := polyOfList l
  let α : Path (toComplex p₀) (toComplex pj) :=
    { toFun := fun t ↦ toComplex (poly.boundaryParam ((t : ℝ) * (j : ℝ)))
      continuous_toFun := toComplex.continuous.comp
        (poly.continuous_boundaryParam.comp (continuous_subtype_val.mul continuous_const))
      source' := by
        change toComplex (poly.boundaryParam ((0 : ℝ) * (j : ℝ))) = toComplex p₀
        rw [zero_mul]
        have h0 : poly.boundaryParam ((⟨0, hnpos⟩ : Fin l.length) : ℕ) = p₀ := by
          rw [Polygon.boundaryParam_natCast, polyOfList_apply]
        simpa using congrArg toComplex h0
      target' := by
        change toComplex (poly.boundaryParam ((1 : ℝ) * (j : ℝ))) = toComplex pj
        rw [one_mul]
        have hj : poly.boundaryParam ((⟨j, by omega⟩ : Fin l.length) : ℕ) = pj := by
          rw [Polygon.boundaryParam_natCast, polyOfList_apply]
        simpa using congrArg toComplex hj }
  let β : Path (toComplex p₀) (toComplex pj) :=
    { toFun := fun t ↦
        toComplex (poly.boundaryParam ((l.length : ℝ) - (t : ℝ) * ((l.length - j : ℕ) : ℝ)))
      continuous_toFun := toComplex.continuous.comp
        (poly.continuous_boundaryParam.comp
          (continuous_const.sub (continuous_subtype_val.mul continuous_const)))
      source' := by
        change toComplex (poly.boundaryParam ((l.length : ℝ) - (0 : ℝ) * ((l.length - j : ℕ) : ℝ)))
          = toComplex p₀
        rw [zero_mul, sub_zero]
        have hper : poly.boundaryParam (0 + (l.length : ℝ)) = poly.boundaryParam 0 :=
          poly.periodic_boundaryParam 0
        rw [zero_add] at hper
        have h0 : poly.boundaryParam ((⟨0, hnpos⟩ : Fin l.length) : ℕ) = p₀ := by
          rw [Polygon.boundaryParam_natCast, polyOfList_apply]
        rw [hper]
        simpa using congrArg toComplex h0
      target' := by
        change toComplex (poly.boundaryParam ((l.length : ℝ) - (1 : ℝ) * ((l.length - j : ℕ) : ℝ)))
          = toComplex pj
        rw [one_mul]
        have hsub : (l.length : ℝ) - ((l.length - j : ℕ) : ℝ) = (j : ℝ) := by
          rw [Nat.cast_sub (by omega)]; ring
        rw [hsub]
        have hj : poly.boundaryParam ((⟨j, by omega⟩ : Fin l.length) : ℕ) = pj := by
          rw [Polygon.boundaryParam_natCast, polyOfList_apply]
        simpa using congrArg toComplex hj }
  have hα_inj : Function.Injective α := by
    intro s t hst
    have hbp := toComplex.injective hst
    have hs_mem : (s : ℝ) * (j : ℝ) ∈ Set.Ico (0 : ℝ) (l.length : ℝ) := by
      refine ⟨mul_nonneg s.2.1 (Nat.cast_nonneg j), ?_⟩
      calc (s : ℝ) * (j : ℝ) ≤ 1 * (j : ℝ) := mul_le_mul_of_nonneg_right s.2.2 (Nat.cast_nonneg j)
        _ < (l.length : ℝ) := by rw [one_mul]; exact_mod_cast (show j < l.length by omega)
    have ht_mem : (t : ℝ) * (j : ℝ) ∈ Set.Ico (0 : ℝ) (l.length : ℝ) := by
      refine ⟨mul_nonneg t.2.1 (Nat.cast_nonneg j), ?_⟩
      calc (t : ℝ) * (j : ℝ) ≤ 1 * (j : ℝ) := mul_le_mul_of_nonneg_right t.2.2 (Nat.cast_nonneg j)
        _ < (l.length : ℝ) := by rw [one_mul]; exact_mod_cast (show j < l.length by omega)
    have heq := hsimp_l.injOn_boundaryParam hs_mem ht_mem hbp
    have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    exact Subtype.ext (mul_right_cancel₀ hjpos.ne' heq)
  have hdiff_pos : (0 : ℝ) < ((l.length - j : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < l.length - j by omega)
  have hβ_mem_Ico : ∀ u : unitInterval, (u : ℝ) ≠ 0 →
      (l.length : ℝ) - (u : ℝ) * ((l.length - j : ℕ) : ℝ) ∈ Set.Ico (0 : ℝ) (l.length : ℝ) := by
    intro u hu0
    have hupos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
    have hle1 : (u : ℝ) * ((l.length - j : ℕ) : ℝ) ≤ 1 * ((l.length - j : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right u.2.2 hdiff_pos.le
    have hle2 : ((l.length - j : ℕ) : ℝ) ≤ (l.length : ℝ) := by exact_mod_cast Nat.sub_le l.length j
    exact ⟨by linarith, by nlinarith⟩
  have hβ_inj : Function.Injective β := by
    intro s t hst
    have hbp := toComplex.injective hst
    have hlt_len : ((l.length - j : ℕ) : ℝ) < (l.length : ℝ) := by
      exact_mod_cast (show l.length - j < l.length by omega)
    by_cases hs0 : (s : ℝ) = 0
    · by_cases ht0 : (t : ℝ) = 0
      · exact Subtype.ext (hs0.trans ht0.symm)
      · exfalso
        have hper : poly.boundaryParam ((l.length : ℝ) - (s : ℝ) * ((l.length - j : ℕ) : ℝ)) =
            poly.boundaryParam 0 := by
          rw [hs0, zero_mul, sub_zero]; simpa using poly.periodic_boundaryParam 0
        rw [hper] at hbp
        have heq := hsimp_l.injOn_boundaryParam
          ⟨le_rfl, by exact_mod_cast hnpos⟩ (hβ_mem_Ico t ht0) hbp
        nlinarith [t.2.2]
    · by_cases ht0 : (t : ℝ) = 0
      · exfalso
        have hper : poly.boundaryParam ((l.length : ℝ) - (t : ℝ) * ((l.length - j : ℕ) : ℝ)) =
            poly.boundaryParam 0 := by
          rw [ht0, zero_mul, sub_zero]; simpa using poly.periodic_boundaryParam 0
        rw [hper] at hbp
        have heq := hsimp_l.injOn_boundaryParam
          (hβ_mem_Ico s hs0) ⟨le_rfl, by exact_mod_cast hnpos⟩ hbp
        nlinarith [s.2.2]
      · have heq := hsimp_l.injOn_boundaryParam (hβ_mem_Ico s hs0) (hβ_mem_Ico t ht0) hbp
        exact Subtype.ext (mul_right_cancel₀ hdiff_pos.ne' (by linarith))
  have hα_fr : Set.range α ⊆ frontier U := by
    rw [hUfr]; rintro _ ⟨t, rfl⟩
    exact ⟨poly.boundaryParam ((t : ℝ) * (j : ℝ)), Polygon.boundaryParam_mem_boundary _ _, rfl⟩
  have hβ_fr : Set.range β ⊆ frontier U := by
    rw [hUfr]; rintro _ ⟨t, rfl⟩
    exact ⟨poly.boundaryParam _, Polygon.boundaryParam_mem_boundary _ _, rfl⟩
  have hαβ_inter : Set.range α ∩ Set.range β = {toComplex p₀, toComplex pj} := by
    ext z
    constructor
    · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
      have hbp := toComplex.injective ht.symm
      by_cases ht0 : (t : ℝ) = 0
      · have : t = 0 := Subtype.ext ht0
        exact Or.inl (ht.symm.trans (by rw [this, β.source]))
      · have hs_mem : (s : ℝ) * (j : ℝ) ∈ Set.Ico (0 : ℝ) (l.length : ℝ) := by
          refine ⟨mul_nonneg s.2.1 (Nat.cast_nonneg j), ?_⟩
          calc (s : ℝ) * (j : ℝ) ≤ 1 * (j : ℝ) :=
                mul_le_mul_of_nonneg_right s.2.2 (Nat.cast_nonneg j)
            _ < (l.length : ℝ) := by rw [one_mul]; exact_mod_cast (show j < l.length by omega)
        have heq := hsimp_l.injOn_boundaryParam hs_mem (hβ_mem_Ico t ht0) hbp
        have hle1 : (s : ℝ) * (j : ℝ) ≤ (j : ℝ) := by
          calc (s : ℝ) * (j : ℝ) ≤ 1 * (j : ℝ) :=
                mul_le_mul_of_nonneg_right s.2.2 (Nat.cast_nonneg j)
            _ = (j : ℝ) := one_mul _
        have hge2 : (j : ℝ) ≤ (l.length : ℝ) - (t : ℝ) * ((l.length - j : ℕ) : ℝ) := by
          have : (t : ℝ) * ((l.length - j : ℕ) : ℝ) ≤ 1 * ((l.length - j : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right t.2.2 hdiff_pos.le
          have hcast : ((l.length - j : ℕ) : ℝ) = (l.length : ℝ) - (j : ℝ) :=
            Nat.cast_sub (by omega)
          linarith
        have hsj : (s : ℝ) * (j : ℝ) = (j : ℝ) := le_antisymm hle1 (heq.symm ▸ hge2)
        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
        have hs1 : s = 1 :=
          Subtype.ext (mul_right_cancel₀ hjpos.ne' (by linarith : (s : ℝ) * (j : ℝ) = 1 * (j : ℝ)))
        exact Or.inr (show α s = toComplex pj by rw [hs1, α.target])
    · rintro (rfl | rfl)
      · exact ⟨⟨0, α.source⟩, ⟨0, β.source⟩⟩
      · exact ⟨⟨1, α.target⟩, ⟨1, β.target⟩⟩
  have hrange_τ : Set.range τ = toComplex '' segment ℝ p₀ pj := by
    rw [Path.range_segment]
    ext z; simp only [Set.mem_image]
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      exact ⟨a • p₀ + b • pj, ⟨a, b, ha, hb, hab, rfl⟩, by simp [map_add, map_smul]⟩
    · rintro ⟨x, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
      exact ⟨a, b, ha, hb, hab, by simp [map_add, map_smul]⟩
  have hrange_α : Set.range α =
      toComplex '' (⋃ (k : Fin l.length) (_ : k.1 < j), poly.edgeSet ℝ k) := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨poly.boundaryParam ((t : ℝ) * (j : ℝ)), ?_, rfl⟩
      by_cases ht1 : (t : ℝ) = 1
      · simp only [ht1, one_mul, Set.mem_iUnion]
        refine ⟨⟨j - 1, by omega⟩, by simp only; omega, ?_⟩
        have hparam := Polygon.boundaryParam_natCast_add (poly := poly) ⟨j - 1, by omega⟩
          (s := 1) ⟨by norm_num, le_rfl⟩
        have hadd : (((⟨j - 1, by omega⟩ : Fin l.length) : ℕ) : ℝ) + 1 = (j : ℝ) := by
          simp only; exact_mod_cast (show (j - 1 : ℕ) + 1 = j by omega)
        rw [hadd] at hparam; rw [hparam]
        exact Polygon.edgePath_mem_edgeSet _ ⟨by norm_num, le_rfl⟩
      · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
        have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
        have hprod_nn : 0 ≤ (t : ℝ) * (j : ℝ) := mul_nonneg t.2.1 hjpos.le
        let k := Nat.floor ((t : ℝ) * (j : ℝ))
        have hklt : k < j := (Nat.floor_lt hprod_nn).mpr (by nlinarith)
        have hk_le : (k : ℝ) ≤ (t : ℝ) * (j : ℝ) := Nat.floor_le hprod_nn
        have hk_lt1 : (t : ℝ) * (j : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        simp only [Set.mem_iUnion]
        refine ⟨⟨k, by omega⟩, hklt, ?_⟩
        have hparam := Polygon.boundaryParam_natCast_add (poly := poly) ⟨k, by omega⟩
          (s := (t : ℝ) * (j : ℝ) - (k : ℝ)) ⟨by linarith, by linarith⟩
        have hadd : (((⟨k, by omega⟩ : Fin l.length) : ℕ) : ℝ) +
            ((t : ℝ) * (j : ℝ) - (k : ℝ)) = (t : ℝ) * (j : ℝ) := by simp
        rw [hadd] at hparam; rw [hparam]
        exact Polygon.edgePath_mem_edgeSet _ ⟨by linarith, by linarith⟩
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨k, hk, hx⟩
      rw [Polygon.edgeSet, affineSegment] at hx
      rcases hx with ⟨s, hs, rfl⟩
      have hparam := Polygon.boundaryParam_natCast_add (poly := poly) k hs
      have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
      have hnum_nn : 0 ≤ (k.1 : ℝ) + s := add_nonneg (Nat.cast_nonneg _) hs.1
      have hnum_le : (k.1 : ℝ) + s ≤ (j : ℝ) := by
        have hk1 : (k.1 : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast (show k.1 + 1 ≤ j by omega)
        linarith [hs.2]
      let t : unitInterval := ⟨((k.1 : ℝ) + s) / (j : ℝ),
        div_nonneg hnum_nn hjpos.le, (div_le_one hjpos).mpr hnum_le⟩
      refine ⟨t, ?_⟩
      change toComplex (poly.boundaryParam ((((k.1 : ℝ) + s) / (j : ℝ)) * (j : ℝ))) = _
      rw [div_mul_cancel₀ _ hjpos.ne', hparam]; rfl
  have hrange_β : Set.range β =
      toComplex '' (⋃ (k : Fin l.length) (_ : j ≤ k.1), poly.edgeSet ℝ k) := by
    ext z
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨poly.boundaryParam _, ?_, rfl⟩
      set r := (l.length : ℝ) - (t : ℝ) * ((l.length - j : ℕ) : ℝ)
      by_cases ht0 : (t : ℝ) = 0
      · have hr : r = (l.length : ℝ) := by simp [r, ht0]
        rw [hr]; simp only [Set.mem_iUnion]
        refine ⟨⟨l.length - 1, by omega⟩, by simp only; omega, ?_⟩
        have hparam := Polygon.boundaryParam_natCast_add (poly := poly) ⟨l.length - 1, by omega⟩
          (s := 1) ⟨by norm_num, le_rfl⟩
        have hadd : (((⟨l.length - 1, by omega⟩ : Fin l.length) : ℕ) : ℝ) + 1 = (l.length : ℝ) := by
          simp only; exact_mod_cast (show (l.length - 1 : ℕ) + 1 = l.length by omega)
        rw [hadd] at hparam; rw [hparam]
        exact Polygon.edgePath_mem_edgeSet _ ⟨by norm_num, le_rfl⟩
      · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
        have hr_lt : r < (l.length : ℝ) := by dsimp only [r]; nlinarith
        have hr_ge : (j : ℝ) ≤ r := by
          dsimp only [r]
          have : (t : ℝ) * ((l.length - j : ℕ) : ℝ) ≤ 1 * ((l.length - j : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right t.2.2 hdiff_pos.le
          have hcast : ((l.length - j : ℕ) : ℝ) = (l.length : ℝ) - (j : ℝ) :=
            Nat.cast_sub (by omega)
          linarith
        have hr_nn : 0 ≤ r := le_trans (Nat.cast_nonneg j) hr_ge
        let k := Nat.floor r
        have hklt : k < l.length := (Nat.floor_lt hr_nn).mpr hr_lt
        have hkge : j ≤ k := Nat.le_floor hr_ge
        have hk_le : (k : ℝ) ≤ r := Nat.floor_le hr_nn
        have hk_lt1 : r < (k : ℝ) + 1 := Nat.lt_floor_add_one _
        simp only [Set.mem_iUnion]
        refine ⟨⟨k, hklt⟩, hkge, ?_⟩
        have hparam := Polygon.boundaryParam_natCast_add (poly := poly) ⟨k, hklt⟩
          (s := r - (k : ℝ)) ⟨by linarith, by linarith⟩
        have hadd : (((⟨k, hklt⟩ : Fin l.length) : ℕ) : ℝ) + (r - (k : ℝ)) = r := by simp
        rw [hadd] at hparam; rw [hparam]
        exact Polygon.edgePath_mem_edgeSet _ ⟨by linarith, by linarith⟩
    · rintro ⟨x, hx, rfl⟩
      simp only [Set.mem_iUnion] at hx
      rcases hx with ⟨k, hk, hx⟩
      rw [Polygon.edgeSet, affineSegment] at hx
      rcases hx with ⟨s, hs, rfl⟩
      have hparam := Polygon.boundaryParam_natCast_add (poly := poly) k hs
      have hcast : ((l.length - j : ℕ) : ℝ) = (l.length : ℝ) - (j : ℝ) := Nat.cast_sub (by omega)
      have hnum_nn : 0 ≤ (l.length : ℝ) - ((k.1 : ℝ) + s) := by
        have hk1 : (k.1 : ℝ) + 1 ≤ (l.length : ℝ) := by
          exact_mod_cast (show k.1 + 1 ≤ l.length by omega)
        linarith [hs.2]
      have hnum_le : (l.length : ℝ) - ((k.1 : ℝ) + s) ≤ ((l.length - j : ℕ) : ℝ) := by
        have hkj : (j : ℝ) ≤ (k.1 : ℝ) := by exact_mod_cast hk
        linarith [hs.1, hcast]
      let t : unitInterval := ⟨((l.length : ℝ) - ((k.1 : ℝ) + s)) / ((l.length - j : ℕ) : ℝ),
        div_nonneg hnum_nn hdiff_pos.le, (div_le_one hdiff_pos).mpr hnum_le⟩
      refine ⟨t, ?_⟩
      change toComplex (poly.boundaryParam
        ((l.length : ℝ) - (((l.length : ℝ) - ((k.1 : ℝ) + s)) / ((l.length - j : ℕ) : ℝ)) *
          ((l.length - j : ℕ) : ℝ))) = _
      rw [div_mul_cancel₀ _ hdiff_pos.ne', sub_sub_cancel, hparam]; rfl
  have hbd1 : Set.range τ ∪ Set.range α = toComplex '' (polyOfList l₁).boundary ℝ := by
    rw [hrange_τ, hrange_α, ← Set.image_union]
    congr 1; ext x
    dsimp only [poly]
    simp only [Set.mem_union, Set.mem_iUnion, Polygon.boundary, polyOfList_edgeSet_eq_segment]
    constructor
    · rintro (hx | ⟨k, hk, hx⟩)
      · refine ⟨⟨j, by omega⟩, ?_⟩
        rcases hl1_edge ⟨j, by omega⟩ with ⟨h, _⟩ | ⟨_, h1, h2⟩
        · simp only at h; omega
        · rw [h1, h2, segment_symm]; exact hx
      · refine ⟨⟨k.1, by omega⟩, ?_⟩
        rcases hl1_edge ⟨k.1, by omega⟩ with ⟨_, h1, h2⟩ | ⟨h, _⟩
        · rw [h1, h2]; exact hx
        · simp only at h; omega
    · rintro ⟨a, ha⟩
      rcases hl1_edge a with ⟨h, h1, h2⟩ | ⟨_, h1, h2⟩
      · rw [h1, h2] at ha; exact Or.inr ⟨⟨a.1, by omega⟩, h, ha⟩
      · rw [h1, h2, segment_symm] at ha; exact Or.inl ha
  have hbd2 : Set.range τ ∪ Set.range β = toComplex '' (polyOfList l₂).boundary ℝ := by
    rw [hrange_τ, hrange_β, ← Set.image_union]
    congr 1; ext x
    dsimp only [poly]
    simp only [Set.mem_union, Set.mem_iUnion, Polygon.boundary, polyOfList_edgeSet_eq_segment]
    constructor
    · rintro (hx | ⟨k, hk, hx⟩)
      · refine ⟨⟨0, by omega⟩, ?_⟩
        rcases hl2_edge ⟨0, by omega⟩ with ⟨_, h1, h2⟩ | ⟨h, _⟩
        · rw [h1, h2]; exact hx
        · simp only at h; omega
      · have hk_lt := k.isLt
        refine ⟨⟨k.1 - j + 1, by omega⟩, ?_⟩
        rcases hl2_edge ⟨k.1 - j + 1, by omega⟩ with ⟨h, _⟩ | ⟨_, h1, h2⟩
        · simp only at h; omega
        · have heq : (⟨j + (k.1 - j + 1) - 1, by omega⟩ : Fin l.length) = k := by
            ext; simp only; omega
          rw [h1, h2, heq]; exact hx
    · rintro ⟨a, ha⟩
      have ha_lt := a.isLt
      rcases hl2_edge a with ⟨_, h1, h2⟩ | ⟨h, h1, h2⟩
      · rw [h1, h2] at ha; exact Or.inl ha
      · rw [h1, h2] at ha; exact Or.inr ⟨⟨j + a.1 - 1, by omega⟩, by simp only; omega, ha⟩
  have hUJ : TauCeti.IsJordanCurve (frontier U) := by rw [hUfr]; exact hJ
  have hunionC := hτ.filledHull_union_filledHull_eq_closure hUo hUb hUJ hα_inj hβ_inj hα_fr hβ_fr
    hαβ_inter
  have hinterC := hτ.filledHull_inter_filledHull_eq_range hUo hUb hUJ hα_inj hβ_inj hα_fr hβ_fr
    hαβ_inter
  obtain ⟨hdisjC, hint_unionC⟩ := hτ.disjoint_and_union_filledHull_sdiff hUo hUb hUJ hα_inj hβ_inj
    hα_fr hβ_fr hαβ_inter
  rw [hbd1, hbd2, hUcl] at hunionC
  rw [hbd1, hbd2, hrange_τ] at hinterC
  rw [hbd1, hbd2] at hdisjC
  rw [hbd1, hbd2, hrange_τ] at hint_unionC
  have hunion : polygonFilledHull l₁ ∪ polygonFilledHull l₂ = polygonFilledHull l := by
    apply toComplex.injective.image_injective
    rw [Set.image_union, image_toComplex_polygonFilledHull, image_toComplex_polygonFilledHull]
    exact hunionC
  have hinter : polygonFilledHull l₁ ∩ polygonFilledHull l₂ = segment ℝ p₀ pj := by
    apply toComplex.injective.image_injective
    rw [Set.image_inter toComplex.injective, image_toComplex_polygonFilledHull,
      image_toComplex_polygonFilledHull]
    exact hinterC
  have hdisj : Disjoint (polygonInterior l₁) (polygonInterior l₂) := by
    rw [Set.disjoint_left]
    intro x hx1 hx2
    have hx1C : toComplex x ∈ toComplex '' polygonInterior l₁ := ⟨x, hx1, rfl⟩
    have hx2C : toComplex x ∈ toComplex '' polygonInterior l₂ := ⟨x, hx2, rfl⟩
    rw [image_toComplex_polygonInterior] at hx1C hx2C
    exact Set.disjoint_left.mp hdisjC hx1C hx2C
  have hint_union : polygonInterior l₁ ∪ polygonInterior l₂ =
      polygonInterior l \ segment ℝ p₀ pj := by
    apply toComplex.injective.image_injective
    rw [Set.image_union, Set.image_sdiff toComplex.injective, image_toComplex_polygonInterior,
      image_toComplex_polygonInterior]
    exact hint_unionC
  exact ⟨hsimp1, hsimp2, hlen1, hlen2, hunion, hinter, hdisj, hint_union⟩

/-- General diagonal splitting: given non-adjacent indices `i, j` of a simple polygon list `l`
whose open segment lies in `polygonInterior l`, there exist two strictly smaller simple polygon
lists `l₁, l₂` whose vertices lie in `l`, with `l₁.length + l₂.length = l.length + 2`, whose
filled hulls cover `polygonFilledHull l` and meet along `segment ℝ l[i] l[j]`, and whose open
interiors partition `polygonInterior l \ segment ℝ l[i] l[j]`. -/
theorem splitSimplePolygon_of_diagonal {l : List (EuclideanSpace ℝ (Fin 2))}
    (hl : IsSimplePolygonList l) {i j : Fin l.length}
    (hnonadj1 : j ≠ i) (hnonadj2 : j ≠ finRotate l.length i)
    (hnonadj3 : i ≠ finRotate l.length j)
    (hdiag : openSegment ℝ (polyOfList l i) (polyOfList l j) ⊆ polygonInterior l) :
    ∃ l₁ l₂ : List (EuclideanSpace ℝ (Fin 2)),
      IsSimplePolygonList l₁ ∧ IsSimplePolygonList l₂ ∧
      l₁.length < l.length ∧ l₂.length < l.length ∧
      l₁.length + l₂.length = l.length + 2 ∧
      (∀ p ∈ l₁, p ∈ l) ∧ (∀ p ∈ l₂, p ∈ l) ∧
      polygonFilledHull l₁ ∪ polygonFilledHull l₂ = polygonFilledHull l ∧
      polygonFilledHull l₁ ∩ polygonFilledHull l₂ =
        segment ℝ (polyOfList l i) (polyOfList l j) ∧
      Disjoint (polygonInterior l₁) (polygonInterior l₂) ∧
      polygonInterior l₁ ∪ polygonInterior l₂ =
        polygonInterior l \ segment ℝ (polyOfList l i) (polyOfList l j) := by
  rcases isSimplePolygonList_iff.mp hl with ⟨hlen_l, _, _⟩
  let l' := l.rotate i.1
  have hl' : IsSimplePolygonList l' := (isSimplePolygonList_rotate_iff l i.1).mpr hl
  have hlen' : l'.length = l.length := List.length_rotate l i.1
  let j' : ℕ := (j.1 + l.length - i.1) % l.length
  have hj'_lt : j' < l'.length := by rw [hlen']; exact Nat.mod_lt _ (by omega)
  have h0_eq : l'[0]'(by omega) = polyOfList l i := by
    simp [l', List.getElem_rotate, polyOfList_apply, Nat.mod_eq_of_lt i.isLt]
  have hj'_eq : l'[j']'hj'_lt = polyOfList l j := by
    simp only [l', List.getElem_rotate, polyOfList_apply]
    congr 1; dsimp only [j']
    rw [Nat.mod_add_mod, show j.1 + l.length - i.1 + i.1 = j.1 + l.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hj'_formula : (i.1 ≤ j.1 ∧ j' = j.1 - i.1) ∨ (j.1 < i.1 ∧ j' = j.1 + l.length - i.1) := by
    by_cases hij : i.1 ≤ j.1
    · refine Or.inl ⟨hij, ?_⟩
      dsimp only [j']
      rw [show j.1 + l.length - i.1 = (j.1 - i.1) + l.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · refine Or.inr ⟨by omega, ?_⟩
      dsimp only [j']
      exact Nat.mod_eq_of_lt (by omega)
  have hj'2 : 2 ≤ j' := by
    by_contra hlt; push Not at hlt
    rcases hj'_formula with ⟨hij, hj'eq⟩ | ⟨hij, hj'eq⟩
    · by_cases h0 : j' = 0
      · exact hnonadj1 (Fin.ext (by omega))
      · have h1 : j' = 1 := by omega
        apply hnonadj2; ext; rw [finRotate_val_eq, Nat.mod_eq_of_lt (by omega)]; omega
    · by_cases h0 : j' = 0
      · omega
      · have h1 : j' = 1 := by omega
        apply hnonadj2; ext
        rw [finRotate_val_eq, show i.1 + 1 = l.length by omega, Nat.mod_self]; omega
  have hj'lt : j' + 1 < l'.length := by
    by_contra hge; push Not at hge
    have hlast : j' = l.length - 1 := by omega
    rcases hj'_formula with ⟨hij, hj'eq⟩ | ⟨hij, hj'eq⟩
    · apply hnonadj3; ext
      rw [finRotate_val_eq, show j.1 + 1 = l.length by omega, Nat.mod_self]; omega
    · apply hnonadj3; ext
      rw [finRotate_val_eq, Nat.mod_eq_of_lt (by omega)]; omega
  have hdiag' : openSegment ℝ (l'[0]'(by omega)) (l'[j']'hj'_lt) ⊆ polygonInterior l' := by
    rw [h0_eq, hj'_eq, polygonInterior_rotate]; exact hdiag
  obtain ⟨h1, h2, hlen1, hlen2, hunion, hinter, hdisj, hint_union⟩ :=
    splitSimplePolygon_of_diagonal_zero hl' hj'2 hj'lt hdiag'
  refine ⟨l'.take (j' + 1), l'[0]'(by omega) :: l'.drop j', h1, h2, by omega, by omega, by omega,
    ?_, ?_, ?_, ?_, hdisj, ?_⟩
  · intro p hp; exact (List.mem_rotate).mp (List.mem_of_mem_take hp)
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact (List.mem_rotate).mp (List.getElem_mem _)
    · exact (List.mem_rotate).mp (List.mem_of_mem_drop hp')
  · rw [hunion, polygonFilledHull_rotate]
  · rw [hinter, h0_eq, hj'_eq]
  · rw [hint_union, polygonInterior_rotate, h0_eq, hj'_eq]

end Papers.arxiv_2303_00147
