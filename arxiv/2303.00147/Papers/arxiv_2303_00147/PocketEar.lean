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
public import Papers.arxiv_2303_00147.ConvexGeometry
public import Papers.arxiv_2303_00147.PolygonGeometry
public import Papers.arxiv_2303_00147.HullBoundaryCycle
public import Papers.arxiv_2303_00147.PolygonSplitting
public import Papers.arxiv_2303_00147.PolygonDiagonal
public import Papers.arxiv_2303_00147.TwoEars

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Basic
import TauCeti.Analysis.Complex.Conformal.PrimeEnd.Crosscut.Decomposition
import TauCeti.Analysis.Complex.PlaneSeparation.Inside
import TauCeti.Analysis.Normed.Module.FilledHull
import TauCeti.Geometry.Polygon.Basic

/-!
# Surrounding-Polygon Pocket-Ear Theorem

Proves the Pocket-Ear Theorem for surrounding polygons (Section 2, following Yamanaka et al. 2021):
every surrounding polygon of a non-collinear finite point set `S` that contains at least one
interior vertex admits an interior vertex whose deletion produces a strictly shorter surrounding
polygon of `S`. This directly justifies the reverse-search tree of surrounding polygons rooted
at the convex hull boundary cycle.

## Main results

* `exists_erase_isSurroundingPolygonSeq_of_gt_hullBoundary`: Pocket-Ear Theorem for
  surrounding polygons.
-/

public section

namespace Papers.arxiv_2303_00147

open Set

/-- Forward `boundaryParam` slice `[0, m]` on a simple polygon is injective. -/
private theorem boundaryParam_fwd_inj {L : List (EuclideanSpace ℝ (Fin 2))} [NeZero L.length]
    (hS : Polygon.IsSimple ℝ (polyOfList L)) {m : ℕ} (hm0 : 0 < m) (hmlt : m < L.length) :
    Function.Injective (fun t : unitInterval ↦
      toComplex ((polyOfList L).boundaryParam ((t : ℝ) * (m : ℝ)))) := by
  intro s t hst
  have hbp := toComplex.injective hst
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hmem : ∀ u : unitInterval, (u : ℝ) * (m : ℝ) ∈ Set.Ico (0 : ℝ) (L.length : ℝ) := fun u ↦
    ⟨mul_nonneg u.2.1 hmpos.le, by
      calc (u : ℝ) * (m : ℝ) ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right u.2.2 hmpos.le
        _ < (L.length : ℝ) := by rw [one_mul]; exact_mod_cast hmlt⟩
  exact Subtype.ext (mul_right_cancel₀ hmpos.ne' (hS.injOn_boundaryParam (hmem s) (hmem t) hbp))

/-- Backward `boundaryParam` slice `[L.length, m]` on a simple polygon is injective. -/
private theorem boundaryParam_bwd_inj {L : List (EuclideanSpace ℝ (Fin 2))} [NeZero L.length]
    (hS : Polygon.IsSimple ℝ (polyOfList L)) {m : ℕ} (hm0 : 0 < m) (hmlt : m < L.length) :
    Function.Injective (fun t : unitInterval ↦
      toComplex ((polyOfList L).boundaryParam
        ((L.length : ℝ) - (t : ℝ) * ((L.length - m : ℕ) : ℝ)))) := by
  intro s t hst
  have hbp := toComplex.injective hst
  have hdiff : (0 : ℝ) < ((L.length - m : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < L.length - m by omega)
  have hlt_len : ((L.length - m : ℕ) : ℝ) < (L.length : ℝ) := by
    exact_mod_cast (show L.length - m < L.length by omega)
  have hmem : ∀ u : unitInterval, (u : ℝ) ≠ 0 →
      (L.length : ℝ) - (u : ℝ) * ((L.length - m : ℕ) : ℝ) ∈ Set.Ico (0 : ℝ) (L.length : ℝ) := by
    intro u hu0
    have hupos : 0 < (u : ℝ) := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
    have hle : (u : ℝ) * ((L.length - m : ℕ) : ℝ) ≤ 1 * ((L.length - m : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right u.2.2 hdiff.le
    exact ⟨by linarith, by nlinarith⟩
  by_cases hs0 : (s : ℝ) = 0
  · by_cases ht0 : (t : ℝ) = 0
    · exact Subtype.ext (hs0.trans ht0.symm)
    · exfalso
      have hper : (polyOfList L).boundaryParam
          ((L.length : ℝ) - (s : ℝ) * ((L.length - m : ℕ) : ℝ)) =
          (polyOfList L).boundaryParam 0 := by
        rw [hs0, zero_mul, sub_zero]; simpa using (polyOfList L).periodic_boundaryParam 0
      rw [hper] at hbp
      have heq := hS.injOn_boundaryParam ⟨le_rfl, by exact_mod_cast (show 0 < L.length by omega)⟩
        (hmem t ht0) hbp
      nlinarith [t.2.2]
  · by_cases ht0 : (t : ℝ) = 0
    · exfalso
      have hper : (polyOfList L).boundaryParam
          ((L.length : ℝ) - (t : ℝ) * ((L.length - m : ℕ) : ℝ)) =
          (polyOfList L).boundaryParam 0 := by
        rw [ht0, zero_mul, sub_zero]; simpa using (polyOfList L).periodic_boundaryParam 0
      rw [hper] at hbp
      have heq := hS.injOn_boundaryParam (hmem s hs0)
        ⟨le_rfl, by exact_mod_cast (show 0 < L.length by omega)⟩ hbp
      nlinarith [s.2.2]
    · have heq := hS.injOn_boundaryParam (hmem s hs0) (hmem t ht0) hbp
      exact Subtype.ext (mul_right_cancel₀ hdiff.ne' (by linarith))

/-- Intersection of the complementary forward and backward boundary arcs equals `{L[0], L[m]}`. -/
private theorem boundaryParam_slice_inter {L : List (EuclideanSpace ℝ (Fin 2))} [NeZero L.length]
    (hS : Polygon.IsSimple ℝ (polyOfList L)) {m : ℕ} (hm0 : 0 < m) (hmlt : m < L.length) :
    Set.range (fun t : unitInterval ↦
      toComplex ((polyOfList L).boundaryParam ((t : ℝ) * (m : ℝ)))) ∩
    Set.range (fun t : unitInterval ↦
      toComplex ((polyOfList L).boundaryParam
        ((L.length : ℝ) - (t : ℝ) * ((L.length - m : ℕ) : ℝ)))) =
    {toComplex (L[0]'(by omega)), toComplex (L[m]'hmlt)} := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hdiff : (0 : ℝ) < ((L.length - m : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < L.length - m by omega)
  have hval0 : (polyOfList L).boundaryParam 0 = L[0]'(by omega) := by
    have := Polygon.boundaryParam_natCast (poly := polyOfList L) ⟨0, by omega⟩
    rw [polyOfList_apply] at this; simpa using this
  have hvalm : (polyOfList L).boundaryParam (m : ℝ) = L[m]'hmlt := by
    have := Polygon.boundaryParam_natCast (poly := polyOfList L) ⟨m, hmlt⟩
    rw [polyOfList_apply] at this; simpa using this
  ext z; constructor
  · rintro ⟨⟨s, rfl⟩, ⟨t, ht⟩⟩
    have hbp := toComplex.injective ht.symm
    by_cases ht0 : (t : ℝ) = 0
    · have hper : (polyOfList L).boundaryParam
          ((L.length : ℝ) - (t : ℝ) * ((L.length - m : ℕ) : ℝ)) =
          L[0]'(by omega) := by
        rw [ht0, zero_mul, sub_zero]
        have := (polyOfList L).periodic_boundaryParam 0
        rw [zero_add] at this; rw [this, hval0]
      refine Or.inl ?_
      change toComplex ((polyOfList L).boundaryParam _) = toComplex (L[0]'(by omega))
      rw [hbp, hper]
    · have htpos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
      have hsmem : (s : ℝ) * (m : ℝ) ∈ Set.Ico (0 : ℝ) (L.length : ℝ) :=
        ⟨mul_nonneg s.2.1 hmpos.le, by
          calc (s : ℝ) * (m : ℝ) ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right s.2.2 hmpos.le
            _ < (L.length : ℝ) := by rw [one_mul]; exact_mod_cast hmlt⟩
      have hcast : ((L.length - m : ℕ) : ℝ) = (L.length : ℝ) - (m : ℝ) := Nat.cast_sub hmlt.le
      have htmem : (L.length : ℝ) - (t : ℝ) * ((L.length - m : ℕ) : ℝ) ∈
          Set.Ico (0 : ℝ) (L.length : ℝ) := by
        have : (t : ℝ) * ((L.length - m : ℕ) : ℝ) ≤ 1 * ((L.length - m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right t.2.2 hdiff.le
        exact ⟨by linarith, by nlinarith⟩
      have heq := hS.injOn_boundaryParam hsmem htmem hbp
      have hle1 : (s : ℝ) * (m : ℝ) ≤ (m : ℝ) := by
        calc (s : ℝ) * (m : ℝ) ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right s.2.2 hmpos.le
          _ = (m : ℝ) := one_mul _
      have hge2 : (m : ℝ) ≤ (L.length : ℝ) - (t : ℝ) * ((L.length - m : ℕ) : ℝ) := by
        have : (t : ℝ) * ((L.length - m : ℕ) : ℝ) ≤ 1 * ((L.length - m : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_right t.2.2 hdiff.le
        linarith
      have hsm : (s : ℝ) * (m : ℝ) = (m : ℝ) := le_antisymm hle1 (heq.symm ▸ hge2)
      refine Or.inr ?_
      change toComplex ((polyOfList L).boundaryParam ((s : ℝ) * (m : ℝ))) = toComplex (L[m]'hmlt)
      rw [hsm, hvalm]
  · rintro (rfl | rfl)
    · refine ⟨⟨0, ?_⟩, ⟨0, ?_⟩⟩
      · change toComplex ((polyOfList L).boundaryParam ((0 : ℝ) * (m : ℝ))) = _
        rw [zero_mul, hval0]
      · change toComplex ((polyOfList L).boundaryParam ((L.length : ℝ) - (0 : ℝ) * _)) = _
        rw [zero_mul, sub_zero]
        have := (polyOfList L).periodic_boundaryParam 0
        rw [zero_add] at this; rw [this, hval0]
    · refine ⟨⟨1, ?_⟩, ⟨1, ?_⟩⟩
      · change toComplex ((polyOfList L).boundaryParam ((1 : ℝ) * (m : ℝ))) = _
        rw [one_mul, hvalm]
      · change toComplex ((polyOfList L).boundaryParam ((L.length : ℝ) - (1 : ℝ) * _)) = _
        have hsub : (L.length : ℝ) - (1 : ℝ) * ((L.length - m : ℕ) : ℝ) = (m : ℝ) := by
          rw [one_mul, Nat.cast_sub hmlt.le]; ring
        rw [hsub, hvalm]

/-- Union of the complementary forward and backward boundary arcs covers the whole boundary. -/
private theorem boundaryParam_slice_union {L : List (EuclideanSpace ℝ (Fin 2))} [NeZero L.length]
    {m : ℕ} (hm0 : 0 < m) (hmlt : m < L.length) :
    Set.range (fun t : unitInterval ↦
      toComplex ((polyOfList L).boundaryParam ((t : ℝ) * (m : ℝ)))) ∪
    Set.range (fun t : unitInterval ↦
      toComplex ((polyOfList L).boundaryParam
        ((L.length : ℝ) - (t : ℝ) * ((L.length - m : ℕ) : ℝ)))) =
    toComplex '' (polyOfList L).boundary ℝ := by
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm0
  have hdiff : (0 : ℝ) < ((L.length - m : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < L.length - m by omega)
  have hcast : ((L.length - m : ℕ) : ℝ) = (L.length : ℝ) - (m : ℝ) := Nat.cast_sub hmlt.le
  ext z; constructor
  · rintro (⟨t, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨_, Polygon.boundaryParam_mem_boundary _ _, rfl⟩
    · exact ⟨_, Polygon.boundaryParam_mem_boundary _ _, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    rw [← Polygon.range_boundaryParam] at hx
    rcases hx with ⟨s, rfl⟩
    let q := Int.floor (s / (L.length : ℝ))
    let s₀ := s - q * (L.length : ℝ)
    have hLpos : (0 : ℝ) < (L.length : ℝ) := by exact_mod_cast (show 0 < L.length by omega)
    have hs₀_lo : 0 ≤ s₀ := by
      have := Int.floor_le (s / (L.length : ℝ))
      dsimp only [s₀, q]; rw [le_div_iff₀ hLpos] at this; linarith
    have hs₀_hi : s₀ < (L.length : ℝ) := by
      have := Int.lt_floor_add_one (s / (L.length : ℝ))
      dsimp only [s₀, q]; rw [div_lt_iff₀ hLpos] at this; linarith
    have hper : (polyOfList L).boundaryParam s = (polyOfList L).boundaryParam s₀ := by
      have := (polyOfList L).periodic_boundaryParam.int_mul q s₀
      simpa [s₀, sub_add_cancel] using this
    rw [hper]
    by_cases hsle : s₀ ≤ (m : ℝ)
    · refine Or.inl ⟨⟨s₀ / (m : ℝ), div_nonneg hs₀_lo hmpos.le,
        (div_le_one hmpos).mpr hsle⟩, ?_⟩
      change toComplex ((polyOfList L).boundaryParam ((s₀ / (m : ℝ)) * (m : ℝ))) = _
      rw [div_mul_cancel₀ _ hmpos.ne']
    · push Not at hsle
      refine Or.inr ⟨⟨((L.length : ℝ) - s₀) / ((L.length - m : ℕ) : ℝ),
        div_nonneg (by linarith) hdiff.le, (div_le_one hdiff).mpr (by linarith)⟩, ?_⟩
      change toComplex ((polyOfList L).boundaryParam
        ((L.length : ℝ) - (((L.length : ℝ) - s₀) / ((L.length - m : ℕ) : ℝ)) *
          ((L.length - m : ℕ) : ℝ))) = _
      rw [div_mul_cancel₀ _ hdiff.ne', sub_sub_cancel]

/-- Range of the forward slice `[0, r]` equals the union of the first `r` edges of
`polyOfList P`. -/
private theorem boundaryParam_fwd_range {P : List (EuclideanSpace ℝ (Fin 2))} [NeZero P.length]
    {r : ℕ} (hr0 : 0 < r) (hrlt : r < P.length) :
    Set.range (fun t : unitInterval ↦
      toComplex ((polyOfList P).boundaryParam ((t : ℝ) * (r : ℝ)))) =
    toComplex '' (⋃ (m : Fin P.length) (_ : m.1 < r), (polyOfList P).edgeSet ℝ m) := by
  ext z; constructor
  · rintro ⟨t, rfl⟩
    refine ⟨(polyOfList P).boundaryParam ((t : ℝ) * (r : ℝ)), ?_, rfl⟩
    by_cases ht1 : (t : ℝ) = 1
    · simp only [ht1, one_mul, Set.mem_iUnion]
      refine ⟨⟨r - 1, by omega⟩, by simp only; omega, ?_⟩
      have hparam := Polygon.boundaryParam_natCast_add (poly := polyOfList P) ⟨r - 1, by omega⟩
        (s := 1) ⟨by norm_num, le_rfl⟩
      have hadd : (((⟨r - 1, by omega⟩ : Fin P.length) : ℕ) : ℝ) + 1 = (r : ℝ) := by
        simp only; exact_mod_cast (show (r - 1 : ℕ) + 1 = r by omega)
      rw [hadd] at hparam; rw [hparam]
      exact Polygon.edgePath_mem_edgeSet _ ⟨by norm_num, le_rfl⟩
    · have htlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
      have hprod_nn : 0 ≤ (t : ℝ) * (r : ℝ) := mul_nonneg t.2.1 hrpos.le
      let m := Nat.floor ((t : ℝ) * (r : ℝ))
      have hmlt : m < r := (Nat.floor_lt hprod_nn).mpr (by nlinarith)
      have hm_le : (m : ℝ) ≤ (t : ℝ) * (r : ℝ) := Nat.floor_le hprod_nn
      have hm_lt1 : (t : ℝ) * (r : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      simp only [Set.mem_iUnion]
      refine ⟨⟨m, by omega⟩, hmlt, ?_⟩
      have hparam := Polygon.boundaryParam_natCast_add (poly := polyOfList P) ⟨m, by omega⟩
        (s := (t : ℝ) * (r : ℝ) - (m : ℝ)) ⟨by linarith, by linarith⟩
      have hadd : (((⟨m, by omega⟩ : Fin P.length) : ℕ) : ℝ) +
          ((t : ℝ) * (r : ℝ) - (m : ℝ)) = (t : ℝ) * (r : ℝ) := by simp
      rw [hadd] at hparam; rw [hparam]
      exact Polygon.edgePath_mem_edgeSet _ ⟨by linarith, by linarith⟩
  · rintro ⟨x, hx, rfl⟩
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨m, hm, hx⟩
    rw [Polygon.edgeSet, affineSegment] at hx
    rcases hx with ⟨s, hs, rfl⟩
    have hparam := Polygon.boundaryParam_natCast_add (poly := polyOfList P) m hs
    have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr0
    let tval := ((m.1 : ℝ) + s) / (r : ℝ)
    have ht0 : 0 ≤ tval := div_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m.1, hs.1]) hrpos.le
    have ht1 : tval ≤ 1 := (div_le_one hrpos).mpr (by
      have : (m.1 : ℝ) + 1 ≤ (r : ℝ) := by exact_mod_cast hm
      linarith [hs.2])
    refine ⟨⟨tval, ht0, ht1⟩, ?_⟩
    change toComplex ((polyOfList P).boundaryParam (tval * (r : ℝ))) = _
    rw [div_mul_cancel₀ _ hrpos.ne', hparam]; rfl

/-- Given a crosscut decomposition of the hull interior `U` where the complementary arc `βP`
lies in `D_big` and the pocket arc `γ_pkt` is the single hull edge `segment ℝ a b`, the pocket
polygon `Q = P.take (r + 1)` is simple and both `openSegment ℝ a b` and `polygonInterior Q` are
disjoint from `polygonFilledHull P`. -/
private theorem pocket_disjoint_of_crosscut_side
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    {P : List (EuclideanSpace ℝ (Fin 2))} [NeZero P.length]
    (hP_list : IsSimplePolygonList P) (hP_subS : ∀ p ∈ P, p ∈ S)
    {r : ℕ} (hr2 : 2 ≤ r) (hrlt : r < P.length)
    (hP_int_mid : ∀ m : ℕ, 1 ≤ m → (hmr : m < r) →
      P[m]'(lt_trans hmr hrlt) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
    {U D_pkt D_big : Set ℂ} (hUo : IsOpen U)
    (hUfr_int : frontier U =
      toComplex '' frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))))
    {τ βP γ_pkt : Path (toComplex (P[0]'(by omega))) (toComplex (P[r]'hrlt))}
    (hτ_eq : ∀ t : unitInterval, τ t = toComplex ((polyOfList P).boundaryParam ((t : ℝ) * (r : ℝ))))
    (hβ_eq : ∀ t : unitInterval, βP t = toComplex ((polyOfList P).boundaryParam
      ((P.length : ℝ) - (t : ℝ) * ((P.length - r : ℕ) : ℝ))))
    (hτ_cc : τ.IsCrosscut U)
    (hDpkt : D_pkt = TauCeti.filledHull (Set.range τ ∪ Set.range γ_pkt))
    (hcap : D_pkt ∩ D_big = Set.range τ)
    (hDbig_bd : ∃ L : Set ℂ, Bornology.IsBounded L ∧ D_big = TauCeti.filledHull L)
    (hτ_big : Set.range τ ⊆ D_big)
    (hSβ_big : βP '' Set.Ioo (0 : unitInterval) 1 ⊆ D_big)
    (hγ_seg : Set.range γ_pkt = toComplex '' segment ℝ (P[0]'(by omega)) (P[r]'hrlt))
    (hab_fr : segment ℝ (P[0]'(by omega)) (P[r]'hrlt) ⊆
      frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))) :
    Disjoint (openSegment ℝ (P[0]'(by omega)) (P[r]'hrlt)) (polygonFilledHull P) ∧
    IsSimplePolygonList (P.take (r + 1)) ∧
    Disjoint (polygonInterior (P.take (r + 1))) (polygonFilledHull P) := by
  let a := P[0]'(by omega)
  let b := P[r]'hrlt
  have hP_nd : P.Nodup := (isSimplePolygonList_iff.mp hP_list).2.1
  have hab_ne : a ≠ b := fun h ↦ by have := (List.Nodup.getElem_inj_iff hP_nd).mp h; omega
  have hrange_τ_fn : Set.range τ = Set.range (fun t : unitInterval ↦
      toComplex ((polyOfList P).boundaryParam ((t : ℝ) * (r : ℝ)))) := by
    ext z; simp [hτ_eq]
  have hrange_β_fn : Set.range βP = Set.range (fun t : unitInterval ↦
      toComplex ((polyOfList P).boundaryParam
        ((P.length : ℝ) - (t : ℝ) * ((P.length - r : ℕ) : ℝ)))) := by
    ext z; simp [hβ_eq]
  have hbdP_sub : toComplex '' (polyOfList P).boundary ℝ ⊆ D_big := by
    rw [← boundaryParam_slice_union (L := P) (m := r) (by omega) hrlt, ← hrange_τ_fn, ← hrange_β_fn]
    refine Set.union_subset hτ_big ?_
    rintro z ⟨t, rfl⟩
    by_cases ht0 : (t : ℝ) = 0
    · rw [show t = 0 from Subtype.ext ht0, βP.source]; exact hτ_big ⟨0, τ.source⟩
    · by_cases ht1 : (t : ℝ) = 1
      · rw [show t = 1 from Subtype.ext ht1, βP.target]; exact hτ_big ⟨1, τ.target⟩
      · exact hSβ_big ⟨t, ⟨show (0 : ℝ) < (t : ℝ) from lt_of_le_of_ne t.2.1 (Ne.symm ht0),
          show (t : ℝ) < (1 : ℝ) from lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩
  obtain ⟨L, hLb, hDbig⟩ := hDbig_bd
  have hfilledP_sub : toComplex '' polygonFilledHull P ⊆ D_big := by
    rw [image_toComplex_polygonFilledHull, hDbig]
    exact filledHull_subset_filledHull_of_subset hLb (hDbig ▸ hbdP_sub)
  let Q := P.take (r + 1)
  have hQ_len : Q.length = r + 1 := List.length_take_of_le (Nat.succ_le_of_lt hrlt)
  have hQ_nd : Q.Nodup := hP_nd.take
  have hQ_edge : ∀ i : Fin Q.length,
      (i.1 < r ∧ polyOfList Q i = polyOfList P ⟨i.1, by have := i.isLt; omega⟩ ∧
        polyOfList Q (finRotate Q.length i) =
          polyOfList P (finRotate P.length ⟨i.1, by have := i.isLt; omega⟩)) ∨
      (i.1 = r ∧ polyOfList Q i = b ∧ polyOfList Q (finRotate Q.length i) = a) := by
    intro i
    have hi_lt : i.1 < r + 1 := hQ_len ▸ i.isLt
    by_cases hi : i.1 < r
    · refine Or.inl ⟨hi, ?_, ?_⟩
      · rw [polyOfList_apply, polyOfList_apply]; simp [Q]
      · have h1 : (finRotate Q.length i).1 = i.1 + 1 := by
          rw [finRotate_val_eq]; exact Nat.mod_eq_of_lt (by omega)
        have h2 : (finRotate P.length ⟨i.1, by omega⟩).1 = i.1 + 1 := by
          rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
        rw [polyOfList_apply, polyOfList_apply]
        have hg : Q[(finRotate Q.length i).1] = P[(finRotate Q.length i).1]'(by omega) := by
          simp only [Q, List.getElem_take]
        rw [hg]; congr 1; omega
    · have hir : i.1 = r := by omega
      refine Or.inr ⟨hir, ?_, ?_⟩
      · rw [polyOfList_apply]; simp [Q, b, hir]
      · have h1 : (finRotate Q.length i).1 = 0 := by
          rw [finRotate_val_eq, hir, ← hQ_len, Nat.mod_self]
        rw [polyOfList_apply]; simp only [Q, List.getElem_take, h1, a]
  have hab_nc : ∀ m : ℕ, (hm : m < r) →
      SegmentsNoncrossing b a (polyOfList P ⟨m, by omega⟩)
        (polyOfList P (finRotate P.length ⟨m, by omega⟩)) := by
    intro m hm
    rw [segmentsNoncrossing_iff]
    intro x ⟨hx1, hx2⟩
    have hrot_m : (finRotate P.length ⟨m, by omega⟩).1 = m + 1 := by
      rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
    have hx1_fr : x ∈ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
      hab_fr (segment_symm ℝ a b ▸ hx1)
    have hnot_int : x ∉ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := hx1_fr.2
    rcases mem_segment_iff_open_or_end.mp hx2 with hopen | hleft | hright
    · exfalso
      rw [polyOfList_apply, polyOfList_apply] at hopen; simp only [hrot_m] at hopen
      by_cases hm0 : m = 0
      · exact hnot_int (openSegment_interior_subset_interior (convex_convexHull ℝ _)
          (hP_int_mid 1 (by omega) (by omega))
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hP_subS _ (List.getElem_mem _))))
          (by rw [openSegment_symm]; simpa [hm0] using hopen))
      · by_cases hm_last : m + 1 = r
        · exact hnot_int (openSegment_interior_subset_interior (convex_convexHull ℝ _)
            (hP_int_mid m (by omega) hm)
            (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hP_subS _ (List.getElem_mem _))))
            hopen)
        · exact hnot_int ((convex_convexHull ℝ _).interior.segment_subset
            (hP_int_mid m (by omega) hm) (hP_int_mid (m + 1) (by omega) (by omega))
            (openSegment_subset_segment _ _ _ hopen))
    · rw [hleft, polyOfList_apply] at hnot_int ⊢
      have hm0 : m = 0 := by by_contra hne; exact hnot_int (hP_int_mid m (by omega) hm)
      exact ⟨Or.inr (by simp [hm0, a]), Or.inl rfl⟩
    · rw [hright, polyOfList_apply] at hnot_int ⊢; simp only [hrot_m] at hnot_int ⊢
      have hm_last : m + 1 = r := by
        by_contra hne; exact hnot_int (hP_int_mid (m + 1) (by omega) (by omega))
      exact ⟨Or.inl (by rw [polyOfList_apply]; simp only [hrot_m, b, hm_last]), Or.inr rfl⟩
  have hQ_list : IsSimplePolygonList Q := by
    refine isSimplePolygonList_of_segmentsNoncrossing (by omega) hQ_nd fun i₁ i₂ hne ↦ ?_
    rcases hQ_edge i₁ with ⟨hi1, he1a, he1b⟩ | ⟨hi1, he1a, he1b⟩ <;>
    rcases hQ_edge i₂ with ⟨hi2, he2a, he2b⟩ | ⟨hi2, he2a, he2b⟩
    · rw [he1a, he1b, he2a, he2b]
      exact hP_list.segmentsNoncrossing (fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h)))
    · rw [he1a, he1b, he2a, he2b]
      exact segmentsNoncrossing_iff.mpr fun x ⟨h1, h2⟩ ↦
        (segmentsNoncrossing_iff.mp (hab_nc i₁.1 hi1) ⟨h2, h1⟩).symm
    · rw [he1a, he1b, he2a, he2b]
      exact hab_nc i₂.1 hi2
    · exact False.elim (hne (Fin.ext (hi1.trans hi2.symm)))
  have hQ_bd : toComplex '' (polyOfList Q).boundary ℝ = Set.range τ ∪ Set.range γ_pkt := by
    rw [hrange_τ_fn, boundaryParam_fwd_range (by omega) hrlt, hγ_seg, ← Set.image_union]
    congr 1; ext x
    simp only [Polygon.boundary, Set.mem_union, Set.mem_iUnion]
    constructor
    · rintro ⟨i, hi⟩
      rw [polyOfList_edgeSet_eq_segment] at hi
      rcases hQ_edge i with ⟨hi_lt, h1, h2⟩ | ⟨_, h1, h2⟩
      · refine Or.inl ⟨⟨i.1, by omega⟩, hi_lt, ?_⟩
        rw [polyOfList_edgeSet_eq_segment, ← h1, ← h2]; exact hi
      · rw [h1, h2, segment_symm] at hi; exact Or.inr hi
    · rintro (⟨m, hm, hx⟩ | hx)
      · refine ⟨⟨m.1, by omega⟩, ?_⟩
        rw [polyOfList_edgeSet_eq_segment] at hx ⊢
        rcases hQ_edge ⟨m.1, by omega⟩ with ⟨_, h1, h2⟩ | ⟨heq, _, _⟩
        · rw [h1, h2]; exact hx
        · dsimp only at heq; omega
      · refine ⟨⟨r, by omega⟩, ?_⟩
        rw [polyOfList_edgeSet_eq_segment]
        rcases hQ_edge ⟨r, by omega⟩ with ⟨hlt, _, _⟩ | ⟨_, h1, h2⟩
        · dsimp only at hlt; omega
        · rw [h1, h2, segment_symm]; exact hx
  have hQ_int_disj : Disjoint (polygonInterior Q) (polygonFilledHull P) := by
    rw [Set.disjoint_left]
    intro x hxQ hxP
    have hzQ : toComplex x ∈ D_pkt \ (Set.range τ ∪ Set.range γ_pkt) := by
      have := (image_toComplex_polygonInterior Q ▸ Set.mem_image_of_mem toComplex hxQ)
      rwa [hQ_bd, ← hDpkt] at this
    have hzP : toComplex x ∈ D_big := hfilledP_sub ⟨x, hxP, rfl⟩
    have hzτ : toComplex x ∈ Set.range τ := hcap ▸ ⟨hzQ.1, hzP⟩
    exact hzQ.2 (Or.inl hzτ)
  have hab_disj : Disjoint (openSegment ℝ a b) (polygonFilledHull P) := by
    rw [Set.disjoint_left]
    intro x hxab hxP
    have hz_pkt : toComplex x ∈ D_pkt := by
      rw [hDpkt]; apply TauCeti.subset_filledHull; right
      rw [hγ_seg]; exact ⟨x, openSegment_subset_segment _ _ _ hxab, rfl⟩
    have hz_big : toComplex x ∈ D_big := hfilledP_sub ⟨x, hxP, rfl⟩
    have hz_τ : toComplex x ∈ Set.range τ := hcap ▸ ⟨hz_pkt, hz_big⟩
    have hfr_x : x ∈ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
      hab_fr (openSegment_subset_segment _ _ _ hxab)
    have hmem_inter : toComplex x ∈ Set.range τ ∩ frontier U := ⟨hz_τ, hUfr_int ▸ ⟨x, hfr_x, rfl⟩⟩
    rw [hτ_cc.range_inter_frontier hUo] at hmem_inter
    rcases hmem_inter with hxa | hxb
    · have hx_eq : x = a := toComplex.injective hxa
      rw [hx_eq] at hxab; exact left_notMem_openSegment_of_ne hab_ne hxab
    · have hx_eq : x = b := toComplex.injective hxb
      rw [hx_eq] at hxab; exact right_notMem_openSegment_of_ne hab_ne hxab
  exact ⟨hab_disj, hQ_list, hQ_int_disj⟩

/-- **Pocket-Ear Theorem** (Section 2, following Yamanaka et al. 2021): Every surrounding polygon
`l` of a non-collinear finite point set `S` with strictly more vertices than
`(hullBoundaryPoints S).card` admits an interior vertex `l[k]` whose deletion `l.eraseIdx k.1` is
still a surrounding polygon of `S`. -/
theorem exists_erase_isSurroundingPolygonSeq_of_gt_hullBoundary
    {S : Finset (EuclideanSpace ℝ (Fin 2))}
    (hnc : ¬ Collinear ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))
    {l : List (EuclideanSpace ℝ (Fin 2))} (hl : IsSurroundingPolygonSeq S l)
    (hgt : (hullBoundaryPoints S).card < l.length) :
    ∃ k : Fin l.length,
      l[k.1] ∈ interiorPoints S ∧ IsSurroundingPolygonSeq S (l.eraseIdx k.1) := by
  classical
  rcases isSurroundingPolygonSeq_iff.mp hl with ⟨hsp, hsurr⟩
  rcases isSimplePolygonSeq_iff.mp hsp with ⟨hlen, hnd, hsubS, hsimp, hopenS⟩
  have hlist : IsSimplePolygonList l := isSimplePolygonList_iff.mpr ⟨hlen, hnd, hsimp⟩
  have hhb_sub : ∀ p ∈ hullBoundaryPoints S, p ∈ l :=
    fun _ hp ↦ hullBoundaryPoints_subset_of_isSurroundingPolygonSeq hl hp
  have h3hb : 3 ≤ (hullBoundaryPoints S).card :=
    (three_le_card_hullVertices_of_not_collinear hnc).trans
      (Finset.card_le_card (hullVertices_subset_hullBoundaryPoints S))
  have h4 : 4 ≤ l.length := by omega
  -- Step 1: Rotate `l` so `P[0] ∈ hullBoundaryPoints S` and `P[1] ∉ hullBoundaryPoints S`.
  have hex_int : ∃ p ∈ l, p ∉ hullBoundaryPoints S := by
    by_contra hall; push Not at hall
    have hcard : l.toFinset.card ≤ (hullBoundaryPoints S).card :=
      Finset.card_le_card (fun p hp ↦ hall p (List.mem_toFinset.mp hp))
    rw [List.toFinset_card_of_nodup hnd] at hcard; omega
  have hex_hb : ∃ p ∈ l, p ∈ hullBoundaryPoints S := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (hullBoundaryPoints S).card)
    exact ⟨v, hhb_sub v hv, hv⟩
  have hex_trans : ∃ s : Fin l.length,
      polyOfList l s ∈ hullBoundaryPoints S ∧
      polyOfList l (finRotate l.length s) ∉ hullBoundaryPoints S := by
    by_contra hnone; push Not at hnone
    obtain ⟨p₀, hp₀_l, hp₀_hb⟩ := hex_hb
    obtain ⟨i₀, hi₀_lt, rfl⟩ := List.getElem_of_mem hp₀_l
    have hall_steps : ∀ d : ℕ, polyOfList l ⟨(i₀ + d) % l.length, Nat.mod_lt _ (by omega)⟩ ∈
        hullBoundaryPoints S := by
      intro d
      induction d with
      | zero => simpa [polyOfList_apply, Nat.mod_eq_of_lt hi₀_lt] using hp₀_hb
      | succ d ih =>
        have hstep := hnone ⟨(i₀ + d) % l.length, Nat.mod_lt _ (by omega)⟩ ih
        have hrot : (finRotate l.length ⟨(i₀ + d) % l.length, Nat.mod_lt _ (by omega)⟩).1 =
            (i₀ + (d + 1)) % l.length := by
          rw [finRotate_val_eq]; dsimp only
          rw [Nat.mod_add_mod, show i₀ + d + 1 = i₀ + (d + 1) by omega]
        rw [polyOfList_apply] at hstep ⊢
        convert hstep using 2
        exact hrot.symm
    obtain ⟨q, hq_l, hq_not⟩ := hex_int
    obtain ⟨iq, hiq_lt, rfl⟩ := List.getElem_of_mem hq_l
    let d := (iq + l.length - i₀) % l.length
    have hmod : (i₀ + d) % l.length = iq := by
      dsimp only [d]
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show i₀ + (iq + l.length - i₀) = iq + l.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hiq_lt]
    have := hall_steps d
    rw [polyOfList_apply] at this; simp only [hmod] at this
    exact hq_not this
  obtain ⟨s₀, hs₀_hb, hs₀_next_not⟩ := hex_trans
  let P := l.rotate s₀.1
  have hP_len : P.length = l.length := List.length_rotate l s₀.1
  have hP_list : IsSimplePolygonList P := (isSimplePolygonList_rotate_iff l s₀.1).mpr hlist
  have hP_subS : ∀ p ∈ P, p ∈ S := fun p hp ↦ hsubS p ((List.mem_rotate).mp hp)
  have hP0_hb : P[0]'(by omega) ∈ hullBoundaryPoints S := by
    simp only [P, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt s₀.isLt]
    rw [← polyOfList_apply l s₀]; exact hs₀_hb
  have hP1_not : P[1]'(by omega) ∉ hullBoundaryPoints S := by
    have hidx : (1 + s₀.1) % l.length = (finRotate l.length s₀).1 := by
      rw [finRotate_val_eq, Nat.add_comm]
    simp only [P, List.getElem_rotate, hidx]
    rw [← polyOfList_apply l (finRotate l.length s₀)]; exact hs₀_next_not
  -- Step 2: Let `r ≥ 2` be the smallest index with `P[r] ∈ hullBoundaryPoints S`.
  have hex_r : ∃ m : ℕ, 2 ≤ m ∧ ∃ hm : m < P.length, P[m]'hm ∈ hullBoundaryPoints S := by
    have hlt : ({P[0]'(by omega)} : Finset _).card < (hullBoundaryPoints S).card := by
      rw [Finset.card_singleton]; omega
    obtain ⟨q, hq_hb, hq_ne⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    rw [Finset.mem_singleton] at hq_ne
    have hq_in_P : q ∈ P := (List.mem_rotate).mpr (hhb_sub q hq_hb)
    obtain ⟨m, hm_lt, rfl⟩ := List.getElem_of_mem hq_in_P
    refine ⟨m, ?_, hm_lt, hq_hb⟩
    by_contra hm2; push Not at hm2
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · exact hq_ne rfl
    · exact hP1_not hq_hb
  have hex_r_min : ∃ r : ℕ, 2 ≤ r ∧ ∃ hrlt : r < P.length, P[r]'hrlt ∈ hullBoundaryPoints S ∧
      ∀ m : ℕ, 1 ≤ m → (hmr : m < r) → P[m]'(lt_trans hmr hrlt) ∉ hullBoundaryPoints S := by
    refine ⟨Nat.find hex_r, (Nat.find_spec hex_r).1, (Nat.find_spec hex_r).2.1,
      (Nat.find_spec hex_r).2.2, fun m hm1 hmr hhb ↦ ?_⟩
    by_cases hm2 : 2 ≤ m
    · exact Nat.find_min hex_r hmr ⟨hm2, lt_trans hmr (Nat.find_spec hex_r).2.1, hhb⟩
    · have hm1' : m = 1 := by omega
      subst hm1'; exact hP1_not hhb
  obtain ⟨r, hr2, hrlt, hPr_hb, hr_min⟩ := hex_r_min
  have hP_int_mid : ∀ m : ℕ, 1 ≤ m → (hmr : m < r) →
      P[m]'(lt_trans hmr hrlt) ∈ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
    intro m hm1 hmr
    have hmS : P[m]'(lt_trans hmr hrlt) ∈ S := hP_subS _ (List.getElem_mem _)
    by_contra hnot
    exact hr_min m hm1 hmr (mem_hullBoundaryPoints_iff.mpr
      ⟨hmS, subset_closure (subset_convexHull ℝ _ (Finset.mem_coe.mpr hmS)), hnot⟩)
  let a := P[0]'(by omega)
  let b := P[r]'hrlt
  have hP_nd : P.Nodup := (isSimplePolygonList_iff.mp hP_list).2.1
  have hab_ne : a ≠ b := fun h ↦ by have := (List.Nodup.getElem_inj_iff hP_nd).mp h; omega
  -- Step 3: Rotate `H0 = hullBoundaryCycle S` so `H[0] = a` and `H[j] = b`.
  let H0 := hullBoundaryCycle S
  have hH0_list : IsSimplePolygonList H0 := by
    rcases isSimplePolygonSeq_iff.mp (isSimplePolygonSeq_hullBoundaryCycle hnc) with
      ⟨h1, h2, _, h3, _⟩
    exact isSimplePolygonList_iff.mpr ⟨h1, h2, h3⟩
  have hH0_len : 3 ≤ H0.length := three_le_length_hullBoundaryCycle hnc
  obtain ⟨ia, hia_lt, hia_eq⟩ := List.getElem_of_mem ((mem_hullBoundaryCycle_iff hnc).mpr hP0_hb)
  let H := H0.rotate ia
  have hH_len : H.length = H0.length := List.length_rotate H0 ia
  have hH_list : IsSimplePolygonList H := (isSimplePolygonList_rotate_iff H0 ia).mpr hH0_list
  have hH_nd : H.Nodup := (isSimplePolygonList_iff.mp hH_list).2.1
  have hH_simp : Polygon.IsSimple ℝ (polyOfList H) := (isSimplePolygonList_iff.mp hH_list).2.2
  have hH_filled : polygonFilledHull H = convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [polygonFilledHull_rotate]; exact (polygonFilledHull_hullBoundaryCycle hnc).2.1
  have hH_int : polygonInterior H =
      interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [← hH_list.interior_polygonFilledHull, hH_filled]
  have hH0_eq : H[0]'(by omega) = a := by
    simp only [H, H0, List.getElem_rotate, zero_add, Nat.mod_eq_of_lt hia_lt]; exact hia_eq
  have hb_in_H : b ∈ H := (List.mem_rotate).mpr ((mem_hullBoundaryCycle_iff hnc).mpr hPr_hb)
  obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hb_in_H
  have hj_pos : 0 < j := by
    by_contra h0; push Not at h0
    have hj0 : j = 0 := by omega
    subst hj0; exact hab_ne (hH0_eq.symm.trans hj_eq)
  -- Step 4: Build crosscut `τ` on `P[0..r]` and boundary arcs `γ₁, γ₂` on `H`.
  have : NeZero P.length := ⟨by omega⟩
  have : NeZero H.length := ⟨by omega⟩
  have hP_simp : Polygon.IsSimple ℝ (polyOfList P) := (isSimplePolygonList_iff.mp hP_list).2.2
  have hP_val0 : (polyOfList P).boundaryParam 0 = a := by
    have := Polygon.boundaryParam_natCast (poly := polyOfList P) ⟨0, by omega⟩
    rw [polyOfList_apply] at this; simpa [a] using this
  have hP_valr : (polyOfList P).boundaryParam (r : ℝ) = b := by
    have := Polygon.boundaryParam_natCast (poly := polyOfList P) ⟨r, hrlt⟩
    rw [polyOfList_apply] at this; simpa [b] using this
  have hH_val0 : (polyOfList H).boundaryParam 0 = a := by
    have := Polygon.boundaryParam_natCast (poly := polyOfList H) ⟨0, by omega⟩
    rw [polyOfList_apply, hH0_eq] at this; simpa using this
  have hH_valj : (polyOfList H).boundaryParam (j : ℝ) = b := by
    have := Polygon.boundaryParam_natCast (poly := polyOfList H) ⟨j, hj_lt⟩
    rw [polyOfList_apply, hj_eq] at this; simpa using this
  let τ : Path (toComplex a) (toComplex b) :=
    { toFun := fun t ↦ toComplex ((polyOfList P).boundaryParam ((t : ℝ) * (r : ℝ)))
      continuous_toFun := toComplex.continuous.comp ((polyOfList P).continuous_boundaryParam.comp
        (continuous_subtype_val.mul continuous_const))
      source' := by
        change toComplex ((polyOfList P).boundaryParam ((0 : ℝ) * (r : ℝ))) = _
        rw [zero_mul, hP_val0]
      target' := by
        change toComplex ((polyOfList P).boundaryParam ((1 : ℝ) * (r : ℝ))) = _
        rw [one_mul, hP_valr] }
  let βP : Path (toComplex a) (toComplex b) :=
    { toFun := fun t ↦ toComplex ((polyOfList P).boundaryParam
        ((P.length : ℝ) - (t : ℝ) * ((P.length - r : ℕ) : ℝ)))
      continuous_toFun := toComplex.continuous.comp ((polyOfList P).continuous_boundaryParam.comp
        (continuous_const.sub (continuous_subtype_val.mul continuous_const)))
      source' := by
        change toComplex ((polyOfList P).boundaryParam ((P.length : ℝ) - (0 : ℝ) * _)) = _
        rw [zero_mul, sub_zero]
        have := (polyOfList P).periodic_boundaryParam 0; rw [zero_add] at this; rw [this, hP_val0]
      target' := by
        change toComplex ((polyOfList P).boundaryParam ((P.length : ℝ) - (1 : ℝ) * _)) = _
        have hsub : (P.length : ℝ) - (1 : ℝ) * ((P.length - r : ℕ) : ℝ) = (r : ℝ) := by
          rw [one_mul, Nat.cast_sub hrlt.le]; ring
        rw [hsub, hP_valr] }
  let γ₁ : Path (toComplex a) (toComplex b) :=
    { toFun := fun t ↦ toComplex ((polyOfList H).boundaryParam ((t : ℝ) * (j : ℝ)))
      continuous_toFun := toComplex.continuous.comp ((polyOfList H).continuous_boundaryParam.comp
        (continuous_subtype_val.mul continuous_const))
      source' := by
        change toComplex ((polyOfList H).boundaryParam ((0 : ℝ) * (j : ℝ))) = _
        rw [zero_mul, hH_val0]
      target' := by
        change toComplex ((polyOfList H).boundaryParam ((1 : ℝ) * (j : ℝ))) = _
        rw [one_mul, hH_valj] }
  let γ₂ : Path (toComplex a) (toComplex b) :=
    { toFun := fun t ↦ toComplex ((polyOfList H).boundaryParam
        ((H.length : ℝ) - (t : ℝ) * ((H.length - j : ℕ) : ℝ)))
      continuous_toFun := toComplex.continuous.comp ((polyOfList H).continuous_boundaryParam.comp
        (continuous_const.sub (continuous_subtype_val.mul continuous_const)))
      source' := by
        change toComplex ((polyOfList H).boundaryParam ((H.length : ℝ) - (0 : ℝ) * _)) = _
        rw [zero_mul, sub_zero]
        have := (polyOfList H).periodic_boundaryParam 0; rw [zero_add] at this; rw [this, hH_val0]
      target' := by
        change toComplex ((polyOfList H).boundaryParam ((H.length : ℝ) - (1 : ℝ) * _)) = _
        have hsub : (H.length : ℝ) - (1 : ℝ) * ((H.length - j : ℕ) : ℝ) = (j : ℝ) := by
          rw [one_mul, Nat.cast_sub hj_lt.le]; ring
        rw [hsub, hH_valj] }
  let U : Set ℂ := toComplex '' polygonInterior H
  have hUo : IsOpen U := toComplex.toHomeomorph.isOpenMap _ hH_list.isOpen_polygonInterior
  have hUb : Bornology.IsBounded U := by
    dsimp only [U]; rw [image_toComplex_polygonInterior]
    exact (TauCeti.isBounded_filledHull.mpr
      (hH_list.isJordanCurve_boundary.isCompact.isBounded)).subset Set.sdiff_subset
  have hUfr : frontier U = toComplex '' (polyOfList H).boundary ℝ := by
    dsimp only [U]
    rw [show toComplex '' polygonInterior H = toComplex.toHomeomorph '' polygonInterior H from rfl,
      ← toComplex.toHomeomorph.image_frontier, hH_list.frontier_polygonInterior]; rfl
  have hconv_cl : IsClosed (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) :=
    (isCompact_convexHull_finset S).isClosed
  have hUfr_int : frontier U =
      toComplex '' frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
    rw [hUfr, ← hH_list.frontier_polygonInterior]
    congr 1
    rw [frontier, frontier, hH_list.closure_polygonInterior,
      hH_list.isOpen_polygonInterior.interior_eq, hconv_cl.closure_eq, hH_filled, hH_int]
  have hUJ : TauCeti.IsJordanCurve (frontier U) := hUfr ▸ hH_list.isJordanCurve_boundary
  have hτ_cc : τ.IsCrosscut U := by
    rw [Path.isCrosscut_def]
    refine ⟨boundaryParam_fwd_inj hP_simp (by omega) hrlt, ?_, ?_, ?_⟩
    · rw [hUfr]; refine ⟨a, ?_, rfl⟩
      simp only [Polygon.boundary, Set.mem_iUnion]
      exact ⟨⟨0, by omega⟩, by
        rw [polyOfList_edgeSet_eq_segment, polyOfList_apply, hH0_eq]
        exact left_mem_segment _ _ _⟩
    · rw [hUfr]; refine ⟨b, ?_, rfl⟩
      simp only [Polygon.boundary, Set.mem_iUnion]
      exact ⟨⟨j, hj_lt⟩, by
        rw [polyOfList_edgeSet_eq_segment, polyOfList_apply, hj_eq]
        exact left_mem_segment _ _ _⟩
    · intro t ht
      change toComplex ((polyOfList P).boundaryParam ((t : ℝ) * (r : ℝ))) ∈ U
      refine ⟨(polyOfList P).boundaryParam ((t : ℝ) * (r : ℝ)), ?_, rfl⟩
      rw [hH_int]
      have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have ht_pos : (0 : ℝ) < (t : ℝ) := ht.1
      have ht_lt1 : (t : ℝ) < (1 : ℝ) := ht.2
      have hprod_pos : 0 < (t : ℝ) * (r : ℝ) := mul_pos ht_pos hrpos
      have hprod_lt : (t : ℝ) * (r : ℝ) < (r : ℝ) := by nlinarith
      let k := Nat.floor ((t : ℝ) * (r : ℝ))
      have hklt : k < r := (Nat.floor_lt hprod_pos.le).mpr hprod_lt
      have hk_le : (k : ℝ) ≤ (t : ℝ) * (r : ℝ) := Nat.floor_le hprod_pos.le
      have hk_lt1 : (t : ℝ) * (r : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
      let s := (t : ℝ) * (r : ℝ) - (k : ℝ)
      have hs0 : 0 ≤ s := by linarith
      have hs1 : s < 1 := by linarith
      have hparam := Polygon.boundaryParam_natCast_add (poly := polyOfList P) ⟨k, by omega⟩
        (s := s) ⟨hs0, hs1.le⟩
      have hadd : (((⟨k, by omega⟩ : Fin P.length) : ℕ) : ℝ) + s = (t : ℝ) * (r : ℝ) := by simp [s]
      rw [hadd] at hparam; rw [hparam]
      have hrot_k : (finRotate P.length ⟨k, by omega⟩).1 = k + 1 := by
        rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
      have hedge : Polygon.edgePath ℝ (polyOfList P) ⟨k, by omega⟩ s =
          AffineMap.lineMap (P[k]'(by omega)) (P[k + 1]'(by omega)) s := by
        change AffineMap.lineMap (polyOfList P ⟨k, by omega⟩)
          (polyOfList P (finRotate P.length ⟨k, by omega⟩)) s = _
        rw [polyOfList_apply, polyOfList_apply]; simp only [hrot_k]
      rw [hedge]
      by_cases hk0 : k = 0
      · have hs_pos : 0 < s := by
          dsimp only [s]; rw [hk0, Nat.cast_zero, sub_zero]; exact hprod_pos
        exact openSegment_interior_subset_interior (convex_convexHull ℝ _)
          (hP_int_mid (k + 1) (by omega) (by omega))
          (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hP_subS _ (List.getElem_mem _))))
          (by rw [openSegment_symm, openSegment_eq_image_lineMap]; exact ⟨s, ⟨hs_pos, hs1⟩, rfl⟩)
      · by_cases hk_last : k + 1 = r
        · by_cases hs0' : s = 0
          · rw [hs0', AffineMap.lineMap_apply_zero]; exact hP_int_mid k (by omega) hklt
          · exact openSegment_interior_subset_interior (convex_convexHull ℝ _)
              (hP_int_mid k (by omega) hklt)
              (subset_convexHull ℝ _ (Finset.mem_coe.mpr (hP_subS _ (List.getElem_mem _))))
              (by rw [openSegment_eq_image_lineMap]
                  exact ⟨s, ⟨lt_of_le_of_ne hs0 (Ne.symm hs0'), hs1⟩, rfl⟩)
        · exact (convex_convexHull ℝ _).interior.segment_subset
            (hP_int_mid k (by omega) hklt) (hP_int_mid (k + 1) (by omega) (by omega))
            (by rw [segment_eq_image_lineMap]; exact ⟨s, ⟨hs0, hs1.le⟩, rfl⟩)
  -- Step 5: Crosscut decomposition of `U` with `γ₁, γ₂` and connectedness of `βP '' Ioo 0 1`.
  have hγ₁_inj : Function.Injective γ₁ := boundaryParam_fwd_inj hH_simp hj_pos hj_lt
  have hγ₂_inj : Function.Injective γ₂ := boundaryParam_bwd_inj hH_simp hj_pos hj_lt
  have hγ₁_fr : Set.range γ₁ ⊆ frontier U := by
    rw [hUfr]; rintro _ ⟨t, rfl⟩; exact ⟨_, Polygon.boundaryParam_mem_boundary _ _, rfl⟩
  have hγ₂_fr : Set.range γ₂ ⊆ frontier U := by
    rw [hUfr]; rintro _ ⟨t, rfl⟩; exact ⟨_, Polygon.boundaryParam_mem_boundary _ _, rfl⟩
  have hγ_inter : Set.range γ₁ ∩ Set.range γ₂ = {toComplex a, toComplex b} := by
    have := boundaryParam_slice_inter hH_simp hj_pos hj_lt; rwa [hH0_eq, hj_eq] at this
  have hγ_union : Set.range γ₁ ∪ Set.range γ₂ = frontier U := by
    rw [hUfr]; exact boundaryParam_slice_union hj_pos hj_lt
  let D₁ := TauCeti.filledHull (Set.range τ ∪ Set.range γ₁)
  let D₂ := TauCeti.filledHull (Set.range τ ∪ Set.range γ₂)
  have hD_union : D₁ ∪ D₂ = closure U :=
    hτ_cc.filledHull_union_filledHull_eq_closure hUo hUb hUJ hγ₁_inj hγ₂_inj hγ₁_fr hγ₂_fr
      hγ_inter
  have hD_inter : D₁ ∩ D₂ = Set.range τ :=
    hτ_cc.filledHull_inter_filledHull_eq_range hUo hUb hUJ hγ₁_inj hγ₂_inj hγ₁_fr hγ₂_fr
      hγ_inter
  have hD₁_cl : IsClosed D₁ :=
    ((isCompact_range τ.continuous).union
      (isCompact_range γ₁.continuous)).isClosed.isClosed_filledHull
  have hD₂_cl : IsClosed D₂ :=
    ((isCompact_range τ.continuous).union
      (isCompact_range γ₂.continuous)).isClosed.isClosed_filledHull
  have hclU : closure U = toComplex '' convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))) := by
    dsimp only [U]
    rw [show toComplex '' polygonInterior H = toComplex.toHomeomorph '' polygonInterior H from rfl,
      ← toComplex.toHomeomorph.image_closure, hH_list.closure_polygonInterior, hH_filled]; rfl
  let Sβ : Set ℂ := βP '' Set.Ioo (0 : unitInterval) 1
  have hSβ_conn : IsPreconnected Sβ := by
    have hIoo : IsPreconnected (Set.Ioo (0 : unitInterval) 1) := by
      have himg : Set.Ioo (0 : unitInterval) 1 =
          (fun x : ℝ ↦ (⟨max 0 (min 1 x), le_max_left _ _,
            max_le (by norm_num) (min_le_left _ _)⟩ : unitInterval)) '' Set.Ioo (0 : ℝ) 1 := by
        ext x; constructor
        · intro hx
          refine ⟨(x : ℝ), ⟨hx.1, hx.2⟩, Subtype.ext ?_⟩
          dsimp only; rw [min_eq_right x.2.2, max_eq_right x.2.1]
        · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
          have h1 : min 1 x = x := min_eq_right hx1.le
          have h2 : max 0 (min 1 x) = x := by rw [h1, max_eq_right hx0.le]
          exact ⟨by change (0 : ℝ) < max 0 (min 1 x); linarith,
            by change max 0 (min 1 x) < (1 : ℝ); linarith⟩
      rw [himg]
      exact isPreconnected_Ioo.image _ (Continuous.subtype_mk
        (continuous_const.max (continuous_const.min continuous_id)) _).continuousOn
    exact hIoo.image βP βP.continuous.continuousOn
  have hSβ_sub : Sβ ⊆ D₁ ∪ D₂ := by
    rw [hD_union, hclU]
    rintro _ ⟨t, _, rfl⟩
    exact ⟨_, convexHull_mono (fun p hp ↦ Finset.mem_coe.mpr (hP_subS p hp))
      (boundary_subset_convexHull_vertices (Polygon.boundaryParam_mem_boundary _ _)), rfl⟩
  have hSβ_disj : Disjoint Sβ (Set.range τ) := by
    rw [Set.disjoint_left]
    rintro z ⟨t, ht, rfl⟩ hτmem
    have hmem : βP t ∈ Set.range τ ∩ Set.range βP := ⟨hτmem, ⟨t, rfl⟩⟩
    rw [show Set.range τ ∩ Set.range βP = {toComplex a, toComplex b} from
      boundaryParam_slice_inter hP_simp (by omega) hrlt] at hmem
    have hβ_inj := boundaryParam_bwd_inj hP_simp (by omega) hrlt
    rcases hmem with h0 | h1
    · have : t = 0 := hβ_inj (h0.trans βP.source.symm)
      rw [this] at ht; exact lt_irrefl _ ht.1
    · have : t = 1 := hβ_inj (h1.trans βP.target.symm)
      rw [this] at ht; exact lt_irrefl _ ht.2
  have hSβ_side : Sβ ⊆ D₁ ∨ Sβ ⊆ D₂ := by
    have hne : Sβ.Nonempty := ⟨βP ⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨⟨1 / 2, by norm_num, by norm_num⟩,
        ⟨by change (0 : ℝ) < 1 / 2; norm_num, by change (1 / 2 : ℝ) < 1; norm_num⟩, rfl⟩⟩
    have hsep : (Sβ ∩ D₁).Nonempty → (Sβ ∩ D₂).Nonempty → False := by
      intro ⟨z₁, hz₁S, hz₁D⟩ ⟨z₂, hz₂S, hz₂D⟩
      have hsub_compl : Sβ ⊆ D₂ᶜ ∪ D₁ᶜ := fun z hz ↦ by
        by_contra hnot; simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hnot
        exact Set.disjoint_left.mp hSβ_disj hz (hD_inter ▸ ⟨hnot.2, hnot.1⟩)
      have hne1 : (Sβ ∩ D₂ᶜ).Nonempty := ⟨z₁, hz₁S, fun hz₁D₂ ↦
        Set.disjoint_left.mp hSβ_disj hz₁S (hD_inter ▸ ⟨hz₁D, hz₁D₂⟩)⟩
      have hne2 : (Sβ ∩ D₁ᶜ).Nonempty := ⟨z₂, hz₂S, fun hz₂D₁ ↦
        Set.disjoint_left.mp hSβ_disj hz₂S (hD_inter ▸ ⟨hz₂D₁, hz₂D⟩)⟩
      obtain ⟨z, hzS, hz_not2, hz_not1⟩ :=
        hSβ_conn D₂ᶜ D₁ᶜ hD₂_cl.isOpen_compl hD₁_cl.isOpen_compl hsub_compl hne1 hne2
      rcases hSβ_sub hzS with h1 | h2
      · exact hz_not1 h1
      · exact hz_not2 h2
    rcases hne with ⟨z₀, hz₀⟩
    rcases hSβ_sub hz₀ with hz1 | hz2
    · exact Or.inl fun z hz ↦ (hSβ_sub hz).resolve_right fun hz' ↦ hsep ⟨z₀, hz₀, hz1⟩ ⟨z, hz, hz'⟩
    · exact Or.inr fun z hz ↦ (hSβ_sub hz).resolve_left fun hz' ↦ hsep ⟨z, hz, hz'⟩ ⟨z₀, hz₀, hz2⟩
  have hβ_sub : ∀ D : Set ℂ, Set.range τ ⊆ D → Sβ ⊆ D → Set.range βP ⊆ D := by
    intro D hτD hSβD; rintro z ⟨t, rfl⟩
    by_cases ht0 : (t : ℝ) = 0
    · rw [show t = 0 from Subtype.ext ht0, βP.source]; exact hτD ⟨0, τ.source⟩
    · by_cases ht1 : (t : ℝ) = 1
      · rw [show t = 1 from Subtype.ext ht1, βP.target]; exact hτD ⟨1, τ.target⟩
      · exact hSβD ⟨t, ⟨show (0 : ℝ) < (t : ℝ) from lt_of_le_of_ne t.2.1 (Ne.symm ht0),
          show (t : ℝ) < (1 : ℝ) from lt_of_le_of_ne t.2.2 ht1⟩, rfl⟩
  -- Step 6: Deduce the pocket disjointness in both cases via `pocket_disjoint_of_crosscut_side`.
  have hpocket : Disjoint (openSegment ℝ a b) (polygonFilledHull P) ∧
      IsSimplePolygonList (P.take (r + 1)) ∧
      Disjoint (polygonInterior (P.take (r + 1))) (polygonFilledHull P) := by
    rcases hSβ_side with hSβ_D1 | hSβ_D2
    · have hj_last : j = H.length - 1 := by
        by_contra hne
        let v_mid := H[j + 1]'(by omega)
        have hv_hb : v_mid ∈ hullBoundaryPoints S :=
          (mem_hullBoundaryCycle_iff hnc).mp ((List.mem_rotate).mp (List.getElem_mem _))
        have hv_in_P : v_mid ∈ P := (List.mem_rotate).mpr (hhb_sub v_mid hv_hb)
        have hv_bdP : toComplex v_mid ∈ toComplex '' (polyOfList P).boundary ℝ := by
          obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hv_in_P
          refine ⟨v_mid, ?_, rfl⟩
          simp only [Polygon.boundary, Set.mem_iUnion]
          exact ⟨⟨m, hm⟩, by
            rw [polyOfList_edgeSet_eq_segment, polyOfList_apply, hmeq]
            exact left_mem_segment _ _ _⟩
        have hv_D1 : toComplex v_mid ∈ D₁ := by
          rw [← boundaryParam_slice_union (L := P) (m := r) (by omega) hrlt] at hv_bdP
          rcases hv_bdP with hτm | hβm
          · exact TauCeti.subset_filledHull (Or.inl hτm)
          · exact hβ_sub D₁ (TauCeti.subset_filledHull.trans
              (TauCeti.filledHull_mono Set.subset_union_left)) hSβ_D1 hβm
        have hv_γ2 : toComplex v_mid ∈ Set.range γ₂ := by
          have hdiff : (0 : ℝ) < ((H.length - j : ℕ) : ℝ) := by
            exact_mod_cast (show 0 < H.length - j by omega)
          let tval := ((H.length : ℝ) - ((j + 1 : ℕ) : ℝ)) / ((H.length - j : ℕ) : ℝ)
          refine ⟨⟨tval, div_nonneg (by
            have : ((j + 1 : ℕ) : ℝ) ≤ (H.length : ℝ) := by
              exact_mod_cast (show j + 1 ≤ H.length by omega)
            linarith) hdiff.le, (div_le_one hdiff).mpr (by
            rw [Nat.cast_sub hj_lt.le, Nat.cast_add, Nat.cast_one]; linarith)⟩, ?_⟩
          change toComplex ((polyOfList H).boundaryParam
            ((H.length : ℝ) - tval * ((H.length - j : ℕ) : ℝ))) = toComplex v_mid
          rw [div_mul_cancel₀ _ hdiff.ne', sub_sub_cancel]
          have := Polygon.boundaryParam_natCast (poly := polyOfList H) ⟨j + 1, by omega⟩
          rw [polyOfList_apply] at this; simpa [v_mid] using congrArg toComplex this
        have hv_inter : toComplex v_mid ∈ Set.range τ ∩ frontier U :=
          ⟨hD_inter ▸ ⟨hv_D1, TauCeti.subset_filledHull (Or.inr hv_γ2)⟩, hγ₂_fr hv_γ2⟩
        rw [hτ_cc.range_inter_frontier hUo] at hv_inter
        rcases hv_inter with hva | hvb
        · have heq := toComplex.injective hva; rw [← hH0_eq] at heq
          have := (List.Nodup.getElem_inj_iff hH_nd).mp heq; omega
        · have heq := toComplex.injective hvb; rw [← hj_eq] at heq
          have := (List.Nodup.getElem_inj_iff hH_nd).mp heq; omega
      have hdiff1 : H.length - j = 1 := by omega
      have hrot_j : finRotate H.length ⟨j, hj_lt⟩ = ⟨0, by omega⟩ := by
        ext; rw [finRotate_val_eq]; dsimp only
        rw [show j + 1 = H.length by omega, Nat.mod_self]
      have hγ₂_seg : Set.range γ₂ = toComplex '' segment ℝ a b := by
        ext z; constructor
        · rintro ⟨t, rfl⟩
          have hparam := Polygon.boundaryParam_natCast_add (poly := polyOfList H) ⟨j, hj_lt⟩
            (s := 1 - (t : ℝ)) ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
          have harg : (H.length : ℝ) - (t : ℝ) * ((H.length - j : ℕ) : ℝ) =
              (((⟨j, hj_lt⟩ : Fin H.length) : ℕ) : ℝ) + (1 - (t : ℝ)) := by
            rw [hdiff1]; simp only [Nat.cast_one, mul_one]
            have : (H.length : ℝ) = (j : ℝ) + 1 := by exact_mod_cast (by omega : H.length = j + 1)
            linarith
          change toComplex ((polyOfList H).boundaryParam _) ∈ _
          rw [harg, hparam]
          have hmem := Polygon.edgePath_mem_edgeSet (poly := polyOfList H) ⟨j, hj_lt⟩
            (r := 1 - (t : ℝ)) ⟨by linarith [t.2.2], by linarith [t.2.1]⟩
          rw [polyOfList_edgeSet_eq_segment, hrot_j, polyOfList_apply, polyOfList_apply,
            hj_eq, hH0_eq, segment_symm] at hmem
          exact ⟨_, hmem, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          rw [segment_symm, segment_eq_image_lineMap] at hx
          rcases hx with ⟨s, ⟨hs0, hs1⟩, rfl⟩
          refine ⟨⟨1 - s, by linarith, by linarith⟩, ?_⟩
          change toComplex ((polyOfList H).boundaryParam _) = _
          have hparam := Polygon.boundaryParam_natCast_add (poly := polyOfList H) ⟨j, hj_lt⟩
            (s := s) ⟨hs0, hs1⟩
          have harg : (H.length : ℝ) - (1 - s) * ((H.length - j : ℕ) : ℝ) =
              (((⟨j, hj_lt⟩ : Fin H.length) : ℕ) : ℝ) + s := by
            rw [hdiff1]; simp only [Nat.cast_one, mul_one]
            have : (H.length : ℝ) = (j : ℝ) + 1 := by exact_mod_cast (by omega : H.length = j + 1)
            linarith
          rw [harg, hparam]; congr 1
          change AffineMap.lineMap (polyOfList H ⟨j, hj_lt⟩)
            (polyOfList H (finRotate H.length ⟨j, hj_lt⟩)) s = _
          rw [hrot_j, polyOfList_apply, polyOfList_apply, hj_eq, hH0_eq]
      have hfr : segment ℝ a b ⊆ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
        have := (hullBoundaryCycle_edge_spec hnc
          ⟨(j + ia) % H0.length, Nat.mod_lt _ (by omega)⟩).2.1
        have h1 : polyOfList H0 ⟨(j + ia) % H0.length, Nat.mod_lt _ (by omega)⟩ = b := by
          rw [polyOfList_apply, ← hj_eq]; simp [H, List.getElem_rotate]
        have h2 : polyOfList H0
            (finRotate H0.length ⟨(j + ia) % H0.length, Nat.mod_lt _ (by omega)⟩) = a := by
          rw [polyOfList_apply, ← hH0_eq]
          simp only [H, List.getElem_rotate, zero_add]; congr 1
          rw [finRotate_val_eq]; dsimp only
          rw [Nat.mod_add_mod, show j + ia + 1 = (j + 1) + ia by omega,
            show j + 1 = H0.length by omega, Nat.add_mod_left]
        rw [h1, h2, segment_symm] at this; exact this
      exact pocket_disjoint_of_crosscut_side hP_list hP_subS hr2 hrlt hP_int_mid hUo hUfr_int
        (fun _ ↦ rfl) (fun _ ↦ rfl) hτ_cc rfl (by rw [Set.inter_comm]; exact hD_inter)
        ⟨Set.range τ ∪ Set.range γ₁,
          ((isCompact_range τ.continuous).union (isCompact_range γ₁.continuous)).isBounded, rfl⟩
        (TauCeti.subset_filledHull.trans (TauCeti.filledHull_mono Set.subset_union_left))
        hSβ_D1 hγ₂_seg hfr
    · have hj1 : j = 1 := by
        by_contra hne
        let v_mid := H[1]'(by omega)
        have hv_hb : v_mid ∈ hullBoundaryPoints S :=
          (mem_hullBoundaryCycle_iff hnc).mp ((List.mem_rotate).mp (List.getElem_mem _))
        have hv_in_P : v_mid ∈ P := (List.mem_rotate).mpr (hhb_sub v_mid hv_hb)
        have hv_bdP : toComplex v_mid ∈ toComplex '' (polyOfList P).boundary ℝ := by
          obtain ⟨m, hm, hmeq⟩ := List.getElem_of_mem hv_in_P
          refine ⟨v_mid, ?_, rfl⟩
          simp only [Polygon.boundary, Set.mem_iUnion]
          exact ⟨⟨m, hm⟩, by
            rw [polyOfList_edgeSet_eq_segment, polyOfList_apply, hmeq]
            exact left_mem_segment _ _ _⟩
        have hv_D2 : toComplex v_mid ∈ D₂ := by
          rw [← boundaryParam_slice_union (L := P) (m := r) (by omega) hrlt] at hv_bdP
          rcases hv_bdP with hτm | hβm
          · exact TauCeti.subset_filledHull (Or.inl hτm)
          · exact hβ_sub D₂ (TauCeti.subset_filledHull.trans
              (TauCeti.filledHull_mono Set.subset_union_left)) hSβ_D2 hβm
        have hv_γ1 : toComplex v_mid ∈ Set.range γ₁ := by
          have hjposR : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj_pos
          refine ⟨⟨1 / (j : ℝ), div_nonneg (by norm_num) hjposR.le,
            (div_le_one hjposR).mpr (by exact_mod_cast (show 1 ≤ j by omega))⟩, ?_⟩
          change toComplex ((polyOfList H).boundaryParam ((1 / (j : ℝ)) * (j : ℝ))) =
            toComplex v_mid
          rw [div_mul_cancel₀ _ hjposR.ne']
          have := Polygon.boundaryParam_natCast (poly := polyOfList H) ⟨1, by omega⟩
          rw [polyOfList_apply] at this; simpa [v_mid] using congrArg toComplex this
        have hv_inter : toComplex v_mid ∈ Set.range τ ∩ frontier U :=
          ⟨hD_inter ▸ ⟨TauCeti.subset_filledHull (Or.inr hv_γ1), hv_D2⟩, hγ₁_fr hv_γ1⟩
        rw [hτ_cc.range_inter_frontier hUo] at hv_inter
        rcases hv_inter with hva | hvb
        · have heq := toComplex.injective hva; rw [← hH0_eq] at heq
          have := (List.Nodup.getElem_inj_iff hH_nd).mp heq; omega
        · have heq := toComplex.injective hvb; rw [← hj_eq] at heq
          have := (List.Nodup.getElem_inj_iff hH_nd).mp heq; omega
      have hH1_eq : H[1]'(by omega) = b := by simpa [hj1] using hj_eq
      have hrot_0 : finRotate H.length ⟨0, by omega⟩ = ⟨1, by omega⟩ := by
        ext; rw [finRotate_val_eq]; dsimp only; exact Nat.mod_eq_of_lt (by omega)
      have hγ₁_seg : Set.range γ₁ = toComplex '' segment ℝ a b := by
        ext z; constructor
        · rintro ⟨t, rfl⟩
          change toComplex ((polyOfList H).boundaryParam ((t : ℝ) * (j : ℝ))) ∈ _
          rw [hj1, Nat.cast_one, mul_one]
          have hparam := Polygon.boundaryParam_natCast_add (poly := polyOfList H) ⟨0, by omega⟩
            (s := (t : ℝ)) t.2
          simp only [Nat.cast_zero, zero_add] at hparam; rw [hparam]
          have hmem := Polygon.edgePath_mem_edgeSet (poly := polyOfList H) ⟨0, by omega⟩ t.2
          rw [polyOfList_edgeSet_eq_segment, hrot_0, polyOfList_apply, polyOfList_apply,
            hH0_eq, hH1_eq] at hmem
          exact ⟨_, hmem, rfl⟩
        · rintro ⟨x, hx, rfl⟩
          rw [segment_eq_image_lineMap] at hx
          rcases hx with ⟨s, ⟨hs0, hs1⟩, rfl⟩
          refine ⟨⟨s, hs0, hs1⟩, ?_⟩
          change toComplex ((polyOfList H).boundaryParam (s * (j : ℝ))) = _
          rw [hj1, Nat.cast_one, mul_one]
          have hparam := Polygon.boundaryParam_natCast_add (poly := polyOfList H) ⟨0, by omega⟩
            (s := s) ⟨hs0, hs1⟩
          simp only [Nat.cast_zero, zero_add] at hparam; rw [hparam]; congr 1
          change AffineMap.lineMap (polyOfList H ⟨0, by omega⟩)
            (polyOfList H (finRotate H.length ⟨0, by omega⟩)) s = _
          rw [hrot_0, polyOfList_apply, polyOfList_apply, hH0_eq, hH1_eq]
      have hfr : segment ℝ a b ⊆ frontier (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2)))) := by
        have := (hullBoundaryCycle_edge_spec hnc ⟨ia, hia_lt⟩).2.1
        have h1 : polyOfList H0 ⟨ia, hia_lt⟩ = a := by rw [polyOfList_apply]; exact hia_eq
        have h2 : polyOfList H0 (finRotate H0.length ⟨ia, hia_lt⟩) = b := by
          rw [polyOfList_apply, ← hH1_eq]
          simp only [H, List.getElem_rotate]; congr 1
          rw [finRotate_val_eq]; dsimp only; rw [Nat.add_comm]
        rw [h1, h2] at this; exact this
      exact pocket_disjoint_of_crosscut_side hP_list hP_subS hr2 hrlt hP_int_mid hUo hUfr_int
        (fun _ ↦ rfl) (fun _ ↦ rfl) hτ_cc rfl hD_inter
        ⟨Set.range τ ∪ Set.range γ₂,
          ((isCompact_range τ.continuous).union (isCompact_range γ₂.continuous)).isBounded, rfl⟩
        (TauCeti.subset_filledHull.trans (TauCeti.filledHull_mono Set.subset_union_left))
        hSβ_D2 hγ₁_seg hfr
  -- Step 7: Pick an interior ear vertex `P[m]` (`1 ≤ m < r`) in pocket `Q = P.take (r + 1)`.
  rcases hpocket with ⟨hab_disj, hQ_list, hQ_int_disj⟩
  let Q := P.take (r + 1)
  have hQ_len : Q.length = r + 1 := List.length_take_of_le (Nat.succ_le_of_lt hrlt)
  have hex_ear_P : ∃ m : Fin P.length, 1 ≤ m.1 ∧ m.1 < r ∧
      Disjoint (openSegment ℝ (polyOfList P ((finRotate P.length).symm m))
        (polyOfList P (finRotate P.length m))) (polygonFilledHull P) := by
    by_cases hr2' : r = 2
    · refine ⟨⟨1, by omega⟩, le_rfl, by dsimp only; omega, ?_⟩
      have hprev : polyOfList P ((finRotate P.length).symm ⟨1, by omega⟩) = a := by
        rw [polyOfList_apply]; simp only [a]
        congr 1; rw [finRotate_symm_val_eq (by omega)]; simp
      have hnext : polyOfList P (finRotate P.length ⟨1, by omega⟩) = b := by
        rw [polyOfList_apply]; simp only [b]
        congr 1; rw [finRotate_val_eq]; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hprev, hnext]; exact hab_disj
    · obtain ⟨e, her, he0, heseg⟩ :=
        exists_ear_avoiding_edge Q.length Q rfl hQ_list (by omega) ⟨r, by omega⟩
      have he_ne_0 : e.1 ≠ 0 := by
        intro h0; apply he0; ext
        rw [finRotate_val_eq]; dsimp only; rw [show r + 1 = Q.length by omega, Nat.mod_self]
        exact h0
      have he_ne_r : e.1 ≠ r := fun h ↦ her (Fin.ext h)
      have he_lt_r : e.1 < r := by have := e.isLt; omega
      refine ⟨⟨e.1, lt_trans he_lt_r hrlt⟩, Nat.pos_of_ne_zero he_ne_0, he_lt_r, ?_⟩
      have hprev : polyOfList P ((finRotate P.length).symm ⟨e.1, by omega⟩) =
          polyOfList Q ((finRotate Q.length).symm e) := by
        rw [polyOfList_apply, polyOfList_apply]
        have hg : Q[((finRotate Q.length).symm e).1] =
            P[((finRotate Q.length).symm e).1]'(by
              have := ((finRotate Q.length).symm e).isLt; omega) := by
          simp only [Q, List.getElem_take]
        rw [hg]; congr 1
        rw [finRotate_symm_val_eq (by omega), finRotate_symm_val_eq (by omega)]
        dsimp only; split_ifs <;> omega
      have hnext : polyOfList P (finRotate P.length ⟨e.1, by omega⟩) =
          polyOfList Q (finRotate Q.length e) := by
        rw [polyOfList_apply, polyOfList_apply]
        have hg : Q[(finRotate Q.length e).1] =
            P[(finRotate Q.length e).1]'(by have := (finRotate Q.length e).isLt; omega) := by
          simp only [Q, List.getElem_take]
        rw [hg]; congr 1
        rw [finRotate_val_eq, finRotate_val_eq]; dsimp only
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hprev, hnext]
      exact hQ_int_disj.mono_left heseg
  obtain ⟨m, hm1, hmr, hmdisj⟩ := hex_ear_P
  let k : Fin l.length := ⟨(m.1 + s₀.1) % l.length, Nat.mod_lt _ (by omega)⟩
  obtain ⟨h0_k, hprev_k, hnext_k⟩ := polyOfList_rotate_neighbors (by omega) s₀.1 m
  have hk_int : l[k.1] ∈ interiorPoints S := by
    have heq : l[k.1] = P[m.1] := by rw [← polyOfList_apply l k, ← h0_k, polyOfList_apply]
    rw [heq]
    exact mem_interiorPoints_iff.mpr ⟨hP_subS _ (List.getElem_mem _), hP_int_mid m.1 hm1 hmr⟩
  have hk_disj : Disjoint (openSegment ℝ (polyOfList l ((finRotate l.length).symm k))
      (polyOfList l (finRotate l.length k))) (polygonFilledHull l) := by
    rw [← hprev_k, ← hnext_k, ← polygonFilledHull_rotate l s₀.1]
    exact hmdisj
  exact ⟨k, hk_int,
    isSurroundingPolygonSeq_eraseIdx_of_disjoint_filledHull hnc hl h4 k hk_int hk_disj⟩

end Papers.arxiv_2303_00147
