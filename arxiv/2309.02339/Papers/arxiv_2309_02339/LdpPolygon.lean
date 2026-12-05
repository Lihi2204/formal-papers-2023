module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ulrike Bücking, Christian Haase, Karin Schaller, Jan-Hendrik de Wiljes,
"LDP Polygons and the Number 12 Revisited", arXiv:2309.02339,
https://arxiv.org/abs/2309.02339 (DOI: https://doi.org/10.37236/12783). Original paper copyright
(c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.AlgebraicGeometry.CalabiYau.ReflexivePolytope
public import PaperLib.Geometry.Polygon.Convex.FanDissection
public import PaperLib.Geometry.Polygon.Convex.WeylMinkowski
public import PaperLib.Geometry.Polygon.Pick
public import PaperLib.Geometry.Toric.SmoothFanTwelve
public import Papers.arxiv_2309_02339.ConeTheorem

import PaperLib.Geometry.Toric.LatticeConeChain
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# LDP Polygons, Dual Polygons, Gauge Function, and Euclidean Area Bridges

This module develops the global polygonal geometry for Section 2 of
Bücking--Haase--Schaller--de Wiljes (`arXiv:2309.02339`):

1. **LDP polygons on canonical carriers** (`LdpPoly`):
   - An `LdpPoly` is a strictly positively convex lattice polygon `Δ = conv(r 0, ..., r (c - 1))`
     in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) whose primitive vertices `r i ∈ ℤ²` are in strict
     counterclockwise cyclic order around `0 ∈ Δ^∘` (`IsCyclicPlanarFanRays r`).
   - Converse reconstruction (`exists_ldpPoly_of_latticePolytope`): every planar lattice polytope
     `Δ` (`AlgebraicGeometry.IsLatticePolytope Δ`) with `0 ∈ interior Δ` whose extreme points are
     primitive equals `P.hullSet` for some `P : LdpPoly`; likewise for the convex hull of any
     finite collection of coprime lattice vectors with `0` in the interior.
   - Spanning fan: `P.spanningFan = TauCeti.Toric.planarCyclicFan P.isCyclicPlanarFanRays`.
2. **Dual polygon, polar duality, and Euclidean area bridges**:
   - `P.dualSet = AlgebraicGeometry.batyrevPolar P.hullSet = P.dualPolygon.hull ℝ`.
   - `(P.nvol : ℝ) = 2 * MeasureTheory.volume.real P.hullSet` and
     `(P.dualNvol : ℝ) = 2 * MeasureTheory.volume.real P.dualSet`.
3. **Piecewise-linear gauge `κ_Δ` and reflexivity**:
   - `P.kappa x = -sInf {λ ≥ 0 | x ∈ λ • P.hullSet}` equals `coneKappa` on each spanning cone.
   - `P.IsReflexive ↔ AlgebraicGeometry.IsReflexivePolytope P.hullSet`, and every planar
     reflexive polygon has primitive extreme points (`isPrimitive_of_isReflexivePolytope`).

## Main declarations

- `Papers.arxiv_2309_02339.LdpPoly.isCyclicPlanarFanRays`,
  `Papers.arxiv_2309_02339.LdpPoly.spanningFan`.
- `Papers.arxiv_2309_02339.LdpPoly.polygon`, `Papers.arxiv_2309_02339.LdpPoly.hullSet`,
  `Papers.arxiv_2309_02339.LdpPoly.zero_mem_interior_hullSet`,
  `Papers.arxiv_2309_02339.LdpPoly.dualSet`, `Papers.arxiv_2309_02339.LdpPoly.dualPolygon`,
  `Papers.arxiv_2309_02339.LdpPoly.dualSet_eq_dualPolygon_hull`.
- `Papers.arxiv_2309_02339.LdpPoly.kappa`, `Papers.arxiv_2309_02339.LdpPoly.kappa_eq_coneKappa`,
  `Papers.arxiv_2309_02339.LdpPoly.nvol`, `Papers.arxiv_2309_02339.LdpPoly.dualNvol`,
  `Papers.arxiv_2309_02339.LdpPoly.nvol_eq_two_mul_volume_real`,
  `Papers.arxiv_2309_02339.LdpPoly.dualNvol_eq_two_mul_volume_real`,
  `Papers.arxiv_2309_02339.LdpPoly.IsReflexive`.

## Source correspondence

- `main.tex`:
  - Section 2.1: `LdpPoly`, `hullSet`, `dualSet`, `nvol`, `dualNvol`,
    `IsReflexive`.
  - Section 2.2: `spanningFan`, `kappa`.

## Formalization Notes

None.
-/

@[expose] public section

open TauCeti.Toric PaperLib.Toric
open scoped BigOperators Pointwise EuclideanGeometry

namespace Papers.arxiv_2309_02339

/-! ### 1. LDP Polygons, Spanning Fan, Dual Polygon, and Gauge `κ_Δ` -/

namespace LdpPoly

/-- Real Euclidean polygon `Polygon (EuclideanSpace ℝ (Fin 2)) P.c` formed by the vertices of
`P`. -/
noncomputable def polygon (P : LdpPoly) : Polygon (EuclideanSpace ℝ (Fin 2)) P.c :=
  Polygon.mk (fun i ↦ toEuclid (intCastVec (P.verts i)))

theorem polygon_apply (P : LdpPoly) (i : Fin P.c) :
    P.polygon i = toEuclid (intCastVec (P.verts i)) := rfl

/-- `P.polygon` is strictly positively convex with respect to `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_polygon (P : LdpPoly) :
    P.polygon.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  refine ⟨P.hc, fun i k hki hkn ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, finRotate_eq_cyclicNext P.hc,
    polygon_apply, polygon_apply, polygon_apply, vsub_eq_sub, vsub_eq_sub,
    ← toEuclid_sub, ← toEuclid_sub, areaForm_toEuclid,
    ← map_sub intCastVec, ← map_sub intCastVec, finTwoDet_intCastVec]
  have hkn' : k ≠ cyclicNext i := by rwa [← finRotate_eq_cyclicNext P.hc]
  exact_mod_cast P.strictConvex i k hki hkn'

/-- The convex hull `Δ = conv(verts) ⊆ EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def hullSet (P : LdpPoly) : Set (EuclideanSpace ℝ (Fin 2)) :=
  P.polygon.hull ℝ

theorem hullSet_def (P : LdpPoly) : P.hullSet = P.polygon.hull ℝ := rfl

/-- The origin `0` lies strictly in the interior of `Δ = P.hullSet`. -/
theorem zero_mem_interior_hullSet (P : LdpPoly) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior P.hullSet := by
  rw [hullSet_def, P.isStrictlyPosConvex_polygon.interior_hull_eq_iInter_openEdgeHalfPlane,
    Set.mem_iInter]
  intro i
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, finRotate_eq_cyclicNext P.hc,
    polygon_apply, polygon_apply, vsub_eq_sub, vsub_eq_sub, zero_sub, ← toEuclid_sub,
    show -toEuclid (intCastVec (P.verts i)) = toEuclid (-intCastVec (P.verts i)) by
      ext k; simp,
    areaForm_toEuclid, finTwoDet_apply]
  simp only [Pi.sub_apply, Pi.neg_apply, intCastVec_apply]
  have hpos : (0 : ℝ) < ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℝ) :=
    Int.cast_pos.mpr (P.det_pos i)
  rw [finTwoDet_apply] at hpos
  push_cast at hpos
  linarith

/-- The origin `0` belongs to `Δ = P.hullSet`. -/
theorem zero_mem_hullSet (P : LdpPoly) : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P.hullSet :=
  interior_subset P.zero_mem_interior_hullSet

/-- For every cone index `i`, the dual vertex `m_{σ_i} = coneDual (r i) (r (cyclicNext i)) ∈ ℚ²`. -/
def dualVert (P : LdpPoly) (i : Fin P.c) : Fin 2 → ℚ :=
  coneDual (P.verts i) (P.verts (cyclicNext i))

theorem dualVert_def (P : LdpPoly) (i : Fin P.c) :
    P.dualVert i = coneDual (P.verts i) (P.verts (cyclicNext i)) := rfl

/-- Pairing `m_{σ_i}` with `r i` equals `-1`. -/
theorem ratDot_dualVert_left (P : LdpPoly) (i : Fin P.c) :
    ratDot (P.dualVert i) (intToRatVec (P.verts i)) = -1 :=
  ratDot_coneDual_left (P.det_pos i).ne'

/-- Pairing `m_{σ_i}` with `r (cyclicNext i)` equals `-1`. -/
theorem ratDot_dualVert_right (P : LdpPoly) (i : Fin P.c) :
    ratDot (P.dualVert i) (intToRatVec (P.verts (cyclicNext i))) = -1 :=
  ratDot_coneDual_right (P.det_pos i).ne'

/-- Strict inequality `-1 < ⟨m_{σ_i}, r k⟩` for every non-incident vertex `k ≠ i, cyclicNext i`. -/
theorem neg_one_lt_ratDot_dualVert (P : LdpPoly) {i k : Fin P.c}
    (hki : k ≠ i) (hkn : k ≠ cyclicNext i) :
    -1 < ratDot (P.dualVert i) (intToRatVec (P.verts k)) := by
  have hdet_pos : 0 < finTwoDet (P.verts i) (P.verts (cyclicNext i)) := P.det_pos i
  have hdetQ : (0 : ℚ) < ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℚ) :=
    Int.cast_pos.mpr hdet_pos
  have hsc : 0 < finTwoDet (P.verts (cyclicNext i) - P.verts i) (P.verts k - P.verts i) :=
    P.strictConvex i k hki hkn
  have hscQ : (0 : ℚ) <
      ((finTwoDet (P.verts (cyclicNext i) - P.verts i) (P.verts k - P.verts i) : ℤ) : ℚ) :=
    Int.cast_pos.mpr hsc
  have hid : ratDot (P.dualVert i) (intToRatVec (P.verts k)) + 1 =
      ((finTwoDet (P.verts (cyclicNext i) - P.verts i) (P.verts k - P.verts i) : ℤ) : ℚ) /
        ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℚ) := by
    rw [dualVert_def, coneDual_def, ratDot_apply, finTwoDet_apply, finTwoDet_apply]
    simp only [Pi.smul_apply, intToRatVec_apply, smoothPairDual_zero, smoothPairDual_one,
      Pi.sub_apply, smul_eq_mul]
    have hne : (P.verts i 0 : ℚ) * (P.verts (cyclicNext i) 1 : ℚ) -
        (P.verts i 1 : ℚ) * (P.verts (cyclicNext i) 0 : ℚ) ≠ 0 := by
      have := hdetQ.ne'
      rw [finTwoDet_apply] at this; exact_mod_cast this
    push_cast
    field_simp [hne]
    ring
  have hpos : (0 : ℚ) < ratDot (P.dualVert i) (intToRatVec (P.verts k)) + 1 := by
    rw [hid]; exact div_pos hscQ hdetQ
  linarith

/-- Non-strict inequality `-1 ≤ ⟨m_{σ_i}, r k⟩` for every vertex `k`. -/
theorem neg_one_le_ratDot_dualVert (P : LdpPoly) (i k : Fin P.c) :
    -1 ≤ ratDot (P.dualVert i) (intToRatVec (P.verts k)) := by
  by_cases hki : k = i
  · subst hki; rw [P.ratDot_dualVert_left]
  · by_cases hkn : k = cyclicNext i
    · subst hkn; rw [P.ratDot_dualVert_right]
    · exact (P.neg_one_lt_ratDot_dualVert hki hkn).le

/-- Every point `x ∈ P.hullSet` satisfies `-1 ≤ ⟨m_{σ_i}, x⟩`. -/
theorem neg_one_le_euclidDot_dualVert_of_mem_hullSet (P : LdpPoly) (i : Fin P.c)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ P.hullSet) :
    -1 ≤ euclidDot (toEuclid (ratToRealVec (P.dualVert i))) x := by
  have hsub : P.hullSet ⊆ {z : EuclideanSpace ℝ (Fin 2) |
      -1 ≤ euclidDot (toEuclid (ratToRealVec (P.dualVert i))) z} := by
    rw [hullSet_def, Polygon.hull_def]
    refine convexHull_min ?_ ?_
    · rintro _ ⟨k, rfl⟩
      rw [Set.mem_ofPred_eq, polygon_apply, euclidDot_ratToReal_intCast]
      exact_mod_cast P.neg_one_le_ratDot_dualVert i k
    · intro a ha b hb s t hs ht hst
      rw [Set.mem_ofPred_eq] at ha hb ⊢
      rw [euclidDot_def] at ha hb ⊢
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith
  exact hsub hx

/-- Consecutive dual vertices are strictly counterclockwise around `0`:
`0 < finTwoDet (P.dualVert i) (P.dualVert (cyclicNext i))`. -/
theorem det_dualVert_pos (P : LdpPoly) (i : Fin P.c) :
    0 < finTwoDet (P.dualVert i) (P.dualVert (cyclicNext i)) := by
  set u := P.verts i
  set v := P.verts (cyclicNext i)
  set w := P.verts (cyclicNext (cyclicNext i))
  have h1 : 0 < finTwoDet u v := P.det_pos i
  have h2 : 0 < finTwoDet v w := P.det_pos (cyclicNext i)
  have hne1 : cyclicNext (cyclicNext i) ≠ i := by
    intro h
    have hval := congrArg Fin.val h
    rw [cyclicNext_val, cyclicNext_val] at hval
    have hi := i.isLt
    have hc := P.hc
    by_cases hlt1 : i.1 + 1 < P.c
    · rw [Nat.mod_eq_of_lt hlt1] at hval
      by_cases hlt2 : i.1 + 1 + 1 < P.c
      · rw [Nat.mod_eq_of_lt hlt2] at hval; omega
      · have : i.1 + 1 + 1 = P.c := by omega
        rw [this, Nat.mod_self] at hval; omega
    · have : i.1 + 1 = P.c := by omega
      rw [this, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : 1 < P.c)] at hval; omega
  have hne2 : cyclicNext (cyclicNext i) ≠ cyclicNext i := by
    intro h
    have h1' : cyclicNext i = i := cyclicNext_injective h
    have hval := congrArg Fin.val h1'
    rw [cyclicNext_val] at hval
    have hi := i.isLt
    have hc := P.hc
    by_cases hlt1 : i.1 + 1 < P.c
    · rw [Nat.mod_eq_of_lt hlt1] at hval; omega
    · have : i.1 + 1 = P.c := by omega
      rw [this, Nat.mod_self] at hval; omega
  have hsc : 0 < finTwoDet (v - u) (w - u) := P.strictConvex i (cyclicNext (cyclicNext i)) hne1 hne2
  have hdet_eq : finTwoDet (P.dualVert i) (P.dualVert (cyclicNext i)) =
      ((finTwoDet (v - u) (w - u) : ℤ) : ℚ) /
        (((finTwoDet u v : ℤ) : ℚ) * ((finTwoDet v w : ℤ) : ℚ)) := by
    rw [dualVert_def, dualVert_def, coneDual_def, coneDual_def, finTwoDet_apply, finTwoDet_apply,
      finTwoDet_apply, finTwoDet_apply]
    simp only [Pi.smul_apply, intToRatVec_apply, smoothPairDual_zero, smoothPairDual_one,
      Pi.sub_apply, smul_eq_mul]
    have h1Q : (u 0 : ℚ) * (v 1 : ℚ) - (u 1 : ℚ) * (v 0 : ℚ) ≠ 0 := by
      have := h1.ne'; rw [finTwoDet_apply] at this; exact_mod_cast this
    have h2Q : (v 0 : ℚ) * (w 1 : ℚ) - (v 1 : ℚ) * (w 0 : ℚ) ≠ 0 := by
      have := h2.ne'; rw [finTwoDet_apply] at this; exact_mod_cast this
    push_cast
    field_simp [h1Q, h2Q]
    ring
  rw [hdet_eq]
  exact div_pos (Int.cast_pos.mpr hsc) (mul_pos (Int.cast_pos.mpr h1) (Int.cast_pos.mpr h2))

/-- For any `x : Fin 2 → ℝ`, `x` belongs to some maximal cone `planarCyclicMaxCone P.verts i`. -/
theorem exists_mem_planarCyclicMaxCone (P : LdpPoly) (x : Fin 2 → ℝ) :
    ∃ i : Fin P.c, x ∈ planarCyclicMaxCone P.verts i := by
  by_cases hx0 : x = 0
  · subst hx0
    exact ⟨⟨0, by have := P.hc; omega⟩, Submodule.zero_mem _⟩
  · have hsq_pos : 0 < x 0 * x 0 + x 1 * x 1 := by
      have : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
        by_contra h; push Not at h; apply hx0; ext k; fin_cases k <;> simp [h]
      rcases this with h0 | h1
      · have h0' : 0 < x 0 * x 0 := mul_self_pos.mpr h0
        have h1' : 0 ≤ x 1 * x 1 := mul_self_nonneg (x 1)
        linarith
      · have h0' : 0 ≤ x 0 * x 0 := mul_self_nonneg (x 0)
        have h1' : 0 < x 1 * x 1 := mul_self_pos.mpr h1
        linarith
    have hxnorm : 0 < ‖toEuclid x‖ := by
      rw [norm_pos_iff]
      intro h; apply hx0; ext k; simpa using congrFun (congrArg WithLp.ofLp h) k
    set d : Fin 2 → ℝ := ![-x 1, x 0]
    have hd_norm : ‖toEuclid d‖ = ‖toEuclid x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      simp only [Fin.sum_univ_two, toEuclid_apply, d, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, neg_sq]
      ring
    have hd_pos : 0 < ‖toEuclid d‖ := hd_norm.symm ▸ hxnorm
    have h0_nhds : P.hullSet ∈ nhds (0 : EuclideanSpace ℝ (Fin 2)) :=
      mem_interior_iff_mem_nhds.mp P.zero_mem_interior_hullSet
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp h0_nhds
    set y : EuclideanSpace ℝ (Fin 2) := ((ε / 2) / ‖toEuclid d‖) • toEuclid d
    have hy_mem : y ∈ P.hullSet := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hd_pos.ne']
      linarith
    have hneg_y_mem : -y ∈ P.hullSet := by
      apply hball
      rw [Metric.mem_ball, dist_zero_right, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hd_pos.ne']
      linarith
    have hc_pos : 0 < (ε / 2) / ‖toEuclid d‖ := by positivity
    have hpos_max : ∃ i : Fin P.c, 0 < finTwoDet (intCastVec (P.verts i)) x ∨
        (finTwoDet (intCastVec (P.verts i)) x = 0 ∧
          0 ≤ (P.verts i 0 : ℝ) * x 0 + (P.verts i 1 : ℝ) * x 1) := by
      by_contra hall
      push Not at hall
      have hdot_nonneg : ∀ z ∈ P.hullSet, 0 ≤ euclidDot (toEuclid d) z := by
        have hsub : P.hullSet ⊆ {z : EuclideanSpace ℝ (Fin 2) | 0 ≤ euclidDot (toEuclid d) z} := by
          rw [hullSet_def, Polygon.hull_def]
          refine convexHull_min ?_ ?_
          · rintro _ ⟨i, rfl⟩
            rw [Set.mem_ofPred_eq, euclidDot_def, polygon_apply]
            simp only [toEuclid_apply, d, intCastVec_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one]
            have hi := (hall i).1
            rw [finTwoDet_apply] at hi
            simp only [intCastVec_apply] at hi
            linarith
          · intro a ha b hb s t hs ht _
            rw [Set.mem_ofPred_eq, euclidDot_def] at ha hb ⊢
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            nlinarith
        exact fun z hz ↦ hsub hz
      have hge := hdot_nonneg (-y) hneg_y_mem
      rw [euclidDot_def] at hge
      simp only [y, PiLp.neg_apply, PiLp.smul_apply, toEuclid_apply, smul_eq_mul, d,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hge
      nlinarith
    have hnot_all_pos : ∃ j : Fin P.c, finTwoDet (intCastVec (P.verts j)) x ≤ 0 := by
      by_contra hall
      push Not at hall
      have hdot_le : ∀ z ∈ P.hullSet, euclidDot (toEuclid d) z ≤ 0 := by
        have hsub : P.hullSet ⊆ {z : EuclideanSpace ℝ (Fin 2) | euclidDot (toEuclid d) z ≤ 0} := by
          rw [hullSet_def, Polygon.hull_def]
          refine convexHull_min ?_ ?_
          · rintro _ ⟨i, rfl⟩
            rw [Set.mem_ofPred_eq, euclidDot_def, polygon_apply]
            simp only [toEuclid_apply, d, intCastVec_apply, Matrix.cons_val_zero,
              Matrix.cons_val_one, Matrix.cons_val_fin_one]
            have hi := hall i
            rw [finTwoDet_apply] at hi
            simp only [intCastVec_apply] at hi
            linarith
          · intro a ha b hb s t hs ht _
            rw [Set.mem_ofPred_eq, euclidDot_def] at ha hb ⊢
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            nlinarith
        exact fun z hz ↦ hsub hz
      have hle := hdot_le y hy_mem
      rw [euclidDot_def] at hle
      simp only [y, PiLp.smul_apply, toEuclid_apply, smul_eq_mul, d,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hle
      nlinarith
    by_cases hray : ∃ i : Fin P.c, finTwoDet (intCastVec (P.verts i)) x = 0 ∧
        0 ≤ (P.verts i 0 : ℝ) * x 0 + (P.verts i 1 : ℝ) * x 1
    · obtain ⟨i, hdet0, hdot⟩ := hray
      refine ⟨i, ?_⟩
      have hv_ne : (P.verts i 0 : ℝ) ≠ 0 ∨ (P.verts i 1 : ℝ) ≠ 0 := by
        by_contra h0; push Not at h0
        have hv0 : P.verts i = 0 := by
          ext k; fin_cases k
          · exact_mod_cast h0.1
          · exact_mod_cast h0.2
        exact (P.prim i).ne_zero hv0
      have hv_sq : 0 < (P.verts i 0 : ℝ) * (P.verts i 0 : ℝ) +
          (P.verts i 1 : ℝ) * (P.verts i 1 : ℝ) := by
        rcases hv_ne with h0 | h1
        · have h0' : 0 < (P.verts i 0 : ℝ) * (P.verts i 0 : ℝ) := mul_self_pos.mpr h0
          have h1' : 0 ≤ (P.verts i 1 : ℝ) * (P.verts i 1 : ℝ) := mul_self_nonneg _
          linarith
        · have h0' : 0 ≤ (P.verts i 0 : ℝ) * (P.verts i 0 : ℝ) := mul_self_nonneg _
          have h1' : 0 < (P.verts i 1 : ℝ) * (P.verts i 1 : ℝ) := mul_self_pos.mpr h1
          linarith
      set t : ℝ := ((P.verts i 0 : ℝ) * x 0 + (P.verts i 1 : ℝ) * x 1) /
        ((P.verts i 0 : ℝ) * (P.verts i 0 : ℝ) + (P.verts i 1 : ℝ) * (P.verts i 1 : ℝ))
      have ht_nn : 0 ≤ t := div_nonneg hdot hv_sq.le
      have hx_eq : x = t • intCastVec (P.verts i) := by
        rw [finTwoDet_apply] at hdet0
        simp only [intCastVec_apply] at hdet0
        ext k; fin_cases k
        · change x 0 = t * (P.verts i 0 : ℝ)
          dsimp only [t]; rw [div_mul_eq_mul_div, eq_div_iff hv_sq.ne']
          linear_combination -(P.verts i 1 : ℝ) * hdet0
        · change x 1 = t * (P.verts i 1 : ℝ)
          dsimp only [t]; rw [div_mul_eq_mul_div, eq_div_iff hv_sq.ne']
          linear_combination (P.verts i 0 : ℝ) * hdet0
      rw [hx_eq, planarCyclicMaxCone_def]
      exact Submodule.smul_mem _ ⟨t, ht_nn⟩ (fst_mem_planarTwoRayCone _ _)
    · obtain ⟨i₀, hi₀⟩ := hpos_max
      have hi₀_pos : 0 < finTwoDet (intCastVec (P.verts i₀)) x := by
        rcases hi₀ with h | h
        · exact h
        · exact absurd ⟨i₀, h⟩ hray
      have hex_step : ∃ m : Fin P.c, 0 < finTwoDet (intCastVec (P.verts m)) x ∧
          finTwoDet (intCastVec (P.verts (cyclicNext m))) x ≤ 0 := by
        by_contra hno
        push Not at hno
        have hall_pos : ∀ k : ℕ, 0 < finTwoDet (intCastVec (P.verts (cyclicNext^[k] i₀))) x := by
          intro k
          induction k with
          | zero => simpa using hi₀_pos
          | succ k ih =>
            rw [Function.iterate_succ_apply']
            exact hno _ ih
        obtain ⟨j, hj⟩ := hnot_all_pos
        have hreach : ∃ d : ℕ, cyclicNext^[d] i₀ = j := by
          refine ⟨(j.1 + P.c - i₀.1) % P.c, ?_⟩
          have hiter : ∀ n : ℕ, (cyclicNext^[n] i₀).1 = (i₀.1 + n) % P.c := by
            intro n
            induction n with
            | zero => simp [Nat.mod_eq_of_lt i₀.isLt]
            | succ n ih =>
              rw [Function.iterate_succ_apply', cyclicNext_val, ih, Nat.mod_add_mod, add_assoc]
          ext
          rw [hiter, Nat.add_mod_mod]
          have : i₀.1 + (j.1 + P.c - i₀.1) = j.1 + P.c := by have := i₀.isLt; omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
        obtain ⟨d, rfl⟩ := hreach
        linarith [hall_pos d]
      obtain ⟨m, hm1, hm2⟩ := hex_step
      refine ⟨m, ?_⟩
      rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_det
        (by rw [finTwoDet_intCastVec]; exact_mod_cast P.det_pos m)]
      refine ⟨hm1.le, ?_⟩
      rw [finTwoDet_swap] at hm2
      linarith

/-- Non-adjacent maximal cones of `P.verts` intersect only at `0`. -/
theorem nonadjacent_inf_eq_bot (P : LdpPoly) {i j : Fin P.c}
    (hji : j ≠ i) (hjn : j ≠ cyclicNext i) (hin : i ≠ cyclicNext j) :
    planarCyclicMaxCone P.verts i ⊓ planarCyclicMaxCone P.verts j = ⊥ := by
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot]
  constructor
  · rintro ⟨hxi, hxj⟩
    rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_exists] at hxi hxj
    obtain ⟨a, b, ha, hb, hxa⟩ := hxi
    obtain ⟨c, d, hc, hd, hxc⟩ := hxj
    have hdisj_i1 : i ≠ j := hji.symm
    have hdisj_i2 : i ≠ cyclicNext j := hin
    have hdisj_i3 : cyclicNext i ≠ j := hjn.symm
    have hdisj_i4 : cyclicNext i ≠ cyclicNext j := fun h ↦ hji (cyclicNext_injective h).symm
    have hm_i_x : euclidDot (toEuclid (ratToRealVec (P.dualVert i))) (toEuclid x) = -(a + b) := by
      rw [hxa, toEuclid_add, toEuclid_smul, toEuclid_smul, euclidDot_def]
      have h1 := euclidDot_ratToReal_intCast (P.dualVert i) (P.verts i)
      have h2 := euclidDot_ratToReal_intCast (P.dualVert i) (P.verts (cyclicNext i))
      rw [P.ratDot_dualVert_left, Rat.cast_neg, Rat.cast_one, euclidDot_def] at h1
      rw [P.ratDot_dualVert_right, Rat.cast_neg, Rat.cast_one, euclidDot_def] at h2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination a * h1 + b * h2
    have hm_j_x : euclidDot (toEuclid (ratToRealVec (P.dualVert j))) (toEuclid x) = -(c + d) := by
      rw [hxc, toEuclid_add, toEuclid_smul, toEuclid_smul, euclidDot_def]
      have h1 := euclidDot_ratToReal_intCast (P.dualVert j) (P.verts j)
      have h2 := euclidDot_ratToReal_intCast (P.dualVert j) (P.verts (cyclicNext j))
      rw [P.ratDot_dualVert_left, Rat.cast_neg, Rat.cast_one, euclidDot_def] at h1
      rw [P.ratDot_dualVert_right, Rat.cast_neg, Rat.cast_one, euclidDot_def] at h2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination c * h1 + d * h2
    have hgt_ij1 : (-1 : ℝ) < euclidDot (toEuclid (ratToRealVec (P.dualVert i)))
        (toEuclid (intCastVec (P.verts j))) := by
      rw [euclidDot_ratToReal_intCast]
      exact_mod_cast P.neg_one_lt_ratDot_dualVert hji hjn
    have hgt_ij2 : (-1 : ℝ) < euclidDot (toEuclid (ratToRealVec (P.dualVert i)))
        (toEuclid (intCastVec (P.verts (cyclicNext j)))) := by
      rw [euclidDot_ratToReal_intCast]
      exact_mod_cast P.neg_one_lt_ratDot_dualVert hdisj_i2.symm hdisj_i4.symm
    have hgt_ji1 : (-1 : ℝ) < euclidDot (toEuclid (ratToRealVec (P.dualVert j)))
        (toEuclid (intCastVec (P.verts i))) := by
      rw [euclidDot_ratToReal_intCast]
      exact_mod_cast P.neg_one_lt_ratDot_dualVert hdisj_i1 hdisj_i2
    have hgt_ji2 : (-1 : ℝ) < euclidDot (toEuclid (ratToRealVec (P.dualVert j)))
        (toEuclid (intCastVec (P.verts (cyclicNext i)))) := by
      rw [euclidDot_ratToReal_intCast]
      exact_mod_cast P.neg_one_lt_ratDot_dualVert hdisj_i3 hdisj_i4
    have hm_i_x' : euclidDot (toEuclid (ratToRealVec (P.dualVert i))) (toEuclid x) =
        c * euclidDot (toEuclid (ratToRealVec (P.dualVert i)))
          (toEuclid (intCastVec (P.verts j))) +
        d * euclidDot (toEuclid (ratToRealVec (P.dualVert i)))
          (toEuclid (intCastVec (P.verts (cyclicNext j)))) := by
      rw [hxc, toEuclid_add, toEuclid_smul, toEuclid_smul, euclidDot_def, euclidDot_def,
        euclidDot_def]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hm_j_x' : euclidDot (toEuclid (ratToRealVec (P.dualVert j))) (toEuclid x) =
        a * euclidDot (toEuclid (ratToRealVec (P.dualVert j)))
          (toEuclid (intCastVec (P.verts i))) +
        b * euclidDot (toEuclid (ratToRealVec (P.dualVert j)))
          (toEuclid (intCastVec (P.verts (cyclicNext i)))) := by
      rw [hxa, toEuclid_add, toEuclid_smul, toEuclid_smul, euclidDot_def, euclidDot_def,
        euclidDot_def]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    by_cases hab : a = 0 ∧ b = 0
    · rw [hxa, hab.1, hab.2, zero_smul, zero_smul, add_zero]
    · have hcd_gt : -(a + b) < -(c + d) := by
        rw [← hm_j_x, hm_j_x']
        rcases lt_or_eq_of_le ha with ha' | rfl
        · nlinarith
        · rcases lt_or_eq_of_le hb with hb' | rfl
          · nlinarith
          · exact absurd ⟨rfl, rfl⟩ hab
      have hab_ge : -(c + d) ≤ -(a + b) := by
        rw [← hm_i_x, hm_i_x']
        nlinarith
      linarith
  · rintro rfl; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _⟩

/-- The primitive vertices of any LDP polygon form a cyclic complete planar fan ray system
`IsCyclicPlanarFanRays P.verts`. -/
theorem isCyclicPlanarFanRays (P : LdpPoly) : IsCyclicPlanarFanRays P.verts :=
  isCyclicPlanarFanRays_of_nonadjacent_disjoint P.hc P.prim P.det_pos
    P.exists_mem_planarCyclicMaxCone fun _ _ h1 h2 h3 ↦ P.nonadjacent_inf_eq_bot h1 h2 h3

/-- The spanning fan `Σ_Δ` of `P` as a genuine `TauCeti.Toric.Fan (intCastVec (d := 2))`
(Definition `defspanfan`). -/
noncomputable def spanningFan (P : LdpPoly) : Fan (intCastVec (d := 2)) :=
  planarCyclicFan P.isCyclicPlanarFanRays

/-- The genuine dual polygon `Δ^* = {y ∈ ℝ² | ∀ x ∈ Δ, -1 ≤ ⟨y, x⟩}` (Section 2.1). -/
def dualSet (P : LdpPoly) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {y | ∀ x ∈ P.hullSet, -1 ≤ euclidDot y x}

theorem dualSet_def (P : LdpPoly) :
    P.dualSet = {y | ∀ x ∈ P.hullSet, -1 ≤ euclidDot y x} := rfl

@[simp, grind =] theorem mem_dualSet_iff (P : LdpPoly) {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ P.dualSet ↔ ∀ x ∈ P.hullSet, -1 ≤ euclidDot y x := Iff.rfl

/-- `y ∈ Δ^*` iff `-1 ≤ ⟨y, r_i⟩` for all vertices `i : Fin P.c`. -/
theorem mem_dualSet_iff_forall_vert (P : LdpPoly) {y : EuclideanSpace ℝ (Fin 2)} :
    y ∈ P.dualSet ↔ ∀ i : Fin P.c, -1 ≤ euclidDot y (P.polygon i) := by
  constructor
  · intro hy i; exact hy _ (P.polygon.apply_mem_hull ℝ i)
  · intro hy x hx
    have hsub : P.hullSet ⊆ {z : EuclideanSpace ℝ (Fin 2) | -1 ≤ euclidDot y z} := by
      rw [hullSet_def, Polygon.hull_def]
      refine convexHull_min ?_ ?_
      · rintro _ ⟨i, rfl⟩; exact hy i
      · intro a ha b hb s t hs ht hst
        rw [Set.mem_ofPred_eq, euclidDot_def] at ha hb ⊢
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith
    exact hsub hx

/-- The Euclidean polygon formed by the rational dual vertices `m_{σ_i}`. -/
noncomputable def dualPolygon (P : LdpPoly) : Polygon (EuclideanSpace ℝ (Fin 2)) P.c :=
  Polygon.mk (fun i ↦ toEuclid (ratToRealVec (P.dualVert i)))

theorem dualPolygon_apply (P : LdpPoly) (i : Fin P.c) :
    P.dualPolygon i = toEuclid (ratToRealVec (P.dualVert i)) := rfl

/-- `P.dualPolygon` is strictly positively convex with respect to `stdPlaneOrientation`. -/
theorem isStrictlyPosConvex_dualPolygon (P : LdpPoly) :
    P.dualPolygon.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  refine ⟨P.hc, fun i k hki hkn ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def, finRotate_eq_cyclicNext P.hc,
    dualPolygon_apply, dualPolygon_apply, dualPolygon_apply, vsub_eq_sub, vsub_eq_sub,
    ← toEuclid_sub, ← toEuclid_sub, areaForm_toEuclid]
  have hkn' : k ≠ cyclicNext i := by rwa [← finRotate_eq_cyclicNext P.hc]
  set v := P.verts (cyclicNext i)
  set m₁ := P.dualVert i
  set m₂ := P.dualVert (cyclicNext i)
  set m₃ := P.dualVert k
  have h1 : ratDot m₁ (intToRatVec v) = -1 := P.ratDot_dualVert_right i
  have h2 : ratDot m₂ (intToRatVec v) = -1 := P.ratDot_dualVert_left (cyclicNext i)
  have hdet_pos : (0 : ℚ) < finTwoDet m₁ m₂ := P.det_dualVert_pos i
  have h3 : (-1 : ℚ) < ratDot m₃ (intToRatVec v) := by
    have hvi1 : cyclicNext i ≠ k := hkn'.symm
    have hvi2 : cyclicNext i ≠ cyclicNext k := fun h ↦ hki (cyclicNext_injective h).symm
    exact P.neg_one_lt_ratDot_dualVert hvi1 hvi2
  have hidentity : finTwoDet (m₂ - m₁) (m₃ - m₁) =
      finTwoDet m₁ m₂ * (ratDot m₃ (intToRatVec v) + 1) := by
    rw [ratDot_apply] at h1 h2 ⊢
    rw [finTwoDet_apply, finTwoDet_apply]
    simp only [Pi.sub_apply, intToRatVec_apply] at h1 h2 ⊢
    have hsub0 : m₂ 0 - m₁ 0 = (v 1 : ℚ) * (m₁ 0 * m₂ 1 - m₁ 1 * m₂ 0) := by
      linear_combination m₂ 0 * h1 - m₁ 0 * h2
    have hsub1 : m₂ 1 - m₁ 1 = -(v 0 : ℚ) * (m₁ 0 * m₂ 1 - m₁ 1 * m₂ 0) := by
      linear_combination m₂ 1 * h1 - m₁ 1 * h2
    linear_combination (m₃ 1 - m₁ 1) * hsub0 - (m₃ 0 - m₁ 0) * hsub1 -
      (m₁ 0 * m₂ 1 - m₁ 1 * m₂ 0) * h1
  have hposQ : (0 : ℚ) < finTwoDet (m₂ - m₁) (m₃ - m₁) := by
    rw [hidentity]; exact mul_pos hdet_pos (by linarith)
  have hcast : finTwoDet (ratToRealVec m₂ - ratToRealVec m₁) (ratToRealVec m₃ - ratToRealVec m₁) =
      ((finTwoDet (m₂ - m₁) (m₃ - m₁) : ℚ) : ℝ) := by
    rw [finTwoDet_apply, finTwoDet_apply]
    simp only [Pi.sub_apply, ratToRealVec_apply]; push_cast; ring
  rw [hcast]
  exact_mod_cast hposQ

/-- **Polar duality identification**: the genuine dual set
`P.dualSet = {y ∈ ℝ² | ∀ x ∈ P.hullSet, -1 ≤ ⟨y, x⟩}` equals `P.dualPolygon.hull ℝ`. -/
theorem dualSet_eq_dualPolygon_hull (P : LdpPoly) :
    P.dualSet = P.dualPolygon.hull ℝ := by
  rw [P.isStrictlyPosConvex_dualPolygon.hull_eq_iInter_closedEdgeHalfPlane]
  ext y
  rw [mem_dualSet_iff_forall_vert, Set.mem_iInter]
  constructor
  · intro hy i
    rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, finRotate_eq_cyclicNext P.hc,
      dualPolygon_apply, dualPolygon_apply, vsub_eq_sub, vsub_eq_sub, ← toEuclid_sub,
      show y - toEuclid (ratToRealVec (P.dualVert i)) =
        toEuclid (WithLp.ofLp y - ratToRealVec (P.dualVert i)) by ext k; simp,
      areaForm_toEuclid]
    set v := P.verts (cyclicNext i)
    set m₁ := P.dualVert i
    set m₂ := P.dualVert (cyclicNext i)
    have h1 : ratDot m₁ (intToRatVec v) = -1 := P.ratDot_dualVert_right i
    have h2 : ratDot m₂ (intToRatVec v) = -1 := P.ratDot_dualVert_left (cyclicNext i)
    have hy_v : -1 ≤ euclidDot y (P.polygon (cyclicNext i)) := hy (cyclicNext i)
    have hsub0 : (m₂ 0 : ℝ) - (m₁ 0 : ℝ) = (v 1 : ℝ) * ((finTwoDet m₁ m₂ : ℚ) : ℝ) := by
      have hQ : m₂ 0 - m₁ 0 = (v 1 : ℚ) * finTwoDet m₁ m₂ := by
        rw [ratDot_apply] at h1 h2; rw [finTwoDet_apply]
        simp only [intToRatVec_apply] at h1 h2
        linear_combination m₂ 0 * h1 - m₁ 0 * h2
      exact_mod_cast hQ
    have hsub1 : (m₂ 1 : ℝ) - (m₁ 1 : ℝ) = -(v 0 : ℝ) * ((finTwoDet m₁ m₂ : ℚ) : ℝ) := by
      have hQ : m₂ 1 - m₁ 1 = -(v 0 : ℚ) * finTwoDet m₁ m₂ := by
        rw [ratDot_apply] at h1 h2; rw [finTwoDet_apply]
        simp only [intToRatVec_apply] at h1 h2
        linear_combination m₂ 1 * h1 - m₁ 1 * h2
      exact_mod_cast hQ
    have h1R : (m₁ 0 : ℝ) * (v 0 : ℝ) + (m₁ 1 : ℝ) * (v 1 : ℝ) = -1 := by
      rw [ratDot_apply] at h1; simp only [intToRatVec_apply] at h1; exact_mod_cast h1
    have hid : finTwoDet (ratToRealVec m₂ - ratToRealVec m₁) (WithLp.ofLp y - ratToRealVec m₁) =
        ((finTwoDet m₁ m₂ : ℚ) : ℝ) * (euclidDot y (P.polygon (cyclicNext i)) + 1) := by
      rw [finTwoDet_apply, euclidDot_def, polygon_apply]
      simp only [Pi.sub_apply, ratToRealVec_apply, toEuclid_apply, intCastVec_apply]
      linear_combination (y 1 - (m₁ 1 : ℝ)) * hsub0 - (y 0 - (m₁ 0 : ℝ)) * hsub1 -
        ((finTwoDet m₁ m₂ : ℚ) : ℝ) * h1R
    rw [hid]
    exact mul_nonneg (Rat.cast_pos.mpr (P.det_dualVert_pos i)).le (by linarith)
  · intro hy k
    have hi := hy (cyclicPrev k)
    rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, finRotate_eq_cyclicNext P.hc,
      cyclicNext_cyclicPrev, dualPolygon_apply, dualPolygon_apply, vsub_eq_sub, vsub_eq_sub,
      ← toEuclid_sub,
      show y - toEuclid (ratToRealVec (P.dualVert (cyclicPrev k))) =
        toEuclid (WithLp.ofLp y - ratToRealVec (P.dualVert (cyclicPrev k))) by ext t; simp,
      areaForm_toEuclid] at hi
    set v := P.verts k
    set m₁ := P.dualVert (cyclicPrev k)
    set m₂ := P.dualVert k
    have h1 : ratDot m₁ (intToRatVec v) = -1 := by
      simpa [cyclicNext_cyclicPrev] using P.ratDot_dualVert_right (cyclicPrev k)
    have h2 : ratDot m₂ (intToRatVec v) = -1 := P.ratDot_dualVert_left k
    have hdet_pos : (0 : ℝ) < ((finTwoDet m₁ m₂ : ℚ) : ℝ) := by
      have := P.det_dualVert_pos (cyclicPrev k)
      rw [cyclicNext_cyclicPrev] at this
      exact Rat.cast_pos.mpr this
    have hsub0 : (m₂ 0 : ℝ) - (m₁ 0 : ℝ) = (v 1 : ℝ) * ((finTwoDet m₁ m₂ : ℚ) : ℝ) := by
      have hQ : m₂ 0 - m₁ 0 = (v 1 : ℚ) * finTwoDet m₁ m₂ := by
        rw [ratDot_apply] at h1 h2; rw [finTwoDet_apply]
        simp only [intToRatVec_apply] at h1 h2
        linear_combination m₂ 0 * h1 - m₁ 0 * h2
      exact_mod_cast hQ
    have hsub1 : (m₂ 1 : ℝ) - (m₁ 1 : ℝ) = -(v 0 : ℝ) * ((finTwoDet m₁ m₂ : ℚ) : ℝ) := by
      have hQ : m₂ 1 - m₁ 1 = -(v 0 : ℚ) * finTwoDet m₁ m₂ := by
        rw [ratDot_apply] at h1 h2; rw [finTwoDet_apply]
        simp only [intToRatVec_apply] at h1 h2
        linear_combination m₂ 1 * h1 - m₁ 1 * h2
      exact_mod_cast hQ
    have h1R : (m₁ 0 : ℝ) * (v 0 : ℝ) + (m₁ 1 : ℝ) * (v 1 : ℝ) = -1 := by
      rw [ratDot_apply] at h1; simp only [intToRatVec_apply] at h1; exact_mod_cast h1
    have hid : finTwoDet (ratToRealVec m₂ - ratToRealVec m₁) (WithLp.ofLp y - ratToRealVec m₁) =
        ((finTwoDet m₁ m₂ : ℚ) : ℝ) * (euclidDot y (P.polygon k) + 1) := by
      rw [finTwoDet_apply, euclidDot_def, polygon_apply]
      simp only [Pi.sub_apply, ratToRealVec_apply, toEuclid_apply, intCastVec_apply]
      linear_combination (y 1 - (m₁ 1 : ℝ)) * hsub0 - (y 0 - (m₁ 0 : ℝ)) * hsub1 -
        ((finTwoDet m₁ m₂ : ℚ) : ℝ) * h1R
    rw [hid] at hi
    nlinarith

/-! ### 3. Normalized volumes `v(Δ)`, `v(Δ^*)` and Lebesgue area bridges -/

/-- Normalized volume `v(Δ) = ∑ i, det(r_i, r_{i+1}) ∈ ℚ` of an LDP polygon. -/
def nvol (P : LdpPoly) : ℚ :=
  ∑ i : Fin P.c, ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℚ)

theorem nvol_def (P : LdpPoly) :
    P.nvol = ∑ i : Fin P.c, ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℚ) := rfl

/-- Normalized volume `v(Δ^*) = ∑ i, det(m_{σ_i}, m_{σ_{i+1}}) ∈ ℚ` of the dual rational polygon. -/
def dualNvol (P : LdpPoly) : ℚ :=
  ∑ i : Fin P.c, finTwoDet (P.dualVert i) (P.dualVert (cyclicNext i))

theorem dualNvol_def (P : LdpPoly) :
    P.dualNvol = ∑ i : Fin P.c, finTwoDet (P.dualVert i) (P.dualVert (cyclicNext i)) := rfl

/-- `v(Δ) = 2 * MeasureTheory.volume.real P.hullSet` (`2 * area(Δ)`). -/
theorem nvol_eq_two_mul_volume_real (P : LdpPoly) :
    (P.nvol : ℝ) = 2 * MeasureTheory.volume.real P.hullSet := by
  rw [hullSet_def, P.isStrictlyPosConvex_polygon.measureReal_hull_eq_signedArea,
    Polygon.signedArea_stdPlaneOrientation_eq_sum_det, nvol_def]
  push_cast
  have h2 : 2 * (2⁻¹ * ∑ i : Fin P.c,
      (P.polygon i 0 * P.polygon (finRotate P.c i) 1 -
        P.polygon i 1 * P.polygon (finRotate P.c i) 0)) =
      ∑ i : Fin P.c,
        (P.polygon i 0 * P.polygon (finRotate P.c i) 1 -
          P.polygon i 1 * P.polygon (finRotate P.c i) 0) := by ring
  rw [h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finRotate_eq_cyclicNext P.hc, polygon_apply, polygon_apply, finTwoDet_apply]
  simp only [toEuclid_apply, intCastVec_apply]
  push_cast; ring

/-- `v(Δ^*) = 2 * MeasureTheory.volume.real P.dualSet` (`2 * area(Δ^*)`). -/
theorem dualNvol_eq_two_mul_volume_real (P : LdpPoly) :
    (P.dualNvol : ℝ) = 2 * MeasureTheory.volume.real P.dualSet := by
  rw [P.dualSet_eq_dualPolygon_hull,
    P.isStrictlyPosConvex_dualPolygon.measureReal_hull_eq_signedArea,
    Polygon.signedArea_stdPlaneOrientation_eq_sum_det, dualNvol_def]
  push_cast
  have h2 : 2 * (2⁻¹ * ∑ i : Fin P.c,
      (P.dualPolygon i 0 * P.dualPolygon (finRotate P.c i) 1 -
        P.dualPolygon i 1 * P.dualPolygon (finRotate P.c i) 0)) =
      ∑ i : Fin P.c,
        (P.dualPolygon i 0 * P.dualPolygon (finRotate P.c i) 1 -
          P.dualPolygon i 1 * P.dualPolygon (finRotate P.c i) 0) := by ring
  rw [h2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [finRotate_eq_cyclicNext P.hc, dualPolygon_apply, dualPolygon_apply, finTwoDet_apply]
  simp only [toEuclid_apply, ratToRealVec_apply]
  push_cast; ring

/-! ### 4. Piecewise-linear gauge function `κ_Δ` and reflexivity -/

/-- The piecewise-linear anticanonical gauge function
`κ_Δ(x) = -sInf {λ ∈ ℝ | 0 ≤ λ ∧ x ∈ λ • Δ}` (Section 1 & Theorem `pezzo12`). -/
noncomputable def kappa (P : LdpPoly) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -sInf {t : ℝ | 0 ≤ t ∧ x ∈ t • P.hullSet}

theorem kappa_def (P : LdpPoly) (x : EuclideanSpace ℝ (Fin 2)) :
    P.kappa x = -sInf {t : ℝ | 0 ≤ t ∧ x ∈ t • P.hullSet} := rfl

/-- Characterization of scaling membership `x ∈ t • Δ` (`0 ≤ t`) via dual vertices:
`x ∈ t • Δ ↔ ∀ i, -t ≤ ⟨m_{σ_i}, x⟩`. -/
theorem mem_smul_hullSet_iff (P : LdpPoly) {t : ℝ} (ht : 0 ≤ t)
    {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ t • P.hullSet ↔ ∀ i : Fin P.c, -t ≤ euclidDot (P.dualPolygon i) x := by
  constructor
  · rintro ⟨z, hz, rfl⟩ i
    have h1 := P.neg_one_le_euclidDot_dualVert_of_mem_hullSet i hz
    rw [dualPolygon_apply, euclidDot_def]
    rw [euclidDot_def] at h1
    simp only [PiLp.smul_apply, smul_eq_mul]
    nlinarith
  · intro h
    by_cases ht0 : t = 0
    · subst ht0
      have hx0 : x = 0 := by
        obtain ⟨i, hxi⟩ := P.exists_mem_planarCyclicMaxCone (WithLp.ofLp x)
        rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_exists] at hxi
        obtain ⟨a, b, ha, hb, hxa⟩ := hxi
        have hi := h i
        rw [dualPolygon_apply, show x = toEuclid (WithLp.ofLp x) by ext k; rfl, hxa,
          toEuclid_add, toEuclid_smul, toEuclid_smul, euclidDot_def] at hi
        have h1 := euclidDot_ratToReal_intCast (P.dualVert i) (P.verts i)
        have h2 := euclidDot_ratToReal_intCast (P.dualVert i) (P.verts (cyclicNext i))
        rw [P.ratDot_dualVert_left, Rat.cast_neg, Rat.cast_one, euclidDot_def] at h1
        rw [P.ratDot_dualVert_right, Rat.cast_neg, Rat.cast_one, euclidDot_def] at h2
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hi
        have hab0 : -(a + b) = euclidDot (toEuclid (ratToRealVec (P.dualVert i)))
            (a • toEuclid (intCastVec (P.verts i)) +
              b • toEuclid (intCastVec (P.verts (cyclicNext i)))) := by
          rw [euclidDot_def]
          simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          linear_combination -(a * h1 + b * h2)
        have hsum0 : a = 0 ∧ b = 0 := by
          have : 0 ≤ -(a + b) := by
            rw [euclidDot_def] at hab0
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hab0
            linarith
          exact ⟨by linarith, by linarith⟩
        ext k
        have hk := congrFun hxa k
        simp only [Pi.add_apply, hsum0.1, hsum0.2, zero_smul] at hk
        simpa using hk
      rw [hx0]
      exact ⟨0, P.zero_mem_hullSet, by simp⟩
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      refine ⟨t⁻¹ • x, ?_, by
        dsimp only
        rw [smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]⟩
      rw [hullSet_def, P.isStrictlyPosConvex_polygon.hull_eq_iInter_closedEdgeHalfPlane,
        Set.mem_iInter]
      intro i
      rw [Polygon.mem_closedEdgeHalfPlane_iff, Polygon.edgeVec_def, finRotate_eq_cyclicNext P.hc,
        polygon_apply, polygon_apply, vsub_eq_sub, vsub_eq_sub, ← toEuclid_sub,
        show t⁻¹ • x - toEuclid (intCastVec (P.verts i)) =
          toEuclid (t⁻¹ • WithLp.ofLp x - intCastVec (P.verts i)) by ext k; simp,
        areaForm_toEuclid]
      have hi := h i
      have hdet_pos : (0 : ℝ) < ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℝ) :=
        Int.cast_pos.mpr (P.det_pos i)
      have hid : finTwoDet (intCastVec (P.verts (cyclicNext i)) - intCastVec (P.verts i))
            (t⁻¹ • WithLp.ofLp x - intCastVec (P.verts i)) =
          ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℝ) *
            (t⁻¹ * euclidDot (P.dualPolygon i) x + 1) := by
        have hdot_mul : ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℝ) *
            euclidDot (P.dualPolygon i) x =
            ((P.verts i 1 : ℝ) - (P.verts (cyclicNext i) 1 : ℝ)) * x 0 +
            ((P.verts (cyclicNext i) 0 : ℝ) - (P.verts i 0 : ℝ)) * x 1 := by
          rw [euclidDot_def, dualPolygon_apply, dualVert_def, coneDual_def]
          simp only [toEuclid_apply, ratToRealVec_apply, Pi.smul_apply, intToRatVec_apply,
            smoothPairDual_zero, smoothPairDual_one, smul_eq_mul]
          push_cast
          have hne : ((finTwoDet (P.verts i) (P.verts (cyclicNext i)) : ℤ) : ℝ) ≠ 0 :=
            hdet_pos.ne'
          field_simp [hne]
        rw [finTwoDet_apply, finTwoDet_apply]
        simp only [Pi.sub_apply, Pi.smul_apply, intCastVec_apply, smul_eq_mul]
        push_cast
        have hdm' : ((P.verts i 0 : ℝ) * (P.verts (cyclicNext i) 1 : ℝ) -
            (P.verts i 1 : ℝ) * (P.verts (cyclicNext i) 0 : ℝ)) *
            euclidDot (P.dualPolygon i) x =
            ((P.verts i 1 : ℝ) - (P.verts (cyclicNext i) 1 : ℝ)) * x 0 +
            ((P.verts (cyclicNext i) 0 : ℝ) - (P.verts i 0 : ℝ)) * x 1 := by
          rw [finTwoDet_apply] at hdot_mul; push_cast at hdot_mul; exact hdot_mul
        linear_combination -t⁻¹ * hdm'
      rw [hid]
      have hinv : -1 ≤ t⁻¹ * euclidDot (P.dualPolygon i) x := by
        have := mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr ht_pos.le)
        rwa [mul_neg, inv_mul_cancel₀ ht_pos.ne'] at this
      exact mul_nonneg hdet_pos.le (by linarith)

private lemma euclidDot_dualVert_cone_comb (P : LdpPoly) (i : Fin P.c) (a b : ℝ) :
    euclidDot (P.dualPolygon i)
      (toEuclid (a • intCastVec (P.verts i) + b • intCastVec (P.verts (cyclicNext i)))) =
    -(a + b) := by
  rw [dualPolygon_apply, toEuclid_add, toEuclid_smul, toEuclid_smul, euclidDot_def]
  have h1 := euclidDot_ratToReal_intCast (P.dualVert i) (P.verts i)
  have h2 := euclidDot_ratToReal_intCast (P.dualVert i) (P.verts (cyclicNext i))
  rw [P.ratDot_dualVert_left, Rat.cast_neg, Rat.cast_one, euclidDot_def] at h1
  rw [P.ratDot_dualVert_right, Rat.cast_neg, Rat.cast_one, euclidDot_def] at h2
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination a * h1 + b * h2

/-- On every maximal cone `σ_i = planarCyclicMaxCone P.verts i`, the gauge `P.kappa` agrees
linearly with `⟨m_{σ_i}, x⟩`. -/
theorem kappa_eq_euclidDot_dualVert (P : LdpPoly) {i : Fin P.c}
    {x : EuclideanSpace ℝ (Fin 2)} (hx : WithLp.ofLp x ∈ planarCyclicMaxCone P.verts i) :
    P.kappa x = euclidDot (P.dualPolygon i) x := by
  rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_exists] at hx
  obtain ⟨a, b, ha, hb, hxa⟩ := hx
  have hmi : euclidDot (P.dualPolygon i) x = -(a + b) := by
    rw [show x = toEuclid (WithLp.ofLp x) by ext k; rfl, hxa]
    exact P.euclidDot_dualVert_cone_comb i a b
  have hmem_ab : a + b ∈ {t : ℝ | 0 ≤ t ∧ x ∈ t • P.hullSet} := by
    refine ⟨by linarith, (P.mem_smul_hullSet_iff (by linarith)).2 fun j ↦ ?_⟩
    rw [dualPolygon_apply, show x = toEuclid (WithLp.ofLp x) by ext k; rfl, hxa,
      toEuclid_add, toEuclid_smul, toEuclid_smul, euclidDot_def]
    have h1 : (-1 : ℝ) ≤ euclidDot (toEuclid (ratToRealVec (P.dualVert j)))
        (toEuclid (intCastVec (P.verts i))) := by
      rw [euclidDot_ratToReal_intCast]; exact_mod_cast P.neg_one_le_ratDot_dualVert j i
    have h2 : (-1 : ℝ) ≤ euclidDot (toEuclid (ratToRealVec (P.dualVert j)))
        (toEuclid (intCastVec (P.verts (cyclicNext i)))) := by
      rw [euclidDot_ratToReal_intCast]
      exact_mod_cast P.neg_one_le_ratDot_dualVert j (cyclicNext i)
    rw [euclidDot_def] at h1 h2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    nlinarith
  have hlb : ∀ t ∈ {t : ℝ | 0 ≤ t ∧ x ∈ t • P.hullSet}, a + b ≤ t := by
    rintro t ⟨ht, hxt⟩
    have hi := (P.mem_smul_hullSet_iff ht).1 hxt i
    linarith
  have hsInf : sInf {t : ℝ | 0 ≤ t ∧ x ∈ t • P.hullSet} = a + b :=
    le_antisymm (csInf_le ⟨a + b, hlb⟩ hmem_ab) (le_csInf ⟨a + b, hmem_ab⟩ hlb)
  rw [kappa_def, hsInf, hmi]

/-- On every lattice point `n ∈ σ_i ∩ ℤ²`, `P.kappa (toEuclid (intCastVec n))` equals the rational
cone gauge `(coneKappa (P.verts i) (P.verts (cyclicNext i)) n : ℝ)`. -/
theorem kappa_eq_coneKappa (P : LdpPoly) {i : Fin P.c} {n : Fin 2 → ℤ}
    (hn : intCastVec n ∈ planarCyclicMaxCone P.verts i) :
    P.kappa (toEuclid (intCastVec n)) =
      (coneKappa (P.verts i) (P.verts (cyclicNext i)) n : ℝ) := by
  have hn' : WithLp.ofLp (toEuclid (intCastVec n)) ∈ planarCyclicMaxCone P.verts i := hn
  rw [P.kappa_eq_euclidDot_dualVert hn', dualPolygon_apply, euclidDot_ratToReal_intCast,
    dualVert_def, ratDot_coneDual_eq_coneKappa]

@[simp] theorem kappa_zero (P : LdpPoly) : P.kappa 0 = 0 := by
  have h0 : WithLp.ofLp (0 : EuclideanSpace ℝ (Fin 2)) ∈
      planarCyclicMaxCone P.verts ⟨0, by have := P.hc; omega⟩ := Submodule.zero_mem _
  rw [P.kappa_eq_euclidDot_dualVert h0, euclidDot_def]; simp

/-- A point `x ∈ ℝ²` belongs to `P.hullSet` iff `-1 ≤ P.kappa x`. -/
theorem mem_hullSet_iff_neg_one_le_kappa (P : LdpPoly) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ P.hullSet ↔ -1 ≤ P.kappa x := by
  obtain ⟨i, hxi⟩ := P.exists_mem_planarCyclicMaxCone (WithLp.ofLp x)
  rw [P.kappa_eq_euclidDot_dualVert hxi]
  constructor
  · intro hx; exact P.neg_one_le_euclidDot_dualVert_of_mem_hullSet i hx
  · intro h
    have h1 := (P.mem_smul_hullSet_iff zero_le_one (x := x)).2 fun j ↦ ?_
    · simpa using h1
    · rw [planarCyclicMaxCone_def, mem_planarTwoRayCone_iff_exists] at hxi
      obtain ⟨a, b, ha, hb, hxa⟩ := hxi
      have hmi : euclidDot (P.dualPolygon i) x = -(a + b) := by
        rw [show x = toEuclid (WithLp.ofLp x) by ext k; rfl, hxa]
        exact P.euclidDot_dualVert_cone_comb i a b
      have h1 : (-1 : ℝ) ≤ euclidDot (toEuclid (ratToRealVec (P.dualVert j)))
          (toEuclid (intCastVec (P.verts i))) := by
        rw [euclidDot_ratToReal_intCast]; exact_mod_cast P.neg_one_le_ratDot_dualVert j i
      have h2 : (-1 : ℝ) ≤ euclidDot (toEuclid (ratToRealVec (P.dualVert j)))
          (toEuclid (intCastVec (P.verts (cyclicNext i)))) := by
        rw [euclidDot_ratToReal_intCast]
        exact_mod_cast P.neg_one_le_ratDot_dualVert j (cyclicNext i)
      rw [dualPolygon_apply, show x = toEuclid (WithLp.ofLp x) by ext k; rfl, hxa,
        toEuclid_add, toEuclid_smul, toEuclid_smul, euclidDot_def]
      rw [euclidDot_def] at h1 h2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      nlinarith

/-- An LDP polygon `P` is **reflexive** (Section 2.1) if its dual polygon `Δ^*` is also a lattice
polygon, i.e., every dual vertex `m_{σ_i}` belongs to the dual integer lattice `ℤ²`. -/
def IsReflexive (P : LdpPoly) : Prop :=
  ∀ i : Fin P.c, ∃ m : Fin 2 → ℤ, P.dualVert i = intToRatVec m

theorem isReflexive_iff (P : LdpPoly) :
    P.IsReflexive ↔ ∀ i : Fin P.c, ∃ m : Fin 2 → ℤ, P.dualVert i = intToRatVec m := Iff.rfl

/-- `P.dualSet` coincides with `AlgebraicGeometry.batyrevPolar P.hullSet`. -/
theorem dualSet_eq_batyrevPolar (P : LdpPoly) :
    P.dualSet = AlgebraicGeometry.batyrevPolar P.hullSet := by
  ext y
  simp only [mem_dualSet_iff, AlgebraicGeometry.mem_batyrevPolar_iff]
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have h1 := h x hx
    rwa [euclidDot_eq_inner] at h1
  · have h1 := h x hx
    rwa [euclidDot_eq_inner]

/-- `P.IsReflexive` holds if and only if `P.hullSet` is a reflexive polytope in the sense of
Batyrev (`AlgebraicGeometry.IsReflexivePolytope P.hullSet`). -/
theorem isReflexive_iff_isReflexivePolytope (P : LdpPoly) :
    P.IsReflexive ↔ AlgebraicGeometry.IsReflexivePolytope P.hullSet := by
  have hlat_P : AlgebraicGeometry.IsLatticePolytope P.hullSet := by
    refine ⟨Finset.univ.image P.verts, ?_⟩
    rw [hullSet_def, Polygon.hull_def, Polygon.vertexSet_def,
      AlgebraicGeometry.latticePolytope_def]
    congr 1; ext x
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image, Set.mem_range,
      polygon_apply, toEuclid_intCastVec_eq_intToEuclidean]
    exact ⟨fun ⟨i, hi⟩ ↦ ⟨P.verts i, ⟨i, rfl⟩, hi⟩,
      fun ⟨_, ⟨i, rfl⟩, hi⟩ ↦ ⟨i, hi⟩⟩
  constructor
  · intro hrefl
    refine ⟨hlat_P, P.zero_mem_interior_hullSet, ?_⟩
    rw [← P.dualSet_eq_batyrevPolar, P.dualSet_eq_dualPolygon_hull]
    classical
    let m : Fin P.c → (Fin 2 → ℤ) := fun i ↦ (hrefl i).choose
    have hm : ∀ i : Fin P.c, P.dualVert i = intToRatVec (m i) :=
      fun i ↦ (hrefl i).choose_spec
    refine ⟨Finset.univ.image m, ?_⟩
    rw [Polygon.hull_def, Polygon.vertexSet_def, AlgebraicGeometry.latticePolytope_def]
    congr 1; ext x
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image, Set.mem_range,
      dualPolygon_apply, hm, ← toEuclid_intCastVec_eq_intToEuclidean]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, rfl⟩
      refine ⟨m i, ⟨i, rfl⟩, ?_⟩
      ext k; simp [ratToRealVec_apply, intToRatVec_apply, intCastVec_apply]
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      refine ⟨i, ?_⟩
      ext k; simp [ratToRealVec_apply, intToRatVec_apply, intCastVec_apply]
  · intro hrefl i
    obtain ⟨T, hT⟩ := hrefl.isLatticePolytope_batyrevPolar
    have hmem : P.dualPolygon i ∈ (P.dualPolygon.hull ℝ).extremePoints ℝ := by
      rw [P.isStrictlyPosConvex_dualPolygon.extremePoints_hull]
      exact ⟨i, rfl⟩
    rw [← P.dualSet_eq_dualPolygon_hull, P.dualSet_eq_batyrevPolar, hT,
      AlgebraicGeometry.latticePolytope_def] at hmem
    obtain ⟨m, _, hm⟩ := extremePoints_convexHull_subset hmem
    refine ⟨m, ?_⟩
    ext k
    have hk := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z k) hm
    rw [← toEuclid_intCastVec_eq_intToEuclidean, dualPolygon_apply, toEuclid_apply,
      toEuclid_apply, ratToRealVec_apply, intCastVec_apply] at hk
    exact Rat.cast_injective hk.symm

end LdpPoly

/-- Every extreme point of a planar reflexive polytope `Δ ⊆ EuclideanSpace ℝ (Fin 2)` is the
lattice embedding of a primitive vector in `ℤ²` (Section 2.1). -/
theorem isPrimitive_of_isReflexivePolytope {Δ : Set (EuclideanSpace ℝ (Fin 2))}
    (hΔ : AlgebraicGeometry.IsReflexivePolytope Δ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Δ.extremePoints ℝ) :
    ∃ v : Fin 2 → ℤ, AlgebraicGeometry.intToEuclidean 2 v = x ∧ TauCeti.IsPrimitive v := by
  obtain ⟨S, rfl⟩ := hΔ.isLatticePolytope
  rw [AlgebraicGeometry.latticePolytope_def] at hx
  obtain ⟨v, _, rfl⟩ := extremePoints_convexHull_subset hx
  have hv_ne0 : v ≠ 0 := by
    rintro rfl
    rw [map_zero] at hx
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp
      (mem_interior_iff_mem_nhds.mp hΔ.zero_mem_interior)
    let y : EuclideanSpace ℝ (Fin 2) := (r / 2) • EuclideanSpace.single 0 (1 : ℝ)
    have hy_norm : ‖y‖ = r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), PiLp.norm_single]
      simp
    have hy_mem : y ∈ AlgebraicGeometry.latticePolytope S :=
      hball (by rw [Metric.mem_ball, dist_zero_right, hy_norm]; linarith)
    have hny_mem : -y ∈ AlgebraicGeometry.latticePolytope S :=
      hball (by rw [Metric.mem_ball, dist_zero_right, norm_neg, hy_norm]; linarith)
    have hcomb : (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • (-y) = 0 := by simp
    have hy_eq := (mem_extremePoints_iff_left.mp hx).2 y hy_mem (-y) hny_mem
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, hcomb⟩
    have h0 : ‖y‖ = 0 := by rw [hy_eq, norm_zero]
    linarith
  refine ⟨v, rfl, isPrimitiveLatticeVector_iff_isPrimitive.mp ⟨hv_ne0, fun d hd ↦ ?_⟩⟩
  have hd_ne0 : d ≠ 0 := by
    rintro rfl
    apply hv_ne0; ext k
    have hk := hd k; simp only [CharP.cast_eq_zero, zero_dvd_iff] at hk; exact hk
  obtain ⟨q0, hq0⟩ := hd 0
  obtain ⟨q1, hq1⟩ := hd 1
  let w : Fin 2 → ℤ := ![q0, q1]
  have hvw : v = (d : ℤ) • w := by
    ext k; fin_cases k
    · simp [w, hq0]
    · simp [w, hq1]
  have hw_ne0 : w ≠ 0 := by
    intro hw0; apply hv_ne0; rw [hvw, hw0, smul_zero]
  by_contra hd_ne1
  have hd_ge2 : 2 ≤ d := by omega
  have hdR_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdR_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hw_euclid : AlgebraicGeometry.intToEuclidean 2 w =
      (d : ℝ)⁻¹ • AlgebraicGeometry.intToEuclidean 2 v +
        (1 - (d : ℝ)⁻¹) • (0 : EuclideanSpace ℝ (Fin 2)) := by
    ext k
    have hk := congrFun hvw k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    simp only [AlgebraicGeometry.intToEuclidean_apply, PiLp.add_apply, PiLp.smul_apply,
      PiLp.zero_apply, smul_eq_mul, mul_zero, add_zero, hk, Int.cast_mul, Int.cast_natCast]
    field_simp [hdR_pos.ne']
  have hw_int : AlgebraicGeometry.intToEuclidean 2 w ∈
      interior (AlgebraicGeometry.latticePolytope S) := by
    rw [hw_euclid]
    exact (AlgebraicGeometry.convex_latticePolytope S).combo_self_interior_mem_interior
      hx.1 hΔ.zero_mem_interior (by positivity)
      (sub_pos.mpr (inv_lt_one_of_one_lt₀ hdR_gt1)) (by ring)
  exact hw_ne0 (hΔ.intToEuclidean_mem_interior_iff.mp hw_int)

end Papers.arxiv_2309_02339
