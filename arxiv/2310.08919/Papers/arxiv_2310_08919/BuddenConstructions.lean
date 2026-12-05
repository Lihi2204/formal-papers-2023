module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ákos G. Horváth, "Elementary Constructions
   of conic sections", arXiv:2310.08919 (v1), https://arxiv.org/abs/2310.08919v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08919.Defs
public import Papers.arxiv_2310_08919.QuadraticConicDefs
public import Mathlib.Geometry.Euclidean.Sphere.Power
public import Mathlib.Geometry.Euclidean.Projection

/-!
# Budden's Central Conic Construction from a Diameter and Conjugate Direction

This module formalizes Subsection 4.4 of Ákos G. Horváth, *Elementary Constructions of conic
sections*, `arXiv:2310.08919v1`, under standard Lean axioms: constructing the axis vertices of a
central conic from a diameter `Q Q'`, a point `P`, and the conjugate diameter direction via a
Thales circle chord ratio, establishing that `R` lies on the Budden conic and the perpendicular
bisectors of `QR` and `Q'R` are symmetry axes, and proving the geometric mean vertex construction
`OA ^ 2 = OM * OT`.

## Main declarations

* `Papers.arxiv_2310_08919.thales_chord_ratio`: Thales circle power and right-angle identity for
  a chord `R R'` meeting `Q Q'` at `W`.
* `Papers.arxiv_2310_08919.thales_chord_ratio_and_axis`: Thales circle power identity together
  with `R ∈ buddenCentralLocus Q Q' v (-ν)` and reflection symmetry across the axes
  `AffineSubspace.perpBisector Q R` and `AffineSubspace.perpBisector Q' R`
  (`fig:buddenratioconstr`).
* `Papers.arxiv_2310_08919.central_conic_from_diameter_point_direction`: Budden's central
  conic vertex construction (`OA ^ 2 = OM * OT`, `fig:buddenconstr`), including both pairs of axis
  vertices `A, 2 • O - A` and `C, 2 • O - C` and axis reflection symmetries.

## Source correspondence

* Subsection 4.4 (`hardconicconstructions_basic.tex`, lines 208–242, `fig:buddenratioconstr`,
  `fig:buddenconstr`): `thales_chord_ratio`, `thales_chord_ratio_and_axis`, and
  `central_conic_from_diameter_point_direction`.

## Formalization notes

* Subsection 4.4 (`hardconicconstructions_basic.tex`, lines 221, 223, 227, `arXiv:2310.08919v1`):
  line 221 states the chord ratio in prose as `R'W : RW = ν`, whereas `fig:buddenratioconstr` and
  line 223 (`WR ^ 2 / (WR * WR') = ν`) use `RW / R'W = ν`; our formalization follows the figure
  and line 223, using signed `-ν` in `buddenCentralLocus Q Q' v (-ν)` to match `def:budden`'s
  negative-`ν` ellipse convention. On line 227, the displayed ratio `EO / OE` is a typographical
  slip for `OE / OQ` (matching line 229, `EM * OQ = QA * OE`), and the construction in lines
  217–242 (`fig:buddenratioconstr`, `fig:buddenconstr`) is formalized in the ellipse case shown in
  the figures (`0 < t_V < 1`, `0 < t_W < 1`, `ν > 0`).
-/

namespace Papers.arxiv_2310_08919

open scoped RealInnerProductSpace

section Helpers

private lemma inner_plane_swap (u v : Plane) : ⟪u, v⟫ = ⟪v, u⟫ :=
  real_inner_comm v u

private lemma norm_sq_of_unit {u : Plane} (hu : ‖u‖ = 1) : ⟪u, u⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq, hu, one_pow]

private lemma midpoint_plane (X Y : Plane) :
    midpoint ℝ X Y = (1 / 2 : ℝ) • X + (1 / 2 : ℝ) • Y := by
  rw [midpoint_eq_smul_add]; norm_num

private lemma lineMap_plane (P Q : Plane) (t : ℝ) :
    AffineMap.lineMap P Q t = (1 - t) • P + t • Q := by
  rw [AffineMap.lineMap_apply]; simp [vsub_eq_sub]; module

private lemma inner_frame {u n : Plane} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : ⟪u, n⟫ = 0)
    (a₁ b₁ a₂ b₂ : ℝ) : ⟪a₁ • u + b₁ • n, a₂ • u + b₂ • n⟫ = a₁ * a₂ + b₁ * b₂ := by
  rw [inner_add_left, inner_add_right, inner_add_right]
  simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    norm_sq_of_unit hu, norm_sq_of_unit hn, hun, inner_plane_swap n u]
  ring

private lemma inner_frame_u {u n : Plane} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : ⟪u, n⟫ = 0)
    (a b : ℝ) : ⟪a • u + b • n, u⟫ = a := by
  have h := inner_frame hu hn hun a b 1 0; simpa using h

private lemma inner_frame_n {u n : Plane} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : ⟪u, n⟫ = 0)
    (a b : ℝ) : ⟪a • u + b • n, n⟫ = b := by
  have h := inner_frame hu hn hun a b 0 1; simpa using h

private lemma dist_sq_frame {O u n : Plane} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : ⟪u, n⟫ = 0)
    (x₁ y₁ x₂ y₂ : ℝ) :
    dist (O + x₁ • u + y₁ • n) (O + x₂ • u + y₂ • n) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq]
  have hdiff : (O + x₁ • u + y₁ • n) - (O + x₂ • u + y₂ • n) =
      (x₁ - x₂) • u + (y₁ - y₂) • n := by module
  rw [hdiff, inner_frame hu hn hun]; ring

private lemma thales_inner_eq_zero {O G F' : Plane}
    (hF' : F' ∈ EuclideanGeometry.Sphere.ofDiameter O G) : ⟪F' - O, F' - G⟫ = 0 := by
  set S := EuclideanGeometry.Sphere.ofDiameter O G
  have hdiam := EuclideanGeometry.Sphere.isDiameter_ofDiameter O G
  have hrO : ‖O - S.center‖ = S.radius :=
    EuclideanGeometry.norm_vsub_center_eq_radius hdiam.left_mem
  have hrF' : ‖F' - S.center‖ = S.radius := EuclideanGeometry.norm_vsub_center_eq_radius hF'
  have hOG : O - S.center = -(G - S.center) := by
    rw [← hdiam.midpoint_eq_center, midpoint_plane]; module
  have h1 : F' - O = (F' - S.center) - (O - S.center) := by abel
  have h2 : F' - G = (F' - S.center) + (O - S.center) := by rw [hOG]; abel
  rw [h1, h2, inner_sub_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, inner_plane_swap (O - S.center) (F' - S.center), hrF', hrO]
  ring

private lemma plane_orthonormal_decomp {ex ey : Plane}
    (hex : ‖ex‖ = 1) (hey : ‖ey‖ = 1) (hexy : ⟪ex, ey⟫ = 0) (O X : Plane) :
    X = O + ⟪X - O, ex⟫ • ex + ⟪X - O, ey⟫ • ey := by
  have hli : LinearIndependent ℝ ![ex, ey] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hsum : c 0 • ex + c 1 • ey = 0 := by simpa [Fin.sum_univ_two] using hc
    have h0 : c 0 = 0 := by
      have hinner := congrArg (fun z ↦ ⟪z, ex⟫) hsum
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left,
        norm_sq_of_unit hex, mul_one, inner_plane_swap ey ex, hexy, mul_zero, add_zero] at hinner
      exact hinner
    have h1 : c 1 = 0 := by
      have hinner := congrArg (fun z ↦ ⟪z, ey⟫) hsum
      simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, inner_zero_left,
        norm_sq_of_unit hey, mul_one, hexy, mul_zero, zero_add] at hinner
      exact hinner
    intro i; fin_cases i <;> assumption
  have hspan : Submodule.span ℝ (Set.range ![ex, ey]) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]
  set z : Plane := (X - O) - (⟪X - O, ex⟫ • ex + ⟪X - O, ey⟫ • ey)
  have hzx : ⟪z, ex⟫ = 0 := by
    simp only [z, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      norm_sq_of_unit hex, mul_one, inner_plane_swap ey ex, hexy, mul_zero, add_zero, sub_self]
  have hzy : ⟪z, ey⟫ = 0 := by
    simp only [z, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      norm_sq_of_unit hey, mul_one, hexy, mul_zero, zero_add, sub_self]
  have hz_orth : ∀ y ∈ Submodule.span ℝ (Set.range ![ex, ey]), ⟪z, y⟫ = 0 := by
    intro y hy
    refine Submodule.span_induction ?_ (by simp)
      (fun a b _ _ ha hb ↦ by rw [inner_add_right, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [inner_smul_right, ha, mul_zero]) hy
    rintro _ ⟨i, rfl⟩; fin_cases i <;> assumption
  have hz0 : z = 0 := inner_self_eq_zero.mp (hz_orth z (hspan ▸ Submodule.mem_top))
  have hXO : X - O = ⟪X - O, ex⟫ • ex + ⟪X - O, ey⟫ • ey := sub_eq_zero.mp hz0
  calc X = O + (X - O) := by abel
    _ = O + (⟪X - O, ex⟫ • ex + ⟪X - O, ey⟫ • ey) := congrArg (O + ·) hXO
    _ = O + ⟪X - O, ex⟫ • ex + ⟪X - O, ey⟫ • ey := by rw [add_assoc]

private lemma starProjection_eq_zero_of_mem_orthogonal {K : Submodule ℝ Plane}
    {w : Plane} (hw : w ∈ Kᗮ) : K.starProjection w = 0 := by
  rw [Submodule.mem_orthogonal] at hw
  have h1 : ⟪K.starProjection w, K.starProjection w⟫ = 0 := by
    have hinner := K.starProjection_inner_eq_zero w (K.starProjection w)
      (K.starProjection_apply_mem w)
    have hw0 := hw (K.starProjection w) (K.starProjection_apply_mem w)
    rw [inner_sub_left, inner_plane_swap] at hinner
    linarith
  exact inner_self_eq_zero.mp h1

private lemma reflectAcross_perpBisector_frame
    {p₁ p₂ p₀ u n : Plane} {c : ℝ} [Nonempty (AffineSubspace.perpBisector p₁ p₂)]
    (hp₀ : p₀ ∈ AffineSubspace.perpBisector p₁ p₂)
    (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) (hun : ⟪u, n⟫ = 0)
    (hc : c ≠ 0) (hp₁₂ : p₂ - p₁ = c • n) (X : Plane) :
    reflectAcross (AffineSubspace.perpBisector p₁ p₂) X =
      p₀ + ⟪X - p₀, u⟫ • u + (-⟪X - p₀, n⟫) • n := by
  let l := AffineSubspace.perpBisector p₁ p₂
  set x := ⟪X - p₀, u⟫
  set y := ⟪X - p₀, n⟫
  have hX : X = p₀ + x • u + y • n := plane_orthonormal_decomp hu hn hun p₀ X
  have hx_mem : x • u ∈ l.direction := by
    rw [AffineSubspace.direction_perpBisector, Submodule.mem_orthogonal]
    intro w hw
    rcases Submodule.mem_span_singleton.mp hw with ⟨r, rfl⟩
    rw [vsub_eq_sub, hp₁₂, inner_smul_left, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, inner_plane_swap n u, hun, mul_zero, mul_zero, mul_zero]
  have hy_mem : y • n ∈ l.directionᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rw [AffineSubspace.direction_perpBisector, Submodule.mem_orthogonal] at hw
    have hw0 : ⟪p₂ -ᵥ p₁, w⟫ = 0 := hw (p₂ -ᵥ p₁) (Submodule.mem_span_singleton_self _)
    rw [vsub_eq_sub, hp₁₂, inner_smul_left, RCLike.conj_to_real, mul_eq_zero] at hw0
    rcases hw0 with hc0 | hnw
    · exact absurd hc0 hc
    · rw [inner_smul_right, inner_plane_swap w n, hnw, mul_zero]
  have hproj : affineProj l X = p₀ + x • u := by
    rw [affineProj_eq_of_mem hp₀]
    have hsub : X - p₀ = x • u + y • n := by rw [hX]; module
    rw [hsub, map_add, Submodule.starProjection_eq_self_iff.mpr hx_mem,
      starProjection_eq_zero_of_mem_orthogonal hy_mem, add_zero]
  rw [reflectAcross_apply, hproj, hX]; module

private lemma budden_locus_iff_frame {O ex ey Q Q' v : Plane}
    (hex : ‖ex‖ = 1) (hey : ‖ey‖ = 1) (hexy : ⟪ex, ey⟫ = 0)
    {m n lam c_w ν : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hlam_gt : -1 < lam) (hlam_lt : lam < 1)
    (hcw : c_w ≠ 0)
    (hQ : Q = O + m • ex + n • ey)
    (hQ' : Q' = O + (-m) • ex + (-n) • ey)
    (hWR_v : ((lam - 1) * m) • ex + ((lam + 1) * n) • ey = c_w • v)
    (hν_coord :
      ν = ((1 - lam) ^ 2 * m ^ 2 + (1 + lam) ^ 2 * n ^ 2) /
        ((1 - lam ^ 2) * (m ^ 2 + n ^ 2)))
    (X : Plane) :
    X ∈ buddenCentralLocus Q Q' v (-ν) ↔
      ((1 + lam) / (2 * m ^ 2)) * ⟪X - O, ex⟫ ^ 2 +
        ((1 - lam) / (2 * n ^ 2)) * ⟪X - O, ey⟫ ^ 2 = 1 := by
  rw [mem_buddenCentralLocus_iff]
  set x_e := ⟪X - O, ex⟫
  set y_e := ⟪X - O, ey⟫
  set S := (1 - lam) ^ 2 * m ^ 2 + (1 + lam) ^ 2 * n ^ 2
  have h1ml2 : 1 - lam ^ 2 ≠ 0 := by
    have : 1 - lam ^ 2 = (1 - lam) * (1 + lam) := by ring
    rw [this]; exact mul_ne_zero (by linarith) (by linarith)
  have hS_pos : 0 < S := by
    dsimp [S]
    have h1 : 0 < (1 - lam) ^ 2 * m ^ 2 := mul_pos (sq_pos_of_pos (by linarith)) (sq_pos_of_pos hm)
    have h2 : 0 ≤ (1 + lam) ^ 2 * n ^ 2 := by positivity
    linarith
  have hcwv_sq : c_w ^ 2 * ‖v‖ ^ 2 = S := by
    have hnorm_sq : ‖c_w • v‖ ^ 2 = c_w ^ 2 * ‖v‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [← hnorm_sq, ← hWR_v, ← real_inner_self_eq_norm_sq, inner_frame hex hey hexy]
    dsimp [S]; ring
  have hQQ'_sq : dist Q Q' ^ 2 = 4 * (m ^ 2 + n ^ 2) := by
    rw [hQ, hQ', dist_sq_frame hex hey hexy]; ring
  have hmn_ne : m ^ 2 + n ^ 2 ≠ 0 := by positivity
  constructor
  · rintro ⟨x, y, hX, heq⟩
    set x_c := 1 - 2 * x
    set t := y / c_w
    have hyv : y • v = t • (((lam - 1) * m) • ex + ((lam + 1) * n) • ey) := by
      rw [hWR_v, smul_smul, div_mul_cancel₀ _ hcw]
    have hlm : AffineMap.lineMap Q Q' x = O + (x_c * m) • ex + (x_c * n) • ey := by
      rw [lineMap_plane, hQ, hQ']; dsimp [x_c]; module
    have hXO : X - O = (m * (x_c + (lam - 1) * t)) • ex + (n * (x_c + (lam + 1) * t)) • ey := by
      rw [hX, hlm, hyv]; module
    have hxe_eq : x_e = m * (x_c + (lam - 1) * t) := by
      dsimp [x_e]; rw [hXO, inner_frame_u hex hey hexy]
    have hye_eq : y_e = n * (x_c + (lam + 1) * t) := by
      dsimp [y_e]; rw [hXO, inner_frame_n hex hey hexy]
    have hyt_sq : y ^ 2 * ‖v‖ ^ 2 = t ^ 2 * S := by
      calc y ^ 2 * ‖v‖ ^ 2 = t ^ 2 * (c_w ^ 2 * ‖v‖ ^ 2) := by
            dsimp [t]; field_simp [hcw]
        _ = t ^ 2 * S := by rw [hcwv_sq]
    have hx_id : -x * (1 - x) = (x_c ^ 2 - 1) / 4 := by dsimp [x_c]; ring
    have hS_eq : t ^ 2 * S = S * (1 - x_c ^ 2) / (1 - lam ^ 2) := by
      rw [← hyt_sq, heq, hx_id, hQQ'_sq, hν_coord]
      dsimp [S]; field_simp [h1ml2, hmn_ne]; ring
    have hxt_eq : x_c ^ 2 + (1 - lam ^ 2) * t ^ 2 = 1 := by
      have hmul : (t ^ 2 * S) * (1 - lam ^ 2) = S * (1 - x_c ^ 2) := by
        rw [hS_eq, div_mul_cancel₀ _ h1ml2]
      have hsub : S * (x_c ^ 2 + (1 - lam ^ 2) * t ^ 2 - 1) = 0 := by linarith
      rcases mul_eq_zero.mp hsub with hS0 | h0
      · exact absurd hS0 hS_pos.ne'
      · linarith
    have hid : ((1 + lam) / (2 * m ^ 2)) * (m * (x_c + (lam - 1) * t)) ^ 2 +
        ((1 - lam) / (2 * n ^ 2)) * (n * (x_c + (lam + 1) * t)) ^ 2 =
        x_c ^ 2 + (1 - lam ^ 2) * t ^ 2 := by
      field_simp [hm.ne', hn.ne']; ring
    rw [hxe_eq, hye_eq, hid, hxt_eq]
  · intro heq
    set t := (y_e / n - x_e / m) / 2
    set x_c := ((1 + lam) * (x_e / m) + (1 - lam) * (y_e / n)) / 2
    refine ⟨(1 - x_c) / 2, t * c_w, ?_, ?_⟩
    · have hx_m : m * (x_c + (lam - 1) * t) = x_e := by
        dsimp [x_c, t]; field_simp [hm.ne', hn.ne']; ring
      have hy_n : n * (x_c + (lam + 1) * t) = y_e := by
        dsimp [x_c, t]; field_simp [hm.ne', hn.ne']; ring
      have hX_dec : X = O + x_e • ex + y_e • ey := plane_orthonormal_decomp hex hey hexy O X
      have hlm : AffineMap.lineMap Q Q' ((1 - x_c) / 2) =
          O + (x_c * m) • ex + (x_c * n) • ey := by
        rw [lineMap_plane, hQ, hQ']; module
      have hyv : (t * c_w) • v = t • (((lam - 1) * m) • ex + ((lam + 1) * n) • ey) := by
        rw [mul_smul, hWR_v]
      rw [hlm, hyv]
      calc X = O + x_e • ex + y_e • ey := hX_dec
        _ = O + (m * (x_c + (lam - 1) * t)) • ex + (n * (x_c + (lam + 1) * t)) • ey := by
            rw [hx_m, hy_n]
        _ = O + (x_c * m) • ex + (x_c * n) • ey +
              t • (((lam - 1) * m) • ex + ((lam + 1) * n) • ey) := by module
    · have hid : x_c ^ 2 + (1 - lam ^ 2) * t ^ 2 =
          ((1 + lam) / (2 * m ^ 2)) * x_e ^ 2 + ((1 - lam) / (2 * n ^ 2)) * y_e ^ 2 := by
        dsimp [x_c, t]; field_simp [hm.ne', hn.ne']; ring
      have hxt_eq : x_c ^ 2 + (1 - lam ^ 2) * t ^ 2 = 1 := by rw [hid, heq]
      have hyt_sq : (t * c_w) ^ 2 * ‖v‖ ^ 2 = t ^ 2 * S := by
        calc (t * c_w) ^ 2 * ‖v‖ ^ 2 = t ^ 2 * (c_w ^ 2 * ‖v‖ ^ 2) := by ring
          _ = t ^ 2 * S := by rw [hcwv_sq]
      have hx_id : -((1 - x_c) / 2) * (1 - (1 - x_c) / 2) * dist Q Q' ^ 2 =
          -(1 - x_c ^ 2) * (m ^ 2 + n ^ 2) := by
        rw [hQQ'_sq]; ring
      have h1xc : 1 - x_c ^ 2 = (1 - lam ^ 2) * t ^ 2 := by linarith
      rw [hyt_sq, mul_assoc (-ν), hx_id, h1xc, hν_coord]
      dsimp [S]; field_simp [h1ml2, hmn_ne]

private lemma budden_conic_axes_from_frame {O ex ey Q Q' R v : Plane}
    (hex : ‖ex‖ = 1) (hey : ‖ey‖ = 1) (hexy : ⟪ex, ey⟫ = 0)
    {m n lam c_w ν : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hlam_gt : -1 < lam) (hlam_lt : lam < 1)
    (hcw : c_w ≠ 0)
    (hQ : Q = O + m • ex + n • ey)
    (hQ' : Q' = O + (-m) • ex + (-n) • ey)
    (hR : R = O + m • ex + (-n) • ey)
    (hWR_v : ((lam - 1) * m) • ex + ((lam + 1) * n) • ey = c_w • v)
    (hν_coord :
      ν = ((1 - lam) ^ 2 * m ^ 2 + (1 + lam) ^ 2 * n ^ 2) /
        ((1 - lam ^ 2) * (m ^ 2 + n ^ 2)))
    (hO_QR : O ∈ AffineSubspace.perpBisector Q R)
    (hO_Q'R : O ∈ AffineSubspace.perpBisector Q' R) :
    R ∈ buddenCentralLocus Q Q' v (-ν) ∧
    (∀ X : Plane,
      have : Nonempty (AffineSubspace.perpBisector Q R) :=
        ⟨⟨midpoint ℝ Q R, AffineSubspace.midpoint_mem_perpBisector Q R⟩⟩
      reflectAcross (AffineSubspace.perpBisector Q R) X ∈ buddenCentralLocus Q Q' v (-ν) ↔
        X ∈ buddenCentralLocus Q Q' v (-ν)) ∧
    (∀ X : Plane,
      have : Nonempty (AffineSubspace.perpBisector Q' R) :=
        ⟨⟨midpoint ℝ Q' R, AffineSubspace.midpoint_mem_perpBisector Q' R⟩⟩
      reflectAcross (AffineSubspace.perpBisector Q' R) X ∈ buddenCentralLocus Q Q' v (-ν) ↔
        X ∈ buddenCentralLocus Q Q' v (-ν)) := by
  have hiff := budden_locus_iff_frame hex hey hexy hm hn hlam_gt hlam_lt hcw hQ hQ' hWR_v hν_coord
  refine ⟨?_, ?_, ?_⟩
  · rw [hiff R]
    have hRx : ⟪R - O, ex⟫ = m := by
      rw [hR, show O + m • ex + (-n) • ey - O = m • ex + (-n) • ey by module,
        inner_frame_u hex hey hexy]
    have hRy : ⟪R - O, ey⟫ = -n := by
      rw [hR, show O + m • ex + (-n) • ey - O = m • ex + (-n) • ey by module,
        inner_frame_n hex hey hexy]
    rw [hRx, hRy]; field_simp [hm.ne', hn.ne']; ring
  · intro X
    have : Nonempty (AffineSubspace.perpBisector Q R) :=
      ⟨⟨midpoint ℝ Q R, AffineSubspace.midpoint_mem_perpBisector Q R⟩⟩
    have hRQ : R - Q = (-2 * n) • ey := by rw [hR, hQ]; module
    have hrefl := reflectAcross_perpBisector_frame hO_QR hex hey hexy
      (by linarith : -2 * n ≠ 0) hRQ X
    change reflectAcross (AffineSubspace.perpBisector Q R) X ∈ buddenCentralLocus Q Q' v (-ν) ↔
      X ∈ buddenCentralLocus Q Q' v (-ν)
    rw [hiff (reflectAcross (AffineSubspace.perpBisector Q R) X), hiff X, hrefl]
    have hrx : ⟪O + ⟪X - O, ex⟫ • ex + (-⟪X - O, ey⟫) • ey - O, ex⟫ = ⟪X - O, ex⟫ := by
      rw [show O + ⟪X - O, ex⟫ • ex + (-⟪X - O, ey⟫) • ey - O =
          ⟪X - O, ex⟫ • ex + (-⟪X - O, ey⟫) • ey by module, inner_frame_u hex hey hexy]
    have hry : ⟪O + ⟪X - O, ex⟫ • ex + (-⟪X - O, ey⟫) • ey - O, ey⟫ = -⟪X - O, ey⟫ := by
      rw [show O + ⟪X - O, ex⟫ • ex + (-⟪X - O, ey⟫) • ey - O =
          ⟪X - O, ex⟫ • ex + (-⟪X - O, ey⟫) • ey by module, inner_frame_n hex hey hexy]
    rw [hrx, hry, neg_sq]
  · intro X
    have : Nonempty (AffineSubspace.perpBisector Q' R) :=
      ⟨⟨midpoint ℝ Q' R, AffineSubspace.midpoint_mem_perpBisector Q' R⟩⟩
    have hRQ' : R - Q' = (2 * m) • ex := by rw [hR, hQ']; module
    have heyx : ⟪ey, ex⟫ = 0 := by rw [inner_plane_swap]; exact hexy
    have hrefl := reflectAcross_perpBisector_frame hO_Q'R hey hex heyx
      (by linarith : 2 * m ≠ 0) hRQ' X
    change reflectAcross (AffineSubspace.perpBisector Q' R) X ∈ buddenCentralLocus Q Q' v (-ν) ↔
      X ∈ buddenCentralLocus Q Q' v (-ν)
    rw [hiff (reflectAcross (AffineSubspace.perpBisector Q' R) X), hiff X, hrefl]
    have hrx : ⟪O + ⟪X - O, ey⟫ • ey + (-⟪X - O, ex⟫) • ex - O, ex⟫ = -⟪X - O, ex⟫ := by
      rw [show O + ⟪X - O, ey⟫ • ey + (-⟪X - O, ex⟫) • ex - O =
          (-⟪X - O, ex⟫) • ex + ⟪X - O, ey⟫ • ey by module, inner_frame_u hex hey hexy]
    have hry : ⟪O + ⟪X - O, ey⟫ • ey + (-⟪X - O, ex⟫) • ex - O, ey⟫ = ⟪X - O, ey⟫ := by
      rw [show O + ⟪X - O, ey⟫ • ey + (-⟪X - O, ex⟫) • ex - O =
          (-⟪X - O, ex⟫) • ex + ⟪X - O, ey⟫ • ey by module, inner_frame_n hex hey hexy]
    rw [hrx, hry, neg_sq]



private lemma budden_coord_identities {O ex ey v M Q Q' A E K L : Plane}
    (hex : ‖ex‖ = 1) (hey : ‖ey‖ = 1) (hexy : ⟪ex, ey⟫ = 0)
    {m n lam ax c_w ν : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hlam_gt : -1 < lam) (hlam_lt : lam < 1)
    (hax : 0 < ax) (hax_sq : ax ^ 2 = 2 * m ^ 2 / (1 + lam))
    (hM : M = O + m • ex)
    (hQ : Q = O + m • ex + n • ey)
    (hQ' : Q' = O + (-m) • ex + (-n) • ey)
    (hA : A = O + ax • ex)
    (hE : E = O + (m ^ 2 / ax) • ex + (m * n / ax) • ey)
    (hK : K = O + (ax + ((m - ax) / ((lam - 1) * m)) * ((lam - 1) * m)) • ex +
      (((m - ax) / ((lam - 1) * m)) * ((lam + 1) * n)) • ey)
    (hL : L = O + (ax + (-1 / (1 + lam)) * ((lam - 1) * m)) • ex +
      ((-1 / (1 + lam)) * ((lam + 1) * n)) • ey)
    (hWR_v : ((lam - 1) * m) • ex + ((lam + 1) * n) • ey = c_w • v)
    (hν_coord :
      ν = ((1 - lam) ^ 2 * m ^ 2 + (1 + lam) ^ 2 * n ^ 2) /
        ((1 - lam ^ 2) * (m ^ 2 + n ^ 2))) :
    E - M = (dist O M / dist O A) • (Q - A) ∧
    dist E K * dist E L = dist E A ^ 2 ∧
    dist A E ^ 2 / (dist E Q * dist E Q') = ν ∧
    A ∈ buddenCentralLocus Q Q' v (-ν) := by
  have h1l : 1 + lam ≠ 0 := by linarith
  have hax_sq' : ax ^ 2 * (1 + lam) = 2 * m ^ 2 := by
    rw [hax_sq, div_mul_cancel₀ _ h1l]
  have hOM_val : dist O M = m := by
    rw [dist_comm, hM, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hex,
      mul_one, abs_of_pos hm]
  have hOA_val : dist O A = ax := by
    rw [dist_comm, hA, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hex,
      mul_one, abs_of_pos hax]
  have hax_gt_m : m < ax := by
    have h1l_lt : 1 + lam < 2 := by linarith
    have : m ^ 2 < ax ^ 2 := by
      rw [hax_sq, lt_div_iff₀ (by linarith)]; nlinarith only [h1l_lt, sq_pos_of_pos hm]
    nlinarith only [this, hm, hax]
  have hE_param : E = O + (ax + (ax / (2 * m)) * ((lam - 1) * m)) • ex +
      ((ax / (2 * m)) * ((lam + 1) * n)) • ey := by
    rw [hE]
    have h1 : m ^ 2 / ax = ax + (ax / (2 * m)) * ((lam - 1) * m) := by
      have hmul : (m ^ 2 / ax) * (2 * ax * (1 + lam)) =
          (ax + (ax / (2 * m)) * ((lam - 1) * m)) * (2 * ax * (1 + lam)) := by
        field_simp [hm.ne', hax.ne', h1l]; nlinarith only [hax_sq']
      exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hax.ne') h1l) hmul
    have h2 : m * n / ax = (ax / (2 * m)) * ((lam + 1) * n) := by
      have hmul : (m * n / ax) * (2 * m * ax) =
          ((ax / (2 * m)) * ((lam + 1) * n)) * (2 * m * ax) := by
        field_simp [hm.ne', hax.ne']; nlinarith only [hax_sq']
      exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hm.ne') hax.ne') hmul
    rw [h1, h2]
  have h_em_qa : E - M = (dist O M / dist O A) • (Q - A) := by
    rw [hOM_val, hOA_val, hE, hM, hQ, hA]
    have h1 : m ^ 2 / ax - m = (m / ax) * (m - ax) := by field_simp [hax.ne']
    have h2 : m * n / ax = (m / ax) * n := by field_simp [hax.ne']
    calc O + (m ^ 2 / ax) • ex + (m * n / ax) • ey - (O + m • ex) =
          (m ^ 2 / ax - m) • ex + (m * n / ax) • ey := by module
      _ = (m / ax) • (O + m • ex + n • ey - (O + ax • ex)) := by rw [h1, h2]; module
  have h_ek_el : dist E K * dist E L = dist E A ^ 2 := by
    set w := ((lam - 1) * m) • ex + ((lam + 1) * n) • ey
    set τE := ax / (2 * m)
    set τK := (m - ax) / ((lam - 1) * m)
    set τL := -1 / (1 + lam)
    have hdist_param : ∀ (Z : Plane) (τ : ℝ),
        Z = O + (ax + τ * ((lam - 1) * m)) • ex + (τ * ((lam + 1) * n)) • ey →
        dist E Z = |τE - τ| * ‖w‖ := by
      intro Z τ hZ
      have hdiff : E - Z = (τE - τ) • w := by rw [hE_param, hZ]; dsimp [τE, w]; module
      rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs]
    have hτE_pos : 0 < τE := by dsimp [τE]; positivity
    have hτK_lt : τK < τE := by
      dsimp [τE, τK]
      have hrewrite : (m - ax) / ((lam - 1) * m) = (ax - m) / ((1 - lam) * m) := by
        field_simp [(by linarith : lam - 1 ≠ 0), (by linarith : 1 - lam ≠ 0), hm.ne']; ring
      rw [hrewrite, div_lt_div_iff₀ (mul_pos (by linarith) hm) (by positivity)]
      have h1l_lt : 1 + lam < 2 := by linarith
      have : (1 + lam) * ax < 2 * m := by
        have hsq : ((1 + lam) * ax) ^ 2 < (2 * m) ^ 2 := by
          calc ((1 + lam) * ax) ^ 2 = (1 + lam) ^ 2 * (2 * m ^ 2 / (1 + lam)) := by
                rw [mul_pow, hax_sq]
            _ = 2 * (1 + lam) * m ^ 2 := by field_simp [h1l]
            _ < (2 * m) ^ 2 := by nlinarith only [h1l_lt, sq_pos_of_pos hm]
        nlinarith only [hsq, mul_pos (by linarith : 0 < 1 + lam) hax, hm]
      nlinarith only [this, hm]
    have hτL_neg : τL < 0 := by dsimp [τL]; exact div_neg_of_neg_of_pos (by norm_num) (by linarith)
    rw [hdist_param K τK hK, hdist_param L τL hL,
      hdist_param A 0 (by rw [hA]; module), sub_zero, abs_of_pos (sub_pos.mpr hτK_lt),
      abs_of_pos (sub_pos.mpr (lt_trans hτL_neg hτE_pos)), abs_of_pos hτE_pos]
    have hτ_id : (τE - τK) * (τE - τL) = τE ^ 2 := by
      dsimp [τE, τK, τL]
      field_simp [hm.ne', (by linarith : lam - 1 ≠ 0), h1l]
      nlinarith only [hax_sq']
    calc (τE - τK) * ‖w‖ * ((τE - τL) * ‖w‖) =
          ((τE - τK) * (τE - τL)) * ‖w‖ ^ 2 := by ring
      _ = (τE * ‖w‖) ^ 2 := by rw [hτ_id]; ring
  have h1mu : 1 - (m / ax) ^ 2 = (1 - lam) / 2 := by
    field_simp [hax.ne']; nlinarith only [hax_sq']
  have hAE_sq : dist A E ^ 2 =
      (1 / (2 * (1 + lam))) * ((1 - lam) ^ 2 * m ^ 2 + (1 + lam) ^ 2 * n ^ 2) := by
    have hA0 : A = O + ax • ex + (0 : ℝ) • ey := by rw [hA]; module
    rw [hA0, hE, dist_sq_frame hex hey hexy]
    have hdiff_x : ax - m ^ 2 / ax = ax * (1 - lam) / 2 := by
      field_simp [hax.ne']; nlinarith only [hax_sq']
    rw [hdiff_x, zero_sub, neg_sq]
    have h1 : (ax * (1 - lam) / 2) ^ 2 + (m * n / ax) ^ 2 =
        ax ^ 2 * ((1 - lam) ^ 2 / 4) + m ^ 2 * n ^ 2 / ax ^ 2 := by ring
    rw [h1, hax_sq]
    field_simp [hm.ne', h1l]; ring
  have hEQ_prod : dist E Q * dist E Q' = ((1 - lam) / 2) * (m ^ 2 + n ^ 2) := by
    have hEQ_val : dist E Q = (1 - m / ax) * Real.sqrt (m ^ 2 + n ^ 2) := by
      have hsq : dist E Q ^ 2 = ((1 - m / ax) * Real.sqrt (m ^ 2 + n ^ 2)) ^ 2 := by
        rw [hE, hQ, dist_sq_frame hex hey hexy, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hax.ne']; ring
      have hnonneg : 0 ≤ 1 - m / ax := sub_nonneg.mpr ((div_le_one hax).mpr hax_gt_m.le)
      exact (sq_eq_sq₀ dist_nonneg (mul_nonneg hnonneg (Real.sqrt_nonneg _))).mp hsq
    have hEQ'_val : dist E Q' = (1 + m / ax) * Real.sqrt (m ^ 2 + n ^ 2) := by
      have hsq : dist E Q' ^ 2 = ((1 + m / ax) * Real.sqrt (m ^ 2 + n ^ 2)) ^ 2 := by
        rw [hE, hQ', dist_sq_frame hex hey hexy, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hax.ne']; ring
      exact (sq_eq_sq₀ dist_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))).mp hsq
    rw [hEQ_val, hEQ'_val]
    have hsq : Real.sqrt (m ^ 2 + n ^ 2) * Real.sqrt (m ^ 2 + n ^ 2) = m ^ 2 + n ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    calc (1 - m / ax) * Real.sqrt (m ^ 2 + n ^ 2) * ((1 + m / ax) * Real.sqrt (m ^ 2 + n ^ 2)) =
          (1 - (m / ax) ^ 2) * (Real.sqrt (m ^ 2 + n ^ 2) * Real.sqrt (m ^ 2 + n ^ 2)) := by ring
      _ = ((1 - lam) / 2) * (m ^ 2 + n ^ 2) := by rw [hsq, h1mu]
  have hAE_ratio : dist A E ^ 2 / (dist E Q * dist E Q') = ν := by
    rw [hAE_sq, hEQ_prod, hν_coord]
    have h1m : 1 - lam ^ 2 = (1 - lam) * (1 + lam) := by ring
    rw [h1m]
    field_simp [h1l, (by linarith : 1 - lam ≠ 0), (by positivity : m ^ 2 + n ^ 2 ≠ 0)]
  refine ⟨h_em_qa, h_ek_el, hAE_ratio, ?_⟩
  rw [mem_buddenCentralLocus_iff]
  refine ⟨(1 - m / ax) / 2, -(ax / (2 * m) * c_w), ?_, ?_⟩
  · have hE_lm : E = AffineMap.lineMap Q Q' ((1 - m / ax) / 2) := by
      rw [hE, lineMap_plane, hQ, hQ']
      have h1 : 1 - 2 * ((1 - m / ax) / 2) = m / ax := by ring
      calc O + (m ^ 2 / ax) • ex + (m * n / ax) • ey =
            O + ((1 - 2 * ((1 - m / ax) / 2)) * m) • ex +
              ((1 - 2 * ((1 - m / ax) / 2)) * n) • ey := by rw [h1]; ring_nf
        _ = (1 - (1 - m / ax) / 2) • (O + m • ex + n • ey) +
              ((1 - m / ax) / 2) • (O + (-m) • ex + (-n) • ey) := by module
    have hAE_vec : A - E = (-(ax / (2 * m) * c_w)) • v := by
      have h1 : A - E = (-(ax / (2 * m))) • (((lam - 1) * m) • ex + ((lam + 1) * n) • ey) := by
        rw [hA, hE_param]; module
      rw [h1, hWR_v, smul_smul, neg_mul]
    rw [← hE_lm]; calc A = E + (A - E) := by abel
      _ = E + (-(ax / (2 * m) * c_w)) • v := by rw [hAE_vec]
  · have hy_norm : (-(ax / (2 * m) * c_w)) ^ 2 * ‖v‖ ^ 2 = dist A E ^ 2 := by
      have hAE_vec : A - E = (-(ax / (2 * m) * c_w)) • v := by
        have h1 : A - E = (-(ax / (2 * m))) • (((lam - 1) * m) • ex + ((lam + 1) * n) • ey) := by
          rw [hA, hE_param]; module
        rw [h1, hWR_v, smul_smul, neg_mul]
      rw [dist_eq_norm, hAE_vec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hQQ'_sq : dist Q Q' ^ 2 = 4 * (m ^ 2 + n ^ 2) := by
      rw [hQ, hQ', dist_sq_frame hex hey hexy]; ring
    have hx_prod : (-((1 - m / ax) / 2) * (1 - (1 - m / ax) / 2)) * dist Q Q' ^ 2 =
        -(dist E Q * dist E Q') := by
      rw [hEQ_prod, hQQ'_sq]
      calc (-((1 - m / ax) / 2) * (1 - (1 - m / ax) / 2)) * (4 * (m ^ 2 + n ^ 2)) =
            -(1 - (m / ax) ^ 2) * (m ^ 2 + n ^ 2) := by ring
        _ = -((1 - lam) / 2 * (m ^ 2 + n ^ 2)) := by rw [h1mu]; ring
    have hprod_ne : dist E Q * dist E Q' ≠ 0 := by rw [hEQ_prod]; positivity
    rw [hy_norm, mul_assoc (-ν), hx_prod, neg_mul_neg, ← hAE_ratio, div_mul_cancel₀ _ hprod_ne]

private lemma budden_vertices_from_frame {O ex ey Q Q' R A v : Plane}
    (hex : ‖ex‖ = 1) (hey : ‖ey‖ = 1) (hexy : ⟪ex, ey⟫ = 0)
    {m n lam ax c_w ν : ℝ}
    (hm : 0 < m) (hn : 0 < n) (hlam_gt : -1 < lam) (hlam_lt : lam < 1)
    (hcw : c_w ≠ 0) (hax_sq : ax ^ 2 = 2 * m ^ 2 / (1 + lam))
    (hQ : Q = O + m • ex + n • ey)
    (hQ' : Q' = O + (-m) • ex + (-n) • ey)
    (hR : R = O + m • ex + (-n) • ey)
    (hA : A = O + ax • ex)
    (hWR_v : ((lam - 1) * m) • ex + ((lam + 1) * n) • ey = c_w • v)
    (hν_coord :
      ν = ((1 - lam) ^ 2 * m ^ 2 + (1 + lam) ^ 2 * n ^ 2) /
        ((1 - lam ^ 2) * (m ^ 2 + n ^ 2))) :
    A ∈ AffineSubspace.perpBisector Q R ∧
    2 • O - A ∈ AffineSubspace.perpBisector Q R ∧
    2 • O - A ∈ buddenCentralLocus Q Q' v (-ν) ∧
    (∃ C : Plane,
      C ≠ O ∧
      C ∈ AffineSubspace.perpBisector Q' R ∧
      C ∈ buddenCentralLocus Q Q' v (-ν) ∧
      2 • O - C ∈ AffineSubspace.perpBisector Q' R ∧
      2 • O - C ∈ buddenCentralLocus Q Q' v (-ν)) := by
  have hiff := budden_locus_iff_frame hex hey hexy hm hn hlam_gt hlam_lt hcw hQ hQ' hWR_v hν_coord
  have hA_bis : A ∈ AffineSubspace.perpBisector Q R := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    have hA0 : A = O + ax • ex + (0 : ℝ) • ey := by rw [hA]; module
    have hsq : dist A Q ^ 2 = dist A R ^ 2 := by
      rw [hA0, hQ, hR, dist_sq_frame hex hey hexy, dist_sq_frame hex hey hexy]; ring
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hA'_eq : 2 • O - A = O + (-ax) • ex + (0 : ℝ) • ey := by rw [hA]; module
  have hA'_bis : 2 • O - A ∈ AffineSubspace.perpBisector Q R := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    have hsq : dist (2 • O - A) Q ^ 2 = dist (2 • O - A) R ^ 2 := by
      rw [hA'_eq, hQ, hR, dist_sq_frame hex hey hexy, dist_sq_frame hex hey hexy]; ring
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hA'_mem : 2 • O - A ∈ buddenCentralLocus Q Q' v (-ν) := by
    rw [hiff (2 • O - A)]
    have hAx : ⟪2 • O - A - O, ex⟫ = -ax := by
      rw [hA'_eq, show O + (-ax) • ex + (0 : ℝ) • ey - O = (-ax) • ex + (0 : ℝ) • ey by module,
        inner_frame_u hex hey hexy]
    have hAy : ⟪2 • O - A - O, ey⟫ = 0 := by
      rw [hA'_eq, show O + (-ax) • ex + (0 : ℝ) • ey - O = (-ax) • ex + (0 : ℝ) • ey by module,
        inner_frame_n hex hey hexy]
    rw [hAx, hAy, neg_sq, hax_sq]
    field_simp [hm.ne', (by linarith : 1 + lam ≠ 0)]; ring
  let by_val := Real.sqrt (2 * n ^ 2 / (1 - lam))
  have hby_pos : 0 < by_val :=
    Real.sqrt_pos.mpr (div_pos (mul_pos two_pos (sq_pos_of_pos hn)) (by linarith))
  have hby_sq : by_val ^ 2 = 2 * n ^ 2 / (1 - lam) :=
    Real.sq_sqrt (div_nonneg (by positivity) (by linarith))
  let C := O + (0 : ℝ) • ex + by_val • ey
  have hC_ne : C ≠ O := by
    intro h0
    have h1 : by_val • ey = 0 := by
      have : C - O = 0 := sub_eq_zero.mpr h0
      simpa [C] using this
    rcases smul_eq_zero.mp h1 with hby0 | hey0
    · exact hby_pos.ne' hby0
    · have : (1 : ℝ) = 0 := by rw [← hey, hey0, norm_zero]
      norm_num at this
  have hC_bis : C ∈ AffineSubspace.perpBisector Q' R := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    have hsq : dist C Q' ^ 2 = dist C R ^ 2 := by
      rw [hQ', hR, dist_sq_frame hex hey hexy, dist_sq_frame hex hey hexy]; ring
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hC_mem : C ∈ buddenCentralLocus Q Q' v (-ν) := by
    rw [hiff C]
    have hCx : ⟪C - O, ex⟫ = 0 := by
      rw [show C - O = (0 : ℝ) • ex + by_val • ey by dsimp [C]; module,
        inner_frame_u hex hey hexy]
    have hCy : ⟪C - O, ey⟫ = by_val := by
      rw [show C - O = (0 : ℝ) • ex + by_val • ey by dsimp [C]; module,
        inner_frame_n hex hey hexy]
    rw [hCx, hCy, hby_sq]
    field_simp [hn.ne', (by linarith : 1 - lam ≠ 0)]; ring
  have hC'_eq : 2 • O - C = O + (0 : ℝ) • ex + (-by_val) • ey := by
    dsimp [C]; module
  have hC'_bis : 2 • O - C ∈ AffineSubspace.perpBisector Q' R := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    have hsq : dist (2 • O - C) Q' ^ 2 = dist (2 • O - C) R ^ 2 := by
      rw [hC'_eq, hQ', hR, dist_sq_frame hex hey hexy, dist_sq_frame hex hey hexy]; ring
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp hsq
  have hC'_mem : 2 • O - C ∈ buddenCentralLocus Q Q' v (-ν) := by
    rw [hiff (2 • O - C)]
    have hCx : ⟪2 • O - C - O, ex⟫ = 0 := by
      rw [hC'_eq, show O + (0 : ℝ) • ex + (-by_val) • ey - O =
          (0 : ℝ) • ex + (-by_val) • ey by module, inner_frame_u hex hey hexy]
    have hCy : ⟪2 • O - C - O, ey⟫ = -by_val := by
      rw [hC'_eq, show O + (0 : ℝ) • ex + (-by_val) • ey - O =
          (0 : ℝ) • ex + (-by_val) • ey by module, inner_frame_n hex hey hexy]
    rw [hCx, hCy, neg_sq, hby_sq]
    field_simp [hn.ne', (by linarith : 1 - lam ≠ 0)]; ring
  exact ⟨hA_bis, hA'_bis, hA'_mem, C, hC_ne, hC_bis, hC_mem, hC'_bis, hC'_mem⟩

private lemma thales_chord_ratio_raw
    {O Q Q' R R' W : Plane} {ν : ℝ}
    (hO : O = midpoint ℝ Q Q')
    (hR : R ∈ EuclideanGeometry.Sphere.ofDiameter Q Q')
    (hR' : R' ∈ EuclideanGeometry.Sphere.ofDiameter Q Q')
    (hW_QQ' : W ∈ lineThrough Q Q')
    (hW_RR' : W ∈ lineThrough R R')
    (hratio : dist R W / dist R' W = ν)
    (hν : 0 < ν) :
    dist R W ^ 2 / (dist W Q * dist W Q') = ν ∧
    ⟪Q - R, Q' - R⟫ = 0 ∧
    O ∈ AffineSubspace.perpBisector Q R ∧
    O ∈ AffineSubspace.perpBisector Q' R := by
  let S_T := EuclideanGeometry.Sphere.ofDiameter Q Q'
  have hdiam := EuclideanGeometry.Sphere.isDiameter_ofDiameter Q Q'
  have hcenter : S_T.center = O := hdiam.midpoint_eq_center.symm.trans hO.symm
  have hpow1 : dist W Q * dist W Q' = |S_T.power W| :=
    EuclideanGeometry.Sphere.mul_dist_eq_abs_power
      (by rwa [lineThrough_def] at hW_QQ') hdiam.left_mem hdiam.right_mem
  have hpow2 : dist W R * dist W R' = |S_T.power W| :=
    EuclideanGeometry.Sphere.mul_dist_eq_abs_power
      (by rwa [lineThrough_def] at hW_RR') hR hR'
  have hdist_eq : dist W Q * dist W Q' = dist R W * dist R' W := by
    rw [hpow1, ← hpow2, dist_comm W R, dist_comm W R']
  have hdRW_ne : dist R W ≠ 0 := fun h0 ↦ by rw [h0, zero_div] at hratio; linarith
  have hratio_budden : dist R W ^ 2 / (dist W Q * dist W Q') = ν := by
    rw [hdist_eq, sq, mul_div_mul_left _ _ hdRW_ne, hratio]
  have horth : ⟪Q - R, Q' - R⟫ = 0 := by
    have h1 := thales_inner_eq_zero hR
    have hQR : Q - R = -(R - Q) := by abel
    have hQ'R : Q' - R = -(R - Q') := by abel
    rw [hQR, hQ'R, inner_neg_left, inner_neg_right, neg_neg, h1]
  have hO_bis_QR : O ∈ AffineSubspace.perpBisector Q R := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq, ← hcenter, dist_comm,
      dist_comm S_T.center R]
    exact EuclideanGeometry.dist_center_eq_dist_center_of_mem_sphere hdiam.left_mem hR
  have hO_bis_Q'R : O ∈ AffineSubspace.perpBisector Q' R := by
    rw [AffineSubspace.mem_perpBisector_iff_dist_eq, ← hcenter, dist_comm,
      dist_comm S_T.center R]
    exact EuclideanGeometry.dist_center_eq_dist_center_of_mem_sphere hdiam.right_mem hR
  exact ⟨hratio_budden, horth, hO_bis_QR, hO_bis_Q'R⟩

private lemma thales_chord_frame
    {O Q Q' v R R' W : Plane} {t_W ν : ℝ}
    (hO : O = midpoint ℝ Q Q')
    (hv_not_QQ' : v ∉ (lineThrough Q Q').direction)
    (hR : R ∈ EuclideanGeometry.Sphere.ofDiameter Q Q')
    (hR' : R' ∈ EuclideanGeometry.Sphere.ofDiameter Q Q')
    (hRR'_ne : R ≠ R') (hRR'_dir : R' - R ∈ ℝ ∙ v)
    (hW : W = AffineMap.lineMap Q Q' t_W) (htW0 : 0 < t_W) (htW1 : t_W < 1)
    (hW_RR' : W ∈ lineThrough R R')
    (hratio : dist R W / dist R' W = ν)
    (hν_pos : 0 < ν) :
    ∃ (ex ey : Plane) (m n lam c_w : ℝ),
      ‖ex‖ = 1 ∧ ‖ey‖ = 1 ∧ ⟪ex, ey⟫ = 0 ∧
      0 < m ∧ 0 < n ∧ -1 < lam ∧ lam < 1 ∧ c_w ≠ 0 ∧
      midpoint ℝ Q R = O + m • ex ∧
      Q = O + m • ex + n • ey ∧
      Q' = O + (-m) • ex + (-n) • ey ∧
      R = O + m • ex + (-n) • ey ∧
      W = O + (lam * m) • ex + (lam * n) • ey ∧
      W - R = ((lam - 1) * m) • ex + ((lam + 1) * n) • ey ∧
      ((lam - 1) * m) • ex + ((lam + 1) * n) • ey = c_w • v ∧
      ν = ((1 - lam) ^ 2 * m ^ 2 + (1 + lam) ^ 2 * n ^ 2) /
        ((1 - lam ^ 2) * (m ^ 2 + n ^ 2)) ∧
      dist R W ^ 2 / (dist W Q * dist W Q') = ν ∧
      ⟪Q - R, Q' - R⟫ = 0 ∧
      O ∈ AffineSubspace.perpBisector Q R ∧
      O ∈ AffineSubspace.perpBisector Q' R := by
  have hW_QQ' : W ∈ lineThrough Q Q' := mem_lineThrough_iff.mpr ⟨t_W, hW⟩
  obtain ⟨hratio_budden, horth_QR, hO_bis_QR, hO_bis_Q'R⟩ :=
    thales_chord_ratio_raw hO hR hR' hW_QQ' hW_RR' hratio hν_pos
  let M := midpoint ℝ Q R
  have hW_not_S : W ∉ EuclideanGeometry.Sphere.ofDiameter Q Q' := by
    intro hW_mem
    have hdiam := EuclideanGeometry.Sphere.isDiameter_ofDiameter Q Q'
    have hd_prod : dist W Q * dist W Q' = 0 :=
      EuclideanGeometry.Sphere.mul_dist_eq_zero_of_mem_sphere
        (by rwa [lineThrough_def] at hW_QQ') hdiam.left_mem hdiam.right_mem hW_mem
    rw [hd_prod, div_zero] at hratio_budden; exact hν_pos.ne' hratio_budden.symm
  have hQR_ne : Q ≠ R := by
    intro h; apply hv_not_QQ'
    have hWR_ne : W ≠ R := fun hWR ↦ hW_not_S (hWR ▸ hR)
    rcases mem_lineThrough_iff.mp hW_RR' with ⟨s_r, hs_r⟩
    have hsr_ne : s_r ≠ 0 := fun hs0 ↦ hWR_ne (by rw [hs_r, hs0, AffineMap.lineMap_apply_zero])
    rcases Submodule.mem_span_singleton.mp hRR'_dir with ⟨c_v, hc_v⟩
    have hcv_ne : c_v ≠ 0 := fun h0 ↦ hRR'_ne (by
      have h0' : R' - R = 0 := by rw [← hc_v, h0, zero_smul]
      exact (sub_eq_zero.mp h0').symm)
    have hWR_in : W -ᵥ R ∈ (lineThrough Q Q').direction :=
      AffineSubspace.vsub_mem_direction hW_QQ' (h ▸ left_mem_lineThrough Q Q')
    have h1 : (s_r * c_v) • v = W -ᵥ R := by
      rw [mul_smul, hc_v, hs_r, lineMap_plane]; simp [vsub_eq_sub]; module
    have h3 := Submodule.smul_mem (lineThrough Q Q').direction (s_r * c_v)⁻¹ (h1 ▸ hWR_in)
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hsr_ne hcv_ne), one_smul] at h3
  have hQ'R_ne : Q' ≠ R := by
    intro h; apply hv_not_QQ'
    have hWR_ne : W ≠ R := fun hWR ↦ hW_not_S (hWR ▸ hR)
    rcases mem_lineThrough_iff.mp hW_RR' with ⟨s_r, hs_r⟩
    have hsr_ne : s_r ≠ 0 := fun hs0 ↦ hWR_ne (by rw [hs_r, hs0, AffineMap.lineMap_apply_zero])
    rcases Submodule.mem_span_singleton.mp hRR'_dir with ⟨c_v, hc_v⟩
    have hcv_ne : c_v ≠ 0 := fun h0 ↦ hRR'_ne (by
      have h0' : R' - R = 0 := by rw [← hc_v, h0, zero_smul]
      exact (sub_eq_zero.mp h0').symm)
    have hWR_in : W -ᵥ R ∈ (lineThrough Q Q').direction :=
      AffineSubspace.vsub_mem_direction hW_QQ' (h ▸ right_mem_lineThrough Q Q')
    have h1 : (s_r * c_v) • v = W -ᵥ R := by
      rw [mul_smul, hc_v, hs_r, lineMap_plane]; simp [vsub_eq_sub]; module
    have h3 := Submodule.smul_mem (lineThrough Q Q').direction (s_r * c_v)⁻¹ (h1 ▸ hWR_in)
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hsr_ne hcv_ne), one_smul] at h3
  have hMO : M - O = (1 / 2 : ℝ) • (R - Q') := by
    dsimp [M]; rw [hO, midpoint_plane, midpoint_plane]; module
  have hQM : Q - M = (1 / 2 : ℝ) • (Q - R) := by
    dsimp [M]; rw [midpoint_plane]; module
  let m := ‖R - Q'‖ / 2
  let n := ‖Q - R‖ / 2
  have hRQ'_ne : R - Q' ≠ 0 := sub_ne_zero.mpr hQ'R_ne.symm
  have hQR_sub_ne : Q - R ≠ 0 := sub_ne_zero.mpr hQR_ne
  have hm_pos : 0 < m := div_pos (norm_pos_iff.mpr hRQ'_ne) two_pos
  have hn_pos : 0 < n := div_pos (norm_pos_iff.mpr hQR_sub_ne) two_pos
  let ex := ‖R - Q'‖⁻¹ • (R - Q')
  let ey := ‖Q - R‖⁻¹ • (Q - R)
  have hex : ‖ex‖ = 1 := norm_smul_inv_norm hRQ'_ne
  have hey : ‖ey‖ = 1 := norm_smul_inv_norm hQR_sub_ne
  have hexy : ⟪ex, ey⟫ = 0 := by
    dsimp [ex, ey]
    have h1 : ⟪R - Q', Q - R⟫ = 0 := by
      have hRQ' : R - Q' = -(Q' - R) := by abel
      rw [hRQ', inner_neg_left, inner_plane_swap, horth_QR, neg_zero]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, h1, mul_zero]
  have hM_coord : M = O + m • ex := by
    have : M = O + (M - O) := by abel
    rw [this, hMO]; dsimp [m, ex]; rw [smul_smul]
    have hc : ‖R - Q'‖ / 2 * ‖R - Q'‖⁻¹ = 1 / 2 := by
      field_simp [norm_ne_zero_iff.mpr hRQ'_ne]
    rw [hc]
  have hQ_coord : Q = O + m • ex + n • ey := by
    have h1 : Q = M + (Q - M) := by abel
    rw [h1, hQM, hM_coord]; dsimp [n, ey]
    have hc : (‖Q - R‖ / 2) • ‖Q - R‖⁻¹ • (Q - R) = (1 / 2 : ℝ) • (Q - R) := by
      rw [smul_smul, show ‖Q - R‖ / 2 * ‖Q - R‖⁻¹ = 1 / 2 by
        field_simp [norm_ne_zero_iff.mpr hQR_sub_ne]]
    rw [hc]
  have hQ'_coord : Q' = O + (-m) • ex + (-n) • ey := by
    have hmid : O = (1 / 2 : ℝ) • Q + (1 / 2 : ℝ) • Q' := hO.trans (midpoint_plane Q Q')
    rw [hQ_coord] at hmid
    have : Q' - (O + (-m) • ex + (-n) • ey) =
        (2 : ℝ) • (((1 / 2 : ℝ) • (O + m • ex + n • ey) + (1 / 2 : ℝ) • Q') - O) := by module
    rw [← hmid, sub_self, smul_zero] at this; exact sub_eq_zero.mp this
  have hR_coord : R = O + m • ex + (-n) • ey := by
    have hmid : M = (1 / 2 : ℝ) • Q + (1 / 2 : ℝ) • R := midpoint_plane Q R
    rw [hM_coord, hQ_coord] at hmid
    have : R - (O + m • ex + (-n) • ey) =
        (2 : ℝ) • (((1 / 2 : ℝ) • (O + m • ex + n • ey) + (1 / 2 : ℝ) • R) - (O + m • ex)) := by
      module
    rw [← hmid, sub_self, smul_zero] at this; exact sub_eq_zero.mp this
  let lam := 1 - 2 * t_W
  have hlam_gt : -1 < lam := by dsimp [lam]; linarith
  have hlam_lt : lam < 1 := by dsimp [lam]; linarith
  have hW_coord : W = O + (lam * m) • ex + (lam * n) • ey := by
    rw [hW, lineMap_plane, hQ_coord, hQ'_coord]; dsimp [lam]; module
  have hWR_ne : W ≠ R := fun h ↦ by rw [h, dist_self, zero_div] at hratio; linarith
  have hRW_dir : W - R ∈ ℝ ∙ v := by
    rcases mem_lineThrough_iff.mp hW_RR' with ⟨s_r, hs_r⟩
    rcases Submodule.mem_span_singleton.mp hRR'_dir with ⟨c_v, hc_v⟩
    refine Submodule.mem_span_singleton.mpr ⟨s_r * c_v, ?_⟩
    rw [hs_r, lineMap_plane, mul_smul, hc_v]; module
  have hWR_vec : W - R = ((lam - 1) * m) • ex + ((lam + 1) * n) • ey := by
    rw [hW_coord, hR_coord]; module
  have hν_coord :
      ν = ((1 - lam) ^ 2 * m ^ 2 + (1 + lam) ^ 2 * n ^ 2) /
        ((1 - lam ^ 2) * (m ^ 2 + n ^ 2)) := by
    have hRW_sq : dist R W ^ 2 = (1 - lam) ^ 2 * m ^ 2 + (1 + lam) ^ 2 * n ^ 2 := by
      rw [hR_coord, hW_coord, dist_sq_frame hex hey hexy]; ring
    have hWQ_val : dist W Q = (1 - lam) * Real.sqrt (m ^ 2 + n ^ 2) := by
      have hsq : dist W Q ^ 2 = ((1 - lam) * Real.sqrt (m ^ 2 + n ^ 2)) ^ 2 := by
        rw [hW_coord, hQ_coord, dist_sq_frame hex hey hexy, mul_pow, Real.sq_sqrt (by positivity)]
        ring
      exact (sq_eq_sq₀ dist_nonneg
        (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).mp hsq
    have hWQ'_val : dist W Q' = (1 + lam) * Real.sqrt (m ^ 2 + n ^ 2) := by
      have hsq : dist W Q' ^ 2 = ((1 + lam) * Real.sqrt (m ^ 2 + n ^ 2)) ^ 2 := by
        rw [hW_coord, hQ'_coord, dist_sq_frame hex hey hexy, mul_pow, Real.sq_sqrt (by positivity)]
        ring
      exact (sq_eq_sq₀ dist_nonneg
        (mul_nonneg (by linarith) (Real.sqrt_nonneg _))).mp hsq
    rw [← hratio_budden, hRW_sq, hWQ_val, hWQ'_val]
    have hsq : Real.sqrt (m ^ 2 + n ^ 2) * Real.sqrt (m ^ 2 + n ^ 2) = m ^ 2 + n ^ 2 :=
      Real.mul_self_sqrt (by positivity)
    calc ((1 - lam) ^ 2 * m ^ 2 + (1 + lam) ^ 2 * n ^ 2) /
          ((1 - lam) * Real.sqrt (m ^ 2 + n ^ 2) * ((1 + lam) * Real.sqrt (m ^ 2 + n ^ 2))) =
          ((1 - lam) ^ 2 * m ^ 2 + (1 + lam) ^ 2 * n ^ 2) /
          ((1 - lam ^ 2) * (Real.sqrt (m ^ 2 + n ^ 2) * Real.sqrt (m ^ 2 + n ^ 2))) := by ring
      _ = ((1 - lam) ^ 2 * m ^ 2 + (1 + lam) ^ 2 * n ^ 2) /
          ((1 - lam ^ 2) * (m ^ 2 + n ^ 2)) := by rw [hsq]
  rcases Submodule.mem_span_singleton.mp hRW_dir with ⟨c_w, hc_w⟩
  have hcw_ne : c_w ≠ 0 := fun h0 ↦ hWR_ne (sub_eq_zero.mp (by rw [← hc_w, h0, zero_smul]))
  have hWR_v : ((lam - 1) * m) • ex + ((lam + 1) * n) • ey = c_w • v :=
    hWR_vec.symm.trans hc_w.symm
  exact ⟨ex, ey, m, n, lam, c_w, hex, hey, hexy, hm_pos, hn_pos, hlam_gt, hlam_lt, hcw_ne,
    hM_coord, hQ_coord, hQ'_coord, hR_coord, hW_coord, hWR_vec, hWR_v, hν_coord,
    hratio_budden, horth_QR, hO_bis_QR, hO_bis_Q'R⟩

end Helpers

public section

/-! ### Subsection 4.4: Central conic from a diameter, a point, and conjugate diameter direction -/

/-- **Subsection 4.4, Thales chord ratio lemma (`fig:buddenratioconstr`)**:
On the Thales circle `S_T = EuclideanGeometry.Sphere.ofDiameter Q Q'` with center
`O = midpoint ℝ Q Q'`, if a chord `R R'` meets the diameter line `lineThrough Q Q'` at `W` with
`dist R W / dist R' W = ν`, then `dist R W ^ 2 / (dist W Q * dist W Q') = ν`,
`⟪Q - R, Q' - R⟫ = 0`, and the perpendicular bisectors `AffineSubspace.perpBisector Q R` and
`AffineSubspace.perpBisector Q' R` pass through `O`. -/
theorem thales_chord_ratio
    {O Q Q' R R' W : Plane} {ν : ℝ}
    (hO : O = midpoint ℝ Q Q')
    (hR : R ∈ EuclideanGeometry.Sphere.ofDiameter Q Q')
    (hR' : R' ∈ EuclideanGeometry.Sphere.ofDiameter Q Q')
    (hW_QQ' : W ∈ lineThrough Q Q')
    (hW_RR' : W ∈ lineThrough R R')
    (hratio : dist R W / dist R' W = ν)
    (hν : 0 < ν) :
    dist R W ^ 2 / (dist W Q * dist W Q') = ν ∧
    ⟪Q - R, Q' - R⟫ = 0 ∧
    O ∈ AffineSubspace.perpBisector Q R ∧
    O ∈ AffineSubspace.perpBisector Q' R :=
  thales_chord_ratio_raw hO hR hR' hW_QQ' hW_RR' hratio hν

/-- **Subsection 4.4, Step 1 (`fig:buddenratioconstr`)**:
On the Thales circle `EuclideanGeometry.Sphere.ofDiameter Q Q'` with center
`O = midpoint ℝ Q Q'`, if a chord `R R'` parallel to `v` meets the interior of segment `Q Q'` at
`W = AffineMap.lineMap Q Q' t_W` (`0 < t_W < 1`) with `dist R W / dist R' W = ν`, then
`dist R W ^ 2 / (dist W Q * dist W Q') = ν`, `⟪Q - R, Q' - R⟫ = 0`, both perpendicular bisectors
`AffineSubspace.perpBisector Q R` and `AffineSubspace.perpBisector Q' R` pass through `O`,
`R ∈ buddenCentralLocus Q Q' v (-ν)`, and orthogonal reflection across either perpendicular bisector
leaves `buddenCentralLocus Q Q' v (-ν)` invariant. -/
theorem thales_chord_ratio_and_axis
    {O Q Q' v R R' W : Plane} {t_W ν : ℝ}
    (hO : O = midpoint ℝ Q Q')
    (hv_not_QQ' : v ∉ (lineThrough Q Q').direction)
    (hR : R ∈ EuclideanGeometry.Sphere.ofDiameter Q Q')
    (hR' : R' ∈ EuclideanGeometry.Sphere.ofDiameter Q Q')
    (hRR'_ne : R ≠ R') (hRR'_dir : R' - R ∈ ℝ ∙ v)
    (hW : W = AffineMap.lineMap Q Q' t_W) (htW0 : 0 < t_W) (htW1 : t_W < 1)
    (hW_RR' : W ∈ lineThrough R R')
    (hratio : dist R W / dist R' W = ν)
    (hν : 0 < ν) :
    dist R W ^ 2 / (dist W Q * dist W Q') = ν ∧
    ⟪Q - R, Q' - R⟫ = 0 ∧
    O ∈ AffineSubspace.perpBisector Q R ∧
    O ∈ AffineSubspace.perpBisector Q' R ∧
    R ∈ buddenCentralLocus Q Q' v (-ν) ∧
    (∀ X : Plane,
      have : Nonempty (AffineSubspace.perpBisector Q R) :=
        ⟨⟨midpoint ℝ Q R, AffineSubspace.midpoint_mem_perpBisector Q R⟩⟩
      reflectAcross (AffineSubspace.perpBisector Q R) X ∈ buddenCentralLocus Q Q' v (-ν) ↔
        X ∈ buddenCentralLocus Q Q' v (-ν)) ∧
    (∀ X : Plane,
      have : Nonempty (AffineSubspace.perpBisector Q' R) :=
        ⟨⟨midpoint ℝ Q' R, AffineSubspace.midpoint_mem_perpBisector Q' R⟩⟩
      reflectAcross (AffineSubspace.perpBisector Q' R) X ∈ buddenCentralLocus Q Q' v (-ν) ↔
        X ∈ buddenCentralLocus Q Q' v (-ν)) := by
  obtain ⟨ex, ey, m, n, lam, c_w, hex, hey, hexy, hm, hn, hlam_gt, hlam_lt, hcw,
    _, hQ, hQ', hR_c, _, _, hWR_v, hν_c, hratio_b, horth, hO_QR, hO_Q'R⟩ :=
    thales_chord_frame hO hv_not_QQ' hR hR' hRR'_ne hRR'_dir hW htW0 htW1 hW_RR' hratio hν
  obtain ⟨hR_mem, hrefl_QR, hrefl_Q'R⟩ :=
    budden_conic_axes_from_frame hex hey hexy hm hn hlam_gt hlam_lt hcw hQ hQ' hR_c
      hWR_v hν_c hO_QR hO_Q'R
  exact ⟨hratio_b, horth, hO_QR, hO_Q'R, hR_mem, hrefl_QR, hrefl_Q'R⟩

/-- **Subsection 4.4, Step 2 (`fig:buddenconstr`)**:
Budden's construction of the axis vertices of a central conic from diameter endpoints `Q, Q'`,
center `O = midpoint ℝ Q Q'`, point `P = V + y_P • v`, and conjugate direction `v`:
using the Thales chord `R R'` parallel to `v` meeting `lineThrough Q Q'` at `W` with ratio `ν`,
let `ℓ_axis = AffineSubspace.perpBisector Q R`, `M = midpoint ℝ Q R`, and `T` be the intersection
of `ℓ_axis` with `parallelLineThrough (lineThrough P V) Q`. For the point `A` on the ray from `O`
through `M` satisfying `dist O A ^ 2 = dist O M * dist O T`, and `E, K, L` on
`parallelLineThrough (lineThrough P V) A` meeting `lineThrough Q Q'`, `lineThrough Q R`, and
`lineThrough Q' R`, the similarity relations `EM ∥ QA`, `dist E K * dist E L = dist E A ^ 2`, and
`dist A E ^ 2 / (dist E Q * dist E Q') = ν` hold, both `A` and its opposite `2 • O - A` lie on
`ℓ_axis ∩ buddenCentralLocus Q Q' v (-ν)`, `R ∈ buddenCentralLocus Q Q' v (-ν)`, both
`AffineSubspace.perpBisector Q R` and `AffineSubspace.perpBisector Q' R` are symmetry axes of
`buddenCentralLocus Q Q' v (-ν)`, and the conjugate axis `AffineSubspace.perpBisector Q' R`
likewise meets `buddenCentralLocus Q Q' v (-ν)` in an opposite pair of vertices `C, 2 • O - C`. -/
theorem central_conic_from_diameter_point_direction
    {O Q Q' P V v R R' W T A E K L : Plane} {t_V y_P t_W ν : ℝ}
    (hO : O = midpoint ℝ Q Q') (hQQ' : Q ≠ Q')
    (hV : V = AffineMap.lineMap Q Q' t_V) (htV0 : 0 < t_V) (htV1 : t_V < 1)
    (hv_ne : v ≠ 0) (hv_not_QQ' : v ∉ (lineThrough Q Q').direction)
    (hyP : y_P ≠ 0) (hP : P = V + y_P • v)
    (hν_def : ν = dist P V ^ 2 / (dist Q V * dist Q' V))
    (hR : R ∈ EuclideanGeometry.Sphere.ofDiameter Q Q')
    (hR' : R' ∈ EuclideanGeometry.Sphere.ofDiameter Q Q')
    (hRR'_ne : R ≠ R') (hRR'_dir : R' - R ∈ ℝ ∙ v)
    (hW : W = AffineMap.lineMap Q Q' t_W) (htW0 : 0 < t_W) (htW1 : t_W < 1)
    (hW_RR' : W ∈ lineThrough R R')
    (hratio : dist R W / dist R' W = ν)
    (hT_axis : T ∈ AffineSubspace.perpBisector Q R)
    (hT_par : T ∈ parallelLineThrough (lineThrough P V) Q)
    (hA_ray : ∃ s_A : ℝ, 0 < s_A ∧ A = O + s_A • (midpoint ℝ Q R - O))
    (hOA_sq : dist O A ^ 2 = dist O (midpoint ℝ Q R) * dist O T)
    (hE_par : E ∈ parallelLineThrough (lineThrough P V) A)
    (hE_QQ' : E ∈ lineThrough Q Q')
    (hK_par : K ∈ parallelLineThrough (lineThrough P V) A)
    (hK_QR : K ∈ lineThrough Q R)
    (hL_par : L ∈ parallelLineThrough (lineThrough P V) A)
    (hL_Q'R : L ∈ lineThrough Q' R) :
    let M := midpoint ℝ Q R
    E - M = (dist O M / dist O A) • (Q - A) ∧
    dist E K * dist E L = dist E A ^ 2 ∧
    dist A E ^ 2 / (dist E Q * dist E Q') = ν ∧
    R ∈ buddenCentralLocus Q Q' v (-ν) ∧
    A ∈ AffineSubspace.perpBisector Q R ∧
    A ∈ buddenCentralLocus Q Q' v (-ν) ∧
    2 • O - A ∈ AffineSubspace.perpBisector Q R ∧
    2 • O - A ∈ buddenCentralLocus Q Q' v (-ν) ∧
    (∀ X : Plane,
      have : Nonempty (AffineSubspace.perpBisector Q R) :=
        ⟨⟨midpoint ℝ Q R, AffineSubspace.midpoint_mem_perpBisector Q R⟩⟩
      reflectAcross (AffineSubspace.perpBisector Q R) X ∈ buddenCentralLocus Q Q' v (-ν) ↔
        X ∈ buddenCentralLocus Q Q' v (-ν)) ∧
    (∀ X : Plane,
      have : Nonempty (AffineSubspace.perpBisector Q' R) :=
        ⟨⟨midpoint ℝ Q' R, AffineSubspace.midpoint_mem_perpBisector Q' R⟩⟩
      reflectAcross (AffineSubspace.perpBisector Q' R) X ∈ buddenCentralLocus Q Q' v (-ν) ↔
        X ∈ buddenCentralLocus Q Q' v (-ν)) ∧
    (∃ C : Plane,
      C ≠ O ∧
      C ∈ AffineSubspace.perpBisector Q' R ∧
      C ∈ buddenCentralLocus Q Q' v (-ν) ∧
      2 • O - C ∈ AffineSubspace.perpBisector Q' R ∧
      2 • O - C ∈ buddenCentralLocus Q Q' v (-ν)) := by
  have hPV_ne : P ≠ V := by
    intro h; rw [hP, add_eq_left] at h
    rcases smul_eq_zero.mp h with rfl | hv0
    · exact hyP rfl
    · exact hv_ne hv0
  have hPV_dir : (lineThrough P V).direction = ℝ ∙ v := by
    rw [lineThrough_def, direction_affineSpan, vectorSpan_pair]
    have hPV : P -ᵥ V = y_P • v := by rw [hP]; simp [vsub_eq_sub]
    rw [hPV, Submodule.span_singleton_smul_eq (IsUnit.mk0 y_P hyP)]
  have hν_pos : 0 < ν := by
    rw [hν_def]
    have hd1 : 0 < dist Q V := dist_pos.mpr (by
      intro h; rw [hV, lineMap_plane] at h
      have h0 : t_V • (Q' - Q) = 0 := by
        convert sub_eq_zero.mpr h.symm using 1; module
      rcases smul_eq_zero.mp h0 with rfl | h1
      · exact htV0.ne' rfl
      · exact hQQ' (sub_eq_zero.mp h1).symm)
    have hd2 : 0 < dist Q' V := dist_pos.mpr (by
      intro h; rw [hV, lineMap_plane] at h
      have h0 : (1 - t_V) • (Q' - Q) = 0 := by
        convert sub_eq_zero.mpr h using 1; module
      rcases smul_eq_zero.mp h0 with h1 | h1
      · linarith
      · exact hQQ' (sub_eq_zero.mp h1).symm)
    exact div_pos (sq_pos_of_pos (dist_pos.mpr hPV_ne)) (mul_pos hd1 hd2)
  obtain ⟨ex, ey, m, n, lam, c_w, hex, hey, hexy, hm_pos, hn_pos, hlam_gt, hlam_lt, hcw_ne,
    hM_coord, hQ_coord, hQ'_coord, hR_coord, _, hWR_vec, hWR_v, hν_coord,
    _, _, hO_QR, hO_Q'R⟩ :=
    thales_chord_frame hO hv_not_QQ' hR hR' hRR'_ne hRR'_dir hW htW0 htW1 hW_RR' hratio hν_pos
  let M := midpoint ℝ Q R
  have hM_coord' : M = O + m • ex := hM_coord
  have hT_coord : T = O + (2 * m / (1 + lam)) • ex := by
    have hyT : ⟪T - O, ey⟫ = 0 := by
      have h1_raw : ⟪T - M, R - Q⟫ = 0 :=
        AffineSubspace.mem_perpBisector_iff_inner_eq_zero.mp hT_axis
      have h1 : ⟪T - M, Q - R⟫ = 0 := by
        have hneg : Q - R = -(R - Q) := by abel
        rw [hneg, inner_neg_right, h1_raw, neg_zero]
      have hQR_ey : Q - R = (2 * n) • ey := by rw [hQ_coord, hR_coord]; module
      have hTM : T - M = (T - O) - m • ex := by rw [hM_coord']; abel
      have hex_ey : ⟪m • ex, (2 * n) • ey⟫ = 0 := by
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, hexy, mul_zero, mul_zero]
      rw [hTM, hQR_ey, inner_sub_left, hex_ey, sub_zero, inner_smul_right, mul_eq_zero] at h1
      rcases h1 with h2n | h0
      · linarith
      · exact h0
    rcases Submodule.mem_span_singleton.mp (hPV_dir ▸ mem_parallelLineThrough_iff.mp hT_par) with
      ⟨c_t, hc_t⟩
    have hT_eq : T = Q + (c_t / c_w) • (W - R) := by
      have h1 : T - Q = c_t • v := by simpa [vsub_eq_sub] using hc_t.symm
      have hWR_v' : W - R = c_w • v := hWR_vec.trans hWR_v
      have hv_eq : c_t • v = (c_t / c_w) • (W - R) := by
        rw [hWR_v', smul_smul, div_mul_cancel₀ _ hcw_ne]
      rw [eq_add_of_sub_eq h1, hv_eq, add_comm]
    have hy_eq : n + (c_t / c_w) * ((lam + 1) * n) = 0 := by
      have hinner := hyT
      rw [hT_eq, hQ_coord, hWR_vec] at hinner
      have hexp : O + m • ex + n • ey +
          (c_t / c_w) • (((lam - 1) * m) • ex + ((lam + 1) * n) • ey) - O =
          (m + (c_t / c_w) * ((lam - 1) * m)) • ex +
            (n + (c_t / c_w) * ((lam + 1) * n)) • ey := by module
      rw [hexp, inner_frame_n hex hey hexy] at hinner; exact hinner
    have hct_val : c_t / c_w = -1 / (1 + lam) := by
      have hfac : n * (1 + (c_t / c_w) * (1 + lam)) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with hn0 | h0
      · exact absurd hn0 hn_pos.ne'
      · field_simp [(by linarith : 1 + lam ≠ 0)] at h0 ⊢; linarith
    rw [hT_eq, hQ_coord, hWR_vec, hct_val]
    have h1l : 1 + lam ≠ 0 := by linarith
    have hx_val : m + (-1 / (1 + lam)) * ((lam - 1) * m) = 2 * m / (1 + lam) := by
      field_simp [h1l]; ring
    have hy_val : n + (-1 / (1 + lam)) * ((lam + 1) * n) = 0 := by field_simp [h1l]; ring
    calc O + m • ex + n • ey +
          (-1 / (1 + lam)) • (((lam - 1) * m) • ex + ((lam + 1) * n) • ey) =
          O + (m + (-1 / (1 + lam)) * ((lam - 1) * m)) • ex +
            (n + (-1 / (1 + lam)) * ((lam + 1) * n)) • ey := by module
      _ = O + (2 * m / (1 + lam)) • ex := by rw [hx_val, hy_val, zero_smul, add_zero]
  rcases hA_ray with ⟨s_A, hsA_pos, hA_eq⟩
  let ax := s_A * m
  have hax_pos : 0 < ax := mul_pos hsA_pos hm_pos
  have hA_coord : A = O + ax • ex := by
    have hA_eq' : A = O + s_A • (M - O) := hA_eq
    rw [hA_eq', hM_coord', add_sub_cancel_left, smul_smul]
  have hOM_val : dist O M = m := by
    rw [dist_comm, hM_coord', dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hex,
      mul_one, abs_of_pos hm_pos]
  have hOT_val : dist O T = 2 * m / (1 + lam) := by
    rw [dist_comm, hT_coord, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hex,
      mul_one, abs_of_pos (div_pos (by linarith) (by linarith))]
  have hOA_val : dist O A = ax := by
    rw [dist_comm, hA_coord, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hex,
      mul_one, abs_of_pos hax_pos]
  have hax_sq : ax ^ 2 = 2 * m ^ 2 / (1 + lam) := by
    rw [← hOA_val, hOA_sq, hOM_val, hOT_val]; ring
  have hpar_A_param : ∀ Z ∈ parallelLineThrough (lineThrough P V) A,
      ∃ τ : ℝ, Z = O + (ax + τ * ((lam - 1) * m)) • ex + (τ * ((lam + 1) * n)) • ey := by
    intro Z hZ
    rcases Submodule.mem_span_singleton.mp (hPV_dir ▸ mem_parallelLineThrough_iff.mp hZ) with
      ⟨c_z, hc_z⟩
    refine ⟨c_z / c_w, ?_⟩
    have h1 : Z - A = c_z • v := by simpa [vsub_eq_sub] using hc_z.symm
    have hWR_v' : W - R = c_w • v := hWR_vec.trans hWR_v
    have hv_eq : c_z • v = (c_z / c_w) • (W - R) := by
      rw [hWR_v', smul_smul, div_mul_cancel₀ _ hcw_ne]
    rw [eq_add_of_sub_eq h1, hA_coord, hv_eq, hWR_vec]; module
  obtain ⟨τE, hE_param⟩ := hpar_A_param E hE_par
  have hτE : τE = ax / (2 * m) := by
    rcases mem_lineThrough_iff.mp hE_QQ' with ⟨s_e, hs_e⟩
    rw [hs_e, lineMap_plane, hQ_coord, hQ'_coord] at hE_param
    have hexp : (1 - s_e) • (O + m • ex + n • ey) + s_e • (O + (-m) • ex + (-n) • ey) =
        O + ((1 - 2 * s_e) * m) • ex + ((1 - 2 * s_e) * n) • ey := by module
    rw [hexp] at hE_param
    have hdiff : ((1 - 2 * s_e) * m) • ex + ((1 - 2 * s_e) * n) • ey =
        (ax + τE * ((lam - 1) * m)) • ex + (τE * ((lam + 1) * n)) • ey := by
      have h0 := congr_arg (fun z : Plane ↦ z - O) hE_param
      have hl : O + ((1 - 2 * s_e) * m) • ex + ((1 - 2 * s_e) * n) • ey - O =
          ((1 - 2 * s_e) * m) • ex + ((1 - 2 * s_e) * n) • ey := by abel
      have hr : O + (ax + τE * ((lam - 1) * m)) • ex + (τE * ((lam + 1) * n)) • ey - O =
          (ax + τE * ((lam - 1) * m)) • ex + (τE * ((lam + 1) * n)) • ey := by abel
      rw [hl, hr] at h0; exact h0
    have hx_eq : ax + τE * ((lam - 1) * m) = (1 - 2 * s_e) * m := by
      have h1 := congr_arg (fun z : Plane ↦ ⟪z, ex⟫) hdiff
      rw [inner_frame_u hex hey hexy, inner_frame_u hex hey hexy] at h1
      exact h1.symm
    have hy_eq : τE * ((lam + 1) * n) = (1 - 2 * s_e) * n := by
      have h1 := congr_arg (fun z : Plane ↦ ⟪z, ey⟫) hdiff
      rw [inner_frame_n hex hey hexy, inner_frame_n hex hey hexy] at h1
      exact h1.symm
    have hrel : (ax - 2 * m * τE) * n = 0 := by
      have : (ax + τE * ((lam - 1) * m)) * n = (τE * ((lam + 1) * n)) * m := by
        rw [hx_eq, hy_eq]; ring
      linarith
    rcases mul_eq_zero.mp hrel with h0 | hn0
    · field_simp [hm_pos.ne']; linarith
    · exact absurd hn0 hn_pos.ne'
  obtain ⟨τK, hK_param⟩ := hpar_A_param K hK_par
  have hτK : τK = (m - ax) / ((lam - 1) * m) := by
    rcases mem_lineThrough_iff.mp hK_QR with ⟨s_k, hs_k⟩
    rw [hs_k, lineMap_plane, hQ_coord, hR_coord] at hK_param
    have hexp : (1 - s_k) • (O + m • ex + n • ey) + s_k • (O + m • ex + (-n) • ey) =
        O + m • ex + ((1 - 2 * s_k) * n) • ey := by module
    rw [hexp] at hK_param
    have hdiff : m • ex + ((1 - 2 * s_k) * n) • ey =
        (ax + τK * ((lam - 1) * m)) • ex + (τK * ((lam + 1) * n)) • ey := by
      have h0 := congr_arg (fun z : Plane ↦ z - O) hK_param
      have hl : O + m • ex + ((1 - 2 * s_k) * n) • ey - O =
          m • ex + ((1 - 2 * s_k) * n) • ey := by abel
      have hr : O + (ax + τK * ((lam - 1) * m)) • ex + (τK * ((lam + 1) * n)) • ey - O =
          (ax + τK * ((lam - 1) * m)) • ex + (τK * ((lam + 1) * n)) • ey := by abel
      rw [hl, hr] at h0; exact h0
    have hx_eq : ax + τK * ((lam - 1) * m) = m := by
      have h1 := congr_arg (fun z : Plane ↦ ⟪z, ex⟫) hdiff
      rw [inner_frame_u hex hey hexy, inner_frame_u hex hey hexy] at h1
      exact h1.symm
    have hden : (lam - 1) * m ≠ 0 := mul_ne_zero (by linarith) hm_pos.ne'
    exact eq_div_of_mul_eq hden (by linarith)
  obtain ⟨τL, hL_param⟩ := hpar_A_param L hL_par
  have hτL : τL = -1 / (1 + lam) := by
    rcases mem_lineThrough_iff.mp hL_Q'R with ⟨s_l, hs_l⟩
    rw [hs_l, lineMap_plane, hQ'_coord, hR_coord] at hL_param
    have hexp : (1 - s_l) • (O + (-m) • ex + (-n) • ey) + s_l • (O + m • ex + (-n) • ey) =
        O + ((2 * s_l - 1) * m) • ex + (-n) • ey := by module
    rw [hexp] at hL_param
    have hdiff : ((2 * s_l - 1) * m) • ex + (-n) • ey =
        (ax + τL * ((lam - 1) * m)) • ex + (τL * ((lam + 1) * n)) • ey := by
      have h0 := congr_arg (fun z : Plane ↦ z - O) hL_param
      have hl : O + ((2 * s_l - 1) * m) • ex + (-n) • ey - O =
          ((2 * s_l - 1) * m) • ex + (-n) • ey := by abel
      have hr : O + (ax + τL * ((lam - 1) * m)) • ex + (τL * ((lam + 1) * n)) • ey - O =
          (ax + τL * ((lam - 1) * m)) • ex + (τL * ((lam + 1) * n)) • ey := by abel
      rw [hl, hr] at h0; exact h0
    have hy_eq : τL * ((lam + 1) * n) = -n := by
      have h1 := congr_arg (fun z : Plane ↦ ⟪z, ey⟫) hdiff
      rw [inner_frame_n hex hey hexy, inner_frame_n hex hey hexy] at h1
      exact h1.symm
    have h1l : 1 + lam ≠ 0 := by linarith
    have hmul : τL * (1 + lam) = -1 := by
      have : (τL * (1 + lam) + 1) * n = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | hn0
      · linarith
      · exact absurd hn0 hn_pos.ne'
    exact eq_div_of_mul_eq h1l hmul
  have hax_sq' : ax ^ 2 * (1 + lam) = 2 * m ^ 2 := by
    rw [hax_sq, div_mul_cancel₀ _ (by linarith)]
  have hE_coord : E = O + (m ^ 2 / ax) • ex + (m * n / ax) • ey := by
    rw [hE_param, hτE]
    have h1 : ax + ax / (2 * m) * ((lam - 1) * m) = m ^ 2 / ax := by
      have hmul : (ax + ax / (2 * m) * ((lam - 1) * m)) * (2 * ax * (1 + lam)) =
          (m ^ 2 / ax) * (2 * ax * (1 + lam)) := by
        field_simp [hm_pos.ne', hax_pos.ne', (by linarith : 1 + lam ≠ 0)]
        nlinarith only [hax_sq']
      exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hax_pos.ne') (by linarith)) hmul
    have h2 : ax / (2 * m) * ((lam + 1) * n) = m * n / ax := by
      have hmul : (ax / (2 * m) * ((lam + 1) * n)) * (2 * m * ax) =
          (m * n / ax) * (2 * m * ax) := by
        field_simp [hm_pos.ne', hax_pos.ne']; nlinarith only [hax_sq']
      exact mul_right_cancel₀ (mul_ne_zero (mul_ne_zero two_ne_zero hm_pos.ne') hax_pos.ne') hmul
    rw [h1, h2]
  have hK_coord : K = O + (ax + ((m - ax) / ((lam - 1) * m)) * ((lam - 1) * m)) • ex +
      (((m - ax) / ((lam - 1) * m)) * ((lam + 1) * n)) • ey := by
    rw [hK_param, hτK]
  have hL_coord : L = O + (ax + (-1 / (1 + lam)) * ((lam - 1) * m)) • ex +
      ((-1 / (1 + lam)) * ((lam + 1) * n)) • ey := by
    rw [hL_param, hτL]
  obtain ⟨h_em_qa, h_ek_el, hAE_ratio, hA_mem⟩ :=
    budden_coord_identities hex hey hexy hm_pos hn_pos hlam_gt hlam_lt hax_pos hax_sq
      hM_coord hQ_coord hQ'_coord hA_coord hE_coord hK_coord hL_coord hWR_v hν_coord
  obtain ⟨hR_mem, hrefl_QR, hrefl_Q'R⟩ :=
    budden_conic_axes_from_frame hex hey hexy hm_pos hn_pos hlam_gt hlam_lt hcw_ne
      hQ_coord hQ'_coord hR_coord hWR_v hν_coord hO_QR hO_Q'R
  obtain ⟨hA_bis, hA'_bis, hA'_mem, C, hC_ne, hC_bis, hC_mem, hC'_bis, hC'_mem⟩ :=
    budden_vertices_from_frame hex hey hexy hm_pos hn_pos hlam_gt hlam_lt hcw_ne hax_sq
      hQ_coord hQ'_coord hR_coord hA_coord hWR_v hν_coord
  exact ⟨h_em_qa, h_ek_el, hAE_ratio, hR_mem, hA_bis, hA_mem, hA'_bis, hA'_mem,
    hrefl_QR, hrefl_Q'R, C, hC_ne, hC_bis, hC_mem, hC'_bis, hC'_mem⟩

/-- Concrete non-vacuity witness for `thales_chord_ratio_and_axis` on the circle of radius `25`
with diameter endpoints `Q = (25, 0)`, `Q' = (-25, 0)`, `R = (7, 24)`, and `R' = (7, -24)`. -/
theorem thales_chord_ratio_and_axis_nonvacuous :
    ∃ (O Q Q' v R R' W : Plane) (t_W ν : ℝ),
      O = midpoint ℝ Q Q' ∧
      v ∉ (lineThrough Q Q').direction ∧
      R ∈ EuclideanGeometry.Sphere.ofDiameter Q Q' ∧
      R' ∈ EuclideanGeometry.Sphere.ofDiameter Q Q' ∧
      R ≠ R' ∧ R' - R ∈ ℝ ∙ v ∧
      W = AffineMap.lineMap Q Q' t_W ∧ 0 < t_W ∧ t_W < 1 ∧
      W ∈ lineThrough R R' ∧ dist R W / dist R' W = ν ∧ 0 < ν := by
  let O : Plane := mkPlane 0 0
  let Q : Plane := mkPlane 25 0
  let Q' : Plane := mkPlane (-25) 0
  let v : Plane := mkPlane 0 1
  let R : Plane := mkPlane 7 24
  let R' : Plane := mkPlane 7 (-24)
  let W : Plane := mkPlane 7 0
  have hdist : ∀ x₁ y₁ x₂ y₂ d : ℝ, 0 ≤ d → (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = d ^ 2 →
      dist (mkPlane x₁ y₁) (mkPlane x₂ y₂) = d := fun x₁ y₁ x₂ y₂ d hd hsq ↦
    (sq_eq_sq₀ dist_nonneg hd).mp (by rw [dist_sq_plane_eq]; simpa using hsq)
  have hsph : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 25 ^ 2 →
      mkPlane x y ∈ EuclideanGeometry.Sphere.ofDiameter Q Q' := fun x y hxy ↦ by
    rw [EuclideanGeometry.Sphere.ofDiameter, EuclideanGeometry.mem_sphere]
    have hmid : midpoint ℝ Q Q' = mkPlane 0 0 := by
      rw [midpoint_plane]; ext <;> simp [Q, Q']
    have hrad : dist Q Q' / 2 = 25 := by
      rw [hdist 25 0 (-25) 0 50 (by norm_num) (by norm_num)]; norm_num
    rw [hmid, hrad]
    exact hdist x y 0 0 25 (by norm_num) (by linarith)
  refine ⟨O, Q, Q', v, R, R', W, 9 / 25, 1, ?_, ?_,
    hsph 7 24 (by norm_num), hsph 7 (-24) (by norm_num),
    fun h ↦ by have := congrArg (fun p ↦ p 1) h; norm_num [R, R'] at this,
    Submodule.mem_span_singleton.mpr ⟨-48, by ext <;> simp [R, R', v]; norm_num⟩,
    ?_, by norm_num, by norm_num, ?_, ?_, by norm_num⟩
  · rw [midpoint_plane]; ext <;> simp [O, Q, Q']
  · rw [lineThrough_def, direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have := congrArg (fun p ↦ p 1) hc; norm_num [v, Q, Q'] at this
  · rw [lineMap_plane]; ext <;> simp [W, Q, Q']; norm_num
  · rw [mem_lineThrough_iff]; refine ⟨1 / 2, ?_⟩
    rw [lineMap_plane]; ext <;> simp [W, R, R'] <;> norm_num
  · rw [hdist 7 24 7 0 24 (by norm_num) (by norm_num),
      hdist 7 (-24) 7 0 24 (by norm_num) (by norm_num)]; norm_num


/-- Concrete non-vacuity witness for `central_conic_from_diameter_point_direction` on the circle
of radius `25` with diameter endpoints `Q = (25, 0)`, `Q' = (-25, 0)`, `R = (7, 24)`, and
vertex `A = (20, 15)`. -/
theorem central_conic_from_diameter_point_direction_nonvacuous :
    ∃ (O Q Q' P V v R R' W T A E K L : Plane) (t_V y_P t_W ν : ℝ),
      O = midpoint ℝ Q Q' ∧ Q ≠ Q' ∧
      V = AffineMap.lineMap Q Q' t_V ∧ 0 < t_V ∧ t_V < 1 ∧
      v ≠ 0 ∧ v ∉ (lineThrough Q Q').direction ∧
      y_P ≠ 0 ∧ P = V + y_P • v ∧
      ν = dist P V ^ 2 / (dist Q V * dist Q' V) ∧
      R ∈ EuclideanGeometry.Sphere.ofDiameter Q Q' ∧
      R' ∈ EuclideanGeometry.Sphere.ofDiameter Q Q' ∧
      R ≠ R' ∧ R' - R ∈ ℝ ∙ v ∧
      W = AffineMap.lineMap Q Q' t_W ∧ 0 < t_W ∧ t_W < 1 ∧
      W ∈ lineThrough R R' ∧ dist R W / dist R' W = ν ∧
      T ∈ AffineSubspace.perpBisector Q R ∧
      T ∈ parallelLineThrough (lineThrough P V) Q ∧
      (∃ s_A : ℝ, 0 < s_A ∧ A = O + s_A • (midpoint ℝ Q R - O)) ∧
      dist O A ^ 2 = dist O (midpoint ℝ Q R) * dist O T ∧
      E ∈ parallelLineThrough (lineThrough P V) A ∧ E ∈ lineThrough Q Q' ∧
      K ∈ parallelLineThrough (lineThrough P V) A ∧ K ∈ lineThrough Q R ∧
      L ∈ parallelLineThrough (lineThrough P V) A ∧ L ∈ lineThrough Q' R := by
  let O : Plane := mkPlane 0 0
  let Q : Plane := mkPlane 25 0
  let Q' : Plane := mkPlane (-25) 0
  let P : Plane := mkPlane 0 25
  let V : Plane := mkPlane 0 0
  let v : Plane := mkPlane 0 1
  let R : Plane := mkPlane 7 24
  let R' : Plane := mkPlane 7 (-24)
  let W : Plane := mkPlane 7 0
  let T : Plane := mkPlane 25 (75 / 4)
  let A : Plane := mkPlane 20 15
  let E : Plane := mkPlane 20 0
  let K : Plane := mkPlane 20 (20 / 3)
  let L : Plane := mkPlane 20 (135 / 4)
  have hmem_line : ∀ x₁ y₁ x₂ y₂ x y t : ℝ,
      x = (1 - t) * x₁ + t * x₂ → y = (1 - t) * y₁ + t * y₂ →
      mkPlane x y ∈ lineThrough (mkPlane x₁ y₁) (mkPlane x₂ y₂) := by
    intro x₁ y₁ x₂ y₂ x y t hx hy
    rw [mem_lineThrough_iff]; refine ⟨t, ?_⟩
    rw [lineMap_plane]; ext <;> simp [hx, hy]
  have hmem_par : ∀ x₀ y₀ x y t : ℝ,
      x = x₀ → y = y₀ + t * (-25) →
      mkPlane x y ∈ parallelLineThrough (lineThrough P V) (mkPlane x₀ y₀) := by
    intro x₀ y₀ x y t hx hy
    rw [mem_parallelLineThrough_iff, lineThrough_def, direction_affineSpan, vectorSpan_pair,
      Submodule.mem_span_singleton]
    refine ⟨-t, ?_⟩
    rw [vsub_eq_sub, vsub_eq_sub]
    ext <;> simp [P, V, hx, hy]
  have hdist : ∀ x₁ y₁ x₂ y₂ d : ℝ, 0 ≤ d → (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = d ^ 2 →
      dist (mkPlane x₁ y₁) (mkPlane x₂ y₂) = d := fun x₁ y₁ x₂ y₂ d hd hsq ↦
    (sq_eq_sq₀ dist_nonneg hd).mp (by rw [dist_sq_plane_eq]; simpa using hsq)
  have hQQ' : Q ≠ Q' := fun h ↦ by
    have := congrArg (fun p ↦ p 0) h; norm_num [Q, Q'] at this
  have hv_ne : v ≠ 0 := fun h ↦ by
    have := congrArg (fun p ↦ p 1) h; norm_num [v] at this
  have hv_not : v ∉ (lineThrough Q Q').direction := by
    rw [lineThrough_def, direction_affineSpan, vectorSpan_pair, Submodule.mem_span_singleton]
    rintro ⟨c, hc⟩
    have := congrArg (fun p ↦ p 1) hc; norm_num [v, Q, Q'] at this
  have hRR' : R ≠ R' := fun h ↦ by
    have := congrArg (fun p ↦ p 1) h; norm_num [R, R'] at this
  have hsph : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 25 ^ 2 →
      mkPlane x y ∈ EuclideanGeometry.Sphere.ofDiameter Q Q' := fun x y hxy ↦ by
    rw [EuclideanGeometry.Sphere.ofDiameter, EuclideanGeometry.mem_sphere]
    have hmid : midpoint ℝ Q Q' = mkPlane 0 0 := by
      rw [midpoint_plane]; ext <;> simp [Q, Q']
    have hrad : dist Q Q' / 2 = 25 := by
      rw [hdist 25 0 (-25) 0 50 (by norm_num) (by norm_num)]; norm_num
    rw [hmid, hrad]
    exact hdist x y 0 0 25 (by norm_num) (by linarith)
  refine ⟨O, Q, Q', P, V, v, R, R', W, T, A, E, K, L, 1 / 2, 25, 9 / 25, 1,
    ?_, hQQ', ?_, by norm_num, by norm_num, hv_ne, hv_not, by norm_num, ?_, ?_,
    hsph 7 24 (by norm_num), hsph 7 (-24) (by norm_num), hRR',
    Submodule.mem_span_singleton.mpr ⟨-48, by ext <;> simp [R, R', v]; norm_num⟩,
    ?_, by norm_num, by norm_num,
    hmem_line 7 24 7 (-24) 7 0 (1 / 2) (by norm_num) (by norm_num), ?_,
    ?_, hmem_par 25 0 25 (75 / 4) (-3 / 4) (by norm_num) (by norm_num),
    ⟨5 / 4, by norm_num, ?_⟩, ?_,
    hmem_par 20 15 20 0 (3 / 5) (by norm_num) (by norm_num),
    hmem_line 25 0 (-25) 0 20 0 (1 / 10) (by norm_num) (by norm_num),
    hmem_par 20 15 20 (20 / 3) (1 / 3) (by norm_num) (by norm_num),
    hmem_line 25 0 7 24 20 (20 / 3) (5 / 18) (by norm_num) (by norm_num),
    hmem_par 20 15 20 (135 / 4) (-3 / 4) (by norm_num) (by norm_num),
    hmem_line (-25) 0 7 24 20 (135 / 4) (45 / 32) (by norm_num) (by norm_num)⟩
  · rw [midpoint_plane]; ext <;> simp [O, Q, Q']
  · rw [lineMap_plane]; ext <;> simp [V, Q, Q']; norm_num
  · ext <;> simp [P, V, v]
  · rw [hdist 0 25 0 0 25 (by norm_num) (by norm_num),
      hdist 25 0 0 0 25 (by norm_num) (by norm_num),
      hdist (-25) 0 0 0 25 (by norm_num) (by norm_num)]; norm_num
  · rw [lineMap_plane]; ext <;> simp [W, Q, Q']; norm_num
  · rw [hdist 7 24 7 0 24 (by norm_num) (by norm_num),
      hdist 7 (-24) 7 0 24 (by norm_num) (by norm_num)]; norm_num
  · rw [AffineSubspace.mem_perpBisector_iff_dist_eq]
    rw [hdist 25 (75 / 4) 25 0 (75 / 4) (by norm_num) (by norm_num),
      hdist 25 (75 / 4) 7 24 (75 / 4) (by norm_num) (by norm_num)]
  · rw [midpoint_plane]; ext <;> simp [A, O, Q, R] <;> norm_num
  · have hM : midpoint ℝ Q R = mkPlane 16 12 := by
      rw [midpoint_plane]; ext <;> simp [Q, R] <;> norm_num
    rw [hM, hdist 0 0 20 15 25 (by norm_num) (by norm_num),
      hdist 0 0 16 12 20 (by norm_num) (by norm_num),
      hdist 0 0 25 (75 / 4) (125 / 4) (by norm_num) (by norm_num)]; norm_num

end

end Papers.arxiv_2310_08919
