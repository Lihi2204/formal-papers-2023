module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudharshan K, Shantanu Nene, "Concyclic
   Centroids and the Anti-Fuhrmann Triangle", arXiv:2312.02024 (v1),
   https://arxiv.org/abs/2312.02024v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02024.RectangularHyperbola

/-!
# Coordinate Charts and Common Orthocenter for Section 2

Formalization of `Proposition 2.1`, `Corollary 2.1`, and `Lemma 2.1` of `arXiv:2312.02024v1`
(*Concyclic Centroids and the Anti-Fuhrmann Triangle* by Sudharshan K and Shantanu Nene),
together with unit-base coordinate formulas for the sub-orthocenters $H_A, H_B, H_C$ and the
common orthocenter $X$ of $\triangle_A, \triangle_B, \triangle_C$:

* Common orthocenter $X$ of $\triangle_A, \triangle_B, \triangle_C$ (`Proposition 2.1`:
  `orthocenterTriangles_common_orthocenter`,
  `orthocenterTriangles_common_orthocenter_mem_rectHyperbola`).
* Concurrency of the circumcircles of $\triangle_A, \triangle_B, \triangle_C$ at the antipode $X'$
  (`Corollary 2.1`: `orthocenterTriangles_circumspheres_concurrent`).
* Parallelism $H X' \parallel P_0 P'$ (`Lemma 2.1`: `orthocenter_antipode_parallel_antipode`).

## Main declarations
* `Papers.arxiv_2312_02024.orthocenterTriangles_common_orthocenter`
* `Papers.arxiv_2312_02024.orthocenterTriangles_common_orthocenter_mem_rectHyperbola`
* `Papers.arxiv_2312_02024.orthocenterTriangles_circumspheres_concurrent`
* `Papers.arxiv_2312_02024.orthocenter_antipode_parallel_antipode`

## Source correspondence
* `main.tex` (`arXiv:2312.02024v1`):
  - Section 2 (`\label{prop:common_ortho}`, lines 133–139):
    `orthocenterTriangles_common_orthocenter`,
    `orthocenterTriangles_common_orthocenter_mem_rectHyperbola`.
  - Section 2 (`\label{cor:conc}`, lines 144–147):
    `orthocenterTriangles_circumspheres_concurrent`.
  - Section 2 (Lemma 2.1, lines 161–167):
    `orthocenter_antipode_parallel_antipode`.

## Formalization Notes
None.
-/

public section

open Affine EuclideanGeometry Matrix
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2312_02024

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

section SectionTwoCharts

/-- Unit-base planar chart placing $A$ at $(0, 0)$ and $B$ at $(c, 0)$ ($c \ne 0$). -/
theorem exists_unitBase_quad [Fact (Module.finrank ℝ V = 2)]
    {A B : P} (hAB : A ≠ B) (C P₀ : P) :
    ∃ (e' : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (c x₃ y₃ px py : ℝ),
      c ≠ 0 ∧ e' A = !₂[0, 0] ∧ e' B = !₂[c, 0] ∧ e' C = !₂[x₃, y₃] ∧ e' P₀ = !₂[px, py] := by
  obtain ⟨e', heA, heB⟩ := exists_unitBase_chart (V := V) hAB
  exact ⟨e', dist A B, e' C 0, e' C 1, e' P₀ 0, e' P₀ 1,
    (dist_pos.mpr hAB).ne', heA, heB, eucl_eq_pair _, eucl_eq_pair _⟩

/-- $H_A$ lies on every rectangular hyperbola passing through $B, C, P_0$. -/
theorem subOrthocenterA_mem_conicOn [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) {B C P₀ : P}
    (hB : B ∈ ConicOn e M) (hC : C ∈ ConicOn e M) (hP : P₀ ∈ ConicOn e M)
    (hHA : AffineIndependent ℝ ![B, P₀, C]) : subOrthocenterA hHA ∈ ConicOn e M := by
  rw [subOrthocenterA_def]; exact rectangularHyperbola_contains_orthocenter e hM (mkTriangle hHA)
    (by rw [mkTriangle_points_zero]; exact hB) (by rw [mkTriangle_points_one]; exact hP)
    (by rw [mkTriangle_points_two]; exact hC)

/-- $H_B$ lies on every rectangular hyperbola passing through $A, C, P_0$. -/
theorem subOrthocenterB_mem_conicOn [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) {A C P₀ : P}
    (hA : A ∈ ConicOn e M) (hC : C ∈ ConicOn e M) (hP : P₀ ∈ ConicOn e M)
    (hHB : AffineIndependent ℝ ![C, P₀, A]) : subOrthocenterB hHB ∈ ConicOn e M := by
  rw [subOrthocenterB_def]; exact rectangularHyperbola_contains_orthocenter e hM (mkTriangle hHB)
    (by rw [mkTriangle_points_zero]; exact hC) (by rw [mkTriangle_points_one]; exact hP)
    (by rw [mkTriangle_points_two]; exact hA)

/-- $H_C$ lies on every rectangular hyperbola passing through $A, B, P_0$. -/
theorem subOrthocenterC_mem_conicOn [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) {A B P₀ : P}
    (hA : A ∈ ConicOn e M) (hB : B ∈ ConicOn e M) (hP : P₀ ∈ ConicOn e M)
    (hHC : AffineIndependent ℝ ![P₀, A, B]) : subOrthocenterC hHC ∈ ConicOn e M := by
  rw [subOrthocenterC_def]; exact rectangularHyperbola_contains_orthocenter e hM (mkTriangle hHC)
    (by rw [mkTriangle_points_zero]; exact hP) (by rw [mkTriangle_points_one]; exact hA)
    (by rw [mkTriangle_points_two]; exact hB)

/-- Unit-base coordinates of the sub-orthocenters $H_A, H_B, H_C$. -/
theorem orthocenterTriangles_coords (e' : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {A B C P₀ : P} {c x₃ y₃ px py : ℝ} (hc : c ≠ 0)
    (heA : e' A = !₂[0, 0]) (heB : e' B = !₂[c, 0])
    (heC : e' C = !₂[x₃, y₃]) (heP : e' P₀ = !₂[px, py])
    (hHA : AffineIndependent ℝ ![B, P₀, C]) (hHB : AffineIndependent ℝ ![C, P₀, A])
    (hHC : AffineIndependent ℝ ![P₀, A, B]) :
    let dA := (px - c) * y₃ - py * (x₃ - c)
    let dB := x₃ * py - y₃ * px
    dA ≠ 0 ∧ dB ≠ 0 ∧ py ≠ 0 ∧ e' (subOrthocenterA hHA) 0 =
        ((px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py) / dA ∧
      e' (subOrthocenterA hHA) 1 =
        ((px - c) * (px * x₃ + py * y₃ - c * px) - (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) / dA ∧
      e' (subOrthocenterB hHB) 0 = ((x₃ * px + y₃ * py) * (py - y₃)) / dB ∧
      e' (subOrthocenterB hHB) 1 = (-(x₃ * px + y₃ * py) * (px - x₃)) / dB ∧
      e' (subOrthocenterC hHC) 0 = px ∧ e' (subOrthocenterC hHC) 1 = px * (c - px) / py := by
  intro dA dB
  have hdA : dA ≠ 0 := fun h0 ↦
    chart_det_ne_zero e' hHA heB heP heC (by dsimp only [dA] at h0; linarith)
  have hdB : dB ≠ 0 := fun h0 ↦
    chart_det_ne_zero e' hHB heC heP heA (by dsimp only [dB] at h0; linarith)
  have hpy : py ≠ 0 := fun h0 ↦
    chart_det_ne_zero e' hHC heP heA heB (by rw [h0]; ring)
  have heHA : e' (subOrthocenterA hHA) =
      !₂[((px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py) / dA,
        ((px - c) * (px * x₃ + py * y₃ - c * px) - (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) /
          dA] := by
    rw [subOrthocenterA_def, mkTriangle_orthocenter_coord e' hHA heB heP heC]
    refine fin2_ext_eq ?_ ?_
    · rw [cons_two_zero, cons_two_zero]; dsimp only [dA]; field_simp [hdA]; ring
    · rw [cons_two_one, cons_two_one]; dsimp only [dA]; field_simp [hdA]; ring
  have heHB : e' (subOrthocenterB hHB) =
      !₂[((x₃ * px + y₃ * py) * (py - y₃)) / dB, (-(x₃ * px + y₃ * py) * (px - x₃)) / dB] := by
    rw [subOrthocenterB_def, mkTriangle_orthocenter_coord e' hHB heC heP heA]
    refine fin2_ext_eq ?_ ?_
    · rw [cons_two_zero, cons_two_zero]; dsimp only [dB]; field_simp [hdB]; ring
    · rw [cons_two_one, cons_two_one]; dsimp only [dB]; field_simp [hdB]; ring
  have heHC : e' (subOrthocenterC hHC) = !₂[px, px * (c - px) / py] := by
    rw [subOrthocenterC_def, mkTriangle_orthocenter_coord e' hHC heP heA heB]
    have hdenC0 : (0 - px) * (0 - py) - (0 - py) * (c - px) ≠ 0 := by
      have : (0 - px) * (0 - py) - (0 - py) * (c - px) = c * py := by ring
      rw [this]; exact mul_ne_zero hc hpy
    refine fin2_ext_eq ?_ ?_
    · rw [cons_two_zero, cons_two_zero, div_eq_iff hdenC0]; ring
    · rw [cons_two_one, cons_two_one, div_eq_div_iff hdenC0 hpy]; ring
  exact ⟨hdA, hdB, hpy, by rw [heHA]; rfl, by rw [heHA]; rfl,
    by rw [heHB]; rfl, by rw [heHB]; rfl, by rw [heHC]; rfl, by rw [heHC]; rfl⟩

/-- Unit-base coordinates of the orthocenter $X$ of $\triangle_A = A H_B H_C$. -/
theorem orthocenterTriangleA_unitBase_coord (e' : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {A B C P₀ : P} {c x₃ y₃ px py : ℝ} (hc : c ≠ 0)
    (heA : e' A = !₂[0, 0]) (heB : e' B = !₂[c, 0])
    (heC : e' C = !₂[x₃, y₃]) (heP : e' P₀ = !₂[px, py])
    (hHA : AffineIndependent ℝ ![B, P₀, C]) (hHB : AffineIndependent ℝ ![C, P₀, A])
    (hHC : AffineIndependent ℝ ![P₀, A, B])
    (hA : AffineIndependent ℝ ![A, subOrthocenterB hHB, subOrthocenterC hHC]) :
    let dB := x₃ * py - y₃ * px
    let dX := c * (py - y₃) - dB
    let qX := px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃
    dB ≠ 0 ∧ py ≠ 0 ∧ dX ≠ 0 ∧ e' (orthocenterTriangleA hA).orthocenter 0 =
        (qX * (px * (c - px) * dB + (x₃ * px + y₃ * py) * (px - x₃) * py)) / (dB * py * dX) ∧
      e' (orthocenterTriangleA hA).orthocenter 1 =
        (qX * y₃ * (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py)) / (dB * dX) := by
  intro dB dX qX
  obtain ⟨_, hdB, hpy, _, _, hux, huy, hvx, hvy⟩ :=
    orthocenterTriangles_coords e' hc heA heB heC heP hHA hHB hHC
  set ux := e' (subOrthocenterB hHB) 0; set uy := e' (subOrthocenterB hHB) 1
  set vx := e' (subOrthocenterC hHC) 0; set vy := e' (subOrthocenterC hHC) 1
  have heHB : e' (subOrthocenterB hHB) = !₂[ux, uy] := eucl_eq_pair _
  have heHC : e' (subOrthocenterC hHC) = !₂[vx, vy] := eucl_eq_pair _
  have hΔX : ux * vy - uy * vx ≠ 0 := by
    have hdet := (affineIndependent_eucl_iff _ _ _).mp (map_affineIndependent_eucl e' hA)
    simp only [heA, heHB, heHC, cons_two_zero, cons_two_one] at hdet
    exact fun h0 ↦ hdet (by linarith)
  have hΔX_fac : ux * vy - uy * vx = (x₃ * px + y₃ * py) * px * dX / (dB * py) := by
    rw [hux, huy, hvx, hvy]; dsimp only [dX, dB]; field_simp [hdB, hpy]; ring
  have hdX : dX ≠ 0 := fun h0 ↦ hΔX (by rw [hΔX_fac, h0]; simp)
  have hP0_ne : x₃ * px + y₃ * py ≠ 0 := fun h0 ↦ hΔX (by rw [hΔX_fac, h0]; simp)
  have hpx0 : px ≠ 0 := fun h0 ↦ hΔX (by rw [hΔX_fac, h0]; simp)
  have heX : e' (orthocenterTriangleA hA).orthocenter =
      !₂[((ux * vx + uy * vy) * (vy - uy)) / (ux * vy - uy * vx),
        ((ux * vx + uy * vy) * (ux - vx)) / (ux * vy - uy * vx)] := by
    rw [orthocenterTriangleA_def, mkTriangle_orthocenter_coord e' hA heA heHB heHC]
    refine fin2_ext_eq ?_ ?_
    · rw [cons_two_zero, cons_two_zero]; field_simp [hΔX]; ring
    · rw [cons_two_one, cons_two_one]; field_simp [hΔX]; ring
  have hdB0 : dB ≠ 0 := hdB
  have hux_dB : ux = ((x₃ * px + y₃ * py) * (py - y₃)) / dB := hux
  have huy_dB : uy = (-(x₃ * px + y₃ * py) * (px - x₃)) / dB := huy
  have hnum0 : (ux * vx + uy * vy) * (vy - uy) =
      (x₃ * px + y₃ * py) * px * qX *
        (px * (c - px) * dB + (x₃ * px + y₃ * py) * (px - x₃) * py) / (dB * py) ^ 2 := by
    rw [hux_dB, huy_dB, hvx, hvy]; field_simp [hdB0, hpy]; dsimp only [qX, dB]; ring
  have hnum1 : (ux * vx + uy * vy) * (ux - vx) =
      (x₃ * px + y₃ * py) * px * qX * y₃ * (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py) /
        (dB ^ 2 * py) := by
    rw [hux_dB, huy_dB, hvx, hvy]; field_simp [hdB0, hpy]; dsimp only [qX, dB]; ring
  refine ⟨hdB, hpy, hdX, ?_, ?_⟩
  · have h0 : e' (orthocenterTriangleA hA).orthocenter 0 =
        ((ux * vx + uy * vy) * (vy - uy)) / (ux * vy - uy * vx) := by rw [heX]; rfl
    rw [h0, hnum0, hΔX_fac]; field_simp [hdB, hpy, hdX, hP0_ne, hpx0]
  · have h1 : e' (orthocenterTriangleA hA).orthocenter 1 =
        ((ux * vx + uy * vy) * (ux - vx)) / (ux * vy - uy * vx) := by rw [heX]; rfl
    rw [h1, hnum1, hΔX_fac]; field_simp [hdB, hpy, hdX, hP0_ne, hpx0]

/-- **Proposition 2.1 (`\label{prop:common_ortho}`, part 1)**: For a quadrangle $ABCP_0$ with
sub-orthocenters $H_A, H_B, H_C$, the triangles $\triangle_A = A H_B H_C$,
$\triangle_B = B H_C H_A$, and $\triangle_C = C H_A H_B$ share a common orthocenter $X$. -/
theorem orthocenterTriangles_common_orthocenter [Fact (Module.finrank ℝ V = 2)] {A B C P₀ : P}
    (hHA : AffineIndependent ℝ ![B, P₀, C]) (hHB : AffineIndependent ℝ ![C, P₀, A])
    (hHC : AffineIndependent ℝ ![P₀, A, B])
    (hA : AffineIndependent ℝ ![A, subOrthocenterB hHB, subOrthocenterC hHC])
    (hB : AffineIndependent ℝ ![B, subOrthocenterC hHC, subOrthocenterA hHA])
    (hC : AffineIndependent ℝ ![C, subOrthocenterA hHA, subOrthocenterB hHB]) :
    (orthocenterTriangleA hA).orthocenter = (orthocenterTriangleB hB).orthocenter ∧
      (orthocenterTriangleB hB).orthocenter = (orthocenterTriangleC hC).orthocenter := by
  obtain ⟨e', c, x₃, y₃, px, py, hc, heA, heB, heC, heP⟩ :=
    exists_unitBase_quad (hHC.injective.ne (by decide : (1 : Fin 3) ≠ 2)) C P₀
  change e' A = !₂[0, 0] at heA
  change e' B = !₂[c, 0] at heB
  obtain ⟨hdA, hdB, hpy, hwx, hwy, hux, huy, hvx, hvy⟩ :=
    orthocenterTriangles_coords e' hc heA heB heC heP hHA hHB hHC
  obtain ⟨_, _, hdX, hXx, hXy⟩ :=
    orthocenterTriangleA_unitBase_coord e' hc heA heB heC heP hHA hHB hHC hA
  set wx := e' (subOrthocenterA hHA) 0; set wy := e' (subOrthocenterA hHA) 1
  set ux := e' (subOrthocenterB hHB) 0; set uy := e' (subOrthocenterB hHB) 1
  set vx := e' (subOrthocenterC hHC) 0; set vy := e' (subOrthocenterC hHC) 1
  have heHA' : e' (subOrthocenterA hHA) = !₂[wx, wy] := eucl_eq_pair _
  have heHB' : e' (subOrthocenterB hHB) = !₂[ux, uy] := eucl_eq_pair _
  have heHC' : e' (subOrthocenterC hHC) = !₂[vx, vy] := eucl_eq_pair _
  have hwx' : wx = ((px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py) /
      ((px - c) * y₃ - py * (x₃ - c)) := hwx
  have hwy' : wy = ((px - c) * (px * x₃ + py * y₃ - c * px) -
      (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) / ((px - c) * y₃ - py * (x₃ - c)) := hwy
  have hux' : ux = ((x₃ * px + y₃ * py) * (py - y₃)) / (x₃ * py - y₃ * px) := hux
  have huy' : uy = (-(x₃ * px + y₃ * py) * (px - x₃)) / (x₃ * py - y₃ * px) := huy
  have hvx' : vx = px := hvx
  have hvy' : vy = px * (c - px) / py := hvy
  set dA := (px - c) * y₃ - py * (x₃ - c)
  set dB := x₃ * py - y₃ * px
  set dX := c * (py - y₃) - dB
  set qX := px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃
  have hwx_cl : dA * wx =
      (px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py := by
    rw [hwx']; exact mul_div_cancel₀ _ hdA
  have hwy_cl : dA * wy =
      (px - c) * (px * x₃ + py * y₃ - c * px) - (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c) := by
    rw [hwy']; exact mul_div_cancel₀ _ hdA
  have hux_cl : dB * ux = (x₃ * px + y₃ * py) * (py - y₃) := by
    rw [hux']; exact mul_div_cancel₀ _ hdB
  have huy_cl : dB * uy = -(x₃ * px + y₃ * py) * (px - x₃) := by
    rw [huy']; exact mul_div_cancel₀ _ hdB
  have hvy_cl : py * vy = px * (c - px) := by
    rw [hvy']; exact mul_div_cancel₀ _ hpy
  have hXx' : dB * py * dX * (e' (orthocenterTriangleA hA).orthocenter 0) =
      qX * (px * (c - px) * dB + (x₃ * px + y₃ * py) * (px - x₃) * py) := by
    rw [hXx]; exact mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero hdB hpy) hdX)
  have hXy' : dB * dX * (e' (orthocenterTriangleA hA).orthocenter 1) =
      qX * y₃ * (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py) := by
    rw [hXy]; exact mul_div_cancel₀ _ (mul_ne_zero hdB hdX)
  have hdB_py_dX : dB * py * dX ≠ 0 := mul_ne_zero (mul_ne_zero hdB hpy) hdX
  have hdB_dX : dB * dX ≠ 0 := mul_ne_zero hdB hdX
  have hXB :
      e' (orthocenterTriangleB hB).orthocenter = e' (orthocenterTriangleA hA).orthocenter := by
    have hΔB : (vx - c) * (wy - 0) - (vy - 0) * (wx - c) ≠ 0 := by
      have hd := (affineIndependent_eucl_iff _ _ _).mp (map_affineIndependent_eucl e' hB)
      simp only [heB, heHC', heHA', cons_two_zero, cons_two_one] at hd
      exact fun h0 ↦ hd (by linarith)
    clear_value wx wy ux uy vx vy
    have hdenB_cl : dA * py * ((vx - c) * (wy - 0) - (vy - 0) * (wx - c)) =
        py * (px - c) * ((px - c) * (px * x₃ + py * y₃ - c * px) -
          (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) -
        px * (c - px) * (((px * x₃ + py * y₃ - x₃ * c) * y₃ -
          (px * x₃ + py * y₃ - c * px) * py) - c * dA) := by
      have h1 : dA * py * ((vx - c) * (wy - 0) - (vy - 0) * (wx - c)) =
          py * (vx - c) * (dA * wy) - (py * vy) * (dA * wx - c * dA) := by ring
      rw [h1, hvx', hwy_cl, hvy_cl, hwx_cl]
    rw [orthocenterTriangleB_def, mkTriangle_orthocenter_coord e' hB heB heHC' heHA']
    refine fin2_ext_eq ?_ ?_
    · rw [cons_two_zero]
      set num0 := (vx * wx + vy * wy - (wx * c + wy * 0)) * (wy - 0) -
        (vx * wx + vy * wy - (c * vx + 0 * vy)) * (vy - 0)
      have hnum0_cl : dA ^ 2 * py ^ 2 * num0 =
          py * ((px * ((px * x₃ + py * y₃ - x₃ * c) * y₃ -
                (px * x₃ + py * y₃ - c * px) * py) * py + px * (c - px) *
              ((px - c) * (px * x₃ + py * y₃ - c * px) -
                (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) -
            c * ((px * x₃ + py * y₃ - x₃ * c) * y₃ -
              (px * x₃ + py * y₃ - c * px) * py) * py) *
            ((px - c) * (px * x₃ + py * y₃ - c * px) -
              (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c))) -
          dA * ((px * ((px * x₃ + py * y₃ - x₃ * c) * y₃ -
                (px * x₃ + py * y₃ - c * px) * py) * py + px * (c - px) *
              ((px - c) * (px * x₃ + py * y₃ - c * px) -
                (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) -
            c * px * dA * py) * (px * (c - px))) := by
        have h1 : dA ^ 2 * py ^ 2 * num0 =
            py * ((vx * (dA * wx) * py + (py * vy) * (dA * wy) - c * (dA * wx) * py) *
              (dA * wy)) -
            dA * ((vx * (dA * wx) * py + (py * vy) * (dA * wy) - c * vx * dA * py) *
              (py * vy)) := by dsimp only [num0]; ring
        rw [h1, hvx', hwx_cl, hwy_cl, hvy_cl]
      clear_value num0
      have hfrac0 : num0 / ((vx - c) * (wy - 0) - (vy - 0) * (wx - c)) =
          (dA ^ 2 * py ^ 2 * num0) /
            (dA * py * (dA * py * ((vx - c) * (wy - 0) - (vy - 0) * (wx - c)))) := by
        rw [div_eq_div_iff hΔB (mul_ne_zero (mul_ne_zero hdA hpy)
          (mul_ne_zero (mul_ne_zero hdA hpy) hΔB))]; ring
      rw [hfrac0, div_eq_iff (mul_ne_zero (mul_ne_zero hdA hpy)
        (mul_ne_zero (mul_ne_zero hdA hpy) hΔB))]
      have hmul : (dB * py * dX) * (dA ^ 2 * py ^ 2 * num0) =
          (qX * (px * (c - px) * dB + (x₃ * px + y₃ * py) * (px - x₃) * py)) *
            (dA * py * (dA * py * ((vx - c) * (wy - 0) - (vy - 0) * (wx - c)))) := by
        rw [hnum0_cl, hdenB_cl]; dsimp only [qX, dX, dB, dA]; ring
      rw [← hXx', mul_assoc (dB * py * dX)] at hmul
      exact mul_left_cancel₀ hdB_py_dX hmul
    · rw [cons_two_one]
      set num1 := (vx - c) * (vx * wx + vy * wy - (c * vx + 0 * vy)) -
        (wx - c) * (vx * wx + vy * wy - (wx * c + wy * 0))
      have hnum1_cl : dA ^ 2 * py * num1 =
          dA * (px - c) * (px * ((px * x₃ + py * y₃ - x₃ * c) * y₃ -
                (px * x₃ + py * y₃ - c * px) * py) * py + px * (c - px) *
              ((px - c) * (px * x₃ + py * y₃ - c * px) -
                (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) - c * px * dA * py) -
          (((px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py) - c * dA) *
            (px * ((px * x₃ + py * y₃ - x₃ * c) * y₃ -
                (px * x₃ + py * y₃ - c * px) * py) * py + px * (c - px) *
              ((px - c) * (px * x₃ + py * y₃ - c * px) -
                (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) -
              c * ((px * x₃ + py * y₃ - x₃ * c) * y₃ -
                (px * x₃ + py * y₃ - c * px) * py) * py) := by
        have h1 : dA ^ 2 * py * num1 =
            dA * (vx - c) * (vx * (dA * wx) * py + (py * vy) * (dA * wy) - c * vx * dA * py) -
            (dA * wx - c * dA) *
              (vx * (dA * wx) * py + (py * vy) * (dA * wy) - c * (dA * wx) * py) := by
          dsimp only [num1]; ring
        rw [h1, hvx', hwx_cl, hwy_cl, hvy_cl]
      clear_value num1
      have hfrac1 : num1 / ((vx - c) * (wy - 0) - (vy - 0) * (wx - c)) =
          (dA ^ 2 * py * num1) /
            (dA * (dA * py * ((vx - c) * (wy - 0) - (vy - 0) * (wx - c)))) := by
        rw [div_eq_div_iff hΔB (mul_ne_zero hdA
          (mul_ne_zero (mul_ne_zero hdA hpy) hΔB))]; ring
      rw [hfrac1, div_eq_iff (mul_ne_zero hdA (mul_ne_zero (mul_ne_zero hdA hpy) hΔB))]
      have hmul : (dB * dX) * (dA ^ 2 * py * num1) =
          (qX * y₃ * (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py)) *
            (dA * (dA * py * ((vx - c) * (wy - 0) - (vy - 0) * (wx - c)))) := by
        rw [hnum1_cl, hdenB_cl]; dsimp only [qX, dX, dB, dA]; ring
      rw [← hXy', mul_assoc (dB * dX)] at hmul
      exact mul_left_cancel₀ hdB_dX hmul
  have hXC :
      e' (orthocenterTriangleC hC).orthocenter = e' (orthocenterTriangleA hA).orthocenter := by
    have hΔC : (wx - x₃) * (uy - y₃) - (wy - y₃) * (ux - x₃) ≠ 0 := by
      have hd := (affineIndependent_eucl_iff _ _ _).mp (map_affineIndependent_eucl e' hC)
      simp only [heC, heHA', heHB', cons_two_zero, cons_two_one] at hd
      exact fun h0 ↦ hd (by linarith)
    have hdenC_cl : dA * dB * ((wx - x₃) * (uy - y₃) - (wy - y₃) * (ux - x₃)) =
        (((px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py) - x₃ * dA) *
          (-(x₃ * px + y₃ * py) * (px - x₃) - y₃ * dB) -
        (((px - c) * (px * x₃ + py * y₃ - c * px) -
            (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) - y₃ * dA) *
          ((x₃ * px + y₃ * py) * (py - y₃) - x₃ * dB) := by
      have h1 : dA * dB * ((wx - x₃) * (uy - y₃) - (wy - y₃) * (ux - x₃)) =
          (dA * wx - x₃ * dA) * (dB * uy - y₃ * dB) -
          (dA * wy - y₃ * dA) * (dB * ux - x₃ * dB) := by ring
      rw [h1, hwx_cl, hwy_cl, hux_cl, huy_cl]
    rw [orthocenterTriangleC_def, mkTriangle_orthocenter_coord e' hC heC heHA' heHB']
    refine fin2_ext_eq ?_ ?_
    · rw [cons_two_zero]
      set num0 := (wx * ux + wy * uy - (ux * x₃ + uy * y₃)) * (uy - y₃) -
        (wx * ux + wy * uy - (x₃ * wx + y₃ * wy)) * (wy - y₃)
      have hnum0_cl : dA ^ 2 * dB ^ 2 * num0 =
          dA * (((px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py) *
              ((x₃ * px + y₃ * py) * (py - y₃)) +
            ((px - c) * (px * x₃ + py * y₃ - c * px) -
                (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) *
              (-(x₃ * px + y₃ * py) * (px - x₃)) -
            (x₃ * ((x₃ * px + y₃ * py) * (py - y₃)) +
              y₃ * (-(x₃ * px + y₃ * py) * (px - x₃))) * dA) *
            (-(x₃ * px + y₃ * py) * (px - x₃) - y₃ * dB) -
          dB * (((px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py) *
              ((x₃ * px + y₃ * py) * (py - y₃)) +
            ((px - c) * (px * x₃ + py * y₃ - c * px) -
                (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) *
              (-(x₃ * px + y₃ * py) * (px - x₃)) -
            (x₃ * ((px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py) +
              y₃ * ((px - c) * (px * x₃ + py * y₃ - c * px) -
                (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c))) * dB) *
            (((px - c) * (px * x₃ + py * y₃ - c * px) -
              (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) - y₃ * dA) := by
        have h1 : dA ^ 2 * dB ^ 2 * num0 =
            dA * ((dA * wx) * (dB * ux) + (dA * wy) * (dB * uy) -
              (x₃ * (dB * ux) + y₃ * (dB * uy)) * dA) * (dB * uy - y₃ * dB) -
            dB * ((dA * wx) * (dB * ux) + (dA * wy) * (dB * uy) -
              (x₃ * (dA * wx) + y₃ * (dA * wy)) * dB) * (dA * wy - y₃ * dA) := by
          dsimp only [num0]; ring
        rw [h1, hwx_cl, hwy_cl, hux_cl, huy_cl]
      clear_value num0
      have hfrac0 : num0 / ((wx - x₃) * (uy - y₃) - (wy - y₃) * (ux - x₃)) =
          (dA ^ 2 * dB ^ 2 * num0) /
            (dA * dB * (dA * dB * ((wx - x₃) * (uy - y₃) - (wy - y₃) * (ux - x₃)))) := by
        rw [div_eq_div_iff hΔC (mul_ne_zero (mul_ne_zero hdA hdB)
          (mul_ne_zero (mul_ne_zero hdA hdB) hΔC))]; ring
      rw [hfrac0, div_eq_iff (mul_ne_zero (mul_ne_zero hdA hdB)
        (mul_ne_zero (mul_ne_zero hdA hdB) hΔC))]
      have hmul : (dB * py * dX) * (dA ^ 2 * dB ^ 2 * num0) =
          (qX * (px * (c - px) * dB + (x₃ * px + y₃ * py) * (px - x₃) * py)) *
            (dA * dB * (dA * dB * ((wx - x₃) * (uy - y₃) - (wy - y₃) * (ux - x₃)))) := by
        rw [hnum0_cl, hdenC_cl]; dsimp only [qX, dX, dB, dA]; ring
      rw [← hXx', mul_assoc (dB * py * dX)] at hmul
      exact mul_left_cancel₀ hdB_py_dX hmul
    · rw [cons_two_one]
      set num1 := (wx - x₃) * (wx * ux + wy * uy - (x₃ * wx + y₃ * wy)) -
        (ux - x₃) * (wx * ux + wy * uy - (ux * x₃ + uy * y₃))
      have hnum1_cl : dA ^ 2 * dB ^ 2 * num1 =
          dB * (((px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py) -
              x₃ * dA) *
            (((px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py) *
                ((x₃ * px + y₃ * py) * (py - y₃)) +
              ((px - c) * (px * x₃ + py * y₃ - c * px) -
                  (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) *
                (-(x₃ * px + y₃ * py) * (px - x₃)) -
              (x₃ * ((px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py) +
                y₃ * ((px - c) * (px * x₃ + py * y₃ - c * px) -
                  (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c))) * dB) -
          dA * ((x₃ * px + y₃ * py) * (py - y₃) - x₃ * dB) *
            (((px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py) *
                ((x₃ * px + y₃ * py) * (py - y₃)) +
              ((px - c) * (px * x₃ + py * y₃ - c * px) -
                  (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) *
                (-(x₃ * px + y₃ * py) * (px - x₃)) -
              (x₃ * ((x₃ * px + y₃ * py) * (py - y₃)) +
                y₃ * (-(x₃ * px + y₃ * py) * (px - x₃))) * dA) := by
        have h1 : dA ^ 2 * dB ^ 2 * num1 =
            dB * (dA * wx - x₃ * dA) * ((dA * wx) * (dB * ux) + (dA * wy) * (dB * uy) -
              (x₃ * (dA * wx) + y₃ * (dA * wy)) * dB) -
            dA * (dB * ux - x₃ * dB) * ((dA * wx) * (dB * ux) + (dA * wy) * (dB * uy) -
              (x₃ * (dB * ux) + y₃ * (dB * uy)) * dA) := by
          dsimp only [num1]; ring
        rw [h1, hwx_cl, hwy_cl, hux_cl, huy_cl]
      clear_value num1
      have hfrac1 : num1 / ((wx - x₃) * (uy - y₃) - (wy - y₃) * (ux - x₃)) =
          (dA ^ 2 * dB ^ 2 * num1) /
            (dA * dB * (dA * dB * ((wx - x₃) * (uy - y₃) - (wy - y₃) * (ux - x₃)))) := by
        rw [div_eq_div_iff hΔC (mul_ne_zero (mul_ne_zero hdA hdB)
          (mul_ne_zero (mul_ne_zero hdA hdB) hΔC))]; ring
      rw [hfrac1, div_eq_iff (mul_ne_zero (mul_ne_zero hdA hdB)
        (mul_ne_zero (mul_ne_zero hdA hdB) hΔC))]
      have hmul : (dB * dX) * (dA ^ 2 * dB ^ 2 * num1) =
          (qX * y₃ * (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py)) *
            (dA * dB * (dA * dB * ((wx - x₃) * (uy - y₃) - (wy - y₃) * (ux - x₃)))) := by
        rw [hnum1_cl, hdenC_cl]; dsimp only [qX, dX, dB, dA]; ring
      rw [← hXy', mul_assoc (dB * dX)] at hmul
      exact mul_left_cancel₀ hdB_dX hmul
  exact ⟨e'.injective hXB.symm, e'.injective (hXB.trans hXC.symm)⟩

private lemma prop21_mem_algebra {m00 m01 c x₃ y₃ px py dB dX qX : ℝ}
    (hy₃ : y₃ ≠ 0) (hdB : dB ≠ 0) (hpy : py ≠ 0) (hdX : dX ≠ 0)
    (hdB_eq : dB = x₃ * py - y₃ * px) (hdX_eq : dX = c * (py - y₃) - dB)
    (hqX_eq : qX = px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃)
    (hP_rel : m00 * (px ^ 2 * y₃ - py ^ 2 * y₃ - c * px * y₃ -
      (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * py) + 2 * m01 * (px - x₃) * py * y₃ = 0) :
    let Xx := (qX * (px * (c - px) * dB + (x₃ * px + y₃ * py) * (px - x₃) * py)) / (dB * py * dX)
    let Xy := (qX * y₃ * (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py)) / (dB * dX)
    m00 * Xx ^ 2 + 2 * m01 * Xx * Xy + -m00 * Xy ^ 2 - m00 * c * Xx -
      (m00 * x₃ ^ 2 + 2 * m01 * x₃ * y₃ + -m00 * y₃ ^ 2 - m00 * c * x₃) / y₃ * Xy = 0 := by
  intro Xx Xy
  set B0 := px ^ 2 + py ^ 2 - x₃ * px - y₃ * py
  set Nx := px * (c - px) * dB + (x₃ * px + y₃ * py) * (px - x₃) * py
  set Ny := y₃ * B0
  set Lx := B0 * (x₃ * px + y₃ * py) * py +
    dB * (-px ^ 3 + y₃ * py * px - py ^ 2 * (px + x₃)) +
    c * (dB * (px ^ 2 + py ^ 2 - y₃ * py) - Nx)
  have hLx_id : qX * Nx - x₃ * dB * py * dX = (px - x₃) * Lx := by
    dsimp only [Lx, Nx, B0]; rw [hqX_eq, hdX_eq, hdB_eq]; ring
  have h0_id : y₃ * (qX * Nx) ^ 2 - y₃ * py ^ 2 * (qX * Ny) ^ 2 -
      c * y₃ * dB * py * dX * (qX * Nx) -
      (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * dB * py ^ 2 * dX * (qX * Ny) =
      qX * Ny * Lx * (px ^ 2 * y₃ - py ^ 2 * y₃ - c * px * y₃ -
        (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * py) := by
    have hqNx : qX * Nx = (px - x₃) * Lx + x₃ * dB * py * dX := by linear_combination hLx_id
    have hlin_Lx : y₃ * (qX * Nx) ^ 2 - c * y₃ * dB * py * dX * (qX * Nx) =
        y₃ * (qX * Nx + (x₃ - c) * dB * py * dX) * ((px - x₃) * Lx) +
          y₃ * x₃ * (x₃ - c) * (dB * py * dX) ^ 2 := by
      calc
        y₃ * (qX * Nx) ^ 2 - c * y₃ * dB * py * dX * (qX * Nx) =
            y₃ * (qX * Nx) * ((px - x₃) * Lx + (x₃ - c) * dB * py * dX) := by
          rw [hqNx]; ring
        _ = y₃ * ((px - x₃) * Lx + x₃ * dB * py * dX) * ((px - x₃) * Lx) +
            y₃ * ((px - x₃) * Lx + x₃ * dB * py * dX) * ((x₃ - c) * dB * py * dX) := by
          conv_lhs => rw [hqNx]
          ring
        _ = y₃ * (((px - x₃) * Lx + x₃ * dB * py * dX) + (x₃ - c) * dB * py * dX) *
              ((px - x₃) * Lx) + y₃ * x₃ * (x₃ - c) * (dB * py * dX) ^ 2 := by ring
        _ = _ := by rw [← hqNx]
    have hB0 : B0 = px ^ 2 + py ^ 2 - x₃ * px - y₃ * py := rfl
    have hNx : Nx = px * (c - px) * dB + (x₃ * px + y₃ * py) * (px - x₃) * py := rfl
    have hNy : Ny = y₃ * B0 := rfl
    have hLx : Lx = B0 * (x₃ * px + y₃ * py) * py +
        dB * (-px ^ 3 + y₃ * py * px - py ^ 2 * (px + x₃)) +
        c * (dB * (px ^ 2 + py ^ 2 - y₃ * py) - Nx) := rfl
    clear_value Xx Xy B0 Nx Ny Lx
    have h_sub : (px - x₃) * Nx + dB * py * dX = (c * dB + y₃ * px ^ 2 - x₃ ^ 2 * py) * B0 := by
      rw [hNx, hB0, hdX_eq, hdB_eq]; ring
    have h_qNx : qX * Nx - c * dB * py * dX =
        B0 * (Nx - c * (c * dB + y₃ * px ^ 2 - x₃ ^ 2 * py)) := by
      have hqB : qX = B0 - c * (px - x₃) := by rw [hqX_eq, hB0]; ring
      calc
        qX * Nx - c * dB * py * dX = B0 * Nx - c * ((px - x₃) * Nx + dB * py * dX) := by
          rw [hqB]; ring
        _ = B0 * (Nx - c * (c * dB + y₃ * px ^ 2 - x₃ ^ 2 * py)) := by rw [h_sub]; ring
    have h_cofac : Nx * (Nx - c * (c * dB + y₃ * px ^ 2 - x₃ ^ 2 * py)) -
        (y₃ * py ^ 2 * (qX * Ny) +
          (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * dB * py ^ 2 * dX +
          Lx * (px ^ 2 * y₃ - py ^ 2 * y₃ - c * px * y₃ -
            (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * py)) = 0 := by
      rw [hLx, hNx, hNy, hB0, hqX_eq, hdX_eq, hdB_eq]; ring
    have hrem : y₃ * x₃ * (x₃ - c) * (dB * py * dX) ^ 2 - y₃ * py ^ 2 * (qX * Ny) ^ 2 -
        (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * dB * py ^ 2 * dX * (qX * Ny) -
        qX * Ny * (px ^ 2 * y₃ - py ^ 2 * y₃ - c * px * y₃ -
          (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * py) * Lx +
        y₃ * (qX * Nx + (x₃ - c) * dB * py * dX) * ((px - x₃) * Lx) = 0 := by
      have h1 : y₃ * (qX * Nx + (x₃ - c) * dB * py * dX) * ((px - x₃) * Lx) =
          y₃ * (qX * Nx + (x₃ - c) * dB * py * dX) * (qX * Nx - x₃ * dB * py * dX) := by
        rw [← hLx_id]
      have h2 : y₃ * (qX * Nx) * (qX * Nx - c * dB * py * dX) =
          qX * Ny * (Nx * (Nx - c * (c * dB + y₃ * px ^ 2 - x₃ ^ 2 * py))) := by
        rw [h_qNx, hNy]; ring
      linear_combination h1 + h2 + (qX * Ny) * h_cofac
    linear_combination hlin_Lx + hrem
  have h1_id : 2 * y₃ * py * (qX * Nx) * (qX * Ny) -
      2 * x₃ * y₃ * dB * py ^ 2 * dX * (qX * Ny) =
      qX * Ny * Lx * (2 * (px - x₃) * py * y₃) := by
    have h2 : 2 * y₃ * py * (qX * Nx) * (qX * Ny) - 2 * x₃ * y₃ * dB * py ^ 2 * dX * (qX * Ny) =
        2 * y₃ * py * (qX * Ny) * (qX * Nx - x₃ * dB * py * dX) := by ring
    rw [h2, hLx_id]; ring
  have htot : m00 * (qX * Nx) ^ 2 * y₃ + 2 * m01 * (qX * Nx) * (qX * Ny) * py * y₃ +
      -m00 * (qX * Ny) ^ 2 * py ^ 2 * y₃ - m00 * c * (qX * Nx) * (dB * py * dX) * y₃ -
      (m00 * x₃ ^ 2 + 2 * m01 * x₃ * y₃ + -m00 * y₃ ^ 2 - m00 * c * x₃) * (qX * Ny) *
        (dB * py * dX) * py = 0 := by
    linear_combination m00 * h0_id + m01 * h1_id + (qX * Ny * Lx) * hP_rel
  have hXx_cl : (dB * py * dX) * Xx = qX * Nx := by
    dsimp only [Xx]; exact mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero hdB hpy) hdX)
  have hXy_cl : (dB * dX) * Xy = qX * Ny := by
    dsimp only [Xy]; rw [mul_div_cancel₀ _ (mul_ne_zero hdB hdX)]; dsimp only [Ny, B0]; ring
  clear_value Xx Xy B0 Nx Ny Lx
  have hcomb : m00 * Xx ^ 2 + 2 * m01 * Xx * Xy + -m00 * Xy ^ 2 - m00 * c * Xx -
      (m00 * x₃ ^ 2 + 2 * m01 * x₃ * y₃ + -m00 * y₃ ^ 2 - m00 * c * x₃) / y₃ * Xy =
      (m00 * (qX * Nx) ^ 2 * y₃ + 2 * m01 * (qX * Nx) * (qX * Ny) * py * y₃ +
        -m00 * (qX * Ny) ^ 2 * py ^ 2 * y₃ - m00 * c * (qX * Nx) * (dB * py * dX) * y₃ -
        (m00 * x₃ ^ 2 + 2 * m01 * x₃ * y₃ + -m00 * y₃ ^ 2 - m00 * c * x₃) * (qX * Ny) *
          (dB * py * dX) * py) / (y₃ * (dB * py * dX) ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hy₃ (pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hdB hpy) hdX))),
      mul_comm]
    have h1 : y₃ * (dB * py * dX) ^ 2 * (m00 * Xx ^ 2 + 2 * m01 * Xx * Xy + -m00 * Xy ^ 2 -
        m00 * c * Xx - (m00 * x₃ ^ 2 + 2 * m01 * x₃ * y₃ + -m00 * y₃ ^ 2 - m00 * c * x₃) / y₃ *
          Xy) =
        m00 * ((dB * py * dX) * Xx) ^ 2 * y₃ +
          2 * m01 * ((dB * py * dX) * Xx) * ((dB * dX) * Xy) * py * y₃ +
          -m00 * ((dB * dX) * Xy) ^ 2 * py ^ 2 * y₃ -
          m00 * c * ((dB * py * dX) * Xx) * (dB * py * dX) * y₃ -
          (y₃ * ((m00 * x₃ ^ 2 + 2 * m01 * x₃ * y₃ + -m00 * y₃ ^ 2 - m00 * c * x₃) / y₃)) *
            ((dB * dX) * Xy) * (dB * py * dX) * py := by ring
    rw [h1, hXx_cl, hXy_cl, mul_div_cancel₀ _ hy₃]
  rw [hcomb, htot, zero_div]

/-- **Proposition 2.1 (`\label{prop:common_ortho}`, part 2)**: The common orthocenter $X$ of
$\triangle_A, \triangle_B, \triangle_C$ lies on every rectangular hyperbola circumscribing
$ABCP_0$. -/
theorem orthocenterTriangles_common_orthocenter_mem_rectHyperbola [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) (T : Affine.Triangle ℝ P) {P₀ : P}
    (h0 : T.points 0 ∈ ConicOn e M) (h1 : T.points 1 ∈ ConicOn e M)
    (h2 : T.points 2 ∈ ConicOn e M) (hP : P₀ ∈ ConicOn e M)
    (hHA : AffineIndependent ℝ ![T.points 1, P₀, T.points 2])
    (hHB : AffineIndependent ℝ ![T.points 2, P₀, T.points 0])
    (hHC : AffineIndependent ℝ ![P₀, T.points 0, T.points 1])
    (hA : AffineIndependent ℝ ![T.points 0, subOrthocenterB hHB, subOrthocenterC hHC]) :
    (orthocenterTriangleA hA).orthocenter ∈ ConicOn e M := by
  obtain ⟨e', M', c, x₃, y₃, hc, hy₃, he0, he1, he2, hcon, hMsym', _, _, _, h11, _,
    _, _, _, heval⟩ := rectHyperbola_unitBase_setup e hM T h0 h1 h2
  rw [← hcon]; set px := e' P₀ 0; set py := e' P₀ 1
  have heP : e' P₀ = !₂[px, py] := eucl_eq_pair _
  obtain ⟨hdB, hpy, hdX, hXx, hXy⟩ :=
    orthocenterTriangleA_unitBase_coord e' hc.ne' he0 he1 he2 heP hHA hHB hHC hA
  have hP_rel := rectHyperbola_unitBase_point_rel e' T hMsym' h11 hc.ne' hy₃ he0 he1 he2
    ((hcon _).mpr h0) ((hcon _).mpr h1) ((hcon _).mpr h2) ((hcon _).mpr hP)
  rw [heval, h11, hXx, hXy]
  exact prop21_mem_algebra hy₃ hdB hpy hdX rfl rfl rfl hP_rel

/-- **Corollary 2.1**: The circumcircles of $\triangle_A, \triangle_B,
\triangle_C$ concur at $X'$, the antipode on $\mathcal{H}_P$ of the common orthocenter $X$. -/
theorem orthocenterTriangles_circumspheres_concurrent [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) (T : Affine.Triangle ℝ P) {P₀ : P}
    (h0 : T.points 0 ∈ ConicOn e M) (h1 : T.points 1 ∈ ConicOn e M)
    (h2 : T.points 2 ∈ ConicOn e M) (hP : P₀ ∈ ConicOn e M)
    (hHA : AffineIndependent ℝ ![T.points 1, P₀, T.points 2])
    (hHB : AffineIndependent ℝ ![T.points 2, P₀, T.points 0])
    (hHC : AffineIndependent ℝ ![P₀, T.points 0, T.points 1])
    (hA : AffineIndependent ℝ ![T.points 0, subOrthocenterB hHB, subOrthocenterC hHC])
    (hB : AffineIndependent ℝ ![T.points 1, subOrthocenterC hHC, subOrthocenterA hHA])
    (hC : AffineIndependent ℝ ![T.points 2, subOrthocenterA hHA, subOrthocenterB hHB]) :
    let X := (orthocenterTriangleA hA).orthocenter
    let X' := Equiv.pointReflection (conicCenter e M) X
    X' ∈ ConicOn e M ∧ X' ∈ (orthocenterTriangleA hA).circumsphere ∧
      X' ∈ (orthocenterTriangleB hB).circumsphere ∧
      X' ∈ (orthocenterTriangleC hC).circumsphere := by
  intro X X'
  have hX_con := orthocenterTriangles_common_orthocenter_mem_rectHyperbola
    e hM T h0 h1 h2 hP hHA hHB hHC hA
  have hHA_con := subOrthocenterA_mem_conicOn e hM h1 h2 hP hHA
  have hHB_con := subOrthocenterB_mem_conicOn e hM h0 h2 hP hHB
  have hHC_con := subOrthocenterC_mem_conicOn e hM h0 h1 hP hHC
  obtain ⟨hXAB, hXBC⟩ := orthocenterTriangles_common_orthocenter hHA hHB hHC hA hB hC
  refine ⟨(pointReflection_conicCenter_mem_conicOn_iff e hM X).mpr hX_con, ?_, ?_, ?_⟩
  · dsimp only [X', X]; rw [orthocenterTriangleA_def]
    exact pointReflection_orthocenter_mem_circumsphere e hM (mkTriangle hA)
      (by rw [mkTriangle_points_zero]; exact h0) (by rw [mkTriangle_points_one]; exact hHB_con)
      (by rw [mkTriangle_points_two]; exact hHC_con)
  · have hX'_B : X' = Equiv.pointReflection (conicCenter e M)
        (orthocenterTriangleB hB).orthocenter := by dsimp only [X', X]; rw [hXAB]
    rw [hX'_B, orthocenterTriangleB_def]
    exact pointReflection_orthocenter_mem_circumsphere e hM (mkTriangle hB)
      (by rw [mkTriangle_points_zero]; exact h1) (by rw [mkTriangle_points_one]; exact hHC_con)
      (by rw [mkTriangle_points_two]; exact hHA_con)
  · have hX'_C : X' = Equiv.pointReflection (conicCenter e M)
        (orthocenterTriangleC hC).orthocenter := by dsimp only [X', X]; rw [hXAB, hXBC]
    rw [hX'_C, orthocenterTriangleC_def]
    exact pointReflection_orthocenter_mem_circumsphere e hM (mkTriangle hC)
      (by rw [mkTriangle_points_zero]; exact h2) (by rw [mkTriangle_points_one]; exact hHA_con)
      (by rw [mkTriangle_points_two]; exact hHB_con)

/-- **Lemma 2.1 (`HX' ∥ PP'`)**: For $X'$ the antipode of $X$ and $P'$ the antipode of $P_0$ on
$\mathcal{H}_P$, the displacement vectors $X' -_{\mathrm{v}} H$ and $P' -_{\mathrm{v}} P_0$ are
proportional (zero $2 \times 2$ determinant in any chart `e`), and when $H \ne X'$ and
$P_0 \ne P'$ the lines $H X'$ and $P_0 P'$ are parallel. -/
theorem orthocenter_antipode_parallel_antipode [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) (T : Affine.Triangle ℝ P) {P₀ : P}
    (h0 : T.points 0 ∈ ConicOn e M) (h1 : T.points 1 ∈ ConicOn e M)
    (h2 : T.points 2 ∈ ConicOn e M) (hP : P₀ ∈ ConicOn e M)
    (hHA : AffineIndependent ℝ ![T.points 1, P₀, T.points 2])
    (hHB : AffineIndependent ℝ ![T.points 2, P₀, T.points 0])
    (hHC : AffineIndependent ℝ ![P₀, T.points 0, T.points 1])
    (hA : AffineIndependent ℝ ![T.points 0, subOrthocenterB hHB, subOrthocenterC hHC]) :
    let Z := conicCenter e M
    let X' := Equiv.pointReflection Z (orthocenterTriangleA hA).orthocenter
    let P' := Equiv.pointReflection Z P₀
    (e X' 0 - e T.orthocenter 0) * (e P' 1 - e P₀ 1) =
        (e X' 1 - e T.orthocenter 1) * (e P' 0 - e P₀ 0) ∧
      (T.orthocenter ≠ X' → P₀ ≠ P' → line[ℝ, T.orthocenter, X'] ∥ line[ℝ, P₀, P']) := by
  intro Z X' P'
  have hcross : (e X' 0 - e T.orthocenter 0) * (e P' 1 - e P₀ 1) =
      (e X' 1 - e T.orthocenter 1) * (e P' 0 - e P₀ 0) := by
    obtain ⟨e', M', c, x₃, y₃, hc, hy₃, he0, he1, he2, hcon, hMsym', _, _, hcen, h11, hD,
      _, hm02, hm12, _⟩ := rectHyperbola_unitBase_setup e hM T h0 h1 h2
    set px := e' P₀ 0; set py := e' P₀ 1
    have heP : e' P₀ = !₂[px, py] := eucl_eq_pair _
    obtain ⟨hdB, hpy, hdX, hXx, hXy⟩ :=
      orthocenterTriangleA_unitBase_coord e' hc.ne' he0 he1 he2 heP hHA hHB hHC hA
    have hP_rel := rectHyperbola_unitBase_point_rel e' T hMsym' h11 hc.ne' hy₃ he0 he1 he2
      ((hcon _).mpr h0) ((hcon _).mpr h1) ((hcon _).mpr h2) ((hcon _).mpr hP)
    let ϕ := e'.symm.trans e; have hϕ : ∀ Y : P, ϕ (e' Y) = e Y := fun Y ↦ by simp [ϕ]
    obtain ⟨B, _, _, _, _, _, _, _, _, _, hdet_cross⟩ := isometry_pullback_conic ϕ hMsym'
    have hcross_chart : (e' X' 0 - e' T.orthocenter 0) * (e' P' 1 - e' P₀ 1) -
          (e' X' 1 - e' T.orthocenter 1) * (e' P' 0 - e' P₀ 0) = 0 := by
      have hZ : e' Z = rectHyperbolaCenter M' := by
        dsimp only [Z]; rw [← hcen, conicCenter_def, AffineIsometryEquiv.apply_symm_apply]
      have hX'_map : e' X' = Equiv.pointReflection (rectHyperbolaCenter M')
          (e' (orthocenterTriangleA hA).orthocenter) := by
        dsimp only [X']; rw [map_pointReflection_eucl, hZ]
      have hP'_map : e' P' = Equiv.pointReflection (rectHyperbolaCenter M') (e' P₀) := by
        dsimp only [P']; rw [map_pointReflection_eucl, hZ]
      simp only [hX'_map, hP'_map, orthocenter_unitBase_coord e' T hc.ne' hy₃ he0 he1 he2,
        Equiv.pointReflection_apply, vsub_eq_sub, vadd_eq_add, PiLp.sub_apply, PiLp.add_apply,
        cons_two_zero, cons_two_one]
      have hZ0 : (M' 0 0 ^ 2 + M' 0 1 ^ 2) * (2 * y₃) * (2 * rectHyperbolaCenter M' 0) =
          2 * y₃ * c * M' 0 0 ^ 2 + 2 * M' 0 1 * (M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ -
            M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃) := by
        rw [rectHyperbolaCenter_zero, hm02, hm12, h11]
        have h1 : (M' 0 0 ^ 2 + M' 0 1 ^ 2) * (2 * y₃) * (2 *
            (-(M' 0 0 * (-(M' 0 0 * c) / 2) + M' 0 1 * (-(M' 0 0 * x₃ ^ 2 +
              2 * M' 0 1 * x₃ * y₃ + -M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃) / (2 * y₃))) /
                (M' 0 0 ^ 2 + M' 0 1 ^ 2))) =
            ((M' 0 0 ^ 2 + M' 0 1 ^ 2) / (M' 0 0 ^ 2 + M' 0 1 ^ 2)) *
              (2 * y₃ * (M' 0 0 * c) * M' 0 0 +
                2 * M' 0 1 * ((2 * y₃) * ((M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ +
                  -M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃) / (2 * y₃)))) := by ring
        rw [h1, div_self hD, one_mul, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hy₃)]; ring
      have hZ1 : (M' 0 0 ^ 2 + M' 0 1 ^ 2) * (2 * y₃) * (2 * rectHyperbolaCenter M' 1) =
          2 * y₃ * c * M' 0 0 * M' 0 1 - 2 * M' 0 0 * (M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ -
            M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃) := by
        rw [rectHyperbolaCenter_one, hm02, hm12, h11]
        have h1 : (M' 0 0 ^ 2 + M' 0 1 ^ 2) * (2 * y₃) * (2 *
            (-(M' 0 1 * (-(M' 0 0 * c) / 2) - M' 0 0 * (-(M' 0 0 * x₃ ^ 2 +
              2 * M' 0 1 * x₃ * y₃ + -M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃) / (2 * y₃))) /
                (M' 0 0 ^ 2 + M' 0 1 ^ 2))) =
            ((M' 0 0 ^ 2 + M' 0 1 ^ 2) / (M' 0 0 ^ 2 + M' 0 1 ^ 2)) *
              (2 * y₃ * M' 0 1 * (M' 0 0 * c) -
                2 * M' 0 0 * ((2 * y₃) * ((M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ +
                  -M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃) / (2 * y₃)))) := by ring
        rw [h1, div_self hD, one_mul, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hy₃)]; ring
      set dB := x₃ * py - y₃ * px
      set dX := c * (py - y₃) - dB
      have hXx_cl : dB * py * dX * (e' (orthocenterTriangleA hA).orthocenter 0) =
          (px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) *
            (px * (c - px) * dB + (x₃ * px + y₃ * py) * (px - x₃) * py) := by
        rw [hXx]; exact mul_div_cancel₀ _ (mul_ne_zero (mul_ne_zero hdB hpy) hdX)
      have hXy_cl : dB * py * dX * (e' (orthocenterTriangleA hA).orthocenter 1) =
          py * ((px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) * y₃ *
            (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py)) := by
        have h1 : dB * py * dX * (e' (orthocenterTriangleA hA).orthocenter 1) =
            py * (dB * dX * (e' (orthocenterTriangleA hA).orthocenter 1)) := by ring
        rw [h1, hXy, mul_div_cancel₀ _ (mul_ne_zero hdB hdX)]
      set K := (M' 0 0 ^ 2 + M' 0 1 ^ 2) * (2 * y₃)
      have hK : K ≠ 0 := mul_ne_zero hD (mul_ne_zero two_ne_zero hy₃)
      have hdB_py_dX : dB * py * dX ≠ 0 := mul_ne_zero (mul_ne_zero hdB hpy) hdX
      dsimp only [K, dX, dB] at hZ0 hZ1 hXx_cl hXy_cl hK hdB_py_dX ⊢
      change M' 0 0 * (px ^ 2 * y₃ - py ^ 2 * y₃ - c * px * y₃ -
          (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * py) + 2 * M' 0 1 * (px - x₃) * py * y₃ = 0 at hP_rel
      change (rectHyperbolaCenter M' 0 - e' (orthocenterTriangleA hA).orthocenter 0 +
              rectHyperbolaCenter M' 0 - x₃) *
            (rectHyperbolaCenter M' 1 - py + rectHyperbolaCenter M' 1 - py) -
          (rectHyperbolaCenter M' 1 - e' (orthocenterTriangleA hA).orthocenter 1 +
              rectHyperbolaCenter M' 1 - x₃ * (c - x₃) / y₃) *
            (rectHyperbolaCenter M' 0 - px + rectHyperbolaCenter M' 0 - px) = 0
      clear_value dX dB K px py
      generalize rectHyperbolaCenter M' 0 = z0 at hZ0 ⊢
      generalize rectHyperbolaCenter M' 1 = z1 at hZ1 ⊢
      generalize e' (orthocenterTriangleA hA).orthocenter 0 = X0 at hXx_cl ⊢
      generalize e' (orthocenterTriangleA hA).orthocenter 1 = X1 at hXy_cl ⊢
      generalize M' 0 0 = m00 at hZ0 hZ1 hP_rel hK ⊢
      generalize M' 0 1 = m01 at hZ0 hZ1 hP_rel hK ⊢
      set Dx := (x₃ * py - y₃ * px) * py * (c * (py - y₃) - (x₃ * py - y₃ * px))
      have hDx_eq : Dx = (x₃ * py - y₃ * px) * py * (c * (py - y₃) - (x₃ * py - y₃ * px)) := rfl
      change Dx * X0 = _ at hXx_cl
      change Dx * X1 = _ at hXy_cl
      change Dx ≠ 0 at hdB_py_dX
      clear_value Dx
      set A0 := Dx * X0 + x₃ * Dx - 2 * px * Dx
      set B1 := y₃ * (Dx * X1) + x₃ * (c - x₃) * Dx - 2 * y₃ * py * Dx
      have hA0_eq : A0 = (px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) *
            (px * (c - px) * (x₃ * py - y₃ * px) + (x₃ * px + y₃ * py) * (px - x₃) * py) +
          (x₃ - 2 * px) * Dx := by
        dsimp only [A0]; rw [hXx_cl]; ring
      have hB1_eq : B1 = y₃ * (py * ((px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) * y₃ *
            (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py))) +
          (x₃ * (c - x₃) - 2 * y₃ * py) * Dx := by
        dsimp only [B1]; rw [hXy_cl]; ring
      clear_value A0 B1
      set Lm00 := 2 * c * B1 + 2 * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * A0 +
        (4 * y₃ * py * A0 - 4 * px * B1)
      set Lm11 := 4 * x₃ * B1 + (4 * y₃ * py * A0 - 4 * px * B1)
      set yLm01 := 2 * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * B1 - 2 * y₃ ^ 2 * c * A0 + 4 * x₃ * y₃ ^ 2 * A0
      have hLm00 : Lm00 = 2 * c * B1 + 2 * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * A0 +
          (4 * y₃ * py * A0 - 4 * px * B1) := rfl
      have hyLm01 : yLm01 =
          2 * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * B1 - 2 * y₃ ^ 2 * c * A0 + 4 * x₃ * y₃ ^ 2 * A0 := rfl
      have hLm11 : Lm11 = 4 * x₃ * B1 + (4 * y₃ * py * A0 - 4 * px * B1) := rfl
      clear_value Lm00 Lm11 yLm01
      set P0 := px ^ 2 * y₃ - py ^ 2 * y₃ - c * px * y₃ - (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * py
      set P1 := (px - x₃) * py * y₃
      have hP0_eq : P0 =
          px ^ 2 * y₃ - py ^ 2 * y₃ - c * px * y₃ - (x₃ ^ 2 - y₃ ^ 2 - c * x₃) * py := rfl
      have hP1_eq : P1 = (px - x₃) * py * y₃ := rfl
      change m00 * P0 + 2 * m01 * (px - x₃) * py * y₃ = 0 at hP_rel
      replace hP_rel : m00 * P0 + 2 * m01 * P1 = 0 := by dsimp only [P1]; linear_combination hP_rel
      clear_value P0 P1
      have hquad_lin : P0 * (2 * P1) * yLm01 - y₃ * ((2 * P1) ^ 2 * Lm00 + P0 ^ 2 * Lm11) =
          (P0 * (2 * P1) * (-2 * y₃ ^ 2 * c + 4 * x₃ * y₃ ^ 2) -
            y₃ * ((2 * P1) ^ 2 * (2 * (x₃ ^ 2 - y₃ ^ 2 - c * x₃) + 4 * y₃ * py) +
              P0 ^ 2 * (4 * y₃ * py))) * A0 +
          (P0 * (2 * P1) * (2 * (x₃ ^ 2 - y₃ ^ 2 - c * x₃)) -
            y₃ * ((2 * P1) ^ 2 * (2 * c - 4 * px) + P0 ^ 2 * (4 * x₃ - 4 * px))) * B1 := by
        rw [hLm00, hyLm01, hLm11]; ring
      have hquad_rel : P0 * (2 * P1) * yLm01 = y₃ * ((2 * P1) ^ 2 * Lm00 + P0 ^ 2 * Lm11) := by
        have h0 : P0 * (2 * P1) * yLm01 - y₃ * ((2 * P1) ^ 2 * Lm00 + P0 ^ 2 * Lm11) = 0 := by
          rw [hquad_lin, hP0_eq, hP1_eq, hA0_eq, hB1_eq, hDx_eq]; ring
        linear_combination h0
      have hquad_zero : y₃ * (m00 ^ 2 * Lm00 + m01 ^ 2 * Lm11) + m00 * m01 * yLm01 = 0 := by
        by_cases hP1_0 : P1 = 0
        · have hpx_x3 : px = x₃ := by
            have h0 : (px - x₃) * py * y₃ = 0 := hP1_eq ▸ hP1_0
            have h1 := ((mul_eq_zero.mp h0).resolve_right hy₃)
            exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hpy)
          have hA0_x3 : A0 = 0 := by rw [hA0_eq, hDx_eq, hpx_x3]; ring
          have hLm11_0 : Lm11 = 0 := by rw [hLm11, hA0_x3, hpx_x3]; ring
          rw [hP1_0, mul_zero, add_zero] at hP_rel
          rcases mul_eq_zero.mp hP_rel with hm00_0 | hP0_0
          · rw [hm00_0, hLm11_0]; ring
          · have hP0_fac : -(y₃ - py) * (x₃ ^ 2 + y₃ * py - c * x₃) = 0 := by
              have h0 := hP0_eq ▸ hP0_0; rw [hpx_x3] at h0; linear_combination -h0
            have hB1_x3 : B1 = 0 := by
              have hB1_fac : B1 = py * (py - y₃) ^ 2 * (x₃ ^ 2 + y₃ * py - c * x₃) ^ 2 := by
                rw [hB1_eq, hDx_eq, hpx_x3]; ring
              rw [hB1_fac]
              rcases mul_eq_zero.mp hP0_fac with hy_eq | hq_eq
              · have hpy_y3 : py = y₃ := by linear_combination hy_eq
                rw [hpy_y3]; ring
              · rw [hq_eq]; ring
            have hLm00_0 : Lm00 = 0 := by rw [hLm00, hA0_x3, hB1_x3]; ring
            have hyLm01_0 : yLm01 = 0 := by rw [hyLm01, hA0_x3, hB1_x3]; ring
            rw [hLm00_0, hyLm01_0, hLm11_0]; ring
        · by_cases hP0_0 : P0 = 0
          · rw [hP0_0, mul_zero, zero_add] at hP_rel
            have hm01_0 : m01 = 0 :=
              (mul_eq_zero.mp ((mul_eq_zero.mp hP_rel).resolve_right hP1_0)).resolve_left
                two_ne_zero
            rw [hP0_0] at hquad_rel
            have hLm00_0 : Lm00 = 0 :=
              (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -hquad_rel :
                y₃ * ((2 * P1) ^ 2 * Lm00) = 0)).resolve_left hy₃)).resolve_left
                (pow_ne_zero 2 (mul_ne_zero two_ne_zero hP1_0))
            rw [hm01_0, hLm00_0]; ring
          · have hmul_q : (P0 * (2 * P1)) *
                (y₃ * (m00 ^ 2 * Lm00 + m01 ^ 2 * Lm11) + m00 * m01 * yLm01) =
                (y₃ * (2 * P1 * Lm00 * m00 + P0 * Lm11 * m01)) * (m00 * P0 + 2 * m01 * P1) +
                  m00 * m01 *
                    (P0 * (2 * P1) * yLm01 - y₃ * ((2 * P1) ^ 2 * Lm00 + P0 ^ 2 * Lm11)) := by
              ring
            rw [hP_rel, mul_zero, zero_add, sub_eq_zero.mpr hquad_rel, mul_zero] at hmul_q
            exact (mul_eq_zero.mp hmul_q).resolve_left
              (mul_ne_zero hP0_0 (mul_ne_zero two_ne_zero hP1_0))
      have hnum : y₃ * (((m00 ^ 2 + m01 ^ 2) * (2 * y₃) * Dx) *
          ((z0 - X0 + z0 - x₃) * (z1 - py + z1 - py) -
          (z1 - X1 + z1 - x₃ * (c - x₃) / y₃) * (z0 - px + z0 - px))) = 0 := by
        have hstep : y₃ * (((m00 ^ 2 + m01 ^ 2) * (2 * y₃) * Dx) *
            ((z0 - X0 + z0 - x₃) * (z1 - py + z1 - py) -
            (z1 - X1 + z1 - x₃ * (c - x₃) / y₃) * (z0 - px + z0 - px))) =
            ((m00 ^ 2 + m01 ^ 2) * (2 * y₃) * (2 * z0)) * B1 -
            y₃ * (((m00 ^ 2 + m01 ^ 2) * (2 * y₃) * (2 * z1)) * A0) +
            (m00 ^ 2 + m01 ^ 2) * (2 * y₃) *
              (2 * y₃ * py * (Dx * X0 + x₃ * Dx) -
                2 * px * (y₃ * (Dx * X1) + x₃ * (c - x₃) * Dx)) := by
          have hy_div : y₃ * (x₃ * (c - x₃) / y₃) = x₃ * (c - x₃) := mul_div_cancel₀ _ hy₃
          rw [hA0_eq, hB1_eq, ← hXx_cl, ← hXy_cl]
          linear_combination (2 * z0 - 2 * px) * (m00 ^ 2 + m01 ^ 2) * (2 * y₃) * Dx * hy_div
        rw [hstep, hZ0, hZ1]
        have hlin_m : (2 * y₃ * c * m00 ^ 2 + 2 * m01 * (m00 * x₃ ^ 2 + 2 * m01 * x₃ * y₃ -
              m00 * y₃ ^ 2 - m00 * c * x₃)) * B1 -
            y₃ * ((2 * y₃ * c * m00 * m01 - 2 * m00 * (m00 * x₃ ^ 2 + 2 * m01 * x₃ * y₃ -
              m00 * y₃ ^ 2 - m00 * c * x₃)) * A0) +
            (m00 ^ 2 + m01 ^ 2) * (2 * y₃) *
              (2 * y₃ * py * (Dx * X0 + x₃ * Dx) -
                2 * px * (y₃ * (Dx * X1) + x₃ * (c - x₃) * Dx)) =
            y₃ * (m00 ^ 2 * Lm00 + m01 ^ 2 * Lm11) + m00 * m01 * yLm01 := by
          rw [hLm00, hyLm01, hLm11, hA0_eq, hB1_eq, ← hXx_cl, ← hXy_cl]; ring
        rw [hlin_m, hquad_zero]
      have hnum0 := (mul_eq_zero.mp hnum).resolve_left hy₃
      exact (mul_eq_zero.mp hnum0).resolve_left (mul_ne_zero hK hdB_py_dX)
    have hdc := hdet_cross (e' X') (e' T.orthocenter) (e' P') (e' P₀)
    simp only [hϕ] at hdc; rw [hcross_chart, mul_zero] at hdc; exact sub_eq_zero.mp hdc
  refine ⟨hcross, fun hHX' hPP' ↦ ?_⟩
  rw [AffineSubspace.parallel_iff_direction_eq_and_eq_bot_iff_eq_bot]
  refine ⟨?_, ⟨fun hbot ↦ absurd (left_mem_affineSpan_pair ℝ T.orthocenter X')
      (hbot ▸ Set.notMem_empty _),
    fun hbot ↦ absurd (left_mem_affineSpan_pair ℝ P₀ P') (hbot ▸ Set.notMem_empty _)⟩⟩
  rw [direction_affineSpan, direction_affineSpan, vectorSpan_pair, vectorSpan_pair]
  set u := e X' -ᵥ e T.orthocenter; set v := e P' -ᵥ e P₀
  have hu_zero : u 0 = e X' 0 - e T.orthocenter 0 := rfl
  have hu_one : u 1 = e X' 1 - e T.orthocenter 1 := rfl
  have hv_zero : v 0 = e P' 0 - e P₀ 0 := rfl
  have hv_one : v 1 = e P' 1 - e P₀ 1 := rfl
  have hu0 : u ≠ 0 := fun h0' ↦ hHX' <| e.injective <| (vsub_eq_zero_iff_eq.mp h0').symm
  have hv0 : v ≠ 0 := fun h0' ↦ hPP' <| e.injective <| (vsub_eq_zero_iff_eq.mp h0').symm
  have hprop : ∃ r : ℝ, r ≠ 0 ∧ v = r • u := by
    by_cases hu00 : u 0 ≠ 0
    · refine ⟨v 0 / u 0, fun hr ↦ hv0 ?_, ?_⟩
      · have hv00 : v 0 = 0 := (div_eq_zero_iff.mp hr).resolve_right hu00
        refine fin2_ext_eq hv00 ?_
        have hc := hcross; rw [← hu_zero, ← hu_one, ← hv_zero, ← hv_one, hv00, mul_zero] at hc
        exact (mul_eq_zero.mp hc).resolve_left hu00
      · refine fin2_ext_eq (by simp [div_mul_cancel₀ _ hu00]) ?_
        change v 1 = (v 0 / u 0) * u 1; field_simp [hu00]
        linarith [show u 0 * v 1 = u 1 * v 0 by
          rw [hu_zero, hu_one, hv_zero, hv_one]; exact hcross]
    · push Not at hu00; have hu01 : u 1 ≠ 0 := fun h1' ↦ hu0 (fin2_ext_eq hu00 h1')
      refine ⟨v 1 / u 1, fun hr ↦ hv0 ?_, ?_⟩
      · have hv01 : v 1 = 0 := (div_eq_zero_iff.mp hr).resolve_right hu01
        refine fin2_ext_eq ?_ hv01
        have hc := hcross
        rw [← hu_zero, ← hu_one, ← hv_zero, ← hv_one, hu00, zero_mul, zero_eq_mul] at hc
        exact hc.resolve_left hu01
      · refine fin2_ext_eq ?_ (by simp [div_mul_cancel₀ _ hu01])
        change v 0 = (v 1 / u 1) * u 0; field_simp [hu01]
        linarith [show u 0 * v 1 = u 1 * v 0 by
          rw [hu_zero, hu_one, hv_zero, hv_one]; exact hcross]
  rcases hprop with ⟨r, hr, hvr⟩
  have hvec_eq : P₀ -ᵥ P' = r • (T.orthocenter -ᵥ X') := by
    apply e.linearIsometryEquiv.injective
    have hm1 : e.linearIsometryEquiv (P₀ -ᵥ P') = -v := by
      change e.linearIsometryEquiv (P₀ -ᵥ P') = -(e P' -ᵥ e P₀)
      exact (e.map_vsub P₀ P').trans (neg_vsub_eq_vsub_rev (e P') (e P₀)).symm
    have hm2 : e.linearIsometryEquiv (T.orthocenter -ᵥ X') = -u := by
      change e.linearIsometryEquiv (T.orthocenter -ᵥ X') = -(e X' -ᵥ e T.orthocenter)
      exact (e.map_vsub T.orthocenter X').trans
        (neg_vsub_eq_vsub_rev (e X') (e T.orthocenter)).symm
    rw [map_smul, hm1, hm2, hvr, smul_neg]
  rw [hvec_eq, Submodule.span_singleton_smul_eq (IsUnit.mk0 r hr)]


end SectionTwoCharts

end Papers.arxiv_2312_02024
