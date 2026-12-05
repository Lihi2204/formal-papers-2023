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

public import Papers.arxiv_2312_02024.OrthologicCharts

/-!
# Orthologic Triangles Inscribed in a Rectangular Hyperbola

Formalization of `Proposition 2.3` of `arXiv:2312.02024v1` (*Concyclic Centroids and the
Anti-Fuhrmann Triangle* by Sudharshan K and Shantanu Nene):

* Orthologic triangles inscribed in a nondegenerate rectangular hyperbola: if $A, B, C, D, E, F$
  lie on $\mathcal{H}$ and one orthology center $P$ lies on $\mathcal{H}$, then the second
  orthology center $Q$ also lies on $\mathcal{H}$ (`Proposition 2.3`:
  `orthologic_triangles_other_orthology_center_mem_rectHyperbola`).

## Main declarations
* `Papers.arxiv_2312_02024.orthologic_triangles_other_orthology_center_mem_rectHyperbola`

## Source correspondence
* `main.tex` (`arXiv:2312.02024v1`):
  - Subsection 2.1 (`\label{prop:orthologic}`, lines 182–188):
    `orthologic_triangles_other_orthology_center_mem_rectHyperbola`.

## Formalization Notes
None.
-/

public section

open Affine EuclideanGeometry Matrix
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2312_02024

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

section SectionTwoHyperbola

private lemma inner_vsub_orthocenter_eq_zero (T : Affine.Triangle ℝ P) :
    ⟪T.points 0 -ᵥ T.orthocenter, T.points 1 -ᵥ T.points 2⟫ = 0 := by
  have hc : ({1, 2}ᶜ : Finset (Fin 3)) = {0} := by decide
  have hmem := T.orthocenter_mem_altitude (i₁ := 0)
  rw [T.altitude_eq_mongePlane (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide),
    Affine.Simplex.mongePlane_def, AffineSubspace.mem_inf_iff, hc,
    Finset.centroid_singleton, ← AffineSubspace.vsub_right_mem_direction_iff_mem
      (AffineSubspace.self_mem_mk' _ _), AffineSubspace.direction_mk',
    Submodule.mem_orthogonal'] at hmem
  have h0 := hmem.1 (T.points 1 -ᵥ T.points 2) (Submodule.mem_span_singleton_self _)
  rw [← neg_vsub_eq_vsub_rev T.orthocenter (T.points 0), inner_neg_left, h0, neg_zero]

private lemma orthocenter_swap01 [Fact (Module.finrank ℝ V = 2)]
    {A B C : P} (h1 : AffineIndependent ℝ ![A, B, C]) (h2 : AffineIndependent ℝ ![B, A, C]) :
    (mkTriangle h1).orthocenter = (mkTriangle h2).orthocenter := by
  have hAB : A ≠ B := h1.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  obtain ⟨e, heA, heB⟩ := exists_unitBase_chart (V := V) hAB
  set c := dist A B; have hc : c ≠ 0 := (dist_pos.mpr hAB).ne'
  set x₃ := e C 0; set y₃ := e C 1; have heC : e C = !₂[x₃, y₃] := eucl_eq_pair _
  have hy₃ : y₃ ≠ 0 := by
    have hd := (affineIndependent_eucl_iff _ _ _).mp (map_affineIndependent_eucl e h1)
    simp only [heA, heB, heC, Matrix.cons_val_zero, Matrix.cons_val_one] at hd
    exact fun h0 ↦ hd (by rw [h0]; ring)
  apply e.injective
  rw [mkTriangle_orthocenter_coord e h1 heA heB heC, mkTriangle_orthocenter_coord e h2 heB heA heC]
  refine fin2_ext_eq ?_ ?_
  · rw [cons_two_zero, cons_two_zero]; field_simp [hc, hy₃]; ring
  · rw [cons_two_one, cons_two_one]; field_simp [hc, hy₃]; ring

private lemma orthologic_case_A_perpB [Fact (Module.finrank ℝ V = 2)] {A B C D F P₀ : P}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hHA : AffineIndependent ℝ ![B, P₀, C]) (hHB : AffineIndependent ℝ ![C, P₀, A])
    (hHC : AffineIndependent ℝ ![P₀, A, B])
    (hA : AffineIndependent ℝ ![A, subOrthocenterB hHB, subOrthocenterC hHC])
    (hD_eq : D = subOrthocenterA hHA) (hF_eq : F = subOrthocenterC hHC) :
    ⟪B -ᵥ (orthocenterTriangleA hA).orthocenter, F -ᵥ D⟫ = 0 := by
  obtain ⟨e', c, x₃, y₃, px, py, hc, heA, heB, heC, heP⟩ :=
    exists_unitBase_quad (A := A) (B := B) (hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)) C P₀
  obtain ⟨hdA, hdB, hpy, hwx, hwy, _, _, hvx, hvy⟩ :=
    orthocenterTriangles_coords e' hc heA heB heC heP hHA hHB hHC
  obtain ⟨_, _, hdX, hXx, hXy⟩ :=
    orthocenterTriangleA_unitBase_coord e' hc heA heB heC heP hHA hHB hHC hA
  rw [← e'.linearIsometryEquiv.inner_map_map, e'.map_vsub, e'.map_vsub, eucl_inner_eq,
    vsub_eq_sub, vsub_eq_sub, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
    hF_eq, hD_eq, heB, cons_two_zero, cons_two_one, hvx]
  set dA := (px - c) * y₃ - py * (x₃ - c)
  set dB := x₃ * py - y₃ * px
  set dX := c * (py - y₃) - dB
  have h1 : dA * (px - e' (subOrthocenterA hHA) 0) =
      px * dA - ((px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py) := by
    rw [hwx]; field_simp [hdA]
  have h2 : dA * py * (e' (subOrthocenterC hHC) 1 - e' (subOrthocenterA hHA) 1) =
      px * (c - px) * dA -
        py * ((px - c) * (px * x₃ + py * y₃ - c * px) -
          (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) := by
    rw [hvy, hwy]; field_simp [hdA, hpy]
  have h3 : dB * py * dX * (c - e' (orthocenterTriangleA hA).orthocenter 0) =
      c * dB * py * dX - (px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) *
        (px * (c - px) * dB + (x₃ * px + y₃ * py) * (px - x₃) * py) := by
    rw [hXx]; field_simp [hdB, hpy, hdX]
  have h4 : dB * dX * (0 - e' (orthocenterTriangleA hA).orthocenter 1) =
      -((px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) * y₃ *
        (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py)) := by
    rw [hXy]; field_simp [hdB, hdX]; ring
  have hprod : (dB * py * dX * (c - e' (orthocenterTriangleA hA).orthocenter 0)) *
        (dA * py * (px - e' (subOrthocenterA hHA) 0)) +
      (dB * py * dX * (0 - e' (orthocenterTriangleA hA).orthocenter 1)) *
        (dA * py * (e' (subOrthocenterC hHC) 1 - e' (subOrthocenterA hHA) 1)) = 0 := by
    have h1' : dA * py * (px - e' (subOrthocenterA hHA) 0) =
        py * (px * dA -
          ((px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py)) := by
      linear_combination py * h1
    have h4' : dB * py * dX * (0 - e' (orthocenterTriangleA hA).orthocenter 1) =
        -(py * ((px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) * y₃ *
          (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py))) := by
      linear_combination py * h4
    rw [h3, h1', h4', h2]; dsimp only [dX, dB, dA]; ring
  have hden : (dB * py * dX) * (dA * py) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hdB hpy) hdX) (mul_ne_zero hdA hpy)
  exact (mul_eq_zero.mp (by linear_combination hprod :
    ((dB * py * dX) * (dA * py)) *
      ((c - e' (orthocenterTriangleA hA).orthocenter 0) *
          (px - e' (subOrthocenterA hHA) 0) +
        (0 - e' (orthocenterTriangleA hA).orthocenter 1) *
          (e' (subOrthocenterC hHC) 1 - e' (subOrthocenterA hHA) 1)) = 0)).resolve_left hden

private lemma orthologic_perpC_coord {c x₃ y₃ px py dA dB dX qX : ℝ}
    (hdA : dA ≠ 0) (hdB : dB ≠ 0) (hpy : py ≠ 0) (hdX : dX ≠ 0)
    (hdA_eq : dA = (px - c) * y₃ - py * (x₃ - c)) (hdB_eq : dB = x₃ * py - y₃ * px)
    (hdX_eq : dX = c * (py - y₃) - dB)
    (hqX_eq : qX = px ^ 2 + py ^ 2 - c * px - x₃ * px - y₃ * py + c * x₃) :
    let wx := ((px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py) / dA
    let wy :=
      ((px - c) * (px * x₃ + py * y₃ - c * px) - (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) / dA
    let ux := ((x₃ * px + y₃ * py) * (py - y₃)) / dB
    let uy := (-(x₃ * px + y₃ * py) * (px - x₃)) / dB
    let Xx := (qX * (px * (c - px) * dB + (x₃ * px + y₃ * py) * (px - x₃) * py)) / (dB * py * dX)
    let Xy := (qX * y₃ * (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py)) / (dB * dX)
    (x₃ - Xx) * (wx - ux) + (y₃ - Xy) * (wy - uy) = 0 := by
  intro wx wy ux uy Xx Xy
  have h1 : dA * dB * (wx - ux) =
      ((px * x₃ + py * y₃ - x₃ * c) * y₃ - (px * x₃ + py * y₃ - c * px) * py) * dB -
      ((x₃ * px + y₃ * py) * (py - y₃)) * dA := by dsimp only [wx, ux]; field_simp [hdA, hdB]
  have h2 : dA * dB * (wy - uy) =
      ((px - c) * (px * x₃ + py * y₃ - c * px) - (x₃ - c) * (px * x₃ + py * y₃ - x₃ * c)) * dB -
      (-(x₃ * px + y₃ * py) * (px - x₃)) * dA := by dsimp only [wy, uy]; field_simp [hdA, hdB]
  have h3 : dB * py * dX * (x₃ - Xx) =
      x₃ * dB * py * dX - qX * (px * (c - px) * dB + (x₃ * px + y₃ * py) * (px - x₃) * py) := by
    dsimp only [Xx]; field_simp [hdB, hpy, hdX]
  have h4 : dB * py * dX * (y₃ - Xy) =
      py * (y₃ * dB * dX - qX * y₃ * (px ^ 2 + py ^ 2 - x₃ * px - y₃ * py)) := by
    dsimp only [Xy]; field_simp [hdB, hdX]
  have hprod : (dA * dB * (wx - ux)) * (dB * py * dX * (x₃ - Xx)) +
      (dA * dB * (wy - uy)) * (dB * py * dX * (y₃ - Xy)) = 0 := by
    rw [h1, h2, h3, h4, hqX_eq, hdX_eq, hdB_eq, hdA_eq]; ring
  have hden : (dA * dB) * (dB * py * dX) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hdA hdB) (mul_ne_zero (mul_ne_zero hdB hpy) hdX)
  exact (mul_eq_zero.mp (by linear_combination hprod :
    ((dA * dB) * (dB * py * dX)) * ((x₃ - Xx) * (wx - ux) + (y₃ - Xy) * (wy - uy)) =
      0)).resolve_left hden

private lemma orthologic_case_A_perpC [Fact (Module.finrank ℝ V = 2)] {A B C D E P₀ : P}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hHA : AffineIndependent ℝ ![B, P₀, C]) (hHB : AffineIndependent ℝ ![C, P₀, A])
    (hHC : AffineIndependent ℝ ![P₀, A, B])
    (hA : AffineIndependent ℝ ![A, subOrthocenterB hHB, subOrthocenterC hHC])
    (hD_eq : D = subOrthocenterA hHA) (hE_eq : E = subOrthocenterB hHB) :
    ⟪C -ᵥ (orthocenterTriangleA hA).orthocenter, D -ᵥ E⟫ = 0 := by
  obtain ⟨e', c, x₃, y₃, px, py, hc, heA, heB, heC, heP⟩ :=
    exists_unitBase_quad (A := A) (B := B) (hABC.injective.ne (by decide : (0 : Fin 3) ≠ 1)) C P₀
  obtain ⟨hdA, hdB, hpy, hwx, hwy, hux, huy, _, _⟩ :=
    orthocenterTriangles_coords e' hc heA heB heC heP hHA hHB hHC
  obtain ⟨_, _, hdX, hXx, hXy⟩ :=
    orthocenterTriangleA_unitBase_coord e' hc heA heB heC heP hHA hHB hHC hA
  rw [← e'.linearIsometryEquiv.inner_map_map, e'.map_vsub, e'.map_vsub, eucl_inner_eq,
    vsub_eq_sub, vsub_eq_sub, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
    hD_eq, hE_eq, heC, cons_two_zero, cons_two_one, hXx, hXy, hwx, hwy, hux, huy]
  exact orthologic_perpC_coord hdA hdB hpy hdX rfl rfl rfl rfl

private lemma orthologic_case_A [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) (hMdet : M.det ≠ 0)
    {A B C D E F P₀ : P}
    (hABC : AffineIndependent ℝ ![A, B, C])
    (hA_con : A ∈ ConicOn e M) (hB_con : B ∈ ConicOn e M) (hC_con : C ∈ ConicOn e M)
    (hP_con : P₀ ∈ ConicOn e M)
    (hHA : AffineIndependent ℝ ![B, P₀, C]) (hHB : AffineIndependent ℝ ![C, P₀, A])
    (hHC : AffineIndependent ℝ ![P₀, A, B])
    (hD_eq : D = subOrthocenterA hHA) (hE_eq : E = subOrthocenterB hHB)
    (hF_eq : F = subOrthocenterC hHC) (hAE : A ≠ E) (hAF : A ≠ F) (hEF : E ≠ F) :
    ∃ Q : P, Q ∈ ConicOn e M ∧
      ⟪A -ᵥ Q, E -ᵥ F⟫ = 0 ∧ ⟪B -ᵥ Q, F -ᵥ D⟫ = 0 ∧ ⟪C -ᵥ Q, D -ᵥ E⟫ = 0 := by
  have hMsym := ((isRectangularHyperbola_def M).mp hM).1
  have hE_con : E ∈ ConicOn e M := hE_eq ▸ subOrthocenterB_mem_conicOn e hM hA_con hC_con hP_con hHB
  have hF_con : F ∈ ConicOn e M := hF_eq ▸ subOrthocenterC_mem_conicOn e hM hA_con hB_con hP_con hHC
  have hA : AffineIndependent ℝ ![A, subOrthocenterB hHB, subOrthocenterC hHC] := by
    rw [← hE_eq, ← hF_eq]; exact unmap_affineIndependent_eucl e <|
      not_collinear_of_isOnConic hMsym hMdet (e.injective.ne hAE) (e.injective.ne hEF)
        (e.injective.ne hAF.symm) ((mem_conicOn_iff e M A).mp hA_con)
        ((mem_conicOn_iff e M E).mp hE_con) ((mem_conicOn_iff e M F).mp hF_con)
  have hpA : ⟪A -ᵥ (orthocenterTriangleA hA).orthocenter, E -ᵥ F⟫ = 0 := by
    have hp := inner_vsub_orthocenter_eq_zero (mkTriangle hA)
    rw [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two,
      ← orthocenterTriangleA_def] at hp; rw [hE_eq, hF_eq]; exact hp
  let T := mkTriangle hABC
  have hT0 : T.points 0 = A := mkTriangle_points_zero hABC
  have hT1 : T.points 1 = B := mkTriangle_points_one hABC
  have hT2 : T.points 2 = C := mkTriangle_points_two hABC
  have hHA' : AffineIndependent ℝ ![T.points 1, P₀, T.points 2] := by rwa [hT1, hT2]
  have hHB' : AffineIndependent ℝ ![T.points 2, P₀, T.points 0] := by rwa [hT2, hT0]
  have hHC' : AffineIndependent ℝ ![P₀, T.points 0, T.points 1] := by rwa [hT0, hT1]
  have hsubB : subOrthocenterB hHB' = subOrthocenterB hHB := by
    rw [subOrthocenterB_def, subOrthocenterB_def]; congr 1
    rw [mkTriangle_def, mkTriangle_def]; congr 1; ext i; fin_cases i <;> simp [hT0, hT2]
  have hsubC : subOrthocenterC hHC' = subOrthocenterC hHC := by
    rw [subOrthocenterC_def, subOrthocenterC_def]; congr 1
    rw [mkTriangle_def, mkTriangle_def]; congr 1; ext i; fin_cases i <;> simp [hT0, hT1]
  have hpts_eq : ![T.points 0, subOrthocenterB hHB', subOrthocenterC hHC'] =
      ![A, subOrthocenterB hHB, subOrthocenterC hHC] := by
    ext i; fin_cases i
    · exact hT0
    · exact hsubB
    · exact hsubC
  have hA' : AffineIndependent ℝ ![T.points 0, subOrthocenterB hHB', subOrthocenterC hHC'] :=
    hpts_eq ▸ hA
  have hQ_con := orthocenterTriangles_common_orthocenter_mem_rectHyperbola e hM T
    (hT0 ▸ hA_con) (hT1 ▸ hB_con) (hT2 ▸ hC_con) hP_con hHA' hHB' hHC' hA'
  have hQ_eq : (orthocenterTriangleA hA').orthocenter = (orthocenterTriangleA hA).orthocenter := by
    rw [orthocenterTriangleA_def, orthocenterTriangleA_def, mkTriangle_def, mkTriangle_def]
    exact congrArg (fun T₀ : Affine.Triangle ℝ P ↦ T₀.orthocenter)
      (Affine.Simplex.ext (fun i ↦ congrFun hpts_eq i))
  exact ⟨(orthocenterTriangleA hA).orthocenter, hQ_eq ▸ hQ_con, hpA,
    orthologic_case_A_perpB hABC hHA hHB hHC hA hD_eq hF_eq,
    orthologic_case_A_perpC hABC hHA hHB hHC hA hD_eq hE_eq⟩

private lemma orthologic_P_eq_first_vertex [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) (hMdet : M.det ≠ 0)
    {A B C D E F : P}
    (hABC : AffineIndependent ℝ ![A, B, C]) (hDEF : AffineIndependent ℝ ![D, E, F])
    (hA : A ∈ ConicOn e M) (hB : B ∈ ConicOn e M) (hC : C ∈ ConicOn e M)
    (hD : D ∈ ConicOn e M) (hE : E ∈ ConicOn e M) (hF : F ∈ ConicOn e M)
    (hAD : A ≠ D) (hAE : A ≠ E) (hAF : A ≠ F)
    (horth0 : ⟪D -ᵥ A, B -ᵥ C⟫ = 0)
    (horth1 : ⟪E -ᵥ A, C -ᵥ A⟫ = 0)
    (horth2 : ⟪F -ᵥ A, A -ᵥ B⟫ = 0) :
    ∃ Q : P, Q ∈ ConicOn e M ∧ ⟪A -ᵥ Q, E -ᵥ F⟫ = 0 ∧ ⟪B -ᵥ Q, F -ᵥ D⟫ = 0 ∧
      ⟪C -ᵥ Q, D -ᵥ E⟫ = 0 := by
  have hMsym := ((isRectangularHyperbola_def M).mp hM).1
  have hEF : E ≠ F := hDEF.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hAEF : AffineIndependent ℝ ![A, E, F] := unmap_affineIndependent_eucl e <|
    not_collinear_of_isOnConic hMsym hMdet (e.injective.ne hAE) (e.injective.ne hEF)
      (e.injective.ne hAF.symm) ((mem_conicOn_iff e M A).mp hA)
      ((mem_conicOn_iff e M E).mp hE) ((mem_conicOn_iff e M F).mp hF)
  set Q := (mkTriangle hAEF).orthocenter
  have hQ_con : Q ∈ ConicOn e M := rectangularHyperbola_contains_orthocenter e hM (mkTriangle hAEF)
    (by rw [mkTriangle_points_zero]; exact hA) (by rw [mkTriangle_points_one]; exact hE)
    (by rw [mkTriangle_points_two]; exact hF)
  have hQ_perpA : ⟪A -ᵥ Q, E -ᵥ F⟫ = 0 := by
    have hp := inner_vsub_orthocenter_eq_zero (mkTriangle hAEF)
    rw [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two] at hp
    exact hp
  let T₁ := mkTriangle hABC
  have hT0 : T₁.points 0 = A := mkTriangle_points_zero hABC
  have hT1 : T₁.points 1 = B := mkTriangle_points_one hABC
  have hT2 : T₁.points 2 = C := mkTriangle_points_two hABC
  have hD_eq : D = T₁.orthocenter := eq_orthocenter_of_mem_rectHyperbola_of_perp e hM hMdet T₁
    (hT0 ▸ hA) (hT1 ▸ hB) (hT2 ▸ hC) hD (hT0 ▸ hAD.symm) (by rwa [hT0, hT1, hT2])
  obtain ⟨e', M', c, x₃, y₃, hc, hy₃, he0, he1, he2, hcon, hMsym', _, hdet', _, h11, _,
    hm22, hm02, hm12, heval⟩ :=
    rectHyperbola_unitBase_setup e hM T₁ (hT0 ▸ hA) (hT1 ▸ hB) (hT2 ▸ hC)
  have hD_coord : e' D = !₂[x₃, x₃ * (c - x₃) / y₃] := by
    rw [hD_eq, orthocenter_unitBase_coord e' T₁ hc.ne' hy₃ he0 he1 he2]
  rw [hT0] at he0; rw [hT1] at he1; rw [hT2] at he2
  have hM'det : M'.det ≠ 0 := hdet'.mpr hMdet
  set fx := e' F 0; set fy := e' F 1
  have hF_perp : ⟪e' F -ᵥ e' A, e' A -ᵥ e' B⟫ = 0 := by
    rw [← e'.map_vsub, ← e'.map_vsub, e'.linearIsometryEquiv.inner_map_map, horth2]
  rw [eucl_inner_eq, he0, he1, vsub_eq_sub, vsub_eq_sub, PiLp.sub_apply, PiLp.sub_apply,
    PiLp.sub_apply, PiLp.sub_apply, cons_two_zero, cons_two_one, cons_two_zero] at hF_perp
  have hfx : fx = 0 := by
    have h0 : -c * fx = 0 := by
      change (fx - 0) * (0 - c) + (fy - 0) * (0 - 0) = 0 at hF_perp; linarith
    exact (mul_eq_zero.mp h0).resolve_left (neg_ne_zero.mpr hc.ne')
  have hfy : fy ≠ 0 := fun h0 ↦ hAF (eq_of_eucl_coords e' hfx h0 he0).symm
  have hF_con := (heval F).mp ((hcon _).mpr hF)
  rw [h11] at hF_con
  change M' 0 0 * fx ^ 2 + 2 * M' 0 1 * fx * fy + -M' 0 0 * fy ^ 2 - M' 0 0 * c * fx -
    (M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ + -M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃) / y₃ * fy =
      0 at hF_con
  rw [hfx] at hF_con
  set kNum := M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ - M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃
  have hkNum_eq : M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ + -M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃ =
      kNum := by dsimp only [kNum]; ring
  rw [hkNum_eq] at hF_con
  have hM00_fy : M' 0 0 * y₃ * fy + kNum = 0 := by
    field_simp [hy₃] at hF_con
    have hmul : fy * (M' 0 0 * y₃ * fy + kNum) = 0 := by linear_combination -hF_con
    exact (mul_eq_zero.mp hmul).resolve_left hfy
  have hM00 : M' 0 0 ≠ 0 := by
    intro h0
    have hk0 : kNum = 0 := by rw [h0] at hM00_fy; linarith
    have hm02_0 : M' 0 2 = 0 := by rw [hm02, h0]; ring
    have hm12_0 : M' 1 2 = 0 := by
      rw [hm12, h11, h0]
      dsimp only [kNum] at hk0; rw [h0] at hk0
      have h2m : 2 * M' 0 1 * x₃ * y₃ = 0 := by linarith
      rw [show (0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ + -0 * y₃ ^ 2 - 0 * c * x₃) =
        2 * M' 0 1 * x₃ * y₃ by ring, h2m]; ring
    apply hM'det
    rw [det_fin_three, hMsym'.apply 0 2, hMsym'.apply 1 2, hm02_0, hm12_0, hm22]
    ring
  have hfy_eq : fy = -kNum / (M' 0 0 * y₃) := by field_simp [hM00, hy₃]; linarith
  set ex := e' E 0; set ey := e' E 1
  have hE_perp : ⟪e' E -ᵥ e' A, e' C -ᵥ e' A⟫ = 0 := by
    rw [← e'.map_vsub, ← e'.map_vsub, e'.linearIsometryEquiv.inner_map_map, horth1]
  rw [eucl_inner_eq, he0, he2, vsub_eq_sub, vsub_eq_sub, PiLp.sub_apply, PiLp.sub_apply,
    PiLp.sub_apply, PiLp.sub_apply, cons_two_zero, cons_two_one] at hE_perp
  have hExy : ex * x₃ + ey * y₃ = 0 := by
    change (ex - 0) * (x₃ - 0) + (ey - 0) * (y₃ - 0) = 0 at hE_perp; linarith
  have hey_eq : ey = -(ex * x₃) / y₃ := by field_simp [hy₃]; linarith
  have hex : ex ≠ 0 := by
    intro h0
    have h1' : ey = 0 := by rw [hey_eq, h0]; ring
    exact hAE (eq_of_eucl_coords e' h0 h1' he0).symm
  have hE_con := (heval E).mp ((hcon _).mpr hE)
  rw [h11] at hE_con
  change M' 0 0 * ex ^ 2 + 2 * M' 0 1 * ex * ey + -M' 0 0 * ey ^ 2 - M' 0 0 * c * ex -
    (M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ + -M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃) / y₃ * ey =
      0 at hE_con
  rw [hkNum_eq, hey_eq] at hE_con
  set denomE := M' 0 0 * (y₃ ^ 2 - x₃ ^ 2) - 2 * M' 0 1 * x₃ * y₃
  set numE := M' 0 0 * c * y₃ ^ 2 - x₃ * kNum
  have hE_fac : ex * (ex * denomE - numE) = 0 := by
    field_simp [hy₃] at hE_con; dsimp only [denomE, numE]; linear_combination hE_con
  have hEx_lin : ex * denomE = numE := sub_eq_zero.mp ((mul_eq_zero.mp hE_fac).resolve_left hex)
  have hdenomE : denomE ≠ 0 := by
    intro h0
    have hnum0 : numE = 0 := by rw [← hEx_lin, h0, mul_zero]
    have hsum0 : M' 0 0 * c * (x₃ ^ 2 + y₃ ^ 2) = 0 := by
      have hid : numE - x₃ * denomE = M' 0 0 * c * (x₃ ^ 2 + y₃ ^ 2) := by
        dsimp only [numE, denomE, kNum]; ring
      rw [h0, hnum0, mul_zero, sub_zero] at hid
      exact hid.symm
    have hxy_ne : x₃ ^ 2 + y₃ ^ 2 ≠ 0 := by positivity
    exact (mul_ne_zero (mul_ne_zero hM00 hc.ne') hxy_ne) hsum0
  have hex_eq : ex = numE / denomE := (eq_div_iff hdenomE).mpr hEx_lin
  have heE : e' E = !₂[ex, ey] := eucl_eq_pair _
  have heF : e' F = !₂[0, fy] := by rw [← hfx]; exact eucl_eq_pair _
  have hQ_coord : e' Q = !₂[-(x₃ * (fy - ey)) / y₃, ey] := by
    dsimp only [Q]
    rw [mkTriangle_orthocenter_coord e' hAEF he0 heE heF]
    have hΔ_AEF : (ex - 0) * (fy - 0) - (ey - 0) * (0 - 0) ≠ 0 :=
      chart_det_ne_zero e' hAEF he0 heE heF
    refine fin2_ext_eq ?_ ?_
    · rw [cons_two_zero, cons_two_zero, hey_eq]; field_simp [hΔ_AEF, hex, hy₃]; ring
    · rw [cons_two_one, cons_two_one]; field_simp [hΔ_AEF]; ring
  refine ⟨Q, hQ_con, hQ_perpA, ?_, ?_⟩
  · rw [← e'.linearIsometryEquiv.inner_map_map, e'.map_vsub, e'.map_vsub, eucl_inner_eq,
      vsub_eq_sub, vsub_eq_sub, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
      he1, hQ_coord, heF, hD_coord, cons_two_zero, cons_two_one, cons_two_zero, cons_two_one,
      cons_two_zero, cons_two_one, cons_two_zero, cons_two_one, hfy_eq, hey_eq, hex_eq]
    field_simp [hM00, hy₃, hdenomE]
    dsimp only [numE, denomE, kNum]; ring
  · rw [← e'.linearIsometryEquiv.inner_map_map, e'.map_vsub, e'.map_vsub, eucl_inner_eq,
      vsub_eq_sub, vsub_eq_sub, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply, PiLp.sub_apply,
      he2, hQ_coord, hD_coord, heE, cons_two_zero, cons_two_one, cons_two_zero, cons_two_one,
      cons_two_zero, cons_two_one, cons_two_zero, cons_two_one, hfy_eq, hey_eq, hex_eq]
    field_simp [hM00, hy₃, hdenomE]
    dsimp only [numE, denomE, kNum]; ring

/-- **Proposition 2.3**: If two triangles $T_1 = ABC$ and
$T_2 = DEF$ are inscribed in a nondegenerate rectangular hyperbola $\mathcal{H}$ and are
orthologic with one orthology center $P_0 \in \mathcal{H}$,
then the other orthology center $Q$ also lies on $\mathcal{H}$. -/
theorem orthologic_triangles_other_orthology_center_mem_rectHyperbola
    [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) (hMdet : M.det ≠ 0)
    (T₁ T₂ : Affine.Triangle ℝ P) {P₀ : P}
    (h10 : T₁.points 0 ∈ ConicOn e M) (h11 : T₁.points 1 ∈ ConicOn e M)
    (h12 : T₁.points 2 ∈ ConicOn e M)
    (h20 : T₂.points 0 ∈ ConicOn e M) (h21 : T₂.points 1 ∈ ConicOn e M)
    (h22 : T₂.points 2 ∈ ConicOn e M) (hP : P₀ ∈ ConicOn e M)
    (horth0 : ⟪T₂.points 0 -ᵥ P₀, T₁.points 1 -ᵥ T₁.points 2⟫ = 0)
    (horth1 : ⟪T₂.points 1 -ᵥ P₀, T₁.points 2 -ᵥ T₁.points 0⟫ = 0)
    (horth2 : ⟪T₂.points 2 -ᵥ P₀, T₁.points 0 -ᵥ T₁.points 1⟫ = 0) :
    ∃ Q : P, Q ∈ ConicOn e M ∧ ⟪T₁.points 0 -ᵥ Q, T₂.points 1 -ᵥ T₂.points 2⟫ = 0 ∧
      ⟪T₁.points 1 -ᵥ Q, T₂.points 2 -ᵥ T₂.points 0⟫ = 0 ∧
      ⟪T₁.points 2 -ᵥ Q, T₂.points 0 -ᵥ T₂.points 1⟫ = 0 := by
  have hMsym := ((isRectangularHyperbola_def M).mp hM).1
  set A := T₁.points 0; set B := T₁.points 1; set C := T₁.points 2
  set D := T₂.points 0; set E := T₂.points 1; set F := T₂.points 2
  have hAB : A ≠ B := T₁.independent.injective.ne (by decide)
  have hBC : B ≠ C := T₁.independent.injective.ne (by decide)
  have hCA : C ≠ A := T₁.independent.injective.ne (by decide)
  have hDE : D ≠ E := T₂.independent.injective.ne (by decide)
  have hEF : E ≠ F := T₂.independent.injective.ne (by decide)
  have hFD : F ≠ D := T₂.independent.injective.ne (by decide)
  have mk_ind : ∀ (X Y Z : P), X ≠ Y → Y ≠ Z → Z ≠ X →
      X ∈ ConicOn e M → Y ∈ ConicOn e M → Z ∈ ConicOn e M →
      AffineIndependent ℝ ![X, Y, Z] := fun X Y Z hXY hYZ hZX hX hY hZ ↦
    unmap_affineIndependent_eucl e <|
      not_collinear_of_isOnConic hMsym hMdet (e.injective.ne hXY) (e.injective.ne hYZ)
        (e.injective.ne hZX) ((mem_conicOn_iff e M X).mp hX) ((mem_conicOn_iff e M Y).mp hY)
        ((mem_conicOn_iff e M Z).mp hZ)
  have hABC := mk_ind A B C hAB hBC hCA h10 h11 h12
  have hBCA := mk_ind B C A hBC hCA hAB h11 h12 h10
  have hCAB := mk_ind C A B hCA hAB hBC h12 h10 h11
  by_cases hP20_eq : P₀ = D
  · exact ⟨A, h10, by simp,
      by rw [hP20_eq] at horth2
         rw [real_inner_comm, ← neg_vsub_eq_vsub_rev A B, inner_neg_right, horth2, neg_zero],
      by rw [hP20_eq] at horth1
         rw [real_inner_comm, ← neg_vsub_eq_vsub_rev E D, inner_neg_left, horth1, neg_zero]⟩
  by_cases hP21_eq : P₀ = E
  · exact ⟨B, h11,
      by rw [hP21_eq] at horth2
         rw [real_inner_comm, ← neg_vsub_eq_vsub_rev F E, inner_neg_left, horth2, neg_zero],
      by simp,
      by rw [hP21_eq] at horth0
         rw [real_inner_comm, ← neg_vsub_eq_vsub_rev B C, inner_neg_right, horth0, neg_zero]⟩
  by_cases hP22_eq : P₀ = F
  · exact ⟨C, h12,
      by rw [hP22_eq] at horth1
         rw [real_inner_comm, ← neg_vsub_eq_vsub_rev C A, inner_neg_right, horth1, neg_zero],
      by rw [hP22_eq] at horth0
         rw [real_inner_comm, ← neg_vsub_eq_vsub_rev D F, inner_neg_left, horth0, neg_zero],
      by simp⟩
  have hP20 : P₀ ≠ D := hP20_eq; have hP21 : P₀ ≠ E := hP21_eq; have hP22 : P₀ ≠ F := hP22_eq
  by_cases hP10_eq : P₀ = A
  · exact orthologic_P_eq_first_vertex e hM hMdet hABC (mk_ind D E F hDE hEF hFD h20 h21 h22)
      h10 h11 h12 h20 h21 h22 (hP10_eq ▸ hP20) (hP10_eq ▸ hP21) (hP10_eq ▸ hP22)
      (hP10_eq ▸ horth0) (hP10_eq ▸ horth1) (hP10_eq ▸ horth2)
  by_cases hP11_eq : P₀ = B
  · obtain ⟨Q, hQ, h1', h2', h3'⟩ := orthologic_P_eq_first_vertex e hM hMdet hBCA
      (mk_ind E F D hEF hFD hDE h21 h22 h20) h11 h12 h10 h21 h22 h20
      (hP11_eq ▸ hP21) (hP11_eq ▸ hP22) (hP11_eq ▸ hP20)
      (hP11_eq ▸ horth1) (hP11_eq ▸ horth2) (hP11_eq ▸ horth0)
    exact ⟨Q, hQ, h3', h1', h2'⟩
  by_cases hP12_eq : P₀ = C
  · obtain ⟨Q, hQ, h1', h2', h3'⟩ := orthologic_P_eq_first_vertex e hM hMdet hCAB
      (mk_ind F D E hFD hDE hEF h22 h20 h21) h12 h10 h11 h22 h20 h21
      (hP12_eq ▸ hP22) (hP12_eq ▸ hP20) (hP12_eq ▸ hP21)
      (hP12_eq ▸ horth2) (hP12_eq ▸ horth0) (hP12_eq ▸ horth1)
    exact ⟨Q, hQ, h2', h3', h1'⟩
  have hP10 : P₀ ≠ A := hP10_eq; have hP11 : P₀ ≠ B := hP11_eq; have hP12 : P₀ ≠ C := hP12_eq
  have hHA := mk_ind B P₀ C hP11.symm hP12 hBC.symm h11 hP h12
  have hHB := mk_ind C P₀ A hP12.symm hP10 hCA.symm h12 hP h10
  have hHC := mk_ind P₀ A B hP10 hAB hP11.symm hP h10 h11
  have hHA_swap := mk_ind P₀ B C hP11 hBC hP12.symm hP h11 h12
  have hHB_swap := mk_ind P₀ C A hP12 hCA hP10.symm hP h12 h10
  have hHC_swap := mk_ind A P₀ B hP10.symm hP11 hAB.symm h10 hP h11
  have hD_eq : D = subOrthocenterA hHA := by
    rw [subOrthocenterA_def, orthocenter_swap01 hHA hHA_swap]
    exact eq_orthocenter_of_mem_rectHyperbola_of_perp e hM hMdet (mkTriangle hHA_swap)
      (by rw [mkTriangle_points_zero]; exact hP) (by rw [mkTriangle_points_one]; exact h11)
      (by rw [mkTriangle_points_two]; exact h12) h20
      (by rw [mkTriangle_points_zero]; exact hP20.symm)
      (by rw [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]; exact horth0)
  have hE_eq : E = subOrthocenterB hHB := by
    rw [subOrthocenterB_def, orthocenter_swap01 hHB hHB_swap]
    exact eq_orthocenter_of_mem_rectHyperbola_of_perp e hM hMdet (mkTriangle hHB_swap)
      (by rw [mkTriangle_points_zero]; exact hP) (by rw [mkTriangle_points_one]; exact h12)
      (by rw [mkTriangle_points_two]; exact h10) h21
      (by rw [mkTriangle_points_zero]; exact hP21.symm)
      (by rw [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]; exact horth1)
  have hF_eq : F = subOrthocenterC hHC := by
    rw [subOrthocenterC_def]
    exact eq_orthocenter_of_mem_rectHyperbola_of_perp e hM hMdet (mkTriangle hHC)
      (by rw [mkTriangle_points_zero]; exact hP) (by rw [mkTriangle_points_one]; exact h10)
      (by rw [mkTriangle_points_two]; exact h11) h22
      (by rw [mkTriangle_points_zero]; exact hP22.symm)
      (by rw [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]; exact horth2)
  have hD_eq' : D = subOrthocenterC hHA_swap := by
    rw [hD_eq, subOrthocenterA_def, subOrthocenterC_def]; exact orthocenter_swap01 hHA hHA_swap
  have hE_eq' : E = subOrthocenterC hHB_swap := by
    rw [hE_eq, subOrthocenterB_def, subOrthocenterC_def]; exact orthocenter_swap01 hHB hHB_swap
  have hE_eq_A : E = subOrthocenterA hHB := by rw [hE_eq, subOrthocenterB_def, subOrthocenterA_def]
  have hF_eq_A : F = subOrthocenterA hHC_swap := by
    rw [hF_eq, subOrthocenterC_def, subOrthocenterA_def]; exact orthocenter_swap01 hHC hHC_swap
  have hF_eq_B : F = subOrthocenterB hHC_swap := by
    rw [hF_eq, subOrthocenterC_def, subOrthocenterB_def]; exact orthocenter_swap01 hHC hHC_swap
  have hD_eq_B : D = subOrthocenterB hHA := by rw [hD_eq, subOrthocenterA_def, subOrthocenterB_def]
  by_cases hA_ok : A ≠ E ∧ A ≠ F
  · exact orthologic_case_A e hM hMdet hABC h10 h11 h12 hP hHA hHB hHC hD_eq hE_eq hF_eq
      hA_ok.1 hA_ok.2 hEF
  · by_cases hB_ok : B ≠ F ∧ B ≠ D
    · obtain ⟨Q, hQ, h1', h2', h3'⟩ := orthologic_case_A e hM hMdet hBCA h11 h12 h10 hP
        hHB hHC_swap hHA_swap hE_eq_A hF_eq_B hD_eq' hB_ok.1 hB_ok.2 hFD
      exact ⟨Q, hQ, h3', h1', h2'⟩
    · by_cases hC_ok : C ≠ D ∧ C ≠ E
      · obtain ⟨Q, hQ, h1', h2', h3'⟩ := orthologic_case_A e hM hMdet hCAB h12 h10 h11 hP
          hHC_swap hHA hHB_swap hF_eq_A hD_eq_B hE_eq' hC_ok.1 hC_ok.2 hDE
        exact ⟨Q, hQ, h2', h3', h1'⟩
      · exfalso; push Not at hA_ok hB_ok hC_ok
        obtain ⟨e', c, x₃, y₃, px, py, hc, heA, heB, heC, heP⟩ := exists_unitBase_quad hAB C P₀
        have hy₃ : y₃ ≠ 0 := fun h0' ↦
          chart_det_ne_zero e' hABC heA heB heC (by rw [h0']; ring)
        have h0' := horth0; have h1' := horth1; have h2' := horth2
        rw [← e'.linearIsometryEquiv.inner_map_map, e'.map_vsub, e'.map_vsub, eucl_inner_eq] at h0'
        rw [← e'.linearIsometryEquiv.inner_map_map, e'.map_vsub, e'.map_vsub, eucl_inner_eq] at h1'
        rw [← e'.linearIsometryEquiv.inner_map_map, e'.map_vsub, e'.map_vsub, eucl_inner_eq] at h2'
        have hcase_eq : (A = E ∧ B = F ∧ C = D) ∨ (A = F ∧ B = D ∧ C = E) := by
          by_cases hAE' : A = E
          · by_cases hBF' : B = F
            · left; exact ⟨hAE', hBF', by_contra fun hCD ↦ hCA ((hC_ok hCD).trans hAE'.symm)⟩
            · exfalso; have hBD' : B = D := hB_ok hBF'
              exact hCA (hAE'.trans (hC_ok (fun hCD ↦ hBC (hBD'.trans hCD.symm))).symm).symm
          · right; have hAF' : A = F := hA_ok hAE'
            have hBD' : B = D := hB_ok (fun hBF' ↦ hAB (hAF'.trans hBF'.symm))
            exact ⟨hAF', hBD', hC_ok (fun hCD' ↦ hBC (hBD'.trans hCD'.symm))⟩
        rcases hcase_eq with ⟨hAE', hBF', hCD'⟩ | ⟨hAF', hBD', hCE'⟩
        · rw [← hCD'] at h0'; rw [← hAE'] at h1'; rw [← hBF'] at h2'
          rw [vsub_eq_sub, vsub_eq_sub, heC, heP, heB] at h0'
          rw [vsub_eq_sub, vsub_eq_sub, heA, heP, heC] at h1'
          rw [vsub_eq_sub, vsub_eq_sub, heB, heP, heA] at h2'
          have h0'' : (x₃ - px) * (c - x₃) + (y₃ - py) * (0 - y₃) = 0 := h0'
          have h1'' : (0 - px) * (x₃ - 0) + (0 - py) * (y₃ - 0) = 0 := h1'
          have h2'' : (c - px) * (0 - c) + (0 - py) * (0 - 0) = 0 := h2'
          have hpx : px = c := by
            have h := (mul_eq_zero.mp (by linarith : c * (c - px) = 0)).resolve_left hc; linarith
          rw [hpx] at h0'' h1''
          have hpos : (x₃ - c / 2) ^ 2 + y₃ ^ 2 + 3 * (c / 2) ^ 2 = 0 := by linarith
          nlinarith [sq_nonneg (x₃ - c / 2), sq_nonneg y₃, sq_pos_of_ne_zero hc]
        · rw [← hBD'] at h0'; rw [← hCE'] at h1'; rw [← hAF'] at h2'
          rw [vsub_eq_sub, vsub_eq_sub, heB, heP, heC] at h0'
          rw [vsub_eq_sub, vsub_eq_sub, heC, heP, heA] at h1'
          rw [vsub_eq_sub, vsub_eq_sub, heA, heP, heB] at h2'
          have h0'' : (c - px) * (c - x₃) + (0 - py) * (0 - y₃) = 0 := h0'
          have h1'' : (x₃ - px) * (x₃ - 0) + (y₃ - py) * (y₃ - 0) = 0 := h1'
          have h2'' : (0 - px) * (0 - c) + (0 - py) * (0 - 0) = 0 := h2'
          have hpx : px = 0 := (mul_eq_zero.mp (by linarith : c * px = 0)).resolve_left hc
          rw [hpx] at h0'' h1''
          have hpos : (x₃ - c / 2) ^ 2 + y₃ ^ 2 + 3 * (c / 2) ^ 2 = 0 := by linarith
          nlinarith [sq_nonneg (x₃ - c / 2), sq_nonneg y₃, sq_pos_of_ne_zero hc]

end SectionTwoHyperbola

end Papers.arxiv_2312_02024
