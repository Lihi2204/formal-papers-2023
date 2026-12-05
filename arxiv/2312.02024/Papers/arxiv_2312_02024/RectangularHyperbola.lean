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

public import Papers.arxiv_2312_02024.ConicCharts

/-!
# Circumrectangular Hyperbolas and Section 1 Lemmas

Formalization of Section 1 (`Lemma 1.1`, `Corollary 1.1`, and `Lemma 1.2`) of `arXiv:2312.02024v1`
(*Concyclic Centroids and the Anti-Fuhrmann Triangle* by Sudharshan K and Shantanu Nene):

* Characterization of circumrectangular hyperbolas via the orthocenter (`Lemma 1.1`:
  `rectangularHyperbola_contains_orthocenter`,
  `circumconic_isRectangularHyperbola_of_contains_orthocenter`, and right-triangle counterexample
  `rightTriangle_circumcircle_contains_orthocenter`).
* Non-degeneracy of the circumrectangular hyperbola pencil matrix
  (`isRectangularHyperbola_circumRectHyperbolaMatrix`).
* Perpendicular chord property (`Corollary 1.1`: `eq_orthocenter_of_mem_rectHyperbola_of_perp`).
* Antipodal intersection of the circumrectangular hyperbola with the circumcircle (`Lemma 1.2`:
  `orthocenter_antipodal_of_mem_circumsphere`, `pointReflection_orthocenter_mem_circumsphere`).

## Main declarations
* `Papers.arxiv_2312_02024.rectangularHyperbola_contains_orthocenter`
* `Papers.arxiv_2312_02024.circumconic_isRectangularHyperbola_of_contains_orthocenter`
* `Papers.arxiv_2312_02024.rightTriangle_circumcircle_contains_orthocenter`
* `Papers.arxiv_2312_02024.isRectangularHyperbola_circumRectHyperbolaMatrix`
* `Papers.arxiv_2312_02024.eq_orthocenter_of_mem_rectHyperbola_of_perp`
* `Papers.arxiv_2312_02024.orthocenter_antipodal_of_mem_circumsphere`
* `Papers.arxiv_2312_02024.pointReflection_orthocenter_mem_circumsphere`

## Source correspondence
* `main.tex` (`arXiv:2312.02024v1`):
  - Section 1 (`\label{lemma:basic}`, lines 93–101): `rectangularHyperbola_contains_orthocenter`,
    `circumconic_isRectangularHyperbola_of_contains_orthocenter`,
    `rightTriangle_circumcircle_contains_orthocenter`.
  - Section 1 (`\label{cor:ortho}`, lines 103–106):
    `eq_orthocenter_of_mem_rectHyperbola_of_perp`.
  - Section 1 (`\label{lemma:basic2}`, lines 122–129):
    `orthocenter_antipodal_of_mem_circumsphere`.

## Formalization Notes
* `Lemma 1.1` (`\label{lemma:basic}`, `arXiv:2312.02024v1`, lines 93–101): The converse direction
  ("if a circumconic $\mathcal{H}$ of $ABC$ contains $H$, then $\mathcal{H}$ is a rectangular
  hyperbola") omits the non-right-angled hypothesis $H \notin \{A, B, C\}$. When $ABC$ is
  right-angled at a vertex (say $A$), $H = A$ imposes no fourth condition beyond passing through
  $A, B, C$, so non-rectangular circumconics such as the circumcircle pass through $A, B, C, H$.
  We formalise the converse with the explicit non-right-angled hypotheses $H \ne A, B, C$ and
  record the right-triangle circumcircle counterexample in
  `rightTriangle_circumcircle_contains_orthocenter`.
-/

public section

open Affine EuclideanGeometry Matrix
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2312_02024

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

section SectionOneResults

/-- **Lemma 1.1 (`\label{lemma:basic}`, forward)**: Every rectangular hyperbola circumscribing a
triangle $T$ passes through the orthocenter $T.\mathrm{orthocenter}$. -/
theorem rectangularHyperbola_contains_orthocenter [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) (T : Affine.Triangle ℝ P)
    (h0 : T.points 0 ∈ ConicOn e M) (h1 : T.points 1 ∈ ConicOn e M)
    (h2 : T.points 2 ∈ ConicOn e M) : T.orthocenter ∈ ConicOn e M := by
  obtain ⟨e', M', c, x₃, y₃, hc, hy₃, he0, he1, he2, hcon, _, _, _, _, h11, _, _, _, _, heval⟩ :=
    rectHyperbola_unitBase_setup e hM T h0 h1 h2
  rw [← hcon, heval, orthocenter_unitBase_coord e' T hc.ne' hy₃ he0 he1 he2,
    cons_two_zero, cons_two_one, h11]
  field_simp [hy₃]; ring

/-- **Lemma 1.1 (`\label{lemma:basic}`, converse for non-right-angled triangles)**: A symmetric
conic with nonzero quadratic part passing through the three vertices and orthocenter of a
non-right-angled triangle ($H \notin \{A, B, C\}$) is a rectangular hyperbola. -/
theorem circumconic_isRectangularHyperbola_of_contains_orthocenter [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hMsym : M.IsSymm) (hMquad : M 0 0 ≠ 0 ∨ M 0 1 ≠ 0 ∨ M 1 1 ≠ 0) (T : Affine.Triangle ℝ P)
    (h0 : T.points 0 ∈ ConicOn e M) (h1 : T.points 1 ∈ ConicOn e M)
    (h2 : T.points 2 ∈ ConicOn e M) (hH : T.orthocenter ∈ ConicOn e M)
    (hne0 : T.orthocenter ≠ T.points 0) (hne1 : T.orthocenter ≠ T.points 1)
    (hne2 : T.orthocenter ≠ T.points 2) : IsRectangularHyperbola M := by
  obtain ⟨e', M', c, x₃, y₃, hc, hy₃, he0, he1, he2, hcon, hMsym', hrect, _, hquad', _⟩ :=
    exists_unitBase_chart_with_conic e T hMsym
  rw [← hrect]
  have hH_coord := orthocenter_unitBase_coord e' T hc.ne' hy₃ he0 he1 he2
  have hx₃ : x₃ ≠ 0 := fun h0' ↦ hne0 <| e'.injective <| by
    rw [hH_coord, he0, h0']; refine fin2_ext_eq rfl ?_
    rw [cons_two_one, cons_two_one]; ring
  have hcx₃ : c - x₃ ≠ 0 := fun h0' ↦ hne1 <| e'.injective <| by
    have hx3c : x₃ = c := by linarith
    rw [hH_coord, he1, hx3c]; refine fin2_ext_eq rfl ?_
    rw [cons_two_one, cons_two_one]; ring
  have hnotC : x₃ * (c - x₃) - y₃ ^ 2 ≠ 0 := fun h0' ↦ hne2 <| e'.injective <| by
    rw [hH_coord, he2]; refine fin2_ext_eq rfl ?_
    rw [cons_two_one, cons_two_one]; field_simp [hy₃]; linarith
  obtain ⟨_, _, _, heval⟩ := circumconic_normal_form e' T hMsym' hc.ne' hy₃ he0 he1 he2
    ((hcon _).mpr h0) ((hcon _).mpr h1) ((hcon _).mpr h2)
  have hH' := (heval T.orthocenter).mp ((hcon _).mpr hH)
  rw [hH_coord, cons_two_zero, cons_two_one] at hH'
  have hfac : (M' 0 0 + M' 1 1) * x₃ * (c - x₃) * (x₃ * (c - x₃) - y₃ ^ 2) = 0 := by
    field_simp [hy₃] at hH'
    linarith [show M' 0 0 * x₃ ^ 2 * y₃ ^ 2 + 2 * M' 0 1 * x₃ * (x₃ * (c - x₃)) * y₃ +
        M' 1 1 * (x₃ * (c - x₃)) ^ 2 - M' 0 0 * c * x₃ * y₃ ^ 2 -
        (M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ + M' 1 1 * y₃ ^ 2 - M' 0 0 * c * x₃) *
          (x₃ * (c - x₃)) =
      (M' 0 0 + M' 1 1) * x₃ * (c - x₃) * (x₃ * (c - x₃) - y₃ ^ 2) by ring]
  have htr' : M' 0 0 + M' 1 1 = 0 :=
    ((mul_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
      hnotC)).resolve_right hcx₃)).resolve_right hx₃)
  rw [isRectangularHyperbola_def]; refine ⟨hMsym', htr', ?_⟩
  rcases hquad'.mpr hMquad with ha | hb | hc'
  · exact Or.inl ha
  · exact Or.inr hb
  · exact Or.inl (fun h00 ↦ hc' (by linarith))

/-- Counterexample showing the non-right-angled hypothesis in the converse of Lemma 1.1 is
necessary: for the right triangle $A = (0, 0), B = (1, 0), C = (0, 1)$, the circumcircle
$x^2 + y^2 - x - y = 0$ contains $A, B, C$ and $H = (0, 0)$, yet is not a rectangular
hyperbola. -/
theorem rightTriangle_circumcircle_contains_orthocenter :
    let A : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
    let B : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let C : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 0, -(1 / 2)], ![0, 1, -(1 / 2)], ![-(1 / 2), -(1 / 2), 0]]
    let e := AffineIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 2))
    ∃ hABC : AffineIndependent ℝ ![A, B, C],
      let T := mkTriangle hABC
      M.IsSymm ∧ (M 0 0 ≠ 0 ∨ M 0 1 ≠ 0 ∨ M 1 1 ≠ 0) ∧
        T.points 0 ∈ ConicOn e M ∧ T.points 1 ∈ ConicOn e M ∧ T.points 2 ∈ ConicOn e M ∧
        T.orthocenter ∈ ConicOn e M ∧ ¬ IsRectangularHyperbola M := by
  intro A B C M e
  have hABC : AffineIndependent ℝ ![A, B, C] := by
    rw [affineIndependent_eucl_iff]; change (1 - 0) * (1 - 0) - (0 - 0) * (0 - 0) ≠ 0; norm_num
  refine ⟨hABC, ?_⟩; intro T
  have hMsym : M.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hH : T.orthocenter = !₂[0, 0] := by
    have heH : e (mkTriangle hABC).orthocenter = !₂[0, 0] := by
      rw [mkTriangle_orthocenter_coord e hABC rfl rfl rfl]; refine fin2_ext_eq ?_ ?_
      · rw [cons_two_zero, cons_two_zero]; norm_num
      · rw [cons_two_one, cons_two_one]; norm_num
    exact heH
  refine ⟨hMsym, Or.inl (by change (1 : ℝ) ≠ 0; norm_num),
    mem_conicOn_of_eq e hMsym (mkTriangle_points_zero hABC) (by
      change 1 * 0 ^ 2 + 2 * 0 * 0 * 0 + 1 * 0 ^ 2 + 2 * -(1 / 2) * 0 + 2 * -(1 / 2) * 0 +
        0 = 0; norm_num),
    mem_conicOn_of_eq e hMsym (mkTriangle_points_one hABC) (by
      change 1 * 1 ^ 2 + 2 * 0 * 1 * 0 + 1 * 0 ^ 2 + 2 * -(1 / 2) * 1 + 2 * -(1 / 2) * 0 +
        0 = 0; norm_num),
    mem_conicOn_of_eq e hMsym (mkTriangle_points_two hABC) (by
      change 1 * 0 ^ 2 + 2 * 0 * 0 * 1 + 1 * 1 ^ 2 + 2 * -(1 / 2) * 0 + 2 * -(1 / 2) * 1 +
        0 = 0; norm_num),
    mem_conicOn_of_eq e hMsym hH (by
      change 1 * 0 ^ 2 + 2 * 0 * 0 * 0 + 1 * 0 ^ 2 + 2 * -(1 / 2) * 0 + 2 * -(1 / 2) * 0 +
        0 = 0; norm_num), ?_⟩
  rw [isRectangularHyperbola_def]; rintro ⟨_, htr, _⟩
  change (1 : ℝ) + 1 = 0 at htr; norm_num at htr

/-- For a triangle $T = ABC$ and a point $P_0 \notin \{A, B, C, H\}$,
`circumRectHyperbolaMatrix` defines a rectangular hyperbola. -/
theorem isRectangularHyperbola_circumRectHyperbolaMatrix [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (T : Affine.Triangle ℝ P) {P₀ : P}
    (h0 : P₀ ≠ T.points 0) (h1 : P₀ ≠ T.points 1) (h2 : P₀ ≠ T.points 2)
    (hH : P₀ ≠ T.orthocenter) :
    IsRectangularHyperbola
      (circumRectHyperbolaMatrix (e (T.points 0)) (e (T.points 1)) (e (T.points 2)) (e P₀)) := by
  set ax := e (T.points 0) 0; set ay := e (T.points 0) 1
  set bx := e (T.points 1) 0; set by_ := e (T.points 1) 1
  set cx := e (T.points 2) 0; set cy := e (T.points 2) 1; set px_e := e P₀ 0; set py_e := e P₀ 1
  set M₀ := circumRectHyperbolaMatrix (e (T.points 0)) (e (T.points 1)) (e (T.points 2)) (e P₀)
  rw [isRectangularHyperbola_def]; refine ⟨circumRectHyperbolaMatrix_symm _ _ _ _, ?_, ?_⟩
  · dsimp only [M₀]; rw [circumRectHyperbolaMatrix_def]; exact add_neg_cancel _
  · by_contra hboth; push Not at hboth
    have hv1 : M₀ 0 1 = 0 := hboth.2; have hv2 : M₀ 0 0 = 0 := hboth.1
    dsimp only [M₀] at hv1 hv2; rw [circumRectHyperbolaMatrix_def] at hv1 hv2; dsimp only at hv1 hv2
    set Δ := (bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax)
    set d₁ := -(((bx ^ 2 - by_ ^ 2) - (ax ^ 2 - ay ^ 2)) * (cy - ay) -
      ((cx ^ 2 - cy ^ 2) - (ax ^ 2 - ay ^ 2)) * (by_ - ay)) / (2 * Δ)
    set e₁ := -((bx - ax) * ((cx ^ 2 - cy ^ 2) - (ax ^ 2 - ay ^ 2)) -
      (cx - ax) * ((bx ^ 2 - by_ ^ 2) - (ax ^ 2 - ay ^ 2))) / (2 * Δ)
    set f₁ := -(ax ^ 2 - ay ^ 2 + 2 * d₁ * ax + 2 * e₁ * ay)
    set d₂ := -((2 * bx * by_ - 2 * ax * ay) * (cy - ay) -
      (2 * cx * cy - 2 * ax * ay) * (by_ - ay)) / (2 * Δ)
    set e₂ := -((bx - ax) * (2 * cx * cy - 2 * ax * ay) -
      (cx - ax) * (2 * bx * by_ - 2 * ax * ay)) / (2 * Δ)
    set f₂ := -(2 * ax * ay + 2 * d₂ * ax + 2 * e₂ * ay)
    change -(px_e ^ 2 - py_e ^ 2 + 2 * d₁ * px_e + 2 * e₁ * py_e + f₁) = 0 at hv1
    change 2 * px_e * py_e + 2 * d₂ * px_e + 2 * e₂ * py_e + f₂ = 0 at hv2
    have hv1' : px_e ^ 2 - py_e ^ 2 + 2 * d₁ * px_e + 2 * e₁ * py_e + f₁ = 0 := neg_eq_zero.mp hv1
    have hΔe : Δ ≠ 0 := (affineIndependent_eucl_iff _ _ _).mp
        (map_affineIndependent_eucl e (triangle_affineIndependent T))
    dsimp only [f₁, d₁, e₁, f₂, d₂, e₂] at hv1' hv2; field_simp [hΔe] at hv1' hv2
    have h01 : T.points 0 ≠ T.points 1 := T.independent.injective.ne (by decide)
    obtain ⟨e', he'0, he'1⟩ := exists_unitBase_chart (V := V) h01
    set c := dist (T.points 0) (T.points 1); have hc : 0 < c := dist_pos.mpr h01
    set x₃ := e' (T.points 2) 0; set y₃ := e' (T.points 2) 1
    have he'2 : e' (T.points 2) = !₂[x₃, y₃] := eucl_eq_pair _
    have hy₃ : y₃ ≠ 0 := fun h0' ↦
      chart_det_ne_zero e' (triangle_affineIndependent T) he'0 he'1 he'2 (by rw [h0']; ring)
    let M₁' : Matrix (Fin 3) (Fin 3) ℝ :=
      Matrix.of ![![1, 0, -c / 2], ![0, -1, -(x₃ ^ 2 - y₃ ^ 2 - c * x₃) / (2 * y₃)],
        ![-c / 2, -(x₃ ^ 2 - y₃ ^ 2 - c * x₃) / (2 * y₃), 0]]
    let M₂' : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![0, 1, 0], ![1, 0, -x₃], ![0, -x₃, 0]]
    have hM₁'sym : M₁'.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have hM₂'sym : M₂'.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    let e_inv := e.symm.trans e'
    have he_inv : ∀ X : P, e_inv (e X) = e' X := fun X ↦ by simp [e_inv]
    have hpull : ∀ N' : Matrix (Fin 3) (Fin 3) ℝ, N'.IsSymm → IsRectangularHyperbola N' →
        T.points 0 ∈ ConicOn e' N' → T.points 1 ∈ ConicOn e' N' →
        T.points 2 ∈ ConicOn e' N' → P₀ ∈ ConicOn e' N' := by
      intro N' hNsym hNrect hN0 hN1 hN2
      obtain ⟨B, _, _, _, _, hBcon, hNsym', hNrect', _, _, _⟩ := isometry_pullback_conic e_inv hNsym
      let N := Bᵀ * N' * B
      have hNcon : ∀ X : P, X ∈ ConicOn e N ↔ X ∈ ConicOn e' N' := fun X ↦ by
        rw [mem_conicOn_iff, mem_conicOn_iff, hBcon, he_inv]
      have hN11 : N 1 1 = -N 0 0 := by linarith [((isRectangularHyperbola_def N).mp
        (hNrect'.mpr hNrect)).2.1]
      have hpt : ∀ i : Fin 3, T.points i ∈ ConicOn e' N' →
          N 0 0 * (e (T.points i) 0) ^ 2 + 2 * N 0 1 * (e (T.points i) 0) * (e (T.points i) 1) +
            N 1 1 * (e (T.points i) 1) ^ 2 + 2 * N 0 2 * (e (T.points i) 0) +
            2 * N 1 2 * (e (T.points i) 1) + N 2 2 = 0 := fun i hi ↦
        (isOnConic_affineToProj_iff_symm hNsym' _).mp
          ((mem_conicOn_iff e N _).mp ((hNcon _).mpr hi))
      have h0e := hpt 0 hN0; have h1e := hpt 1 hN1; have h2e := hpt 2 hN2
      change N 0 0 * ax ^ 2 + 2 * N 0 1 * ax * ay + N 1 1 * ay ^ 2 +
        2 * N 0 2 * ax + 2 * N 1 2 * ay + N 2 2 = 0 at h0e
      change N 0 0 * bx ^ 2 + 2 * N 0 1 * bx * by_ + N 1 1 * by_ ^ 2 +
        2 * N 0 2 * bx + 2 * N 1 2 * by_ + N 2 2 = 0 at h1e
      change N 0 0 * cx ^ 2 + 2 * N 0 1 * cx * cy + N 1 1 * cy ^ 2 +
        2 * N 0 2 * cx + 2 * N 1 2 * cy + N 2 2 = 0 at h2e
      rw [← hNcon, mem_conicOn_iff, isOnConic_affineToProj_iff_symm hNsym']
      change N 0 0 * px_e ^ 2 + 2 * N 0 1 * px_e * py_e + N 1 1 * py_e ^ 2 +
        2 * N 0 2 * px_e + 2 * N 1 2 * py_e + N 2 2 = 0
      rw [hN11] at h0e h1e h2e ⊢
      have hElim : 2 * Δ * (N 0 0 * px_e ^ 2 + 2 * N 0 1 * px_e * py_e + -N 0 0 * py_e ^ 2 +
            2 * N 0 2 * px_e + 2 * N 1 2 * py_e + N 2 2) = 0 := by
        dsimp only [Δ]; linear_combination 2 * N 0 0 * hv1' + 2 * N 0 1 * hv2 +
          2 * ((bx - px_e) * (cy - py_e) - (by_ - py_e) * (cx - px_e)) * h0e -
          2 * ((cx - ax) * (py_e - ay) - (cy - ay) * (px_e - ax)) * h1e -
          2 * ((px_e - ax) * (by_ - ay) - (py_e - ay) * (bx - ax)) * h2e
      exact (mul_eq_zero.mp hElim).resolve_left (mul_ne_zero two_ne_zero hΔe)
    have hP1 : P₀ ∈ ConicOn e' M₁' := hpull M₁' hM₁'sym ((isRectangularHyperbola_def M₁').mpr
        ⟨hM₁'sym, by change (1 : ℝ) + -1 = 0; ring, Or.inl (by change (1 : ℝ) ≠ 0; norm_num)⟩)
      (mem_conicOn_of_eq e' hM₁'sym he'0 (by simp [M₁']))
      (mem_conicOn_of_eq e' hM₁'sym he'1 (by simp [M₁']; ring))
      (mem_conicOn_of_eq e' hM₁'sym he'2 (by simp [M₁']; field_simp [hy₃]; ring))
    have hP2 : P₀ ∈ ConicOn e' M₂' := hpull M₂' hM₂'sym ((isRectangularHyperbola_def M₂').mpr
        ⟨hM₂'sym, by simp [M₂'], Or.inr (by simp [M₂'])⟩)
      (mem_conicOn_of_eq e' hM₂'sym he'0 (by simp [M₂']))
      (mem_conicOn_of_eq e' hM₂'sym he'1 (by simp [M₂']))
      (mem_conicOn_of_eq e' hM₂'sym he'2 (by simp [M₂']))
    rw [mem_conicOn_iff, isOnConic_affineToProj_iff_symm hM₁'sym] at hP1
    rw [mem_conicOn_iff, isOnConic_affineToProj_iff_symm hM₂'sym] at hP2
    set px := e' P₀ 0; set py := e' P₀ 1
    change 1 * px ^ 2 + 2 * 0 * px * py + -1 * py ^ 2 +
      2 * (-c / 2) * px + 2 * (-(x₃ ^ 2 - y₃ ^ 2 - c * x₃) / (2 * y₃)) * py + 0 = 0 at hP1
    change 0 * px ^ 2 + 2 * 1 * px * py + 0 * py ^ 2 + 2 * 0 * px + 2 * -x₃ * py + 0 = 0 at hP2
    rcases mul_eq_zero.mp (by linarith : 2 * py * (px - x₃) = 0) with h2py | hpx3
    · have hpy0 : py = 0 := (mul_eq_zero.mp h2py).resolve_left two_ne_zero; rw [hpy0] at hP1
      rcases mul_eq_zero.mp (by linarith : px * (px - c) = 0) with hpx0 | hpxc
      · exact h0 (eq_of_eucl_coords e' hpx0 hpy0 he'0)
      · exact h1 (eq_of_eucl_coords e' (sub_eq_zero.mp hpxc) hpy0 he'1)
    · have hpx_eq : px = x₃ := sub_eq_zero.mp hpx3; rw [hpx_eq] at hP1
      have hprod1 : (py - y₃) * (y₃ * py - x₃ * (c - x₃)) = 0 := by
        field_simp [hy₃] at hP1; linarith [show
          (1 * x₃ ^ 2 + 2 * 0 * x₃ * py + -1 * py ^ 2 + 2 * (-c / 2) * x₃ + 0) * (2 * y₃) +
            2 * -(x₃ ^ 2 - y₃ ^ 2 - c * x₃) * py =
          -2 * (py - y₃) * (y₃ * py - x₃ * (c - x₃)) by ring]
      rcases mul_eq_zero.mp hprod1 with hpyC | hpyH
      · exact h2 (eq_of_eucl_coords e' hpx_eq (sub_eq_zero.mp hpyC) he'2)
      · exact hH (eq_of_eucl_coords e' hpx_eq (by field_simp [hy₃]; linarith)
          (orthocenter_unitBase_coord e' T hc.ne' hy₃ he'0 he'1 he'2))

/-- **Corollary 1.1**: If $A, B, C$ lie on a nondegenerate rectangular
hyperbola $\mathcal{H}$ and the line through $A$ perpendicular to $BC$ intersects $\mathcal{H}$
again at $D \ne A$, then $D$ is the orthocenter of $ABC$. -/
theorem eq_orthocenter_of_mem_rectHyperbola_of_perp [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) (hMdet : M.det ≠ 0) (T : Affine.Triangle ℝ P)
    (h0 : T.points 0 ∈ ConicOn e M) (h1 : T.points 1 ∈ ConicOn e M)
    (h2 : T.points 2 ∈ ConicOn e M) {D : P}
    (hD : D ∈ ConicOn e M) (hD0 : D ≠ T.points 0)
    (hperp : ⟪D -ᵥ T.points 0, T.points 1 -ᵥ T.points 2⟫ = 0) : D = T.orthocenter := by
  obtain ⟨e', M', c, x₃, y₃, hc, hy₃, he0, he1, he2, hcon, hMsym', _, hdet', _, h11, _,
    hm22, hm02, hm12, heval⟩ := rectHyperbola_unitBase_setup e hM T h0 h1 h2
  have hM'det : M'.det ≠ 0 := hdet'.mpr hMdet
  have hperp' : ⟪e' D -ᵥ e' (T.points 0), e' (T.points 1) -ᵥ e' (T.points 2)⟫ = 0 := by
    rw [← e'.map_vsub, ← e'.map_vsub, e'.linearIsometryEquiv.inner_map_map, hperp]
  rw [eucl_inner_eq, he0, he1, he2] at hperp'
  change (e' D 0 - 0) * (c - x₃) + (e' D 1 - 0) * (0 - y₃) = 0 at hperp'
  set dx := e' D 0; set dy := e' D 1
  have hdy : dy = dx * (c - x₃) / y₃ := by field_simp [hy₃]; linarith
  have hdx0 : dx ≠ 0 := fun h0' ↦ hD0 <|
    eq_of_eucl_coords e' h0' (by change dy = 0; rw [hdy, h0']; ring) he0
  have hD' := (heval D).mp ((hcon _).mpr hD); rw [h11] at hD'
  change M' 0 0 * dx ^ 2 + 2 * M' 0 1 * dx * dy + -M' 0 0 * dy ^ 2 - M' 0 0 * c * dx -
    (M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ + -M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃) / y₃ * dy =
      0 at hD'
  rw [hdy] at hD'
  have hfac : dx * (dx - x₃) *
      (M' 0 0 * (y₃ ^ 2 - (c - x₃) ^ 2) + 2 * M' 0 1 * (c - x₃) * y₃) = 0 := by
    field_simp [hy₃] at hD'
    linarith [show M' 0 0 * dx ^ 2 * y₃ ^ 2 + 2 * M' 0 1 * dx * (dx * (c - x₃)) * y₃ +
        -M' 0 0 * (dx * (c - x₃)) ^ 2 - M' 0 0 * c * dx * y₃ ^ 2 -
        (M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ + -M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃) *
          (dx * (c - x₃)) =
      dx * (dx - x₃) * (M' 0 0 * (y₃ ^ 2 - (c - x₃) ^ 2) + 2 * M' 0 1 * (c - x₃) * y₃) by ring]
  rcases mul_eq_zero.mp hfac with hdx12 | hdeg
  · rcases mul_eq_zero.mp hdx12 with hdx0' | hdxx3
    · exact absurd hdx0' hdx0
    · have hdx_eq : dx = x₃ := sub_eq_zero.mp hdxx3
      exact eq_of_eucl_coords e' hdx_eq (by change dy = _; rw [hdy, hdx_eq])
        (orthocenter_unitBase_coord e' T hc.ne' hy₃ he0 he1 he2)
  · exfalso; apply hM'det
    rw [det_fin_three, hMsym'.apply 0 1, h11, hMsym'.apply 0 2, hMsym'.apply 1 2,
      hm22, hm02, hm12, h11]
    by_cases hcx : c - x₃ = 0
    · have hM00 : M' 0 0 = 0 := by
        rw [hcx] at hdeg
        exact (mul_eq_zero.mp (by linarith : M' 0 0 * y₃ ^ 2 = 0)).resolve_right (pow_ne_zero 2 hy₃)
      rw [hM00]; ring
    · have hM01_eq : M' 0 1 = -M' 0 0 * (y₃ ^ 2 - (c - x₃) ^ 2) / (2 * (c - x₃) * y₃) := by
        field_simp [hcx, hy₃]; linarith
      rw [hM01_eq]; field_simp [hcx, hy₃]; ring

/-- **Lemma 1.2**: If a rectangular hyperbola $\mathcal{H}$ circumscribing
triangle $ABC$ intersects the circumcircle of $ABC$ at a fourth point $H' \notin \{A, B, C\}$,
then $H$ and $H'$ are antipodal on $\mathcal{H}$, i.e., the center of $\mathcal{H}$ is the
midpoint of $H H'$. -/
theorem orthocenter_antipodal_of_mem_circumsphere [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) (T : Affine.Triangle ℝ P)
    (h0 : T.points 0 ∈ ConicOn e M) (h1 : T.points 1 ∈ ConicOn e M)
    (h2 : T.points 2 ∈ ConicOn e M) {H' : P}
    (hH' : H' ∈ ConicOn e M) (hcirc : H' ∈ T.circumsphere)
    (hne0 : H' ≠ T.points 0) (hne1 : H' ≠ T.points 1) (hne2 : H' ≠ T.points 2) :
    conicCenter e M = midpoint ℝ T.orthocenter H' := by
  obtain ⟨e', M', c, x₃, y₃, hc, hy₃, he0, he1, he2, hcon, _, _, _, hcen, h11, hD,
    _, hm02, hm12, heval⟩ := rectHyperbola_unitBase_setup e hM T h0 h1 h2
  rw [← hcen]
  have hO := circumcenter_unitBase_coord e' T hc.ne' hy₃ he0 he1 he2
  have hdist : dist H' T.circumcenter ^ 2 = dist (T.points 0) T.circumcenter ^ 2 := by
    have h1' : dist H' T.circumsphere.center = T.circumsphere.radius := Metric.mem_sphere.mp hcirc
    have h2' : dist (T.points 0) T.circumsphere.center = T.circumsphere.radius :=
      Metric.mem_sphere.mp (T.mem_circumsphere 0)
    change dist H' T.circumcenter = T.circumradius at h1'
    change dist (T.points 0) T.circumcenter = T.circumradius at h2'
    rw [h1', h2']
  rw [← e'.dist_map, ← e'.dist_map, eucl_dist_sq, eucl_dist_sq, hO, he0,
    cons_two_zero, cons_two_one, cons_two_zero, cons_two_one] at hdist
  set hx := e' H' 0; set hy := e' H' 1
  have hcirc_eq : hx ^ 2 + hy ^ 2 - c * hx - ((x₃ ^ 2 + y₃ ^ 2 - c * x₃) / y₃) * hy = 0 := by
    field_simp [hy₃] at hdist ⊢
    have hmul : 4 * y₃ * (y₃ * (hx ^ 2 + hy ^ 2 - hx * c) - hy * (x₃ ^ 2 + y₃ ^ 2 - c * x₃)) =
        0 := by linear_combination hdist
    have hnum := (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) hy₃)
    linarith
  have hcon_eq := (heval H').mp ((hcon _).mpr hH'); rw [h11] at hcon_eq
  have hline : 2 * hy * y₃ * (M' 0 1 * (hx - x₃) - M' 0 0 * (hy - y₃)) = 0 := by
    field_simp [hy₃] at hcirc_eq hcon_eq; linear_combination hcon_eq - M' 0 0 * hcirc_eq
  have hhy_ne : hy ≠ 0 := by
    intro h0'; rw [h0'] at hcirc_eq
    rcases mul_eq_zero.mp (by linarith : hx * (hx - c) = 0) with hx0 | hxc
    · exact hne0 (eq_of_eucl_coords e' hx0 h0' he0)
    · exact hne1 (eq_of_eucl_coords e' (sub_eq_zero.mp hxc) h0' he1)
  have hslope : M' 0 1 * (hx - x₃) - M' 0 0 * (hy - y₃) = 0 :=
    (mul_eq_zero.mp hline).resolve_left (mul_ne_zero (mul_ne_zero two_ne_zero hhy_ne) hy₃)
  have hcirc_clr : y₃ * (hx ^ 2 + hy ^ 2 - c * hx) - (x₃ ^ 2 + y₃ ^ 2 - c * x₃) * hy = 0 := by
    field_simp [hy₃] at hcirc_eq; linarith
  by_cases hhy_y3 : hy = y₃
  · by_cases hM01 : M' 0 1 = 0
    · have hM00 : M' 0 0 ≠ 0 := fun h00 ↦ hD (by rw [h00, hM01]; ring)
      rw [hhy_y3] at hcirc_eq
      have hfac : (hx - x₃) * (hx - (c - x₃)) = 0 := by field_simp [hy₃] at hcirc_eq; linarith
      rcases mul_eq_zero.mp hfac with hx3 | hxc3
      · exact False.elim (hne2 (eq_of_eucl_coords e' (sub_eq_zero.mp hx3) hhy_y3 he2))
      · have hx_c : hx = c - x₃ := sub_eq_zero.mp hxc3
        apply e'.injective
        rw [conicCenter_def, AffineIsometryEquiv.apply_symm_apply, map_midpoint_eucl,
          orthocenter_unitBase_coord e' T hc.ne' hy₃ he0 he1 he2]
        refine fin2_ext_eq ?_ ?_
        · rw [rectHyperbolaCenter_zero, midpoint_eucl_zero, hm02, hm12, h11, hM01, cons_two_zero]
          change -(M' 0 0 * (-(M' 0 0 * c) / 2) + 0 * _) / (M' 0 0 ^ 2 + 0 ^ 2) =
            (1 / 2 : ℝ) * (hx - x₃) + x₃
          rw [hx_c]; field_simp [hM00]; ring
        · rw [rectHyperbolaCenter_one, midpoint_eucl_one, hm02, hm12, h11, hM01, cons_two_one]
          change -(0 * _ - M' 0 0 * (-(M' 0 0 * x₃ ^ 2 + 2 * 0 * x₃ * y₃ + -M' 0 0 * y₃ ^ 2 -
            M' 0 0 * c * x₃) / (2 * y₃))) / (M' 0 0 ^ 2 + 0 ^ 2) =
            (1 / 2 : ℝ) * (hy - x₃ * (c - x₃) / y₃) + x₃ * (c - x₃) / y₃
          rw [hhy_y3]; field_simp [hM00, hy₃]; ring
    · rw [hhy_y3, sub_self, mul_zero, sub_zero] at hslope
      exact False.elim (hne2 (eq_of_eucl_coords e'
        (sub_eq_zero.mp ((mul_eq_zero.mp hslope).resolve_left hM01)) hhy_y3 he2))
  · have hhy_ne_y3 : hy ≠ y₃ := hhy_y3
    set D := M' 0 0 ^ 2 + M' 0 1 ^ 2; set numX := M' 0 0 ^ 2 * c * y₃ +
      M' 0 1 * (M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ - M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃)
    set numY := M' 0 0 * M' 0 1 * c * y₃ -
      M' 0 0 * (M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ - M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃)
    have hquadX0 : (hx - x₃) * (y₃ * D * (hx + x₃) - numX) = 0 := by
      dsimp only [D, numX]; linear_combination M' 0 0 ^ 2 * hcirc_clr +
        (M' 0 0 * y₃ * (hy + y₃) + M' 0 1 * y₃ * (hx - x₃) -
          M' 0 0 * (x₃ ^ 2 + y₃ ^ 2 - c * x₃)) * hslope
    have hquadY0 : (hy - y₃) * (D * (y₃ * hy + x₃ * (c - x₃)) - numY) = 0 := by
      dsimp only [D, numY]; linear_combination M' 0 1 ^ 2 * hcirc_clr -
        y₃ * (M' 0 1 * (hx + x₃ - c) + M' 0 0 * (hy - y₃)) * hslope
    have hY_eq : D * (y₃ * hy + x₃ * (c - x₃)) = numY :=
      sub_eq_zero.mp ((mul_eq_zero.mp hquadY0).resolve_left (sub_ne_zero.mpr hhy_ne_y3))
    have hX_eq : y₃ * D * (hx + x₃) = numX := by
      by_cases hxx3 : hx = x₃
      · have hM00 : M' 0 0 = 0 := by
          rw [hxx3, sub_self, mul_zero, zero_sub, neg_eq_zero] at hslope
          exact (mul_eq_zero.mp hslope).resolve_right (sub_ne_zero.mpr hhy_ne_y3)
        rw [hxx3]; dsimp only [D, numX]; rw [hM00]; ring
      · exact sub_eq_zero.mp ((mul_eq_zero.mp hquadX0).resolve_left (sub_ne_zero.mpr hxx3))
    have hD0 : M' 0 0 ^ 2 + M' 0 1 ^ 2 ≠ 0 := hD
    apply e'.injective
    rw [conicCenter_def, AffineIsometryEquiv.apply_symm_apply, map_midpoint_eucl,
      orthocenter_unitBase_coord e' T hc.ne' hy₃ he0 he1 he2]
    refine fin2_ext_eq ?_ ?_
    · rw [rectHyperbolaCenter_zero, midpoint_eucl_zero, hm02, hm12, h11, cons_two_zero]
      dsimp only [D, numX] at hX_eq
      have hX_num : y₃ * (M' 0 0 ^ 2 + M' 0 1 ^ 2) * (e' H' 0 + x₃) =
          M' 0 0 ^ 2 * c * y₃ + M' 0 1 * (M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ -
            M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃) := hX_eq
      field_simp [hD0, hy₃]; linear_combination -hX_num
    · rw [rectHyperbolaCenter_one, midpoint_eucl_one, hm02, hm12, h11, cons_two_one]
      dsimp only [D, numY] at hY_eq
      have hY_num : (M' 0 0 ^ 2 + M' 0 1 ^ 2) * (y₃ * e' H' 1 + x₃ * (c - x₃)) =
          M' 0 0 * M' 0 1 * c * y₃ - M' 0 0 * (M' 0 0 * x₃ ^ 2 + 2 * M' 0 1 * x₃ * y₃ -
            M' 0 0 * y₃ ^ 2 - M' 0 0 * c * x₃) := hY_eq
      field_simp [hD0, hy₃]; linear_combination -hY_num

/-- For any triangle $T$ inscribed in a rectangular hyperbola `ConicOn e M`, the antipode
`Equiv.pointReflection (conicCenter e M) T.orthocenter` lies on the circumcircle
`T.circumsphere`. -/
theorem pointReflection_orthocenter_mem_circumsphere [Fact (Module.finrank ℝ V = 2)]
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsRectangularHyperbola M) (T : Affine.Triangle ℝ P)
    (h0 : T.points 0 ∈ ConicOn e M) (h1 : T.points 1 ∈ ConicOn e M)
    (h2 : T.points 2 ∈ ConicOn e M) :
    Equiv.pointReflection (conicCenter e M) T.orthocenter ∈ T.circumsphere := by
  obtain ⟨e', M', c, x₃, y₃, hc, hy₃, he0, he1, he2, _, _, _, _, hcen, h11, hD,
    _, hm02, hm12, _⟩ := rectHyperbola_unitBase_setup e hM T h0 h1 h2
  rw [← hcen]; have h0R : dist (T.points 0) T.circumcenter = T.circumradius :=
    Metric.mem_sphere.mp (T.mem_circumsphere 0)
  change dist (Equiv.pointReflection (conicCenter e' M') T.orthocenter) T.circumcenter =
    T.circumradius
  rw [← h0R, ← sq_eq_sq₀ dist_nonneg dist_nonneg, ← e'.dist_map, ← e'.dist_map,
    map_pointReflection_eucl, conicCenter_def, AffineIsometryEquiv.apply_symm_apply,
    orthocenter_unitBase_coord e' T hc.ne' hy₃ he0 he1 he2,
    circumcenter_unitBase_coord e' T hc.ne' hy₃ he0 he1 he2, he0,
    eucl_dist_sq, eucl_dist_sq, Equiv.pointReflection_apply]
  change ((rectHyperbolaCenter M' 0 - x₃ + rectHyperbolaCenter M' 0) - c / 2) ^ 2 +
      ((rectHyperbolaCenter M' 1 - x₃ * (c - x₃) / y₃ + rectHyperbolaCenter M' 1) -
        (x₃ ^ 2 + y₃ ^ 2 - c * x₃) / (2 * y₃)) ^ 2 =
    (0 - c / 2) ^ 2 + (0 - (x₃ ^ 2 + y₃ ^ 2 - c * x₃) / (2 * y₃)) ^ 2
  rw [rectHyperbolaCenter_zero, rectHyperbolaCenter_one, hm02, hm12, h11]
  field_simp [hD, hy₃]; ring

end SectionOneResults

end Papers.arxiv_2312_02024
