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

public import Papers.arxiv_2312_02024.AntiFuhrmannCharts
public import Papers.arxiv_2312_02024.ConcyclicCentroids
public import Papers.arxiv_2312_02024.FuhrmannTriangle

/-!
# The Anti-Fuhrmann Triangle and Anti-Fuhrmann Circle

Formalization of Section 5 (`The Anti-Fuhrmann Triangle`) and Subsection 5.1
(`Further Properties`) of `arXiv:2312.02024v1` (*Concyclic Centroids and the Anti-Fuhrmann
Triangle* by Sudharshan K and Shantanu Nene), proving properties of the Anti-Fuhrmann triangle
$\triangle_r$, the Anti-Fuhrmann circle $\Omega_r$, the common point of the circumcircles of
$\triangle_A, \triangle_B, \triangle_C$, and the reflections of the Euler line of $\triangle_r$
about its sidelines under standard Lean axioms.

## Main declarations
* `Papers.arxiv_2312_02024.centroids_pointReflection`: Lemma 5.1 — the quadruples of centroids
  $(G, G_A, G_B, G_C)$ and $(G', G_a, G_b, G_c)$ are reflections of one another in a point.
* `Papers.arxiv_2312_02024.antiFuhrmannTriangle_eq_pointReflection_fuhrmannTriangle`:
  Theorem 5.1 — the Anti-Fuhrmann triangle $\triangle_r$ is the reflection of the Fuhrmann
  triangle $\triangle_f$ about the midpoint of $H I$.
* `Papers.arxiv_2312_02024.antiFuhrmannTriangle_orthocenter_and_eulerReflectionPoint`:
  Corollary 5.1 — the orthocenter and Euler reflection point of $\triangle_r$ are $H$ and $I$.
* `Papers.arxiv_2312_02024.antiFuhrmannCircle_center_eq_pointReflection`:
  Proposition 5.1 — the center $O_r$ of $\Omega_r$ is the reflection of $O$ about $I$.
* `Papers.arxiv_2312_02024.common_circumsphere_point_mem_line_antiFuhrmannCenter_orthocenter`
  and `exists_common_circumsphere_point_mem_line_antiFuhrmannCenter_orthocenter`:
  Proposition 5.2 — the common point $X$ ($X \ne N_a$) of the circumcircles of $\triangle_A$,
  $\triangle_B$, and $\triangle_C$ lies on the line $O_r H$.
* `Papers.arxiv_2312_02024.reflection_antiFuhrmann_eulerLine_eq_lines`:
  Proposition 5.3 — the reflections of the Euler line $O_r H$ of $\triangle_r$ about its
  sidelines $O_B O_C, O_C O_A, O_A O_B$ are the lines $H_A I, H_B I, H_C I$.

## Source correspondence
* `main.tex` (`arXiv:2312.02024v1`):
  - Section 5 (`The Anti-Fuhrmann Triangle`, lines 319–322):
    `centroids_pointReflection`.
  - Section 5 (`The Anti-Fuhrmann Triangle`, lines 312–315):
    `antiFuhrmannTriangle_eq_pointReflection_fuhrmannTriangle`.
  - Section 5 (`The Anti-Fuhrmann Triangle`, lines 334–337):
    `antiFuhrmannTriangle_orthocenter_and_eulerReflectionPoint`.
  - Subsection 5.1 (`Further Properties`, Proposition 5.1, lines 340–342):
    `antiFuhrmannCircle_center_eq_pointReflection`.
  - Subsection 5.1 (`Further Properties`, lines 349–352):
    `common_circumsphere_point_mem_line_antiFuhrmannCenter_orthocenter`,
    `exists_common_circumsphere_point_mem_line_antiFuhrmannCenter_orthocenter`.
  - Subsection 5.1 (`Further Properties`, Proposition 5.3, lines 359–361):
    `reflection_antiFuhrmann_eulerLine_eq_lines`.

## Formalization Notes
None.
-/

public section

open Affine EuclideanGeometry
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2312_02024

section CentroidReflection

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P]

private theorem triangle_centroid_vsub' (T : Affine.Triangle ℝ P) (p₀ : P) :
    T.centroid -ᵥ p₀ =
      (1 / 3 : ℝ) • ((T.points 0 -ᵥ p₀) + (T.points 1 -ᵥ p₀) + (T.points 2 -ᵥ p₀)) := by
  rw [Affine.Simplex.centroid, Finset.centroid_def,
    Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ (by simp)) p₀,
    vadd_vsub, Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  simp only [Finset.centroidWeights_apply, Finset.card_univ, Fintype.card_fin]
  norm_num

private theorem pointReflection_eq_of_midpoint_eq {M X Y : P} (h : midpoint ℝ X Y = M) :
    Equiv.pointReflection M X = Y := by
  rw [← h, Equiv.pointReflection_apply]
  dsimp only [midpoint, AffineMap.lineMap_apply]
  rw [vadd_vsub, ← add_vadd]
  have h1 : (⅟2 : ℝ) • (Y -ᵥ X) + (⅟2 : ℝ) • (Y -ᵥ X) = Y -ᵥ X := by norm_num; module
  rw [h1, vsub_vadd]

/-- **Lemma 5.1**: Let $G_A, G_B, G_C, G$ and
$G_a, G_b, G_c, G'$ be the centroids of $\triangle_A, \triangle_B, \triangle_C, ABC$ and
$\triangle_a, \triangle_b, \triangle_c, H_A H_B H_C$ respectively. Then $(G, G_A, G_B, G_C)$ and
$(G', G_a, G_b, G_c)$ are reflections of one another in the midpoint $M$ of $G G'$. -/
theorem centroids_pointReflection (T : Affine.Triangle ℝ P) {P₀ : P}
    {hBPC : AffineIndependent ℝ ![T.points 1, P₀, T.points 2]}
    {hCPA : AffineIndependent ℝ ![T.points 2, P₀, T.points 0]}
    {hPAB : AffineIndependent ℝ ![P₀, T.points 0, T.points 1]}
    {hA : AffineIndependent ℝ
      ![T.points 0, subOrthocenterB hCPA, subOrthocenterC hPAB]}
    {hB : AffineIndependent ℝ
      ![T.points 1, subOrthocenterC hPAB, subOrthocenterA hBPC]}
    {hC : AffineIndependent ℝ
      ![T.points 2, subOrthocenterA hBPC, subOrthocenterB hCPA]}
    {ha : AffineIndependent ℝ ![subOrthocenterA hBPC, T.points 1, T.points 2]}
    {hb : AffineIndependent ℝ ![subOrthocenterB hCPA, T.points 2, T.points 0]}
    {hc : AffineIndependent ℝ ![subOrthocenterC hPAB, T.points 1, T.points 0]}
    {hH : AffineIndependent ℝ
      ![subOrthocenterA hBPC, subOrthocenterB hCPA, subOrthocenterC hPAB]} :
    let M := midpoint ℝ T.centroid (mkTriangle hH).centroid
    Equiv.pointReflection M T.centroid = (mkTriangle hH).centroid ∧
      Equiv.pointReflection M (orthocenterTriangleA hA).centroid =
        (fuhrmannSubTriangleA ha).centroid ∧
      Equiv.pointReflection M (orthocenterTriangleB hB).centroid =
        (fuhrmannSubTriangleB hb).centroid ∧
      Equiv.pointReflection M (orthocenterTriangleC hC).centroid =
        (fuhrmannSubTriangleC hc).centroid := by
  intro M
  set p₀ := T.points 0
  have hmid : ∀ T₁ T₂ : Affine.Triangle ℝ P,
      (T₁.points 0 -ᵥ p₀) + (T₁.points 1 -ᵥ p₀) + (T₁.points 2 -ᵥ p₀) +
        ((T₂.points 0 -ᵥ p₀) + (T₂.points 1 -ᵥ p₀) + (T₂.points 2 -ᵥ p₀)) =
      (T.points 0 -ᵥ p₀) + (T.points 1 -ᵥ p₀) + (T.points 2 -ᵥ p₀) +
        (subOrthocenterA hBPC -ᵥ p₀) + (subOrthocenterB hCPA -ᵥ p₀) +
        (subOrthocenterC hPAB -ᵥ p₀) →
      midpoint ℝ T₁.centroid T₂.centroid = M := by
    intro T₁ T₂ hsum
    apply vsub_left_cancel (p := p₀)
    dsimp [M, midpoint, AffineMap.lineMap_apply]
    rw [vadd_vsub_assoc, vadd_vsub_assoc,
      ← vsub_sub_vsub_cancel_right T₂.centroid T₁.centroid p₀,
      ← vsub_sub_vsub_cancel_right (mkTriangle hH).centroid T.centroid p₀,
      triangle_centroid_vsub' T₁ p₀, triangle_centroid_vsub' T₂ p₀,
      triangle_centroid_vsub' T p₀, triangle_centroid_vsub' (mkTriangle hH) p₀]
    simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]
    have h1 : (⅟2 : ℝ) •
        ((1 / 3 : ℝ) • ((T₂.points 0 -ᵥ p₀) + (T₂.points 1 -ᵥ p₀) + (T₂.points 2 -ᵥ p₀)) -
         (1 / 3 : ℝ) • ((T₁.points 0 -ᵥ p₀) + (T₁.points 1 -ᵥ p₀) + (T₁.points 2 -ᵥ p₀))) +
        (1 / 3 : ℝ) • ((T₁.points 0 -ᵥ p₀) + (T₁.points 1 -ᵥ p₀) + (T₁.points 2 -ᵥ p₀)) =
      (1 / 6 : ℝ) • ((T₁.points 0 -ᵥ p₀) + (T₁.points 1 -ᵥ p₀) + (T₁.points 2 -ᵥ p₀) +
        ((T₂.points 0 -ᵥ p₀) + (T₂.points 1 -ᵥ p₀) + (T₂.points 2 -ᵥ p₀))) := by
      norm_num; module
    rw [h1, hsum]; norm_num; module
  refine ⟨pointReflection_eq_of_midpoint_eq rfl,
    pointReflection_eq_of_midpoint_eq (hmid _ _ ?_),
    pointReflection_eq_of_midpoint_eq (hmid _ _ ?_),
    pointReflection_eq_of_midpoint_eq (hmid _ _ ?_)⟩
  · simp only [orthocenterTriangleA_def, fuhrmannSubTriangleA_def,
      mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]; module
  · simp only [orthocenterTriangleB_def, fuhrmannSubTriangleB_def,
      mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]; module
  · simp only [orthocenterTriangleC_def, fuhrmannSubTriangleC_def,
      mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]; module

end CentroidReflection

section AntiFuhrmannMainResults

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]

/-- **Theorem 5.1**: The Anti-Fuhrmann triangle $\triangle_r$ is the
reflection of the Fuhrmann triangle $\triangle_f$ about the midpoint $M$ of $H I$. -/
theorem antiFuhrmannTriangle_eq_pointReflection_fuhrmannTriangle (T : Affine.Triangle ℝ P)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]}
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]}
    {ha : AffineIndependent ℝ ![subOrthocenterA hBIC, T.points 1, T.points 2]}
    {hb : AffineIndependent ℝ ![subOrthocenterB hCIA, T.points 2, T.points 0]}
    {hc : AffineIndependent ℝ ![subOrthocenterC hIAB, T.points 1, T.points 0]}
    {hf : AffineIndependent ℝ
      ![(fuhrmannSubTriangleA ha).circumcenter,
        (fuhrmannSubTriangleB hb).circumcenter,
        (fuhrmannSubTriangleC hc).circumcenter]}
    {hA : AffineIndependent ℝ ![T.points 0, subOrthocenterB hCIA, subOrthocenterC hIAB]}
    {hB : AffineIndependent ℝ ![T.points 1, subOrthocenterC hIAB, subOrthocenterA hBIC]}
    {hC : AffineIndependent ℝ ![T.points 2, subOrthocenterA hBIC, subOrthocenterB hCIA]}
    {hr : AffineIndependent ℝ
      ![(orthocenterTriangleA hA).circumcenter,
        (orthocenterTriangleB hB).circumcenter,
        (orthocenterTriangleC hC).circumcenter]} :
    let M := midpoint ℝ T.orthocenter T.incenter
    Equiv.pointReflection M ((fuhrmannTriangle ha hb hc hf).points 0) =
        (antiFuhrmannTriangle hA hB hC hr).points 0 ∧
      Equiv.pointReflection M ((fuhrmannTriangle ha hb hc hf).points 1) =
        (antiFuhrmannTriangle hA hB hC hr).points 1 ∧
      Equiv.pointReflection M ((fuhrmannTriangle ha hb hc hf).points 2) =
        (antiFuhrmannTriangle hA hB hC hr).points 2 := by
  intro M
  obtain ⟨e, r, t₂, t₃, _, ht₂, ht₃, h1t, _, heI, heA, heB, heC,
    heHA, heHB, heHC, heH, _, _, heOA, heOB, heOC, _, _⟩ :=
    antiFuhrmann_chart_setup T (hA := hA) (hB := hB) (hC := hC) (hr := hr)
  have h1t' : 1 + t₃ * t₂ ≠ 0 := by linarith
  obtain ⟨heOa, heOb, heOc⟩ :=
    chart_fuhrmann_circumcenters ht₂ ht₃ h1t heA heB heC heHA heHB heHC (ha := ha) (hb := hb)
      (hc := hc)
  refine ⟨pointReflection_chart_eq e heH heI
      (by rw [fuhrmannTriangle_def, mkTriangle_points_zero, heOa])
      (by rw [antiFuhrmannTriangle_def, mkTriangle_points_zero, heOA]) ?_ ?_,
    pointReflection_chart_eq e heH heI
      (by rw [fuhrmannTriangle_def, mkTriangle_points_one, heOb])
      (by rw [antiFuhrmannTriangle_def, mkTriangle_points_one, heOB]) ?_ ?_,
    pointReflection_chart_eq e heH heI
      (by rw [fuhrmannTriangle_def, mkTriangle_points_two, heOc])
      (by rw [antiFuhrmannTriangle_def, mkTriangle_points_two, heOC]) ?_ ?_⟩
  · rw [cH_zero, cOa_zero, cOA_zero]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring
  · rw [cH_one, cOa_one, cOA_one]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring
  · rw [cH_zero, cOb_zero, cOB_zero]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring
  · rw [cH_one, cOb_one, cOB_one]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring
  · rw [cH_zero, cOc_zero, cOC_zero]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring
  · rw [cH_one, cOc_one, cOC_one]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring

private theorem exists_fuhrmann_triangles (T : Affine.Triangle ℝ P)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]}
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]}
    {hA : AffineIndependent ℝ ![T.points 0, subOrthocenterB hCIA, subOrthocenterC hIAB]}
    {hB : AffineIndependent ℝ ![T.points 1, subOrthocenterC hIAB, subOrthocenterA hBIC]}
    {hC : AffineIndependent ℝ ![T.points 2, subOrthocenterA hBIC, subOrthocenterB hCIA]}
    (hr : AffineIndependent ℝ
      ![(orthocenterTriangleA hA).circumcenter,
        (orthocenterTriangleB hB).circumcenter,
        (orthocenterTriangleC hC).circumcenter]) :
    ∃ (ha : AffineIndependent ℝ ![subOrthocenterA hBIC, T.points 1, T.points 2])
      (hb : AffineIndependent ℝ ![subOrthocenterB hCIA, T.points 2, T.points 0])
      (hc : AffineIndependent ℝ ![subOrthocenterC hIAB, T.points 1, T.points 0]),
      AffineIndependent ℝ
        ![(fuhrmannSubTriangleA ha).circumcenter,
          (fuhrmannSubTriangleB hb).circumcenter,
          (fuhrmannSubTriangleC hc).circumcenter] := by
  obtain ⟨e, r, t₂, t₃, hr_pos, ht₂, ht₃, h1t, hdx, _, heA, heB, heC,
    heHA, heHB, heHC, _, _, _, _, _, _, _, _⟩ :=
    antiFuhrmann_chart_setup T (hA := hA) (hB := hB) (hC := hC) (hr := hr)
  have ht₂₃ : t₂ - t₃ ≠ 0 := sub_ne_zero.mpr (by linarith)
  have ha' : AffineIndependent ℝ ![cHA r t₂ t₃, cB r t₃, cC r t₂] := by
    rw [affineIndependent_eucl_iff]
    have hid : (cB r t₃ 0 - cHA r t₂ t₃ 0) * (cC r t₂ 1 - cHA r t₂ t₃ 1) -
        (cB r t₃ 1 - cHA r t₂ t₃ 1) * (cC r t₂ 0 - cHA r t₂ t₃ 0) =
        r ^ 2 * (t₂ - t₃) / (t₂ ^ 2 * t₃ ^ 2) := by
      simp only [cHA_zero, cHA_one, cB_zero, cB_one, cC_zero, cC_one]
      field_simp [ht₂.ne, ht₃.ne]; ring
    rw [hid]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 2 hr_pos.ne') ht₂₃)
      (mul_ne_zero (pow_ne_zero 2 ht₂.ne') (pow_ne_zero 2 ht₃.ne))
  have hb' : AffineIndependent ℝ ![cHB r t₂ t₃, cC r t₂, cA r t₂ t₃] := by
    rw [affineIndependent_eucl_iff]
    have hid : (cC r t₂ 0 - cHB r t₂ t₃ 0) * (cA r t₂ t₃ 1 - cHB r t₂ t₃ 1) -
        (cC r t₂ 1 - cHB r t₂ t₃ 1) * (cA r t₂ t₃ 0 - cHB r t₂ t₃ 0) =
        r ^ 2 * (t₂ - t₃) * (1 + t₂ ^ 2) / (t₂ ^ 2 * (1 + t₂ * t₃) ^ 2) := by
      simp only [cHB_zero, cHB_one, cC_zero, cC_one, cA_zero, cA_one]
      field_simp [ht₂.ne, h1t.ne', pow_ne_zero 2 h1t.ne']; ring
    rw [hid]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr_pos.ne') ht₂₃) (by positivity))
      (mul_ne_zero (pow_ne_zero 2 ht₂.ne') (pow_ne_zero 2 h1t.ne'))
  have hc' : AffineIndependent ℝ ![cHC r t₂ t₃, cB r t₃, cA r t₂ t₃] := by
    rw [affineIndependent_eucl_iff]
    have hid : (cB r t₃ 0 - cHC r t₂ t₃ 0) * (cA r t₂ t₃ 1 - cHC r t₂ t₃ 1) -
        (cB r t₃ 1 - cHC r t₂ t₃ 1) * (cA r t₂ t₃ 0 - cHC r t₂ t₃ 0) =
        -(r ^ 2 * (t₂ - t₃) * (1 + t₃ ^ 2)) / (t₃ ^ 2 * (1 + t₂ * t₃) ^ 2) := by
      have h1t' : 1 + t₃ * t₂ ≠ 0 := by rw [mul_comm]; exact h1t.ne'
      simp only [cHC_zero, cHC_one, cB_zero, cB_one, cA_zero, cA_one]
      field_simp [ht₃.ne, h1t']; ring
    rw [hid]
    exact div_ne_zero
      (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr_pos.ne') ht₂₃)
        (by positivity)))
      (mul_ne_zero (pow_ne_zero 2 ht₃.ne) (pow_ne_zero 2 h1t.ne'))
  have ha := (affineIndependent_chart_iff e heHA heB heC).mpr ha'
  have hb := (affineIndependent_chart_iff e heHB heC heA).mpr hb'
  have hc := (affineIndependent_chart_iff e heHC heB heA).mpr hc'
  refine ⟨ha, hb, hc, ?_⟩
  obtain ⟨heOa, heOb, heOc⟩ :=
    chart_fuhrmann_circumcenters ht₂ ht₃ h1t heA heB heC heHA heHB heHC (ha := ha) (hb := hb)
      (hc := hc)
  have hf' : AffineIndependent ℝ ![cOa r t₂ t₃, cOb r t₂ t₃, cOc r t₂ t₃] := by
    rw [affineIndependent_eucl_iff]
    have hid : (cOb r t₂ t₃ 0 - cOa r t₂ t₃ 0) * (cOc r t₂ t₃ 1 - cOa r t₂ t₃ 1) -
        (cOb r t₂ t₃ 1 - cOa r t₂ t₃ 1) * (cOc r t₂ t₃ 0 - cOa r t₂ t₃ 0) =
        r ^ 2 * (t₃ - t₂) * denomX t₂ t₃ / (4 * t₂ ^ 2 * t₃ ^ 2 * (1 + t₂ * t₃) ^ 2) := by
      simp only [cOa_zero, cOa_one, cOb_zero, cOb_one, cOc_zero, cOc_one, denomX_def]
      field_simp [ht₂.ne', ht₃.ne, h1t.ne', pow_ne_zero 2 h1t.ne']; ring
    rw [hid]
    exact div_ne_zero
      (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hr_pos.ne') (sub_ne_zero.mpr (by linarith))) hdx)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 ht₂.ne'))
        (pow_ne_zero 2 ht₃.ne)) (pow_ne_zero 2 h1t.ne'))
  exact (affineIndependent_chart_iff e heOa heOb heOc).mpr hf'

omit [Fact (Module.finrank ℝ V = 2)] in
private theorem eulerReflection_weight_sum_ne_zero' {P₀ P₁ P₂ : P}
    (hf : AffineIndependent ℝ ![P₀, P₁, P₂])
    (hne : dist P₁ P₂ ^ 2 ≠ dist P₂ P₀ ^ 2 ∨ dist P₂ P₀ ^ 2 ≠ dist P₀ P₁ ^ 2) :
    let a2 := dist P₁ P₂ ^ 2; let b2 := dist P₂ P₀ ^ 2; let c2 := dist P₀ P₁ ^ 2
    a2 * (c2 - a2) * (a2 - b2) + b2 * (a2 - b2) * (b2 - c2) +
      c2 * (b2 - c2) * (c2 - a2) ≠ 0 := by
  intro a2 b2 c2
  have ha2 : 0 < a2 :=
    sq_pos_of_pos (dist_pos.mpr (hf.injective.ne (by decide : (1 : Fin 3) ≠ 2)))
  have hb2 : 0 < b2 :=
    sq_pos_of_pos (dist_pos.mpr (hf.injective.ne (by decide : (2 : Fin 3) ≠ 0)))
  have hc2 : 0 < c2 :=
    sq_pos_of_pos (dist_pos.mpr (hf.injective.ne (by decide : (0 : Fin 3) ≠ 1)))
  set x1 := b2 + c2 - a2; set y1 := c2 + a2 - b2; set z1 := a2 + b2 - c2
  have hxyz_id : a2 * (c2 - a2) * (a2 - b2) + b2 * (a2 - b2) * (b2 - c2) +
      c2 * (b2 - c2) * (c2 - a2) = x1 * y1 * z1 - a2 * b2 * c2 := by dsimp [x1, y1, z1]; ring
  have hpos_prod : 0 < a2 * b2 * c2 := mul_pos (mul_pos ha2 hb2) hc2
  have hlt : x1 * y1 * z1 - a2 * b2 * c2 < 0 := by
    by_cases hx : x1 ≤ 0
    · have hy : 0 < y1 := by dsimp [x1, y1]; linarith
      have hz : 0 < z1 := by dsimp [x1, z1]; linarith
      exact sub_neg.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hx hy.le) hz.le) hpos_prod)
    · push Not at hx
      by_cases hy : y1 ≤ 0
      · have hz : 0 < z1 := by dsimp [y1, z1]; linarith
        exact sub_neg.mpr (lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hx.le hy) hz.le) hpos_prod)
      · push Not at hy
        by_cases hz : z1 ≤ 0
        · exact sub_neg.mpr
            (lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (mul_pos hx hy).le hz) hpos_prod)
        · push Not at hz
          have hsos : 8 * (a2 * b2 * c2 - x1 * y1 * z1) =
              x1 * (y1 - z1) ^ 2 + y1 * (z1 - x1) ^ 2 + z1 * (x1 - y1) ^ 2 := by
            dsimp [x1, y1, z1]; ring
          have hpos8 : 0 < 8 * (a2 * b2 * c2 - x1 * y1 * z1) := by
            rw [hsos]
            have hne_pair : z1 ≠ x1 ∨ y1 ≠ z1 := by
              rcases hne with hab | hbc
              · by_cases hzx : z1 = x1
                · exact Or.inr fun hyz ↦ hab (by dsimp [x1, y1, z1] at *; linarith)
                · exact Or.inl hzx
              · exact Or.inr fun hyz ↦ hbc (by dsimp [y1, z1] at hyz; linarith)
            rcases hne_pair with hzx | hyz
            · have := mul_pos hy (sq_pos_of_ne_zero (sub_ne_zero.mpr hzx))
              nlinarith [mul_nonneg hx.le (sq_nonneg (y1 - z1)),
                mul_nonneg hz.le (sq_nonneg (x1 - y1))]
            · have := mul_pos hx (sq_pos_of_ne_zero (sub_ne_zero.mpr hyz))
              nlinarith [mul_nonneg hy.le (sq_nonneg (z1 - x1)),
                mul_nonneg hz.le (sq_nonneg (x1 - y1))]
          linarith
  rw [hxyz_id]; exact hlt.ne

/-- **Corollary 5.1**: The orthocenter and Euler reflection point
of the Anti-Fuhrmann triangle $\triangle_r$ are $H$ and $I$ respectively. -/
theorem antiFuhrmannTriangle_orthocenter_and_eulerReflectionPoint (T : Affine.Triangle ℝ P)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]}
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]}
    {hA : AffineIndependent ℝ ![T.points 0, subOrthocenterB hCIA, subOrthocenterC hIAB]}
    {hB : AffineIndependent ℝ ![T.points 1, subOrthocenterC hIAB, subOrthocenterA hBIC]}
    {hC : AffineIndependent ℝ ![T.points 2, subOrthocenterA hBIC, subOrthocenterB hCIA]}
    {hr : AffineIndependent ℝ
      ![(orthocenterTriangleA hA).circumcenter,
        (orthocenterTriangleB hB).circumcenter,
        (orthocenterTriangleC hC).circumcenter]} :
    (antiFuhrmannTriangle hA hB hC hr).orthocenter = T.orthocenter ∧
      eulerReflectionPoint (antiFuhrmannTriangle hA hB hC hr) = T.incenter := by
  obtain ⟨ha, hb, hc, hf⟩ := exists_fuhrmann_triangles T hr
  let M := midpoint ℝ T.orthocenter T.incenter
  let φ : P ≃ᵃⁱ[ℝ] P := AffineIsometryEquiv.pointReflection ℝ M
  have href := antiFuhrmannTriangle_eq_pointReflection_fuhrmannTriangle T
    (ha := ha) (hb := hb) (hc := hc) (hf := hf) (hA := hA) (hB := hB) (hC := hC) (hr := hr)
  have htri : antiFuhrmannTriangle hA hB hC hr =
      ⟨φ.toAffineIsometry ∘ (fuhrmannTriangle ha hb hc hf).points,
        (fuhrmannTriangle ha hb hc hf).independent.map'
          φ.toAffineIsometry.toAffineMap φ.toAffineIsometry.injective⟩ := by
    ext i; fin_cases i <;> [exact href.1.symm; exact href.2.1.symm; exact href.2.2.symm]
  have horth : (antiFuhrmannTriangle hA hB hC hr).orthocenter = T.orthocenter := by
    rw [htri, orthocenter_map (fuhrmannTriangle ha hb hc hf) φ.toAffineIsometry,
      fuhrmannTriangle_orthocenter_eq_incenter T (ha := ha) (hb := hb) (hc := hc) (hf := hf)]
    exact pointReflection_eq_of_midpoint_eq (midpoint_comm _ _)
  have heuler : eulerReflectionPoint (antiFuhrmannTriangle hA hB hC hr) = T.incenter := by
    let Tf := fuhrmannTriangle ha hb hc hf
    have hne_sides : dist (Tf.points 1) (Tf.points 2) ^ 2 ≠ dist (Tf.points 2) (Tf.points 0) ^ 2 ∨
        dist (Tf.points 2) (Tf.points 0) ^ 2 ≠ dist (Tf.points 0) (Tf.points 1) ^ 2 := by
      by_contra hboth; push Not at hboth
      rcases hboth with ⟨hab, hbc⟩
      obtain ⟨e, r, t₂, t₃, hr_pos, ht₂, ht₃, h1t, hdx, heI, heA, heB, heC,
        heHA, heHB, heHC, _, _, _, _, _, _, _, _⟩ :=
        antiFuhrmann_chart_setup T (hA := hA) (hB := hB) (hC := hC) (hr := hr)
      obtain ⟨heOa, heOb, heOc⟩ :=
        chart_fuhrmann_circumcenters ht₂ ht₃ h1t heA heB heC heHA heHB heHC (ha := ha) (hb := hb)
          (hc := hc)
      have hd0 : dist (Tf.points 0) (Tf.points 1) ^ 2 =
          (cOa r t₂ t₃ 0 - cOb r t₂ t₃ 0) ^ 2 + (cOa r t₂ t₃ 1 - cOb r t₂ t₃ 1) ^ 2 := by
        dsimp [Tf]; rw [fuhrmannTriangle_def, mkTriangle_points_zero, mkTriangle_points_one,
          ← e.dist_map, heOa, heOb, eucl_dist_sq]; rfl
      have hd1 : dist (Tf.points 1) (Tf.points 2) ^ 2 =
          (cOb r t₂ t₃ 0 - cOc r t₂ t₃ 0) ^ 2 + (cOb r t₂ t₃ 1 - cOc r t₂ t₃ 1) ^ 2 := by
        dsimp [Tf]; rw [fuhrmannTriangle_def, mkTriangle_points_one, mkTriangle_points_two,
          ← e.dist_map, heOb, heOc, eucl_dist_sq]; rfl
      have hd2 : dist (Tf.points 2) (Tf.points 0) ^ 2 =
          (cOc r t₂ t₃ 0 - cOa r t₂ t₃ 0) ^ 2 + (cOc r t₂ t₃ 1 - cOa r t₂ t₃ 1) ^ 2 := by
        dsimp [Tf]; rw [fuhrmannTriangle_def, mkTriangle_points_two, mkTriangle_points_zero,
          ← e.dist_map, heOc, heOa, eucl_dist_sq]; rfl
      rw [hd1, hd2] at hab; rw [hd2, hd0] at hbc
      have hf' := (affineIndependent_chart_iff e heOa heOb heOc).mp hf
      have hcirc : (mkTriangle hf').circumcenter =
          (3 : ℝ)⁻¹ • (cOa r t₂ t₃ + cOb r t₂ t₃ + cOc r t₂ t₃) := by
        refine circumcenter_eucl_eq' (mkTriangle hf') _ ?_ ?_ <;>
          · simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two,
              eucl_dist_sq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
            first | linear_combination hab / 3 | linear_combination (hab + hbc) / 3
      have horth0 : (mkTriangle hf').orthocenter = !₂[0, 0] := by
        have htri_f : Tf.map e.toAffineIsometry.toAffineMap e.toAffineIsometry.injective =
            mkTriangle hf' := by
          ext i; fin_cases i <;> simp [Tf, fuhrmannTriangle_def, mkTriangle_def, heOa, heOb, heOc]
        have hmap := orthocenter_map Tf e.toAffineIsometry
        change Triangle.orthocenter
          (Tf.map e.toAffineIsometry.toAffineMap e.toAffineIsometry.injective) =
          e Tf.orthocenter at hmap
        rw [htri_f] at hmap
        rw [hmap, show Tf = fuhrmannTriangle ha hb hc hf from rfl,
          fuhrmannTriangle_orthocenter_eq_incenter T (ha := ha) (hb := hb) (hc := hc) (hf := hf),
          heI]
      have hcent_formula : (mkTriangle hf').centroid =
          (3 : ℝ)⁻¹ • (cOa r t₂ t₃ + cOb r t₂ t₃ + cOc r t₂ t₃) := by
        rw [centroid_eq_coord]
        simp [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]
      have heuler_line := (mkTriangle hf').orthocenter_eq_smul_vsub_vadd_circumcenter
      rw [horth0, hcirc, ← hcent_formula] at heuler_line
      have hcent0 : (3 : ℝ)⁻¹ • (cOa r t₂ t₃ + cOb r t₂ t₃ + cOc r t₂ t₃) = !₂[0, 0] := by
        rw [← hcent_formula]; simpa using heuler_line.symm
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hcent0
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hcent0
      change (3 : ℝ)⁻¹ * (cOa r t₂ t₃ 0 + cOb r t₂ t₃ 0 + cOc r t₂ t₃ 0) = 0 at h1
      change (3 : ℝ)⁻¹ * (cOa r t₂ t₃ 1 + cOb r t₂ t₃ 1 + cOc r t₂ t₃ 1) = 0 at h2
      simp only [cOa_zero, cOa_one, cOb_zero, cOb_one, cOc_zero, cOc_one] at h1 h2
      field_simp [ht₂.ne', ht₃.ne, h1t.ne'] at h1 h2
      have hp1 : (t₂ + t₃) * (1 + 3 * t₂ * t₃) = 0 := by
        have hm : 2 * r * ((t₂ + t₃) * (1 + 3 * t₂ * t₃)) = 0 := by linear_combination h1
        exact (mul_eq_zero.mp hm).resolve_left (by positivity)
      have hp2 : t₂ ^ 2 + t₃ ^ 2 - 1 - 4 * t₂ * t₃ - 9 * t₂ ^ 2 * t₃ ^ 2 = 0 := by
        have hm : r * (t₂ ^ 2 + t₃ ^ 2 - 1 - 4 * t₂ * t₃ - 9 * t₂ ^ 2 * t₃ ^ 2) = 0 := by
          linear_combination h2
        exact (mul_eq_zero.mp hm).resolve_left hr_pos.ne'
      apply hdx
      have hsos : denomX t₂ t₃ = (1 + 3 * t₂ * t₃) ^ 2 + (t₂ + t₃) ^ 2 := by rw [denomX_def]; ring
      rcases mul_eq_zero.mp hp1 with hs | hp
      · have hp_sq : (1 + 3 * t₂ * t₃) ^ 2 = 0 := by linear_combination (t₂ + t₃) * hs - hp2
        rw [hsos, hs, hp_sq]; ring
      · have hs_sq : (t₂ + t₃) ^ 2 = 0 := by linear_combination (1 + 3 * t₂ * t₃) * hp + hp2
        rw [hsos, hp, hs_sq]; ring
    have hf_ind : AffineIndependent ℝ ![Tf.points 0, Tf.points 1, Tf.points 2] := by
      convert Tf.independent using 1; ext i; fin_cases i <;> rfl
    have hsum := eulerReflection_weight_sum_ne_zero' hf_ind hne_sides
    rw [htri, eulerReflectionPoint_map (fuhrmannTriangle ha hb hc hf) φ.toAffineIsometry hsum,
      fuhrmannTriangle_eulerReflectionPoint_eq_orthocenter T
        (ha := ha) (hb := hb) (hc := hc) (hf := hf)]
    exact pointReflection_eq_of_midpoint_eq rfl
  exact ⟨horth, heuler⟩

/-- **Proposition 5.1**: The center $O_r$ of the Anti-Fuhrmann circle $\Omega_r$ is the
reflection of the circumcenter $O$ of $\triangle A B C$ about the incenter $I$. -/
theorem antiFuhrmannCircle_center_eq_pointReflection (T : Affine.Triangle ℝ P)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]}
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]}
    {hA : AffineIndependent ℝ ![T.points 0, subOrthocenterB hCIA, subOrthocenterC hIAB]}
    {hB : AffineIndependent ℝ ![T.points 1, subOrthocenterC hIAB, subOrthocenterA hBIC]}
    {hC : AffineIndependent ℝ ![T.points 2, subOrthocenterA hBIC, subOrthocenterB hCIA]}
    {hr : AffineIndependent ℝ
      ![(orthocenterTriangleA hA).circumcenter,
        (orthocenterTriangleB hB).circumcenter,
        (orthocenterTriangleC hC).circumcenter]} :
    (antiFuhrmannCircle hA hB hC hr).center =
      Equiv.pointReflection T.incenter T.circumcenter := by
  obtain ⟨e, r, t₂, t₃, _, _, _, _, _, heI, _, _, _, _, _, _, _, heO, _, _, _, _, heOr, _⟩ :=
    antiFuhrmann_chart_setup T (hA := hA) (hB := hB) (hC := hC) (hr := hr)
  apply e.injective
  rw [heOr, Equiv.pointReflection_apply, e.map_vadd, e.map_vsub, heI, heO]
  ext i; fin_cases i
  · change cOr r t₂ t₃ 0 = (0 - cO r t₂ t₃ 0) + 0; rw [cOr_zero, cO_zero]; ring
  · change cOr r t₂ t₃ 1 = (0 - cO r t₂ t₃ 1) + 0; rw [cOr_one, cO_one]; ring

end AntiFuhrmannMainResults

section ConcurrencyAndReflections

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
  [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)]

private theorem cX_mem_line_cOr_cH (r t₂ t₃ : ℝ) :
    cX r t₂ t₃ ∈ line[ℝ, cOr r t₂ t₃, cH r t₂ t₃] := by
  let s := -((1 + t₂ ^ 2) * (1 + t₃ ^ 2)) / denomX t₂ t₃
  convert AffineMap.lineMap_mem_affineSpan_pair s (cOr r t₂ t₃) (cH r t₂ t₃) using 1
  ext i; fin_cases i
  · change (1 - s) * cOr r t₂ t₃ 0 + s * cH r t₂ t₃ 0 =
      s * (cH r t₂ t₃ 0 - cOr r t₂ t₃ 0) + cOr r t₂ t₃ 0
    ring
  · change (1 - s) * cOr r t₂ t₃ 1 + s * cH r t₂ t₃ 1 =
      s * (cH r t₂ t₃ 1 - cOr r t₂ t₃ 1) + cOr r t₂ t₃ 1
    ring

private theorem cX_on_circumspheres {r t₂ t₃ : ℝ}
    (ht₂ : 0 < t₂) (ht₃ : t₃ < 0) (h1t : 0 < 1 + t₂ * t₃) (hdx : denomX t₂ t₃ ≠ 0) :
    (cX r t₂ t₃ 0 - cOA r t₂ t₃ 0) ^ 2 + (cX r t₂ t₃ 1 - cOA r t₂ t₃ 1) ^ 2 =
      (cA r t₂ t₃ 0 - cOA r t₂ t₃ 0) ^ 2 + (cA r t₂ t₃ 1 - cOA r t₂ t₃ 1) ^ 2 ∧
    (cX r t₂ t₃ 0 - cOB r t₂ t₃ 0) ^ 2 + (cX r t₂ t₃ 1 - cOB r t₂ t₃ 1) ^ 2 =
      (cB r t₃ 0 - cOB r t₂ t₃ 0) ^ 2 + (cB r t₃ 1 - cOB r t₂ t₃ 1) ^ 2 ∧
    (cX r t₂ t₃ 0 - cOC r t₂ t₃ 0) ^ 2 + (cX r t₂ t₃ 1 - cOC r t₂ t₃ 1) ^ 2 =
      (cC r t₂ 0 - cOC r t₂ t₃ 0) ^ 2 + (cC r t₂ 1 - cOC r t₂ t₃ 1) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [cX_zero, cX_one, cOr_zero, cOr_one, cH_zero, cH_one, cOA_zero, cOA_one,
      cA_zero, cA_one]
    field_simp [ht₂.ne', ht₃.ne, h1t.ne', hdx]; rw [denomX_def]; ring
  · simp only [cX_zero, cX_one, cOr_zero, cOr_one, cH_zero, cH_one, cOB_zero, cOB_one,
      cB_zero, cB_one]
    field_simp [ht₂.ne', ht₃.ne, h1t.ne', hdx]; rw [denomX_def]; ring
  · simp only [cX_zero, cX_one, cOr_zero, cOr_one, cH_zero, cH_one, cOC_zero, cOC_one,
      cC_zero, cC_one]
    field_simp [ht₂.ne', ht₃.ne, h1t.ne', hdx]; rw [denomX_def]; ring

private theorem cX_ne_cNa {r t₂ t₃ : ℝ}
    (hr : 0 < r) (ht₂ : 0 < t₂) (ht₃ : t₃ < 0) (h1t : 0 < 1 + t₂ * t₃) (hdx : denomX t₂ t₃ ≠ 0) :
    cX r t₂ t₃ ≠ cNa r t₂ t₃ := by
  intro heq
  obtain ⟨h1, h2, h3⟩ := cX_on_circumspheres ht₂ ht₃ h1t hdx
  rw [heq] at h1 h2 h3
  simp only [cNa_zero, cNa_one, cOA_zero, cOA_one, cA_zero, cA_one] at h1
  field_simp [hr.ne', ht₂.ne', ht₃.ne, h1t.ne'] at h1
  have hfac : 8 * (1 + t₂ * t₃) *
      (t₂ + t₃ + 2 * t₂ ^ 2 * t₃) * (t₂ + t₃ + 2 * t₂ * t₃ ^ 2) = 0 := by
    linear_combination h1
  have hPA : (t₂ + t₃ + 2 * t₂ ^ 2 * t₃) * (t₂ + t₃ + 2 * t₂ * t₃ ^ 2) = 0 := by
    have hmul : (8 * (1 + t₂ * t₃)) *
        ((t₂ + t₃ + 2 * t₂ ^ 2 * t₃) * (t₂ + t₃ + 2 * t₂ * t₃ ^ 2)) = 0 := by
      linear_combination hfac
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) h1t.ne')
  rcases mul_eq_zero.mp hPA with hcase1 | hcase2
  · have hpos : 0 < 1 + 2 * t₂ ^ 2 := by positivity
    have ht₃_eq : t₃ = -t₂ / (1 + 2 * t₂ ^ 2) :=
      eq_div_of_mul_eq hpos.ne' (by linear_combination hcase1)
    simp only [cNa_zero, cNa_one, cOB_zero, cOB_one, cB_zero, cB_one] at h2
    field_simp [hr.ne', ht₂.ne', ht₃.ne, h1t.ne'] at h2
    rw [ht₃_eq] at h2; field_simp [hpos.ne'] at h2
    have hpoly : 32 * t₂ ^ 4 * (1 + t₂ ^ 2) ^ 2 = 0 := by linear_combination -h2
    have hpos_poly : 0 < 32 * t₂ ^ 4 * (1 + t₂ ^ 2) ^ 2 := by positivity
    linarith
  · have hpos : 0 < 1 + 2 * t₃ ^ 2 := by positivity
    have ht₂_eq : t₂ = -t₃ / (1 + 2 * t₃ ^ 2) :=
      eq_div_of_mul_eq hpos.ne' (by linear_combination hcase2)
    simp only [cNa_zero, cNa_one, cOC_zero, cOC_one, cC_zero, cC_one] at h3
    field_simp [hr.ne', ht₂.ne', ht₃.ne, h1t.ne'] at h3
    rw [ht₂_eq] at h3; field_simp [hpos.ne'] at h3
    have hpoly : 32 * t₃ ^ 4 * (1 + t₃ ^ 2) ^ 2 = 0 := by linear_combination -h3
    have ht₃_pos : 0 < t₃ ^ 2 := sq_pos_of_ne_zero ht₃.ne
    have hpos_poly : 0 < 32 * (t₃ ^ 2) ^ 2 * (1 + t₃ ^ 2) ^ 2 := by positivity
    linarith

/-- **Proposition 5.2 (`\label{prop:common_ortho_2}`, uniqueness/incidence)**: Any common point
$X$ of the circumcircles of $\triangle_A, \triangle_B$, and $\triangle_C$ lies on the line
$O_r H$. -/
theorem common_circumsphere_point_mem_line_antiFuhrmannCenter_orthocenter
    (T : Affine.Triangle ℝ P)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]}
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]}
    {hA : AffineIndependent ℝ ![T.points 0, subOrthocenterB hCIA, subOrthocenterC hIAB]}
    {hB : AffineIndependent ℝ ![T.points 1, subOrthocenterC hIAB, subOrthocenterA hBIC]}
    {hC : AffineIndependent ℝ ![T.points 2, subOrthocenterA hBIC, subOrthocenterB hCIA]}
    {hr : AffineIndependent ℝ
      ![(orthocenterTriangleA hA).circumcenter,
        (orthocenterTriangleB hB).circumcenter,
        (orthocenterTriangleC hC).circumcenter]}
    {X : P}
    (hXA : X ∈ (orthocenterTriangleA hA).circumsphere)
    (hXB : X ∈ (orthocenterTriangleB hB).circumsphere)
    (hXC : X ∈ (orthocenterTriangleC hC).circumsphere) :
    X ∈ line[ℝ, (antiFuhrmannCircle hA hB hC hr).center, T.orthocenter] := by
  obtain ⟨e, r, t₂, t₃, _, ht₂, ht₃, h1t, hdx, _, heA, heB, heC,
    _, _, _, heH, _, _, heOA, heOB, heOC, heOr, hr'⟩ :=
    antiFuhrmann_chart_setup T (hA := hA) (hB := hB) (hC := hC) (hr := hr)
  have hdistA := (mem_circumsphere_chart_iff e (orthocenterTriangleA hA) heOA
    (by rw [orthocenterTriangleA_def, mkTriangle_points_zero, heA]) X).mp hXA
  have hdistB := (mem_circumsphere_chart_iff e (orthocenterTriangleB hB) heOB
    (by rw [orthocenterTriangleB_def, mkTriangle_points_zero, heB]) X).mp hXB
  have hdistC := (mem_circumsphere_chart_iff e (orthocenterTriangleC hC) heOC
    (by rw [orthocenterTriangleC_def, mkTriangle_points_zero, heC]) X).mp hXC
  obtain ⟨hcXA, hcXB, hcXC⟩ := cX_on_circumspheres ht₂ ht₃ h1t hdx
  have hlin1 : (cOB r t₂ t₃ 0 - cOA r t₂ t₃ 0) * (e X 0 - cX r t₂ t₃ 0) +
      (cOB r t₂ t₃ 1 - cOA r t₂ t₃ 1) * (e X 1 - cX r t₂ t₃ 1) = 0 := by
    linear_combination (hdistA - hcXA - hdistB + hcXB) / 2
  have hlin2 : (cOC r t₂ t₃ 0 - cOA r t₂ t₃ 0) * (e X 0 - cX r t₂ t₃ 0) +
      (cOC r t₂ t₃ 1 - cOA r t₂ t₃ 1) * (e X 1 - cX r t₂ t₃ 1) = 0 := by
    linear_combination (hdistA - hcXA - hdistC + hcXC) / 2
  have hΔ := (affineIndependent_eucl_iff (cOA r t₂ t₃) (cOB r t₂ t₃) (cOC r t₂ t₃)).mp hr'
  have heX : e X = cX r t₂ t₃ := by
    ext i; fin_cases i
    · have hm : ((cOB r t₂ t₃ 0 - cOA r t₂ t₃ 0) * (cOC r t₂ t₃ 1 - cOA r t₂ t₃ 1) -
          (cOB r t₂ t₃ 1 - cOA r t₂ t₃ 1) * (cOC r t₂ t₃ 0 - cOA r t₂ t₃ 0)) *
          (e X 0 - cX r t₂ t₃ 0) = 0 := by
        linear_combination (cOC r t₂ t₃ 1 - cOA r t₂ t₃ 1) * hlin1 -
          (cOB r t₂ t₃ 1 - cOA r t₂ t₃ 1) * hlin2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hΔ)
    · have hm : ((cOB r t₂ t₃ 0 - cOA r t₂ t₃ 0) * (cOC r t₂ t₃ 1 - cOA r t₂ t₃ 1) -
          (cOB r t₂ t₃ 1 - cOA r t₂ t₃ 1) * (cOC r t₂ t₃ 0 - cOA r t₂ t₃ 0)) *
          (e X 1 - cX r t₂ t₃ 1) = 0 := by
        linear_combination -(cOC r t₂ t₃ 0 - cOA r t₂ t₃ 0) * hlin1 +
          (cOB r t₂ t₃ 0 - cOA r t₂ t₃ 0) * hlin2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_left hΔ)
  exact mem_line_of_chart_mem e heOr heH (by rw [heX]; exact cX_mem_line_cOr_cH r t₂ t₃)

/-- **Proposition 5.2 (`\label{prop:common_ortho_2}`, existence)**: There exists a common point
$X \ne N_a$ of the circumcircles of $\triangle_A, \triangle_B$, and $\triangle_C$ lying on the
line $O_r H$. -/
theorem exists_common_circumsphere_point_mem_line_antiFuhrmannCenter_orthocenter
    (T : Affine.Triangle ℝ P)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]}
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]}
    {hA : AffineIndependent ℝ ![T.points 0, subOrthocenterB hCIA, subOrthocenterC hIAB]}
    {hB : AffineIndependent ℝ ![T.points 1, subOrthocenterC hIAB, subOrthocenterA hBIC]}
    {hC : AffineIndependent ℝ ![T.points 2, subOrthocenterA hBIC, subOrthocenterB hCIA]}
    {hr : AffineIndependent ℝ
      ![(orthocenterTriangleA hA).circumcenter,
        (orthocenterTriangleB hB).circumcenter,
        (orthocenterTriangleC hC).circumcenter]} :
    ∃ X : P,
      X ∈ (orthocenterTriangleA hA).circumsphere ∧
      X ∈ (orthocenterTriangleB hB).circumsphere ∧
      X ∈ (orthocenterTriangleC hC).circumsphere ∧
      X ≠ nagelPoint T ∧
      X ∈ line[ℝ, (antiFuhrmannCircle hA hB hC hr).center, T.orthocenter] := by
  obtain ⟨e, r, t₂, t₃, hr_pos, ht₂, ht₃, h1t, hdx, _, heA, heB, heC,
    _, _, _, heH, _, heNa, heOA, heOB, heOC, heOr, _⟩ :=
    antiFuhrmann_chart_setup T (hA := hA) (hB := hB) (hC := hC) (hr := hr)
  obtain ⟨hcXA, hcXB, hcXC⟩ := cX_on_circumspheres ht₂ ht₃ h1t hdx
  refine ⟨e.symm (cX r t₂ t₃),
    (mem_circumsphere_chart_iff e (orthocenterTriangleA hA) heOA
      (by rw [orthocenterTriangleA_def, mkTriangle_points_zero, heA]) _).mpr
      (by rw [e.apply_symm_apply]; exact hcXA),
    (mem_circumsphere_chart_iff e (orthocenterTriangleB hB) heOB
      (by rw [orthocenterTriangleB_def, mkTriangle_points_zero, heB]) _).mpr
      (by rw [e.apply_symm_apply]; exact hcXB),
    (mem_circumsphere_chart_iff e (orthocenterTriangleC hC) heOC
      (by rw [orthocenterTriangleC_def, mkTriangle_points_zero, heC]) _).mpr
      (by rw [e.apply_symm_apply]; exact hcXC),
    fun h ↦ cX_ne_cNa hr_pos ht₂ ht₃ h1t hdx
      (by rw [← e.apply_symm_apply (cX r t₂ t₃), h, heNa]),
    mem_line_of_chart_mem e heOr heH
      (by rw [e.apply_symm_apply]; exact cX_mem_line_cOr_cH r t₂ t₃)⟩

private theorem e_reflection_line_eq
    (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (P₁ P₂ Q : P) :
    e (reflection line[ℝ, P₁, P₂] Q) = reflection line[ℝ, e P₁, e P₂] (e Q) := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
  have hline_map : (line[ℝ, P₁, P₂]).map e.toAffineMap = line[ℝ, e P₁, e P₂] := by
    rw [AffineSubspace.map_span, Set.image_pair]; rfl
  let vM : V := (line[ℝ, P₁, P₂]).direction.starProjection (Q -ᵥ P₁)
  let M : P := vM +ᵥ P₁
  have hM_mem : M ∈ line[ℝ, P₁, P₂] :=
    (line[ℝ, P₁, P₂]).vadd_mem_of_mem_direction
      ((line[ℝ, P₁, P₂]).direction.starProjection_apply_mem (Q -ᵥ P₁))
      (left_mem_affineSpan_pair ℝ P₁ P₂)
  have hQM_orth : Q -ᵥ M ∈ (line[ℝ, P₁, P₂]).directionᗮ := by
    change Q -ᵥ (vM +ᵥ P₁) ∈ _
    rw [vsub_vadd_eq_vsub_sub]
    exact (line[ℝ, P₁, P₂]).direction.sub_starProjection_mem_orthogonal (Q -ᵥ P₁)
  have href : reflection line[ℝ, P₁, P₂] Q = -(Q -ᵥ M) +ᵥ M := by
    conv_lhs => rw [← vsub_vadd Q M]
    exact reflection_orthogonal_vadd hM_mem hQM_orth
  have heM_mem : e M ∈ line[ℝ, e P₁, e P₂] := by
    rw [← hline_map]; exact ⟨M, hM_mem, rfl⟩
  have heQM_orth : e Q -ᵥ e M ∈ (line[ℝ, e P₁, e P₂]).directionᗮ := by
    rw [direction_affineSpan, vectorSpan_pair, Submodule.mem_orthogonal']
    rw [Submodule.mem_orthogonal'] at hQM_orth
    rintro y hy; rcases Submodule.mem_span_singleton.mp hy with ⟨r, rfl⟩
    rw [real_inner_smul_right, ← neg_vsub_eq_vsub_rev (e P₂) (e P₁), inner_neg_right,
      ← e.map_vsub, ← e.map_vsub, e.linearIsometryEquiv.inner_map_map]
    have h0 := hQM_orth (P₂ -ᵥ P₁) (by
      rw [direction_affineSpan, vectorSpan_pair, ← neg_vsub_eq_vsub_rev P₁ P₂]
      exact neg_mem (Submodule.mem_span_singleton_self (P₁ -ᵥ P₂)))
    rw [h0, neg_zero, mul_zero]
  have href' : reflection line[ℝ, e P₁, e P₂] (e Q) = -(e Q -ᵥ e M) +ᵥ e M := by
    conv_lhs => rw [← vsub_vadd (e Q) (e M)]
    exact reflection_orthogonal_vadd heM_mem heQM_orth
  rw [href, href', e.map_vadd, map_neg, e.map_vsub]

private theorem mem_line_origin_of_det_eq_zero
    {Z R : EuclideanSpace ℝ (Fin 2)} (hZ : Z ≠ !₂[0, 0])
    (hdet : Z 0 * R 1 - Z 1 * R 0 = 0) : R ∈ line[ℝ, Z, !₂[0, 0]] := by
  have hcoord : Z 0 ≠ 0 ∨ Z 1 ≠ 0 := by
    by_contra hboth; push Not at hboth; apply hZ; ext i; fin_cases i <;> simp [hboth]
  rcases hcoord with hZ0 | hZ1
  · have hmem := AffineMap.lineMap_mem_affineSpan_pair (R 0 / Z 0) !₂[0, 0] Z
    rw [Set.pair_comm] at hmem; convert hmem using 1; ext i; fin_cases i
    · change R 0 = (R 0 / Z 0) * (Z 0 - 0) + 0; field_simp [hZ0]; ring
    · change R 1 = (R 0 / Z 0) * (Z 1 - 0) + 0; field_simp [hZ0]; linear_combination hdet
  · have hmem := AffineMap.lineMap_mem_affineSpan_pair (R 1 / Z 1) !₂[0, 0] Z
    rw [Set.pair_comm] at hmem; convert hmem using 1; ext i; fin_cases i
    · change R 0 = (R 1 / Z 1) * (Z 0 - 0) + 0; field_simp [hZ1]; linear_combination -hdet
    · change R 1 = (R 1 / Z 1) * (Z 1 - 0) + 0; field_simp [hZ1]; ring

private theorem line_eq_line_of_mem_of_mem {P₁ P₂ Q₁ Q₂ : P} (hP : P₁ ≠ P₂) (hQ : Q₁ ≠ Q₂)
    (h1 : P₁ ∈ line[ℝ, Q₁, Q₂]) (h2 : P₂ ∈ line[ℝ, Q₁, Q₂]) :
    line[ℝ, P₁, P₂] = line[ℝ, Q₁, Q₂] := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_fact_finrank_eq_two
  have hle : line[ℝ, P₁, P₂] ≤ line[ℝ, Q₁, Q₂] := affineSpan_pair_le_of_mem_of_mem h1 h2
  have hfin1 : Module.finrank ℝ (line[ℝ, P₁, P₂]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hP)]
  have hfin2 : Module.finrank ℝ (line[ℝ, Q₁, Q₂]).direction = 1 := by
    rw [direction_affineSpan, vectorSpan_pair, finrank_span_singleton (vsub_ne_zero.mpr hQ)]
  exact AffineSubspace.ext_of_direction_eq
    (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) (by rw [hfin1, hfin2]))
    ⟨P₁, left_mem_affineSpan_pair ℝ P₁ P₂, h1⟩

private theorem eucl_sum_sq_ne_zero {P₁ P₂ : EuclideanSpace ℝ (Fin 2)} (h : P₁ ≠ P₂) :
    (P₂ 0 - P₁ 0) ^ 2 + (P₂ 1 - P₁ 1) ^ 2 ≠ 0 := by
  intro h0; apply h; ext i; fin_cases i
  · change P₁ 0 = P₂ 0
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (P₂ 1 - P₁ 1)]))).symm
  · change P₁ 1 = P₂ 1
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (P₂ 0 - P₁ 0)]))).symm

private theorem refl_det_eq_zero {P₁ P₂ X Q : EuclideanSpace ℝ (Fin 2)} (hP : P₁ ≠ P₂)
    (hpoly :
      let dx := P₂ 0 - P₁ 0; let dy := P₂ 1 - P₁ 1; let L2 := dx ^ 2 + dy ^ 2
      let dot := (X 0 - P₁ 0) * dx + (X 1 - P₁ 1) * dy
      Q 0 * (L2 * (2 * P₁ 1 - X 1) + 2 * dot * dy) -
        Q 1 * (L2 * (2 * P₁ 0 - X 0) + 2 * dot * dx) = 0) :
    Q 0 * (reflection line[ℝ, P₁, P₂] X) 1 - Q 1 * (reflection line[ℝ, P₁, P₂] X) 0 = 0 := by
  dsimp only at hpoly
  have hL2 : (P₂ 0 - P₁ 0) ^ 2 + (P₂ 1 - P₁ 1) ^ 2 ≠ 0 := eucl_sum_sq_ne_zero hP
  rw [reflection_line_eq_coord hP]
  change Q 0 * (2 * (P₁ 1 + (((X 0 - P₁ 0) * (P₂ 0 - P₁ 0) + (X 1 - P₁ 1) * (P₂ 1 - P₁ 1)) /
      ((P₂ 0 - P₁ 0) ^ 2 + (P₂ 1 - P₁ 1) ^ 2)) * (P₂ 1 - P₁ 1)) - X 1) -
    Q 1 * (2 * (P₁ 0 + (((X 0 - P₁ 0) * (P₂ 0 - P₁ 0) + (X 1 - P₁ 1) * (P₂ 1 - P₁ 1)) /
      ((P₂ 0 - P₁ 0) ^ 2 + (P₂ 1 - P₁ 1) ^ 2)) * (P₂ 0 - P₁ 0)) - X 0) = 0
  field_simp [hL2]; linear_combination hpoly

private theorem refl_det_eq_zero_scaled {P₁ P₂ X Q : EuclideanSpace ℝ (Fin 2)}
    (hP : P₁ ≠ P₂) {D : ℝ} (hD : D ≠ 0)
    (P₁0 P₁1 P₂0 P₂1 X0 X1 Q0 Q1 : ℝ)
    (hP₁0 : P₁ 0 = P₁0 / D) (hP₁1 : P₁ 1 = P₁1 / D)
    (hP₂0 : P₂ 0 = P₂0 / D) (hP₂1 : P₂ 1 = P₂1 / D)
    (hX0 : X 0 = X0 / D) (hX1 : X 1 = X1 / D)
    (hQ0 : Q 0 = Q0 / D) (hQ1 : Q 1 = Q1 / D)
    (hpoly :
      let dx := P₂0 - P₁0; let dy := P₂1 - P₁1; let L2 := dx ^ 2 + dy ^ 2
      let dot := (X0 - P₁0) * dx + (X1 - P₁1) * dy
      Q0 * (L2 * (2 * P₁1 - X1) + 2 * dot * dy) -
        Q1 * (L2 * (2 * P₁0 - X0) + 2 * dot * dx) = 0) :
    Q 0 * (reflection line[ℝ, P₁, P₂] X) 1 - Q 1 * (reflection line[ℝ, P₁, P₂] X) 0 = 0 := by
  refine refl_det_eq_zero hP ?_
  dsimp only at hpoly ⊢
  rw [hP₁0, hP₁1, hP₂0, hP₂1, hX0, hX1, hQ0, hQ1]
  field_simp [hD]
  linear_combination hpoly

private theorem refl_cOr_OB_OC {r t₂ t₃ : ℝ}
    (ht₂ : 0 < t₂) (ht₃ : t₃ < 0) (h1t : 0 < 1 + t₂ * t₃) (hP : cOB r t₂ t₃ ≠ cOC r t₂ t₃) :
    cHA r t₂ t₃ 0 * (reflection line[ℝ, cOB r t₂ t₃, cOC r t₂ t₃] (cOr r t₂ t₃)) 1 -
      cHA r t₂ t₃ 1 * (reflection line[ℝ, cOB r t₂ t₃, cOC r t₂ t₃] (cOr r t₂ t₃)) 0 = 0 := by
  have hD_ne : 4 * t₂ * t₃ * (1 + t₂ * t₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht₂.ne') ht₃.ne) h1t.ne'
  exact refl_det_eq_zero_scaled hP hD_ne
    (2 * r * t₃ * (t₂ ^ 2 - 2 * t₂ * t₃ - 1)) (2 * r * (t₂ ^ 2 - 2 * t₂ * t₃ - 1))
    (2 * r * t₂ * (t₃ ^ 2 - 2 * t₂ * t₃ - 1)) (2 * r * (t₃ ^ 2 - 2 * t₂ * t₃ - 1))
    (-2 * r * (t₂ + t₃) * (1 + t₂ * t₃))
    (-r * ((1 - t₂ ^ 2) * (1 - t₃ ^ 2) - 4 * t₂ ^ 2 * t₃ ^ 2))
    0 (-4 * r * (1 + t₂ * t₃) ^ 2)
    (by rw [cOB_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOB_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOC_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOC_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOr_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    rfl
    (by rw [cHA_zero]; ring)
    (by rw [cHA_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne'])
    (by dsimp only; ring)

private theorem refl_cH_OB_OC {r t₂ t₃ : ℝ}
    (ht₂ : 0 < t₂) (ht₃ : t₃ < 0) (h1t : 0 < 1 + t₂ * t₃) (hP : cOB r t₂ t₃ ≠ cOC r t₂ t₃) :
    cHA r t₂ t₃ 0 * (reflection line[ℝ, cOB r t₂ t₃, cOC r t₂ t₃] (cH r t₂ t₃)) 1 -
      cHA r t₂ t₃ 1 * (reflection line[ℝ, cOB r t₂ t₃, cOC r t₂ t₃] (cH r t₂ t₃)) 0 = 0 := by
  have hD_ne : 4 * t₂ * t₃ * (1 + t₂ * t₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht₂.ne') ht₃.ne) h1t.ne'
  exact refl_det_eq_zero_scaled hP hD_ne
    (2 * r * t₃ * (t₂ ^ 2 - 2 * t₂ * t₃ - 1)) (2 * r * (t₂ ^ 2 - 2 * t₂ * t₃ - 1))
    (2 * r * t₂ * (t₃ ^ 2 - 2 * t₂ * t₃ - 1)) (2 * r * (t₃ ^ 2 - 2 * t₂ * t₃ - 1))
    (4 * r * t₂ * t₃ * (t₂ + t₃))
    (2 * r * ((t₃ ^ 2 - 1) * (1 - t₂ ^ 2) - 2 * t₂ * t₃ * (1 + t₂ * t₃)))
    0 (-4 * r * (1 + t₂ * t₃) ^ 2)
    (by rw [cOB_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOB_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOC_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOC_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cH_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne'])
    (by rw [cH_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cHA_zero]; ring)
    (by rw [cHA_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne'])
    (by dsimp only; ring)

private theorem refl_cOr_OC_OA {r t₂ t₃ : ℝ}
    (ht₂ : 0 < t₂) (ht₃ : t₃ < 0) (h1t : 0 < 1 + t₂ * t₃) (hP : cOC r t₂ t₃ ≠ cOA r t₂ t₃) :
    cHB r t₂ t₃ 0 * (reflection line[ℝ, cOC r t₂ t₃, cOA r t₂ t₃] (cOr r t₂ t₃)) 1 -
      cHB r t₂ t₃ 1 * (reflection line[ℝ, cOC r t₂ t₃, cOA r t₂ t₃] (cOr r t₂ t₃)) 0 = 0 := by
  have hD_ne : 4 * t₂ * t₃ * (1 + t₂ * t₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht₂.ne') ht₃.ne) h1t.ne'
  exact refl_det_eq_zero_scaled hP hD_ne
    (2 * r * t₂ * (t₃ ^ 2 - 2 * t₂ * t₃ - 1)) (2 * r * (t₃ ^ 2 - 2 * t₂ * t₃ - 1))
    (2 * r * (t₂ + t₃) * (t₂ * t₃ - 1)) (2 * r * (t₂ + t₃) ^ 2)
    (-2 * r * (t₂ + t₃) * (1 + t₂ * t₃))
    (-r * ((1 - t₂ ^ 2) * (1 - t₃ ^ 2) - 4 * t₂ ^ 2 * t₃ ^ 2))
    (8 * r * t₂ * t₃ ^ 2) (4 * r * t₃ ^ 2 * (1 - t₂ ^ 2))
    (by rw [cOC_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOC_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOA_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOA_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOr_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    rfl
    (by rw [cHB_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cHB_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne'])
    (by dsimp only; ring)

private theorem refl_cH_OC_OA {r t₂ t₃ : ℝ}
    (ht₂ : 0 < t₂) (ht₃ : t₃ < 0) (h1t : 0 < 1 + t₂ * t₃) (hP : cOC r t₂ t₃ ≠ cOA r t₂ t₃) :
    cHB r t₂ t₃ 0 * (reflection line[ℝ, cOC r t₂ t₃, cOA r t₂ t₃] (cH r t₂ t₃)) 1 -
      cHB r t₂ t₃ 1 * (reflection line[ℝ, cOC r t₂ t₃, cOA r t₂ t₃] (cH r t₂ t₃)) 0 = 0 := by
  have hD_ne : 4 * t₂ * t₃ * (1 + t₂ * t₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht₂.ne') ht₃.ne) h1t.ne'
  exact refl_det_eq_zero_scaled hP hD_ne
    (2 * r * t₂ * (t₃ ^ 2 - 2 * t₂ * t₃ - 1)) (2 * r * (t₃ ^ 2 - 2 * t₂ * t₃ - 1))
    (2 * r * (t₂ + t₃) * (t₂ * t₃ - 1)) (2 * r * (t₂ + t₃) ^ 2)
    (4 * r * t₂ * t₃ * (t₂ + t₃))
    (2 * r * ((t₃ ^ 2 - 1) * (1 - t₂ ^ 2) - 2 * t₂ * t₃ * (1 + t₂ * t₃)))
    (8 * r * t₂ * t₃ ^ 2) (4 * r * t₃ ^ 2 * (1 - t₂ ^ 2))
    (by rw [cOC_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOC_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOA_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOA_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cH_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne'])
    (by rw [cH_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cHB_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cHB_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne'])
    (by dsimp only; ring)

private theorem refl_cOr_OA_OB {r t₂ t₃ : ℝ}
    (ht₂ : 0 < t₂) (ht₃ : t₃ < 0) (h1t : 0 < 1 + t₂ * t₃) (hP : cOA r t₂ t₃ ≠ cOB r t₂ t₃) :
    cHC r t₂ t₃ 0 * (reflection line[ℝ, cOA r t₂ t₃, cOB r t₂ t₃] (cOr r t₂ t₃)) 1 -
      cHC r t₂ t₃ 1 * (reflection line[ℝ, cOA r t₂ t₃, cOB r t₂ t₃] (cOr r t₂ t₃)) 0 = 0 := by
  have hD_ne : 4 * t₂ * t₃ * (1 + t₂ * t₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht₂.ne') ht₃.ne) h1t.ne'
  exact refl_det_eq_zero_scaled hP hD_ne
    (2 * r * (t₂ + t₃) * (t₂ * t₃ - 1)) (2 * r * (t₂ + t₃) ^ 2)
    (2 * r * t₃ * (t₂ ^ 2 - 2 * t₂ * t₃ - 1)) (2 * r * (t₂ ^ 2 - 2 * t₂ * t₃ - 1))
    (-2 * r * (t₂ + t₃) * (1 + t₂ * t₃))
    (-r * ((1 - t₂ ^ 2) * (1 - t₃ ^ 2) - 4 * t₂ ^ 2 * t₃ ^ 2))
    (8 * r * t₂ ^ 2 * t₃) (4 * r * t₂ ^ 2 * (1 - t₃ ^ 2))
    (by rw [cOA_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOA_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOB_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOB_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOr_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    rfl
    (by rw [cHC_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cHC_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne'])
    (by dsimp only; ring)

private theorem refl_cH_OA_OB {r t₂ t₃ : ℝ}
    (ht₂ : 0 < t₂) (ht₃ : t₃ < 0) (h1t : 0 < 1 + t₂ * t₃) (hP : cOA r t₂ t₃ ≠ cOB r t₂ t₃) :
    cHC r t₂ t₃ 0 * (reflection line[ℝ, cOA r t₂ t₃, cOB r t₂ t₃] (cH r t₂ t₃)) 1 -
      cHC r t₂ t₃ 1 * (reflection line[ℝ, cOA r t₂ t₃, cOB r t₂ t₃] (cH r t₂ t₃)) 0 = 0 := by
  have hD_ne : 4 * t₂ * t₃ * (1 + t₂ * t₃) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht₂.ne') ht₃.ne) h1t.ne'
  exact refl_det_eq_zero_scaled hP hD_ne
    (2 * r * (t₂ + t₃) * (t₂ * t₃ - 1)) (2 * r * (t₂ + t₃) ^ 2)
    (2 * r * t₃ * (t₂ ^ 2 - 2 * t₂ * t₃ - 1)) (2 * r * (t₂ ^ 2 - 2 * t₂ * t₃ - 1))
    (4 * r * t₂ * t₃ * (t₂ + t₃))
    (2 * r * ((t₃ ^ 2 - 1) * (1 - t₂ ^ 2) - 2 * t₂ * t₃ * (1 + t₂ * t₃)))
    (8 * r * t₂ ^ 2 * t₃) (4 * r * t₂ ^ 2 * (1 - t₃ ^ 2))
    (by rw [cOA_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOA_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOB_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cOB_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cH_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne'])
    (by rw [cH_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cHC_zero]; field_simp [ht₂.ne', ht₃.ne, h1t.ne']; ring)
    (by rw [cHC_one]; field_simp [ht₂.ne', ht₃.ne, h1t.ne'])
    (by dsimp only; ring)

/-- **Proposition 5.3**: The reflections of the Euler line $O_r H$ of the Anti-Fuhrmann triangle
$\triangle_r$ about its sidelines $O_B O_C$, $O_C O_A$, and $O_A O_B$ are precisely the lines
$H_A I$, $H_B I$, and $H_C I$. -/
theorem reflection_antiFuhrmann_eulerLine_eq_lines (T : Affine.Triangle ℝ P)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]}
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]}
    {hA : AffineIndependent ℝ ![T.points 0, subOrthocenterB hCIA, subOrthocenterC hIAB]}
    {hB : AffineIndependent ℝ ![T.points 1, subOrthocenterC hIAB, subOrthocenterA hBIC]}
    {hC : AffineIndependent ℝ ![T.points 2, subOrthocenterA hBIC, subOrthocenterB hCIA]}
    {hr : AffineIndependent ℝ
      ![(orthocenterTriangleA hA).circumcenter,
        (orthocenterTriangleB hB).circumcenter,
        (orthocenterTriangleC hC).circumcenter]} :
    let O_A := (orthocenterTriangleA hA).circumcenter
    let O_B := (orthocenterTriangleB hB).circumcenter
    let O_C := (orthocenterTriangleC hC).circumcenter
    let O_r := (antiFuhrmannCircle hA hB hC hr).center
    let H := T.orthocenter
    let I := T.incenter
    (line[ℝ, O_r, H]).map (reflection line[ℝ, O_B, O_C]).toAffineMap =
        line[ℝ, subOrthocenterA hBIC, I] ∧
      (line[ℝ, O_r, H]).map (reflection line[ℝ, O_C, O_A]).toAffineMap =
        line[ℝ, subOrthocenterB hCIA, I] ∧
      (line[ℝ, O_r, H]).map (reflection line[ℝ, O_A, O_B]).toAffineMap =
        line[ℝ, subOrthocenterC hIAB, I] := by
  intro O_A O_B O_C O_r H I
  obtain ⟨e, r, t₂, t₃, hr_pos, ht₂, ht₃, h1t, hdx, heI, _, _, _,
    heHA, heHB, heHC, heH, _, _, heOA, heOB, heOC, heOr, hr'⟩ :=
    antiFuhrmann_chart_setup T (hA := hA) (hB := hB) (hC := hC) (hr := hr)
  have hOBC' : cOB r t₂ t₃ ≠ cOC r t₂ t₃ := hr'.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hOCA' : cOC r t₂ t₃ ≠ cOA r t₂ t₃ := hr'.injective.ne (by decide : (2 : Fin 3) ≠ 0)
  have hOAB' : cOA r t₂ t₃ ≠ cOB r t₂ t₃ := hr'.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hHA' : cHA r t₂ t₃ ≠ !₂[0, 0] := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    change -r * (1 + t₂ * t₃) / (t₂ * t₃) = 0 at h1
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hr_pos.ne') h1t.ne')
      (mul_ne_zero ht₂.ne' ht₃.ne) h1
  have hHB' : cHB r t₂ t₃ ≠ !₂[0, 0] := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    change 2 * r * t₃ / (1 + t₂ * t₃) = 0 at h0
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr_pos.ne') ht₃.ne) h1t.ne' h0
  have hHC' : cHC r t₂ t₃ ≠ !₂[0, 0] := fun h ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    change 2 * r * t₂ / (1 + t₂ * t₃) = 0 at h0
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr_pos.ne') ht₂.ne') h1t.ne' h0
  have hHAI : subOrthocenterA hBIC ≠ I := fun h ↦ hHA' (by rw [← heHA, h, heI])
  have hHBI : subOrthocenterB hCIA ≠ I := fun h ↦ hHB' (by rw [← heHB, h, heI])
  have hHCI : subOrthocenterC hIAB ≠ I := fun h ↦ hHC' (by rw [← heHC, h, heI])
  have hOrH : O_r ≠ H := fun heq ↦ by
    have hc_eq : cOr r t₂ t₃ = cH r t₂ t₃ := by
      dsimp only [O_r, H] at heq; rw [← heOr, heq, heH]
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc_eq
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc_eq
    rw [cOr_zero, cH_zero] at h0; rw [cOr_one, cH_one] at h1
    field_simp [hr_pos.ne', ht₂.ne', ht₃.ne, h1t.ne'] at h0 h1
    have hp1 : (t₂ + t₃) * (1 + 3 * t₂ * t₃) = 0 := by linear_combination -h0
    have hp2 : (1 + 3 * t₂ * t₃) ^ 2 - (t₂ + t₃) ^ 2 = 0 := by linear_combination h1 / 2
    apply hdx
    have hsos : denomX t₂ t₃ = (1 + 3 * t₂ * t₃) ^ 2 + (t₂ + t₃) ^ 2 := by rw [denomX_def]; ring
    rcases mul_eq_zero.mp hp1 with hs | hp
    · have hp_sq : (1 + 3 * t₂ * t₃) ^ 2 = 0 := by linear_combination (t₂ + t₃) * hs + hp2
      rw [hsos, hs, hp_sq]; ring
    · have hs_sq : (t₂ + t₃) ^ 2 = 0 := by linear_combination (1 + 3 * t₂ * t₃) * hp - hp2
      rw [hsos, hp, hs_sq]; ring
  have hrefl_side : ∀ {O₁ O₂ H_i : P} {O₁' O₂' H_i' : EuclideanSpace ℝ (Fin 2)},
      H_i ≠ I → H_i' ≠ !₂[0, 0] →
      e O₁ = O₁' → e O₂ = O₂' → e H_i = H_i' →
      (H_i' 0 * (reflection line[ℝ, O₁', O₂'] (cOr r t₂ t₃)) 1 -
        H_i' 1 * (reflection line[ℝ, O₁', O₂'] (cOr r t₂ t₃)) 0 = 0) →
      (H_i' 0 * (reflection line[ℝ, O₁', O₂'] (cH r t₂ t₃)) 1 -
        H_i' 1 * (reflection line[ℝ, O₁', O₂'] (cH r t₂ t₃)) 0 = 0) →
      (line[ℝ, O_r, H]).map (reflection line[ℝ, O₁, O₂]).toAffineMap = line[ℝ, H_i, I] := by
    intro O₁ O₂ H_i O₁' O₂' H_i' hHi hHi' heO₁ heO₂ heHi hdetOr hdetH
    rw [AffineSubspace.map_span, Set.image_pair]
    refine line_eq_line_of_mem_of_mem
      (fun h ↦ hOrH ((reflection line[ℝ, O₁, O₂]).injective h)) hHi
      (mem_line_of_chart_mem e heHi heI (mem_line_origin_of_det_eq_zero hHi' ?_))
      (mem_line_of_chart_mem e heHi heI (mem_line_origin_of_det_eq_zero hHi' ?_))
    · change H_i' 0 * (e (reflection line[ℝ, O₁, O₂] O_r)) 1 -
        H_i' 1 * (e (reflection line[ℝ, O₁, O₂] O_r)) 0 = 0
      rwa [e_reflection_line_eq e, heO₁, heO₂, heOr]
    · change H_i' 0 * (e (reflection line[ℝ, O₁, O₂] H)) 1 -
        H_i' 1 * (e (reflection line[ℝ, O₁, O₂] H)) 0 = 0
      rwa [e_reflection_line_eq e, heO₁, heO₂, heH]
  exact ⟨hrefl_side hHAI hHA' heOB heOC heHA
      (refl_cOr_OB_OC ht₂ ht₃ h1t hOBC') (refl_cH_OB_OC ht₂ ht₃ h1t hOBC'),
    hrefl_side hHBI hHB' heOC heOA heHB
      (refl_cOr_OC_OA ht₂ ht₃ h1t hOCA') (refl_cH_OC_OA ht₂ ht₃ h1t hOCA'),
    hrefl_side hHCI hHC' heOA heOB heHC
      (refl_cOr_OA_OB ht₂ ht₃ h1t hOAB') (refl_cH_OA_OB ht₂ ht₃ h1t hOAB')⟩

end ConcurrencyAndReflections

end Papers.arxiv_2312_02024
