module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leokadia Bialas-Ciez, Dimitri Jordan Kenne,
   Alvise Sommariva, Marco Vianello, "Chebyshev admissible meshes and Lebesgue constants of
   complex polynomial projections", arXiv:2311.06511 (arXiv:2311.06511v1),
   https://arxiv.org/abs/2311.06511v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06511.FeketePoints
public import Papers.arxiv_2311_06511.LejaSequences
public import Papers.arxiv_2311_06511.ThinQRMatrix

/-!
# Benchmark Parametric Curves, Planar Domains, and End-to-End Witnesses

This module formalizes the closed unit disk end-to-end mesh/Fekete/pseudo-Leja/thin-QR pipeline,
general `TauCeti.filledHull` lifting for finite piecewise-parametric boundary unions, and all six
benchmark curve and compact planar domain families from Section 2 (items 1--6 and Figures 1 and 3,
`main.tex:336-399`) of `main.tex` (`arXiv:2311.06511v1`) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* Filled-hull lifting (`isOptimalAdmissibleMesh_filledHull_of_piecewiseCurve`) and unit-disk
  pipeline (`isOptimalAdmissibleMesh_closedUnitDisk`, `closedUnitDisk_joint_pipeline_witness`).
* Benchmark items 1--6 (`main.tex:385-399`, Figures 1 and 3): (1) segments, closed polygons, and
  12-sided M-shaped polygon; (2) cubic arcs, linear+cubic spline unions, and 4-arc curvilinear
  polygon; (3) sun-shaped domain (`closedBall 0 1` union 8 radial rays of length `0.5`); (4) lune
  `B(-1, 3 / 2) \ B(1, 3 / 2)`; (5) cardioid; (6) self-intersecting torpedo curve; plus negative
  boundary witnesses.

## Main declarations

* `Papers.arxiv_2311_06511.isOptimalAdmissibleMesh_filledHull_of_piecewiseCurve`,
  `Papers.arxiv_2311_06511.isOptimalAdmissibleMesh_closedUnitDisk`,
  `Papers.arxiv_2311_06511.closedUnitDisk_joint_pipeline_witness`
* `Papers.arxiv_2311_06511.segmentArc`, `segmentArc_def`, `isOptimalAdmissibleMesh_segment`,
  `closedPolygonArcs`, `closedPolygonArcs_def`, `isOptimalAdmissibleMesh_closedPolygon`,
  `mPolygonVertices`, `mPolygonVertices_def`, `isOptimalAdmissibleMesh_mPolygon`
* `Papers.arxiv_2311_06511.isOptimalAdmissibleMesh_cubicArc`,
  `isOptimalAdmissibleMesh_linear_cubic_spline_union`, `curvilinearPolygonArcs`,
  `curvilinearPolygonArcs_def`, `isOptimalAdmissibleMesh_curvilinearPolygon`
* `Papers.arxiv_2311_06511.sunDirection`, `sunDirection_def`, `sunDomain`, `sunDomain_def`,
  `sunArcs`, `sunArcs_def`, `isOptimalAdmissibleMesh_sunDomain`, `luneDomain`, `luneDomain_def`,
  `luneArcs`, `luneArcs_def`, `isOptimalAdmissibleMesh_luneDomain`,
  `isOptimalAdmissibleMesh_cardioid`, `isOptimalAdmissibleMesh_torpedo`
* `Papers.arxiv_2311_06511.segmentArc_same_not_polynomiallyDetermining`,
  `algCurveImage_const_not_polynomiallyDetermining`

## Source correspondence

`main.tex` (`arXiv:2311.06511v1`), Section 2:
* Figures 1 & 3 (`main.tex:336-383`) and items 1--6 (`main.tex:385-399`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06511

open Bornology Metric Set Filter Topology Polynomial.Chebyshev
open scoped Polynomial Matrix

/-! ### 1. General Filled-Hull Lifting and Trigonometric Helpers -/

private lemma outerBoundary_subset_frontier {K : Set ℂ} (hK : IsClosed K) :
    Complex.outerBoundary K ⊆ frontier K := fun z hz ↦ by
  have hz_mem := Complex.outerBoundary_subset hK hz
  rw [Complex.outerBoundary_def] at hz
  exact ⟨subset_closure hz_mem, fun h ↦ hz.2 (interior_mono TauCeti.subset_filledHull h)⟩
private lemma optimal_filledHull_of_optimal {Γ : Set ℂ} {Z : ℕ → Finset ℂ} {c : ℝ}
    (hmesh : IsOptimalAdmissibleMesh Γ Z c) :
    IsCompact (TauCeti.filledHull Γ) ∧ IsOptimalAdmissibleMesh (TauCeti.filledHull Γ) Z c := by
  have hΓ := (isAdmissibleMesh_iff.mp (isOptimalAdmissibleMesh_iff.mp hmesh)).1
  have hFH := Metric.isCompact_of_isClosed_isBounded hΓ.isClosed.isClosed_filledHull
    (TauCeti.isBounded_filledHull.mpr hΓ.isBounded)
  have hconn := TauCeti.isConnected_compl_filledHull
    (Complex.rank_real_complex ▸ Cardinal.one_lt_two) hΓ.isBounded
  have hunb : ¬ IsBounded (TauCeti.filledHull Γ)ᶜ := fun hbdd ↦
    NormedSpace.unbounded_univ ℝ ℂ (union_compl_self _ ▸
      (TauCeti.isBounded_filledHull.mpr hΓ.isBounded).union hbdd)
  refine ⟨hFH, hmesh.of_outerBoundary_subset hFH ?_ TauCeti.subset_filledHull⟩
  rw [Complex.outerBoundary_def,
    TauCeti.filledHull_eq_self hconn.isPreconnected hunb, ← Complex.outerBoundary_def]
  exact Complex.outerBoundary_subset hΓ.isClosed

/-- **Filled-hull lifting for piecewise Chebyshev meshes**: any well-formed finite union
`Γ = piecewiseCurveImage J arcs` containing a nonconstant arc has a compact filled hull
`TauCeti.filledHull Γ`, and `piecewiseChebyshevMesh J arcs m` is an optimal admissible mesh on
both `Γ` and `TauCeti.filledHull Γ`. -/
theorem isOptimalAdmissibleMesh_filledHull_of_piecewiseCurve {ι : Type*} {J : Finset ι}
    {arcs : ι → ParametricArc} (harcs : ∀ j ∈ J, IsParametricArc (arcs j))
    (hnc : ∃ j₀ ∈ J, IsNonconstantOnInterval (arcs j₀)) {m : ℝ} (hm : 1 < m) :
    let Γ := piecewiseCurveImage J arcs
    let Z := piecewiseChebyshevMesh J arcs m
    IsCompact (TauCeti.filledHull Γ) ∧
    IsOptimalAdmissibleMesh Γ Z (chebyshevMeshConst m) ∧
    IsOptimalAdmissibleMesh (TauCeti.filledHull Γ) Z (chebyshevMeshConst m) := by
  have hmesh := isOptimalAdmissibleMesh_piecewiseChebyshevMesh harcs hnc hm
  exact ⟨(optimal_filledHull_of_optimal hmesh).1, hmesh, (optimal_filledHull_of_optimal hmesh).2⟩
private lemma closedTrigCurve_optimal (kind : ChebyshevNodeKind) {k : ℕ} {z : ℝ → ℂ}
    (hdeg : Complex.IsTrigPolyDegLE k z) (t₁ t₂ : ℝ) (hne : z t₁ ≠ z t₂) {m : ℝ} (hm : 1 < m) :
    IsOptimalAdmissibleMesh (trigCurveImage 0 (2 * Real.pi) z)
      (trigCurveMesh kind 0 (2 * Real.pi) m k z) (chebyshevMeshConst m) ∧
    IsOptimalAdmissibleMesh (TauCeti.filledHull (trigCurveImage 0 (2 * Real.pi) z))
      (trigCurveMesh kind 0 (2 * Real.pi) m k z) (chebyshevMeshConst m) := by
  have hnc : ¬ Complex.IsTrigPolyDegLE 0 z := by
    rw [Complex.isTrigPolyDegLE_zero_iff]; rintro ⟨c, hc⟩; exact hne ((hc t₁).trans (hc t₂).symm)
  have hmesh := isOptimalAdmissibleMesh_trigCurveMesh kind
    (by positivity : (0 : ℝ) < 2 * Real.pi) (by linarith) hdeg hnc hm
  exact ⟨hmesh, (optimal_filledHull_of_optimal hmesh).2⟩
private lemma isTrigPolyDegLE_circleShift (c r : ℂ) :
    Complex.IsTrigPolyDegLE 1 (fun t : ℝ ↦ c + r * Complex.exp (Complex.I * (t : ℂ))) := by
  refine ((Complex.isTrigPolyDegLE_const c 1).add
    ((Complex.isTrigPolyDegLE_cos_sin (le_rfl : 1 ≤ 1) 1 Complex.I).smul r)).congr fun t ↦ ?_
  rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm Complex.I (t : ℂ),
    Complex.exp_ofReal_mul_I]
  simp only [Nat.cast_one, one_mul, Complex.ofReal_cos, Complex.ofReal_sin]; ring
private lemma not_isTrigPolyDegLE_zero_circleShift (c : ℂ) {r : ℂ} (hr : r ≠ 0) :
    ¬ Complex.IsTrigPolyDegLE 0 (fun t : ℝ ↦ c + r * Complex.exp (Complex.I * (t : ℂ))) := by
  rw [Complex.isTrigPolyDegLE_zero_iff]; rintro ⟨a, ha⟩
  have h := (ha 0).trans (ha Real.pi).symm
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_comm Complex.I,
    Complex.exp_pi_mul_I, mul_neg, mul_one] at h
  exact hr (by linear_combination (add_left_cancel h) / 2)
private lemma exists_mem_Icc_two_pi_exp_eq {u : ℂ} (hu : ‖u‖ = 1) :
    ∃ t ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Complex.exp (Complex.I * (t : ℂ)) = u := by
  have hexp : Complex.exp (Complex.I * (u.arg : ℂ)) = u := by
    simpa [hu, mul_comm] using Complex.norm_mul_exp_arg_mul_I u
  rcases le_or_gt 0 u.arg with hnn | hneg
  · exact ⟨u.arg, ⟨hnn, (Complex.arg_le_pi u).trans (by linarith [Real.pi_pos])⟩, hexp⟩
  · refine ⟨u.arg + 2 * Real.pi, ⟨by linarith [Complex.neg_pi_lt_arg u], by linarith⟩, ?_⟩
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, hexp,
      show Complex.I * ↑(2 * Real.pi) = 2 * ↑Real.pi * Complex.I by push_cast; ring,
      Complex.exp_two_pi_mul_I, mul_one]
private lemma unitCircleArc_spec (kind : ChebyshevNodeKind) :
    let arc := ParametricArc.trigonometric kind 0 (2 * Real.pi) 1
      (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
    arc.image = Metric.sphere (0 : ℂ) 1 ∧ IsParametricArc arc ∧ IsNonconstantOnInterval arc := by
  have hdeg : Complex.IsTrigPolyDegLE 1 (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) := by
    simpa using isTrigPolyDegLE_circleShift 0 1
  have hnc : ¬ Complex.IsTrigPolyDegLE 0 (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) := by
    simpa using not_isTrigPolyDegLE_zero_circleShift 0 one_ne_zero
  refine ⟨?_, isParametricArc_trigonometric.mpr ⟨by positivity, by linarith, le_rfl, hdeg⟩,
    isNonconstantOnInterval_trigonometric kind (by positivity) hdeg hnc⟩
  ext w; rw [ParametricArc.image_trigonometric, mem_trigCurveImage_iff, mem_sphere_zero_iff_norm]
  exact ⟨by rintro ⟨t, -, rfl⟩; exact Complex.norm_exp_I_mul_ofReal t,
    exists_mem_Icc_two_pi_exp_eq⟩

/-! ### 2. Closed Unit Disk and Joint End-to-End Pipeline Witness -/

/-- Optimal admissible Chebyshev mesh on `Metric.closedBall (0 : ℂ) 1` via
`Metric.sphere (0 : ℂ) 1`. -/
theorem isOptimalAdmissibleMesh_closedUnitDisk (kind : ChebyshevNodeKind) {m : ℝ} (hm : 1 < m) :
    trigCurveImage 0 (2 * Real.pi) (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))) =
      Metric.sphere (0 : ℂ) 1 ∧
    IsOptimalAdmissibleMesh (Metric.closedBall (0 : ℂ) 1)
      (trigCurveMesh kind 0 (2 * Real.pi) m 1 (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ))))
      (chebyshevMeshConst m) := by
  obtain ⟨htrace, _⟩ := unitCircleArc_spec kind; rw [ParametricArc.image_trigonometric] at htrace
  have hmesh := (closedTrigCurve_optimal kind (by simpa using isTrigPolyDegLE_circleShift 0 1)
    0 Real.pi (by simp [mul_comm Complex.I, Complex.exp_pi_mul_I]; norm_num) hm).1
  exact ⟨htrace, hmesh.of_outerBoundary_subset (isCompact_closedBall 0 1)
    (by rw [htrace, Complex.outerBoundary_closedBall]) (htrace ▸ Metric.sphere_subset_closedBall)⟩
/-- Joint non-vacuity witness on `Metric.closedBall (0 : ℂ) 1` simultaneously instantiating
Chebyshev meshes, `2 ≤ (Z n).card`, `0 < meshRadius`, shifted-scaled bases, discrete Fekete
points, `maxIm`-initialized injective pseudo-Leja sequences, thin-QR factorization `Q * R`, and
the `matrixInftyNorm` sandwich for `nodalProjCLM`. -/
theorem closedUnitDisk_joint_pipeline_witness (kind : ChebyshevNodeKind) {n : ℕ} (hn : 1 ≤ n)
    {m : ℝ} (hm : 1 < m) :
    let K : Set ℂ := Metric.closedBall (0 : ℂ) 1
    let arcs : Fin 1 → ParametricArc := fun _ ↦
      .trigonometric kind 0 (2 * Real.pi) 1 (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
    let Z := piecewiseChebyshevMesh Finset.univ arcs m
    let zEnum : Fin (Z n).card → ℂ := Subtype.val ∘ (Z n).equivFin.symm
    let p : Fin (n + 1) → ℂ[X] := fun j ↦ meshShiftedScaledBasis zEnum j
    IsOptimalAdmissibleMesh K Z (chebyshevMeshConst m) ∧ 2 ≤ (Z n).card ∧
    0 < meshRadius zEnum ∧
    (∃ ξF : Fin (n + 1) → Z n, IsFeketeTuple (Z n : Set ℂ) p ξF) ∧
    ∃ (ξL : Fin (n + 1) → ℂ) (hmem : ∀ i, ξL i ∈ K)
      (Q R : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ),
      let L := nodalProjCLM Finset.univ (fun i ↦ (⟨ξL i, hmem i⟩ : K))
        (Lagrange.basis Finset.univ ξL)
      let M_inf := matrixInftyNorm (vandermondeLike p (Subtype.val : Z n → ℂ) * R⁻¹ * Qᴴ)
      ξL 0 ∈ Z 1 ∧ (∀ w ∈ Z 1, w.im ≤ (ξL 0).im) ∧ IsPseudoLejaSequence Z ξL ∧
      Function.Injective ξL ∧ Q.IsUnitaryCols ∧ IsUnit R.det ∧ M_inf ≤ ‖L‖ ∧
      ‖L‖ ≤ chebyshevMeshConst m * M_inf := by
  intro K arcs Z zEnum p
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  obtain ⟨htrace, harc₀, hnc₀⟩ := unitCircleArc_spec kind
  rw [ParametricArc.image_trigonometric] at htrace
  have harcs : ∀ j ∈ (Finset.univ : Finset (Fin 1)), IsParametricArc (arcs j) := fun _ _ ↦ harc₀
  have hnc : ∃ j₀ ∈ Finset.univ, IsNonconstantOnInterval (arcs j₀) := ⟨0, Finset.mem_univ 0, hnc₀⟩
  have himg : piecewiseCurveImage Finset.univ arcs = Metric.sphere (0 : ℂ) 1 := by
    ext w; simp [piecewiseCurveImage_def, arcs, htrace]
  have hout : Complex.outerBoundary K ⊆ piecewiseCurveImage Finset.univ arcs := by
    rw [himg, Complex.outerBoundary_closedBall]
  have hsub : piecewiseCurveImage Finset.univ arcs ⊆ K := himg ▸ Metric.sphere_subset_closedBall
  have hopt := isOptimalAdmissibleMesh_of_outerBoundary_subset_piecewiseCurve
    (isCompact_closedBall 0 1) harcs hnc hout hsub hm
  have hcard : 2 ≤ (Z n).card :=
    (Nat.succ_le_succ hn).trans ((isOptimalAdmissibleMesh_iff.mp hopt).card_ge_succ hn)
  have hz_inj := Subtype.val_injective.comp (Z n).equivFin.symm.injective
  obtain ⟨hp_deg, hp_li, _⟩ := linearIndependent_and_span_meshShiftedScaledBasis hcard hz_inj n
  obtain ⟨hFek_ex, _⟩ := discreteFekete_piecewiseChebyshevMesh_le
    harcs hnc hout hsub hn hm hp_li hp_deg
  obtain ⟨_, _, ξL, hξ0_mem, hξ0_max, hleja, hinjL, hmem, _⟩ :=
    exists_injective_pseudoLejaSequence_maxIm (isOptimalAdmissibleMesh_iff.mp hopt) n
  obtain ⟨Q, R, hQ, _, _, hR, hQR⟩ := exists_thin_qr_vandermondeLike le_rfl hp_li hp_deg hinjL
  obtain ⟨_, _, _, hlag⟩ := norm_nodalProjCLM_sandwich_matrixInftyNorm_thin_qr
    (ξ := fun i ↦ (⟨ξL i, hmem i⟩ : K)) harcs hout hsub hn hm hp_deg
    (fun i j hij ↦ hinjL (congrArg Subtype.val hij)) hQ hR hQR
  exact ⟨hopt, hcard, meshRadius_pos_of_injective hcard hz_inj, hFek_ex,
    ξL, hmem, Q, R, hξ0_mem, hξ0_max, hleja, hinjL, hQ, hR, (hlag rfl).1, (hlag rfl).2⟩

/-! ### 3. Benchmark Item 1: Line Segments, Closed Polygons, and 12-Sided M-Polygon -/

/-- Parametric algebraic arc of degree bound `1` tracing `segment ℝ z₀ z₁` on `[0, 1]`. -/
noncomputable def segmentArc (kind : ChebyshevNodeKind) (z₀ z₁ : ℂ) : ParametricArc :=
  .algebraic kind 0 1 1 (Polynomial.C z₀ + Polynomial.C (z₁ - z₀) * Polynomial.X)
/-- Definitional formula for `segmentArc`. -/
theorem segmentArc_def (kind : ChebyshevNodeKind) (z₀ z₁ : ℂ) :
    segmentArc kind z₀ z₁ =
      .algebraic kind 0 1 1 (Polynomial.C z₀ + Polynomial.C (z₁ - z₀) * Polynomial.X) := by rfl
private lemma segmentArc_spec (kind : ChebyshevNodeKind) (z₀ z₁ : ℂ) :
    (segmentArc kind z₀ z₁).image = segment ℝ z₀ z₁ ∧
    IsParametricArc (segmentArc kind z₀ z₁) ∧
    (segmentArc kind z₀ z₁).eval 0 = z₀ ∧ (segmentArc kind z₀ z₁).eval 1 = z₁ := by
  have himg : (segmentArc kind z₀ z₁).image = segment ℝ z₀ z₁ := by
    rw [segmentArc_def, ParametricArc.image_algebraic, algCurveImage_def, segment_eq_image']
    exact Set.image_congr fun t _ ↦ by simp [Complex.real_smul, mul_comm]
  have hdeg : (Polynomial.C z₀ + Polynomial.C (z₁ - z₀) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  exact ⟨himg, segmentArc_def kind z₀ z₁ ▸ isParametricArc_algebraic.mpr
    ⟨zero_le_one, le_rfl, hdeg⟩, by simp [segmentArc_def], by simp [segmentArc_def]⟩
/-- Non-degenerate segments `segment ℝ z₀ z₁` (`z₀ ≠ z₁`) yield optimal Chebyshev meshes. -/
theorem isOptimalAdmissibleMesh_segment (kind : ChebyshevNodeKind) {z₀ z₁ : ℂ} (hne : z₀ ≠ z₁)
    {m : ℝ} (hm : 1 < m) :
    (segmentArc kind z₀ z₁).image = segment ℝ z₀ z₁ ∧
    IsParametricArc (segmentArc kind z₀ z₁) ∧ IsNonconstantOnInterval (segmentArc kind z₀ z₁) ∧
    IsOptimalAdmissibleMesh (segment ℝ z₀ z₁) ((segmentArc kind z₀ z₁).mesh m)
      (chebyshevMeshConst m) := by
  obtain ⟨himg, harc, h0, h1⟩ := segmentArc_spec kind z₀ z₁
  have hnc : IsNonconstantOnInterval (segmentArc kind z₀ z₁) :=
    (isNonconstantOnInterval_def _).mpr ⟨0, by simp [segmentArc_def], 1,
      by simp [segmentArc_def], by rw [h0, h1]; exact hne⟩
  exact ⟨himg, harc, hnc, himg ▸ isOptimalAdmissibleMesh_parametricArc harc hnc hm⟩
/-- Cyclic tuple of `N + 1` parametric linear `segmentArc` edges joining consecutive vertices
`v i` to `v (i + 1)` of a closed polygon in `ℂ`. -/
noncomputable def closedPolygonArcs (kind : ChebyshevNodeKind) {N : ℕ}
    (v : Fin (N + 1) → ℂ) : Fin (N + 1) → ParametricArc :=
  fun i ↦ segmentArc kind (v i) (v (i + 1))
/-- Definitional formula for `closedPolygonArcs`. -/
theorem closedPolygonArcs_def (kind : ChebyshevNodeKind) {N : ℕ} (v : Fin (N + 1) → ℂ) :
    closedPolygonArcs kind v = fun i ↦ segmentArc kind (v i) (v (i + 1)) := by rfl
/-- Any closed polygon with at least one non-degenerate edge (`∃ i, v i ≠ v (i + 1)`) admits an
optimal Chebyshev admissible mesh on both its boundary union and its compact filled hull. -/
theorem isOptimalAdmissibleMesh_closedPolygon (kind : ChebyshevNodeKind) {N : ℕ}
    {v : Fin (N + 1) → ℂ} (hne : ∃ i : Fin (N + 1), v i ≠ v (i + 1)) {m : ℝ} (hm : 1 < m) :
    let arcs := closedPolygonArcs kind v
    let Γ := piecewiseCurveImage Finset.univ arcs
    let Z := piecewiseChebyshevMesh Finset.univ arcs m
    Γ = (⋃ i : Fin (N + 1), segment ℝ (v i) (v (i + 1))) ∧
    (∀ i : Fin (N + 1), (arcs i).eval 0 = v i ∧ (arcs i).eval 1 = v (i + 1) ∧
      (arcs i).eval 1 = (arcs (i + 1)).eval 0) ∧
    IsCompact (TauCeti.filledHull Γ) ∧
    IsOptimalAdmissibleMesh Γ Z (chebyshevMeshConst m) ∧
    IsOptimalAdmissibleMesh (TauCeti.filledHull Γ) Z (chebyshevMeshConst m) := by
  intro arcs Γ Z; obtain ⟨i₀, hi₀⟩ := hne
  have harcs : ∀ i ∈ (Finset.univ : Finset (Fin (N + 1))), IsParametricArc (arcs i) := fun i _ ↦
    (segmentArc_spec kind (v i) (v (i + 1))).2.1
  have hnc : ∃ j ∈ Finset.univ, IsNonconstantOnInterval (arcs j) :=
    ⟨i₀, Finset.mem_univ i₀, (isOptimalAdmissibleMesh_segment kind hi₀ hm).2.2.1⟩
  obtain ⟨hFH, hoptΓ, hoptFH⟩ := isOptimalAdmissibleMesh_filledHull_of_piecewiseCurve harcs hnc hm
  have himg : Γ = ⋃ i : Fin (N + 1), segment ℝ (v i) (v (i + 1)) := by
    ext w; rw [mem_piecewiseCurveImage_iff, Set.mem_iUnion]
    exact exists_congr fun i ↦ by
      simp [arcs, closedPolygonArcs_def, (segmentArc_spec kind (v i) (v (i + 1))).1]
  have hcont : ∀ i : Fin (N + 1), (arcs i).eval 0 = v i ∧ (arcs i).eval 1 = v (i + 1) ∧
      (arcs i).eval 1 = (arcs (i + 1)).eval 0 := fun i ↦ by
    have hs₁ := (segmentArc_spec kind (v i) (v (i + 1))).2.2
    have hs₂ := (segmentArc_spec kind (v (i + 1)) (v (i + 1 + 1))).2.2
    exact ⟨hs₁.1, hs₁.2, hs₁.2.trans hs₂.1.symm⟩
  exact ⟨himg, hcont, hFH, hoptΓ, hoptFH⟩
/-- Twelve-vertex M-shaped polygon (`main.tex:387`, Figure 1 `polygon_20_2N.eps.png`) in `ℂ`. -/
noncomputable def mPolygonVertices : Fin 12 → ℂ :=
  ![0, 3 * Complex.I, 1 + 3 * Complex.I, (5 / 2 : ℂ) + (3 / 2 : ℂ) * Complex.I,
    4 + 3 * Complex.I, 5 + 3 * Complex.I, 5, 4, 4 + 2 * Complex.I,
    (5 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I, 1 + 2 * Complex.I, 1]
/-- Definitional formula for `mPolygonVertices`. -/
theorem mPolygonVertices_def :
    mPolygonVertices =
      ![0, 3 * Complex.I, 1 + 3 * Complex.I, (5 / 2 : ℂ) + (3 / 2 : ℂ) * Complex.I,
        4 + 3 * Complex.I, 5 + 3 * Complex.I, 5, 4, 4 + 2 * Complex.I,
        (5 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I, 1 + 2 * Complex.I, 1] := by rfl
private def mPolygonGridCoords : Fin 12 → ℤ × ℤ :=
  ![(0, 0), (0, 6), (2, 6), (5, 3), (8, 6), (10, 6), (10, 0), (8, 0), (8, 4), (5, 1), (2, 4),
    (2, 0)]
private lemma mPolygonVertices_grid (i : Fin 12) :
    2 * (mPolygonVertices i).re = (mPolygonGridCoords i).1 ∧
    2 * (mPolygonVertices i).im = (mPolygonGridCoords i).2 := by
  fin_cases i <;> simp [mPolygonVertices_def, mPolygonGridCoords] <;> norm_num
private lemma mPolygonVertices_injective : Function.Injective mPolygonVertices := fun i j hij ↦ by
  have h1 := ((mPolygonVertices_grid i).1.symm.trans (congrArg (fun z : ℂ ↦ 2 * z.re) hij)).trans
    (mPolygonVertices_grid j).1
  have h2 := ((mPolygonVertices_grid i).2.symm.trans (congrArg (fun z : ℂ ↦ 2 * z.im) hij)).trans
    (mPolygonVertices_grid j).2
  have hg : Function.Injective mPolygonGridCoords := by decide
  exact hg (Prod.ext (by exact_mod_cast h1) (by exact_mod_cast h2))
/-- **Benchmark item 1 (`main.tex:387`)**: the 12 vertices of `mPolygonVertices` are pairwise
distinct, every edge of the M-shaped 12-gon is non-degenerate, and `piecewiseChebyshevMesh` is an
optimal Chebyshev admissible mesh on both the 12-sided polygon boundary and its filled hull. -/
theorem isOptimalAdmissibleMesh_mPolygon (kind : ChebyshevNodeKind) {m : ℝ} (hm : 1 < m) :
    let arcs := closedPolygonArcs kind mPolygonVertices
    let Γ := piecewiseCurveImage Finset.univ arcs
    let Z := piecewiseChebyshevMesh Finset.univ arcs m
    Function.Injective mPolygonVertices ∧
    (∀ i : Fin 12, mPolygonVertices i ≠ mPolygonVertices (i + 1)) ∧
    Γ = (⋃ i : Fin 12, segment ℝ (mPolygonVertices i) (mPolygonVertices (i + 1))) ∧
    IsCompact (TauCeti.filledHull Γ) ∧
    IsOptimalAdmissibleMesh Γ Z (chebyshevMeshConst m) ∧
    IsOptimalAdmissibleMesh (TauCeti.filledHull Γ) Z (chebyshevMeshConst m) := by
  intro arcs Γ Z
  have hne : ∀ i : Fin 12, mPolygonVertices i ≠ mPolygonVertices (i + 1) := fun i h ↦ by
    have hi : i = i + 1 := mPolygonVertices_injective h; clear h; revert i hi; decide
  obtain ⟨himg, _, hFH, hoptΓ, hoptFH⟩ :=
    isOptimalAdmissibleMesh_closedPolygon kind ⟨0, hne 0⟩ hm
  exact ⟨mPolygonVertices_injective, hne, himg, hFH, hoptΓ, hoptFH⟩

/-! ### 4. Benchmark Item 2: Cubic Splines and Curvilinear Polygons -/

/-- Every non-constant cubic arc (`1 ≤ q.natDegree ≤ 3`) on `[0, 1]` yields an optimal mesh. -/
theorem isOptimalAdmissibleMesh_cubicArc (kind : ChebyshevNodeKind) {q : ℂ[X]}
    (hq_pos : 1 ≤ q.natDegree) (hq : q.natDegree ≤ 3) {m : ℝ} (hm : 1 < m) :
    IsParametricArc (.algebraic kind 0 1 3 q) ∧
    IsNonconstantOnInterval (.algebraic kind 0 1 3 q) ∧
    IsOptimalAdmissibleMesh (algCurveImage 0 1 q) (algCurveMesh kind 0 1 m 3 q)
      (chebyshevMeshConst m) :=
  ⟨isParametricArc_algebraic.mpr ⟨zero_le_one, by decide, hq⟩,
    isNonconstantOnInterval_algebraic kind zero_lt_one 3 hq_pos,
    isOptimalAdmissibleMesh_algCurveMesh kind zero_lt_one hq_pos hq hm⟩
/-- **General linear-and-cubic spline union**: any finite union of linear segments
`segment ℝ (segStart i) (segEnd i)` (`i ∈ J₁`) and cubic polynomial spline arcs
`algCurveImage (a j) (b j) (q j)` (`j ∈ J₂`, `a j ≤ b j`, `deg(q j) ≤ 3`) with at least one
non-degenerate piece admits an optimal Chebyshev admissible mesh on both the boundary union and
its compact filled hull. -/
theorem isOptimalAdmissibleMesh_linear_cubic_spline_union {ι₁ ι₂ : Type*}
    (kind : ChebyshevNodeKind) (J₁ : Finset ι₁) (J₂ : Finset ι₂)
    (segStart segEnd : ι₁ → ℂ) (a b : ι₂ → ℝ) (q : ι₂ → ℂ[X])
    (hcubic : ∀ j ∈ J₂, a j ≤ b j ∧ (q j).natDegree ≤ 3)
    (hnc : (∃ i ∈ J₁, segStart i ≠ segEnd i) ∨
      (∃ j ∈ J₂, a j < b j ∧ 1 ≤ (q j).natDegree))
    {m : ℝ} (hm : 1 < m) :
    let arcs : ι₁ ⊕ ι₂ → ParametricArc :=
      Sum.elim (fun i ↦ segmentArc kind (segStart i) (segEnd i))
        (fun j ↦ .algebraic kind (a j) (b j) 3 (q j))
    let J : Finset (ι₁ ⊕ ι₂) := J₁.disjSum J₂
    let Γ := piecewiseCurveImage J arcs
    let Z := piecewiseChebyshevMesh J arcs m
    Γ = (⋃ i ∈ J₁, segment ℝ (segStart i) (segEnd i)) ∪
        (⋃ j ∈ J₂, algCurveImage (a j) (b j) (q j)) ∧
    IsCompact (TauCeti.filledHull Γ) ∧
    IsOptimalAdmissibleMesh Γ Z (chebyshevMeshConst m) ∧
    IsOptimalAdmissibleMesh (TauCeti.filledHull Γ) Z (chebyshevMeshConst m) := by
  intro arcs J Γ Z
  have harcs : ∀ u ∈ J, IsParametricArc (arcs u) := by
    rintro (i | j) hu
    · exact (segmentArc_spec kind (segStart i) (segEnd i)).2.1
    · rcases hcubic j (Finset.inr_mem_disjSum.mp hu) with ⟨hab, hq⟩
      exact isParametricArc_algebraic.mpr ⟨hab, by decide, hq⟩
  have hnc_arc : ∃ u ∈ J, IsNonconstantOnInterval (arcs u) := by
    rcases hnc with ⟨i, hi, hne⟩ | ⟨j, hj, hab, hdeg⟩
    · exact ⟨Sum.inl i, Finset.inl_mem_disjSum.mpr hi,
        (isOptimalAdmissibleMesh_segment kind hne hm).2.2.1⟩
    · exact ⟨Sum.inr j, Finset.inr_mem_disjSum.mpr hj,
        isNonconstantOnInterval_algebraic kind hab 3 hdeg⟩
  obtain ⟨hFH, hoptΓ, hoptFH⟩ :=
    isOptimalAdmissibleMesh_filledHull_of_piecewiseCurve harcs hnc_arc hm
  have himg : Γ = (⋃ i ∈ J₁, segment ℝ (segStart i) (segEnd i)) ∪
      (⋃ j ∈ J₂, algCurveImage (a j) (b j) (q j)) := by
    ext w
    simp only [Γ, J, arcs, mem_piecewiseCurveImage_iff, Set.mem_union, Set.mem_iUnion₂,
      Sum.exists, Sum.elim_inl, Sum.elim_inr, Finset.inl_mem_disjSum, Finset.inr_mem_disjSum,
      ParametricArc.image_algebraic, exists_prop]
    exact or_congr (exists_congr fun i ↦ and_congr_right fun _ ↦ by
      rw [(segmentArc_spec kind (segStart i) (segEnd i)).1]) Iff.rfl
  exact ⟨himg, hFH, hoptΓ, hoptFH⟩
/-- Concrete 4-arc closed curvilinear polygon (`main.tex:388`, Figure 1 `curvpoly_20_2N.eps.png`)
joining two linear `segmentArc` edges and two cubic polynomial spline edges on `[0, 1]`. -/
noncomputable def curvilinearPolygonArcs (kind : ChebyshevNodeKind) : Fin 4 → ParametricArc
  | 0 => segmentArc kind 0 (-1 + 2 * Complex.I)
  | 1 => segmentArc kind (-1 + 2 * Complex.I) (1 + 3 * Complex.I)
  | 2 => .algebraic kind 0 1 3
      (Polynomial.C (1 + 3 * Complex.I) + Polynomial.C 3 * Polynomial.X +
        Polynomial.C (-3 - 3 * Complex.I) * Polynomial.X ^ 2 + Polynomial.X ^ 3)
  | 3 => .algebraic kind 0 1 3
      (Polynomial.C 2 + Polynomial.C (-2 + 2 * Complex.I) * Polynomial.X +
        Polynomial.C (-3 * Complex.I) * Polynomial.X ^ 2 +
        Polynomial.C Complex.I * Polynomial.X ^ 3)
/-- Definitional formula for `curvilinearPolygonArcs`. -/
theorem curvilinearPolygonArcs_def (kind : ChebyshevNodeKind) (i : Fin 4) :
    curvilinearPolygonArcs kind i = match i with
      | 0 => segmentArc kind 0 (-1 + 2 * Complex.I)
      | 1 => segmentArc kind (-1 + 2 * Complex.I) (1 + 3 * Complex.I)
      | 2 => .algebraic kind 0 1 3
          (Polynomial.C (1 + 3 * Complex.I) + Polynomial.C 3 * Polynomial.X +
            Polynomial.C (-3 - 3 * Complex.I) * Polynomial.X ^ 2 + Polynomial.X ^ 3)
      | 3 => .algebraic kind 0 1 3
          (Polynomial.C 2 + Polynomial.C (-2 + 2 * Complex.I) * Polynomial.X +
            Polynomial.C (-3 * Complex.I) * Polynomial.X ^ 2 +
            Polynomial.C Complex.I * Polynomial.X ^ 3) := by fin_cases i <;> rfl
private lemma natDegree_cubic_eq (c₀ c₁ c₂ : ℂ) {c₃ : ℂ} (hc : c₃ ≠ 0) :
    (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2 +
      Polynomial.C c₃ * Polynomial.X ^ 3).natDegree = 3 := by
  have hlo : (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X +
      Polynomial.C c₂ * Polynomial.X ^ 2).natDegree ≤ 2 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le
      ((Polynomial.natDegree_add_le _ _).trans (max_le ((Polynomial.natDegree_C _).trans_le
        (by decide)) ((Polynomial.natDegree_C_mul_le _ _).trans (by simp))))
      ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
  · exact Polynomial.natDegree_C_mul_X_pow 3 c₃ hc
  · rw [Polynomial.natDegree_C_mul_X_pow 3 c₃ hc]; omega
/-- **Benchmark item 2 (`main.tex:388`)**: the 4-arc closed curvilinear polygon
`curvilinearPolygonArcs` consists of well-formed linear and genuine degree-`3` cubic spline edges
with matching endpoints around the loop, and `piecewiseChebyshevMesh` is optimal on both its
boundary and its compact filled hull. -/
theorem isOptimalAdmissibleMesh_curvilinearPolygon (kind : ChebyshevNodeKind) {m : ℝ}
    (hm : 1 < m) :
    let arcs := curvilinearPolygonArcs kind
    let Γ := piecewiseCurveImage Finset.univ arcs
    let Z := piecewiseChebyshevMesh Finset.univ arcs m
    (∀ i : Fin 4, IsParametricArc (arcs i)) ∧
    (∀ i : Fin 4, (arcs i).eval 1 = (arcs (i + 1)).eval 0) ∧
    (Polynomial.C (1 + 3 * Complex.I) + Polynomial.C 3 * Polynomial.X +
      Polynomial.C (-3 - 3 * Complex.I) * Polynomial.X ^ 2 + Polynomial.X ^ 3).natDegree = 3 ∧
    (Polynomial.C 2 + Polynomial.C (-2 + 2 * Complex.I) * Polynomial.X +
      Polynomial.C (-3 * Complex.I) * Polynomial.X ^ 2 +
      Polynomial.C Complex.I * Polynomial.X ^ 3).natDegree = 3 ∧
    IsCompact (TauCeti.filledHull Γ) ∧
    IsOptimalAdmissibleMesh Γ Z (chebyshevMeshConst m) ∧
    IsOptimalAdmissibleMesh (TauCeti.filledHull Γ) Z (chebyshevMeshConst m) := by
  intro arcs Γ Z
  have hdeg2 : (Polynomial.C (1 + 3 * Complex.I) + Polynomial.C 3 * Polynomial.X +
      Polynomial.C (-3 - 3 * Complex.I) * Polynomial.X ^ 2 + Polynomial.X ^ 3).natDegree = 3 := by
    simpa using natDegree_cubic_eq (1 + 3 * Complex.I) 3 (-3 - 3 * Complex.I) one_ne_zero
  have hdeg3 : (Polynomial.C 2 + Polynomial.C (-2 + 2 * Complex.I) * Polynomial.X +
      Polynomial.C (-3 * Complex.I) * Polynomial.X ^ 2 +
      Polynomial.C Complex.I * Polynomial.X ^ 3).natDegree = 3 :=
    natDegree_cubic_eq 2 (-2 + 2 * Complex.I) (-3 * Complex.I) Complex.I_ne_zero
  have harcs : ∀ i ∈ (Finset.univ : Finset (Fin 4)), IsParametricArc (arcs i) := fun i _ ↦ by
    dsimp only [arcs]; fin_cases i <;> rw [curvilinearPolygonArcs_def]
    · exact (segmentArc_spec kind 0 (-1 + 2 * Complex.I)).2.1
    · exact (segmentArc_spec kind (-1 + 2 * Complex.I) (1 + 3 * Complex.I)).2.1
    · exact (isOptimalAdmissibleMesh_cubicArc kind (by omega) hdeg2.le hm).1
    · exact (isOptimalAdmissibleMesh_cubicArc kind (by omega) hdeg3.le hm).1
  have hcont : ∀ i : Fin 4, (arcs i).eval 1 = (arcs (i + 1)).eval 0 := fun i ↦ by
    dsimp only [arcs]; fin_cases i <;> simp [curvilinearPolygonArcs_def, segmentArc_def] <;> ring
  have hnc : ∃ j₀ ∈ Finset.univ, IsNonconstantOnInterval (arcs j₀) := by
    refine ⟨2, Finset.mem_univ 2, ?_⟩; dsimp only [arcs]; rw [curvilinearPolygonArcs_def]
    exact (isOptimalAdmissibleMesh_cubicArc kind (by omega) hdeg2.le hm).2.1
  obtain ⟨hFH, hoptΓ, hoptFH⟩ := isOptimalAdmissibleMesh_filledHull_of_piecewiseCurve harcs hnc hm
  exact ⟨fun i ↦ harcs i (Finset.mem_univ i), hcont, hdeg2, hdeg3, hFH, hoptΓ, hoptFH⟩

/-! ### 5. Benchmark Items 3--6: Sun-Shaped Domain, Lune, Cardioid, and Torpedo -/

/-- The `j`-th radial unit root `exp(2π i j / 8)` (`j : Fin 8`) of the sun-shaped domain. -/
noncomputable def sunDirection (j : Fin 8) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / 8 : ℝ))
/-- Definitional formula for `sunDirection`. -/
theorem sunDirection_def (j : Fin 8) :
    sunDirection j = Complex.exp (Complex.I * (2 * Real.pi * (j : ℝ) / 8 : ℝ)) := by rfl
/-- Sun-shaped compact domain (`main.tex:389`): `closedBall 0 1` union 8 radial segments of
length `1 / 2`. -/
noncomputable def sunDomain : Set ℂ := Metric.closedBall (0 : ℂ) 1 ∪
  ⋃ j : Fin 8, segment ℝ (sunDirection j) ((3 / 2 : ℂ) * sunDirection j)
/-- Definitional formula for `sunDomain`. -/
theorem sunDomain_def : sunDomain = Metric.closedBall (0 : ℂ) 1 ∪
    ⋃ j : Fin 8, segment ℝ (sunDirection j) ((3 / 2 : ℂ) * sunDirection j) := by rfl
/-- The 9 parametric arcs (`Option (Fin 8)`) covering the unit circle and 8 radial rays of
`sunDomain`. -/
noncomputable def sunArcs (kind : ChebyshevNodeKind) : Option (Fin 8) → ParametricArc
  | none => .trigonometric kind 0 (2 * Real.pi) 1 (fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ)))
  | some j => segmentArc kind (sunDirection j) ((3 / 2 : ℂ) * sunDirection j)
/-- Definitional formula for `sunArcs`. -/
theorem sunArcs_def (kind : ChebyshevNodeKind) (idx : Option (Fin 8)) :
    sunArcs kind idx = match idx with
      | none => .trigonometric kind 0 (2 * Real.pi) 1 (fun t ↦ Complex.exp (Complex.I * (t : ℂ)))
      | some j => segmentArc kind (sunDirection j) ((3 / 2 : ℂ) * sunDirection j) := by rfl
/-- **Benchmark item 3 (`main.tex:389`)**: `sunDomain` is compact, each radial ray has length
`1 / 2` extending outside `closedBall 0 1`, and the 9-arc `piecewiseChebyshevMesh` is optimal on
`sunDomain`. -/
theorem isOptimalAdmissibleMesh_sunDomain (kind : ChebyshevNodeKind) {m : ℝ} (hm : 1 < m) :
    let Γ := piecewiseCurveImage Finset.univ (sunArcs kind)
    IsCompact sunDomain ∧
    (∀ j : Fin 8, dist ((3 / 2 : ℂ) * sunDirection j) (sunDirection j) = 1 / 2 ∧
      (3 / 2 : ℂ) * sunDirection j ∈ sunDomain \ Metric.closedBall (0 : ℂ) 1) ∧
    Complex.outerBoundary sunDomain ⊆ Γ ∧ Γ ⊆ sunDomain ∧
    IsOptimalAdmissibleMesh sunDomain (piecewiseChebyshevMesh Finset.univ (sunArcs kind) m)
      (chebyshevMeshConst m) := by
  intro Γ
  let ray : Fin 8 → Set ℂ := fun j ↦ segment ℝ (sunDirection j) ((3 / 2 : ℂ) * sunDirection j)
  have hdir_norm : ∀ j : Fin 8, ‖sunDirection j‖ = 1 := fun j ↦ by
    rw [sunDirection_def]; exact Complex.norm_exp_I_mul_ofReal _
  have hray_len : ∀ j : Fin 8, dist ((3 / 2 : ℂ) * sunDirection j) (sunDirection j) = 1 / 2 ∧
      (3 / 2 : ℂ) * sunDirection j ∈ sunDomain \ Metric.closedBall (0 : ℂ) 1 := fun j ↦
    ⟨by rw [dist_eq_norm, show (3 / 2 : ℂ) * sunDirection j - sunDirection j =
          (1 / 2 : ℂ) * sunDirection j by ring, norm_mul, hdir_norm j]; norm_num,
      sunDomain_def ▸ Or.inr (Set.mem_iUnion.mpr ⟨j, right_mem_segment ℝ _ _⟩),
      by rw [mem_closedBall_zero_iff, norm_mul, hdir_norm j]; norm_num⟩
  have hseg : ∀ j : Fin 8,
      (segmentArc kind (sunDirection j) ((3 / 2 : ℂ) * sunDirection j)).image = ray j ∧
      IsParametricArc (segmentArc kind (sunDirection j) ((3 / 2 : ℂ) * sunDirection j)) :=
    fun j ↦ let hs := segmentArc_spec kind (sunDirection j) ((3 / 2 : ℂ) * sunDirection j)
      ⟨hs.1, hs.2.1⟩
  have hcomp_rays : IsCompact (⋃ j : Fin 8, ray j) :=
    isCompact_iUnion fun j ↦ (hseg j).1 ▸ isCompact_parametricArc_image (hseg j).2
  have hcomp : IsCompact sunDomain := sunDomain_def ▸ (isCompact_closedBall 0 1).union hcomp_rays
  obtain ⟨htrace_circ, harc_circ, hnc_circ⟩ := unitCircleArc_spec kind
  have himg_eq : Γ = Metric.sphere (0 : ℂ) 1 ∪ ⋃ j : Fin 8, ray j := by
    ext w; rw [mem_piecewiseCurveImage_iff]; simp only [Finset.mem_univ, true_and, Option.exists,
      sunArcs_def, htrace_circ, Set.mem_union, Set.mem_iUnion]
    exact or_congr_right (exists_congr fun j ↦ by rw [(hseg j).1])
  have hout : Complex.outerBoundary sunDomain ⊆ Γ :=
    (outerBoundary_subset_frontier hcomp.isClosed).trans fun z ⟨hzc, hzi⟩ ↦ by
      rw [himg_eq]; rw [sunDomain_def, closure_union] at hzc
      exact hzc.imp (fun hza ↦ frontier_closedBall' (0 : ℂ) 1 ▸
        ⟨hza, fun hi ↦ hzi (sunDomain_def ▸ interior_mono subset_union_left hi)⟩)
        (fun hzb ↦ hcomp_rays.isClosed.closure_eq ▸ hzb)
  have hsub : Γ ⊆ sunDomain :=
    himg_eq ▸ sunDomain_def ▸ Set.union_subset_union Metric.sphere_subset_closedBall Subset.rfl
  have harcs : ∀ idx ∈ (Finset.univ : Finset (Option (Fin 8))),
      IsParametricArc (sunArcs kind idx) := by
    rintro (_ | j) _ <;> rw [sunArcs_def]; exacts [harc_circ, (hseg j).2]
  refine ⟨hcomp, hray_len, hout, hsub, ?_⟩
  exact isOptimalAdmissibleMesh_of_outerBoundary_subset_piecewiseCurve
    hcomp harcs ⟨none, Finset.mem_univ none, by rw [sunArcs_def]; exact hnc_circ⟩ hout hsub hm
/-- Closed lune domain `closedBall (-1) (3 / 2) \ ball 1 (3 / 2)` (`main.tex:390`). -/
noncomputable def luneDomain : Set ℂ :=
  Metric.closedBall (-1 : ℂ) (3 / 2) \ Metric.ball (1 : ℂ) (3 / 2)
/-- Definitional formula for `luneDomain`. -/
theorem luneDomain_def :
    luneDomain = Metric.closedBall (-1 : ℂ) (3 / 2) \ Metric.ball (1 : ℂ) (3 / 2) := by rfl
/-- Two subperiodic circular trigonometric arcs of degree `1` covering `frontier luneDomain`. -/
noncomputable def luneArcs (kind : ChebyshevNodeKind) : Fin 2 → ParametricArc
  | 0 => .trigonometric kind (Real.arccos (2 / 3)) (2 * Real.pi - Real.arccos (2 / 3)) 1
      (fun t : ℝ ↦ (-1 : ℂ) + (3 / 2 : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
  | 1 => .trigonometric kind (Real.arccos (-2 / 3)) (2 * Real.pi - Real.arccos (-2 / 3)) 1
      (fun t : ℝ ↦ (1 : ℂ) + (3 / 2 : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
/-- Definitional formula for `luneArcs`. -/
theorem luneArcs_def (kind : ChebyshevNodeKind) (j : Fin 2) :
    luneArcs kind j = match j with
      | 0 => .trigonometric kind (Real.arccos (2 / 3)) (2 * Real.pi - Real.arccos (2 / 3)) 1
          (fun t : ℝ ↦ (-1 : ℂ) + (3 / 2 : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
      | 1 => .trigonometric kind (Real.arccos (-2 / 3)) (2 * Real.pi - Real.arccos (-2 / 3)) 1
          (fun t : ℝ ↦ (1 : ℂ) + (3 / 2 : ℂ) * Complex.exp (Complex.I * (t : ℂ))) := by rfl
private lemma cos_le_iff_mem_Icc_arccos {c t : ℝ} (hc_lo : -1 ≤ c) (hc_hi : c ≤ 1)
    (ht : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    Real.cos t ≤ c ↔ t ∈ Set.Icc (Real.arccos c) (2 * Real.pi - Real.arccos c) := by
  have hα_nn := Real.arccos_nonneg c; have hα_pi := Real.arccos_le_pi c
  have hcos_α := Real.cos_arccos hc_lo hc_hi; rcases le_or_gt t Real.pi with ht_pi | ht_gt
  · exact ⟨fun hle ↦ ⟨le_of_not_gt fun hlt ↦ not_lt_of_ge hle
        (hcos_α ▸ Real.cos_lt_cos_of_nonneg_of_le_pi ht.1 hα_pi hlt), by linarith⟩,
      fun hmem ↦ hcos_α ▸ Real.antitoneOn_cos ⟨hα_nn, hα_pi⟩ ⟨ht.1, ht_pi⟩ hmem.1⟩
  · have hsym : Real.cos (2 * Real.pi - t) = Real.cos t := by
      rw [← Real.cos_neg, show -(2 * Real.pi - t) = t - 2 * Real.pi by ring, Real.cos_sub_two_pi]
    exact ⟨fun hle ↦ ⟨by linarith, le_of_not_gt fun hgt ↦ not_lt_of_ge (hsym.trans_le hle)
        (hcos_α ▸ Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [ht.2]) hα_pi (by linarith))⟩,
      fun hmem ↦ hsym ▸ hcos_α ▸ Real.antitoneOn_cos ⟨hα_nn, hα_pi⟩
        ⟨by linarith [ht.2], by linarith⟩ (by linarith [hmem.2])⟩
private lemma subperiodicCircleArc_spec (kind : ChebyshevNodeKind) (c : ℂ) {d : ℝ}
    (hd_lo : -1 < d) (hd_hi : d ≤ 1) :
    let arc := ParametricArc.trigonometric kind (Real.arccos d) (2 * Real.pi - Real.arccos d) 1
      (fun t : ℝ ↦ c + (3 / 2 : ℂ) * Complex.exp (Complex.I * (t : ℂ)))
    IsParametricArc arc ∧ IsNonconstantOnInterval arc ∧
    ∀ w : ℂ, w ∈ arc.image ↔ ‖w - c‖ = 3 / 2 ∧ (2 / 3 : ℝ) * (w - c).re ≤ d := by
  intro arc; have hlt : Real.arccos d < Real.pi :=
    Real.arccos_neg_one ▸ Real.arccos_lt_arccos (by norm_num) hd_lo hd_hi
  refine ⟨isParametricArc_trigonometric.mpr ⟨by linarith, by linarith [Real.arccos_nonneg d],
    le_rfl, isTrigPolyDegLE_circleShift _ _⟩,
    isNonconstantOnInterval_trigonometric kind (by linarith) (isTrigPolyDegLE_circleShift _ _)
      (not_isTrigPolyDegLE_zero_circleShift c (by norm_num)), fun w ↦ ?_⟩
  rw [ParametricArc.image_trigonometric, mem_trigCurveImage_iff]; constructor
  · rintro ⟨t, ht, rfl⟩
    have ht2pi : t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) :=
      ⟨(Real.arccos_nonneg d).trans ht.1, ht.2.trans (by linarith [Real.arccos_nonneg d])⟩
    have hre : (2 / 3 : ℝ) * (c + (3 / 2 : ℂ) * Complex.exp (Complex.I * (t : ℂ)) - c).re =
        Real.cos t := by
      rw [add_sub_cancel_left, mul_comm Complex.I, Complex.exp_ofReal_mul_I]
      simp [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.mul_re]; ring
    exact ⟨by rw [add_sub_cancel_left, norm_mul, Complex.norm_exp_I_mul_ofReal]; norm_num,
      hre.trans_le ((cos_le_iff_mem_Icc_arccos hd_lo.le hd_hi ht2pi).mpr ht)⟩
  · rintro ⟨hnorm, hre⟩
    obtain ⟨t, ht2pi, htexp⟩ := exists_mem_Icc_two_pi_exp_eq (u := (2 / 3 : ℂ) * (w - c))
      (by rw [norm_mul, hnorm]; norm_num)
    have hcos : Real.cos t = (2 / 3 : ℝ) * (w - c).re := by
      have := congrArg Complex.re htexp; rw [mul_comm Complex.I, Complex.exp_ofReal_mul_I] at this
      simpa [-Complex.ofReal_cos, -Complex.ofReal_sin, Complex.mul_re] using this
    exact ⟨t, (cos_le_iff_mem_Icc_arccos hd_lo.le hd_hi ht2pi).mp (hcos.trans_le hre),
      by rw [htexp]; ring⟩
/-- **Benchmark item 4 (`main.tex:390`)**: `luneDomain` is compact and nonempty, its frontier
and `outerBoundary` are covered inside `luneDomain` by `luneArcs`, and `piecewiseChebyshevMesh`
is optimal on `luneDomain`. -/
theorem isOptimalAdmissibleMesh_luneDomain (kind : ChebyshevNodeKind) {m : ℝ} (hm : 1 < m) :
    let Γ := piecewiseCurveImage Finset.univ (luneArcs kind)
    IsCompact luneDomain ∧ (-1 : ℂ) ∈ luneDomain ∧ frontier luneDomain ⊆ Γ ∧
    Complex.outerBoundary luneDomain ⊆ Γ ∧ Γ ⊆ luneDomain ∧
    IsOptimalAdmissibleMesh luneDomain (piecewiseChebyshevMesh Finset.univ (luneArcs kind) m)
      (chebyshevMeshConst m) := by
  intro Γ; have hcomp : IsCompact luneDomain := luneDomain_def ▸
    (isCompact_closedBall (-1 : ℂ) (3 / 2)).of_isClosed_subset
      (isClosed_closedBall.sdiff Metric.isOpen_ball) sdiff_subset
  have hmem_neg1 : (-1 : ℂ) ∈ luneDomain := luneDomain_def ▸
    ⟨Metric.mem_closedBall_self (by norm_num), by rw [Metric.mem_ball, dist_eq_norm]; norm_num⟩
  have hsq : ∀ w : ℂ, ‖w - 1‖ ^ 2 - ‖w + 1‖ ^ 2 = -4 * w.re := fun w ↦ by
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]; ring
  obtain ⟨harc0, hnc0, himg0⟩ := subperiodicCircleArc_spec kind (-1) (d := 2 / 3)
    (by norm_num) (by norm_num)
  obtain ⟨harc1, _, himg1⟩ := subperiodicCircleArc_spec kind 1 (d := -2 / 3)
    (by norm_num) (by norm_num)
  have hsub : Γ ⊆ luneDomain := fun w hw ↦ by
    rcases mem_piecewiseCurveImage_iff.mp hw with ⟨j, -, hwj⟩
    rw [luneDomain_def]; fin_cases j <;> rw [luneArcs_def] at hwj
    · obtain ⟨hn, hre⟩ := (himg0 w).mp hwj
      simp only [sub_neg_eq_add, Complex.add_re, Complex.one_re] at hn hre
      exact ⟨by simpa [mem_closedBall, dist_eq_norm, sub_neg_eq_add] using hn.le,
        by rw [Metric.mem_ball, dist_eq_norm, not_lt]; nlinarith [hsq w, norm_nonneg (w - 1)]⟩
    · obtain ⟨hn, hre⟩ := (himg1 w).mp hwj; simp only [Complex.sub_re, Complex.one_re] at hre
      exact ⟨by rw [mem_closedBall, dist_eq_norm, sub_neg_eq_add]; nlinarith [hsq w,
        norm_nonneg (w + 1)], by rw [Metric.mem_ball, dist_eq_norm, hn]; norm_num⟩
  have hfr : frontier luneDomain ⊆ Γ := by
    rw [luneDomain_def, Set.sdiff_eq]; intro w hw; rw [mem_piecewiseCurveImage_iff]
    rcases frontier_inter_subset _ _ hw with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [frontier_closedBall'] at h1
      rw [Metric.isOpen_ball.isClosed_compl.closure_eq, mem_compl_iff] at h2
      have hn1 : ‖w + 1‖ = 3 / 2 := by simpa [mem_sphere, dist_eq_norm, sub_neg_eq_add] using h1
      have hw2 : 3 / 2 ≤ ‖w - 1‖ := by simpa [Metric.mem_ball, dist_eq_norm] using h2
      exact ⟨0, Finset.mem_univ 0, by rw [luneArcs_def, himg0]; exact ⟨by simpa [sub_neg_eq_add]
        using hn1, by simp only [sub_neg_eq_add, Complex.add_re, Complex.one_re]
                      nlinarith [hsq w, norm_nonneg (w - 1)]⟩⟩
    · rw [isClosed_closedBall.closure_eq] at h1
      rw [frontier_compl, frontier_ball _ (by norm_num : (3 / 2 : ℝ) ≠ 0)] at h2
      have hw1 : ‖w + 1‖ ≤ 3 / 2 := by
        simpa [mem_closedBall, dist_eq_norm, sub_neg_eq_add] using h1
      have hn2 : ‖w - 1‖ = 3 / 2 := by simpa [mem_sphere, dist_eq_norm] using h2
      exact ⟨1, Finset.mem_univ 1, by rw [luneArcs_def, himg1]; exact ⟨hn2, by
        simp only [Complex.sub_re, Complex.one_re]; nlinarith [hsq w, norm_nonneg (w + 1)]⟩⟩
  have hout := (outerBoundary_subset_frontier hcomp.isClosed).trans hfr
  have harcs : ∀ j ∈ (Finset.univ : Finset (Fin 2)), IsParametricArc (luneArcs kind j) := by
    intro j _; fin_cases j <;> rw [luneArcs_def]; exacts [harc0, harc1]
  refine ⟨hcomp, hmem_neg1, hfr, hout, hsub, ?_⟩
  exact isOptimalAdmissibleMesh_of_outerBoundary_subset_piecewiseCurve
    hcomp harcs ⟨0, Finset.mem_univ 0, by rw [luneArcs_def]; exact hnc0⟩ hout hsub hm
/-- **Benchmark item 5 (`main.tex:391-393`)**: `cardioidCurve` has trigonometric degree `≤ 2`,
`cardioidCurve 0 = 0 ≠ -2 = cardioidCurve π`, and generates an optimal Chebyshev mesh on both its
curve trace and enclosed filled hull. -/
theorem isOptimalAdmissibleMesh_cardioid (kind : ChebyshevNodeKind) {m : ℝ} (hm : 1 < m) :
    Complex.IsTrigPolyDegLE 2 cardioidCurve ∧ cardioidCurve 0 = 0 ∧
    cardioidCurve Real.pi = -2 ∧ cardioidCurve (2 * Real.pi) = cardioidCurve 0 ∧
    IsOptimalAdmissibleMesh (trigCurveImage 0 (2 * Real.pi) cardioidCurve)
      (trigCurveMesh kind 0 (2 * Real.pi) m 2 cardioidCurve) (chebyshevMeshConst m) ∧
    IsOptimalAdmissibleMesh (TauCeti.filledHull (trigCurveImage 0 (2 * Real.pi) cardioidCurve))
      (trigCurveMesh kind 0 (2 * Real.pi) m 2 cardioidCurve) (chebyshevMeshConst m) := by
  have hr : Complex.IsTrigPolyDegLE 1 (fun θ : ℝ ↦ ((1 - Real.cos θ : ℝ) : ℂ)) :=
    ((Complex.isTrigPolyDegLE_const 1 1).add
      (Complex.isTrigPolyDegLE_cos_sin (le_rfl : 1 ≤ 1) (-1) 0)).congr fun θ ↦ by
      simp [Complex.ofReal_cos, sub_eq_add_neg]
  have hdeg : Complex.IsTrigPolyDegLE 2 cardioidCurve :=
    (isTrigPolyDegLE_polarCurve hr).congr fun t ↦ by rw [cardioidCurve_def]; push_cast; ring
  have h0 : cardioidCurve 0 = 0 := by simp [cardioidCurve_def]
  have hpi : cardioidCurve Real.pi = -2 := by simp [cardioidCurve_def]; norm_num
  obtain ⟨h1, h2⟩ := closedTrigCurve_optimal kind hdeg 0 Real.pi (by rw [h0, hpi]; norm_num) hm
  exact ⟨hdeg, h0, hpi, by simp [cardioidCurve_def], h1, h2⟩
/-- **Benchmark item 6 (`main.tex:395-398`)**: `torpedoCurve` has trigonometric degree `≤ 4`,
self-intersects at `π / 4` and `3π / 4` (`torpedoCurve 0 = 1`), and generates an optimal
Chebyshev mesh on both its trace and filled hull. -/
theorem isOptimalAdmissibleMesh_torpedo (kind : ChebyshevNodeKind) {m : ℝ} (hm : 1 < m) :
    Complex.IsTrigPolyDegLE 4 torpedoCurve ∧ torpedoCurve (Real.pi / 4) = 0 ∧
    torpedoCurve (3 * Real.pi / 4) = 0 ∧ torpedoCurve 0 = 1 ∧
    torpedoCurve (2 * Real.pi) = torpedoCurve 0 ∧
    IsOptimalAdmissibleMesh (trigCurveImage 0 (2 * Real.pi) torpedoCurve)
      (trigCurveMesh kind 0 (2 * Real.pi) m 4 torpedoCurve) (chebyshevMeshConst m) ∧
    IsOptimalAdmissibleMesh (TauCeti.filledHull (trigCurveImage 0 (2 * Real.pi) torpedoCurve))
      (trigCurveMesh kind 0 (2 * Real.pi) m 4 torpedoCurve) (chebyshevMeshConst m) := by
  have hc1 : Complex.IsTrigPolyDegLE 1 (fun θ : ℝ ↦ (Real.cos θ : ℂ)) :=
    (Complex.isTrigPolyDegLE_cos_sin (le_rfl : 1 ≤ 1) 1 0).congr fun θ ↦ by
      simp [Complex.ofReal_cos]
  have hc2 : Complex.IsTrigPolyDegLE 2 (fun θ : ℝ ↦ (Real.cos (2 * θ) : ℂ)) :=
    Complex.isTrigPolyDegLE_two_cos_two_mul.congr fun θ ↦ by simp [Complex.ofReal_cos]
  have hdeg : Complex.IsTrigPolyDegLE 4 torpedoCurve :=
    (isTrigPolyDegLE_polarCurve (hc1.mul hc2)).congr fun t ↦ by
      rw [torpedoCurve_def, Pi.mul_apply, mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I]
      push_cast; ring
  have hpi4 : torpedoCurve (Real.pi / 4) = 0 := by
    rw [torpedoCurve_def, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]; simp
  have h3pi4 : torpedoCurve (3 * Real.pi / 4) = 0 := by
    rw [torpedoCurve_def, show 2 * (3 * Real.pi / 4) = Real.pi + Real.pi / 2 by ring,
      Real.cos_add_pi_div_two, Real.sin_pi]; simp
  have h0 : torpedoCurve 0 = 1 := by simp [torpedoCurve_def]
  have h2pi : torpedoCurve (2 * Real.pi) = torpedoCurve 0 := by
    rw [h0, torpedoCurve_def, Real.cos_two_pi, show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi
      by ring, Real.cos_add_two_pi, Real.cos_two_pi, show Complex.I * ↑(2 * Real.pi) =
        2 * ↑Real.pi * Complex.I by push_cast; ring, Complex.exp_two_pi_mul_I]; norm_num
  obtain ⟨h1, h2⟩ :=
    closedTrigCurve_optimal kind hdeg 0 (Real.pi / 4) (by rw [h0, hpi4]; norm_num) hm
  exact ⟨hdeg, hpi4, h3pi4, h0, h2pi, h1, h2⟩

/-! ### 6. Negative Boundary Witnesses -/

/-- Negative witness (`z₀ = z₁` degenerate segment): `segmentArc kind z₀ z₀` collapses to the
singleton `{z₀}`, fails `IsNonconstantOnInterval`, and `segment ℝ z₀ z₀` fails
`IsPolynomiallyDetermining`. -/
theorem segmentArc_same_not_polynomiallyDetermining (kind : ChebyshevNodeKind) (z₀ : ℂ) :
    (segmentArc kind z₀ z₀).image = {z₀} ∧
    ¬ IsNonconstantOnInterval (segmentArc kind z₀ z₀) ∧
    ¬ IsPolynomiallyDetermining (segment ℝ z₀ z₀) := by
  have himg : (segmentArc kind z₀ z₀).image = {z₀} := by
    rw [(segmentArc_spec kind z₀ z₀).1, segment_same]
  have hnc : ¬ IsNonconstantOnInterval (segmentArc kind z₀ z₀) := by
    rw [isNonconstantOnInterval_def]; rintro ⟨t₁, -, t₂, -, hne⟩; simp [segmentArc_def] at hne
  have hndet : ¬ IsPolynomiallyDetermining (segment ℝ z₀ z₀) := fun hdet ↦
    Polynomial.X_sub_C_ne_zero z₀ <|
      isPolynomiallyDetermining_iff.mp hdet (Polynomial.X - Polynomial.C z₀) fun z hz ↦ by
        rw [segment_same, Set.mem_singleton_iff] at hz; simp [hz]
  exact ⟨himg, hnc, hndet⟩
/-- Negative witness (`q = Polynomial.C c` constant algebraic arc): the trace
`algCurveImage a b (Polynomial.C c)` lies inside `{c}` and fails `IsPolynomiallyDetermining`
for every `a b : ℝ` and `c : ℂ`. -/
theorem algCurveImage_const_not_polynomiallyDetermining (a b : ℝ) (c : ℂ) :
    algCurveImage a b (Polynomial.C c) ⊆ {c} ∧
    ¬ IsPolynomiallyDetermining (algCurveImage a b (Polynomial.C c)) := by
  have hsub : algCurveImage a b (Polynomial.C c) ⊆ {c} := by
    intro z hz; rw [mem_algCurveImage_iff] at hz; rcases hz with ⟨t, -, rfl⟩; simp
  have hndet : ¬ IsPolynomiallyDetermining (algCurveImage a b (Polynomial.C c)) := fun hdet ↦
    Polynomial.X_sub_C_ne_zero c <|
      isPolynomiallyDetermining_iff.mp hdet (Polynomial.X - Polynomial.C c) fun z hz ↦ by
        rw [Set.mem_singleton_iff.mp (hsub hz)]; simp
  exact ⟨hsub, hndet⟩

end Papers.arxiv_2311_06511
end
