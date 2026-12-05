module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduardo Paluzo-Hidalgo, Miguel A.
   Gutiérrez-Naranjo, Rocio Gonzalez-Diaz, "Trainable and Explainable Simplicial Map Neural
   Networks", arXiv:2306.00010 (v1), https://arxiv.org/abs/2306.00010, DOI:
   https://doi.org/10.1016/j.ins.2024.120474. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_00010.Counterexamples

import Mathlib.Tactic.FinCases

/-!
# Worked Example 1 and Section 5 Explainability Witnesses

Formalizes Worked Example 1 (`\label{example}`, Section 3, lines 377–410) and the Section 5
explainability distance-vs-contribution witnesses (`\label{sec:Explain}`, lines 707–715) on
the canonical 2D square Delaunay complex `K_ex` and 2D triangle `K_exp`, using standard Lean
axioms.

- `example1_centerOfMass_and_values` and `example1_smnnPhiU_values`: centroid `(3/4, 3/4)`,
  radial sphere projection, barycentric coordinates, `smnnExtFeatureVec`, and `smnnPhiU` values
  at `(0, -3/20)` and `(0, 1/2)`.
- `explainability_equal_distance_unequal_contribution` and
  `explainability_smnnFeatureVec_unequal_contribution`: equal Euclidean distances with distinct
  barycentric weights `1/4 ≠ 1/2` separating `vertexContribution`.

## Source correspondence

- `main.tex` (`arXiv:2306.00010v1`): Worked Example 1
  (`\label{example}`, lines 377–410; `images/example_hand.png`) and Section 5
  (`\label{sec:Explain}`, lines 707–715).
-/

public section

namespace Papers.arxiv_2306_00010

open Finset Set Geometry
open scoped BigOperators

section WorkedExampleAndExplainability

/-- **Worked Example 1 (`\label{example}`, Section 3, lines 377–410;
`images/example_hand.png`)**: verifies the centroid `(3/4, 3/4)`, sphere projection
`sphereProj 1 (0, 1/2) = (0, 1)`, barycentric coordinates for `(0, -3/20)` and `(0, 1/2)`, and
softmax outputs `(1/2, 1/2)`. -/
theorem example1_centerOfMass_and_values :
    let v₁ := pt2 (1 / 2) (1 / 2)
    let v₂ := pt2 (1 / 2) 1
    let v₃ := pt2 1 (1 / 2)
    let v₄ := pt2 1 1
    let V : Finset (Euc 2) := {v₁, v₂, v₃, v₄}
    let tv₁ := pt2 (-1 / 4) (-1 / 4)
    let tv₂ := pt2 (-1 / 4) (1 / 4)
    let tv₃ := pt2 (1 / 4) (-1 / 4)
    let tv₄ := pt2 (1 / 4) (1 / 4)
    centerOfMass V = pt2 (3 / 4) (3 / 4) ∧
    pt2 (3 / 4) (3 / 5) - centerOfMass V = pt2 0 (-3 / 20) ∧
    pt2 (3 / 4) (5 / 4) - centerOfMass V = pt2 0 (1 / 2) ∧
    sphereProj 1 (pt2 0 (1 / 2)) = pt2 0 1 ∧
    (3 / 10 : ℝ) • tv₁ + (1 / 5 : ℝ) • tv₂ + (1 / 2 : ℝ) • tv₃ = pt2 0 (-3 / 20) ∧
    (1 / 3 : ℝ) • pt2 0 1 + (1 / 3 : ℝ) • tv₂ + (1 / 3 : ℝ) • tv₄ = pt2 0 (1 / 2) ∧
    softmax ![1 / 2, 1 / 2] = ![1 / 2, 1 / 2] ∧
    softmax ![1 / 3, 1 / 3] = ![1 / 2, 1/2] := by
  intro v₁ v₂ v₃ v₄ V tv₁ tv₂ tv₃ tv₄
  have h12 : v₁ ≠ v₂ := pt2_ne1 (by norm_num); have h13 : v₁ ≠ v₃ := pt2_ne0 (by norm_num)
  have h14 : v₁ ≠ v₄ := pt2_ne0 (by norm_num); have h23 : v₂ ≠ v₃ := pt2_ne0 (by norm_num)
  have h24 : v₂ ≠ v₄ := pt2_ne0 (by norm_num); have h34 : v₃ ≠ v₄ := pt2_ne1 (by norm_num)
  have hcard : V.card = 4 := by simp [V, h12, h13, h14, h23, h24, h34]
  have hcom : centerOfMass V = pt2 (3 / 4) (3 / 4) := by
    have hsumV : ∑ x ∈ V, x = v₁ + (v₂ + (v₃ + v₄)) := by
      simp only [V]
      rw [Finset.sum_insert (by simp [h12, h13, h14]),
        Finset.sum_insert (by simp [h23, h24]), Finset.sum_insert (by simp [h34]),
        Finset.sum_singleton]
    rw [centerOfMass_def ⟨v₁, by simp [V]⟩, hcard, hsumV]
    ext i; fin_cases i <;> simp [v₁, v₂, v₃, v₄] <;> norm_num
  have hnorm_x2 : ‖pt2 0 (1 / 2)‖ = 1 / 2 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, pt2_apply_zero, pt2_apply_one, Real.norm_eq_abs,
      sq_abs]
    norm_num [show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  refine ⟨hcom, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [hcom]; norm_num
  · ext i; fin_cases i <;> simp [hcom]; norm_num
  · rw [sphereProj_def, hnorm_x2]; ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp [tv₁, tv₂, tv₃] <;> norm_num
  · ext i; fin_cases i <;> simp [tv₂, tv₄] <;> norm_num
  · ext j; fin_cases j <;> simp [softmax_apply, Fin.sum_univ_two, ← two_mul] <;> field_simp
  · ext j; fin_cases j <;> simp [softmax_apply, Fin.sum_univ_two, ← two_mul] <;> field_simp

/-- **Worked Example 1 (`\label{example}`, Section 3, lines 377–410, `smnnExtFeatureVec` and
`smnnPhiU` form)**: verifies that the 2-triangle square Delaunay complex `K_ex` satisfies all
hypotheses of Lemma 1, computes `smnnExtFeatureVec K_ex 1 ω_ex` and
`smnnPhiU K_ex 1 ω_ex M_ex` at `(0, -3/20)` and `(0, 1/2)`. -/
theorem example1_smnnPhiU_values :
    let tv₁ := pt2 (-1 / 4) (-1 / 4)
    let tv₂ := pt2 (-1 / 4) (1 / 4)
    let tv₃ := pt2 (1 / 4) (-1 / 4)
    let tv₄ := pt2 (1 / 4) (1 / 4)
    let ω_ex : Fin 4 → Euc 2 := ![tv₁, tv₂, tv₃, tv₄]
    let M_ex : Matrix (Fin 2) (Fin 4) ℝ := Matrix.of ![![1, 1, 0, 0], ![0, 0, 1, 1]]
    K_ex.faces.Finite ∧
    Convex ℝ K_ex.space ∧
    K_ex.space ∈ nhds (0 : Euc 2) ∧
    K_ex.space ⊆ Metric.ball (0 : Euc 2) 1 ∧
    smnnExtFeatureVec K_ex 1 ω_ex (pt2 0 (-3 / 20)) = ![3 / 10, 1 / 5, 1 / 2, 0] ∧
    smnnPhiU K_ex 1 ω_ex M_ex (pt2 0 (-3 / 20)) = ![1 / 2, 1 / 2] ∧
    smnnExtFeatureVec K_ex 1 ω_ex (pt2 0 (1 / 2)) = ![0, 1 / 3, 0, 1 / 3] ∧
    smnnPhiU K_ex 1 ω_ex M_ex (pt2 0 (1 / 2)) = ![1 / 2, 1 / 2] := by
  intro tv₁ tv₂ tv₃ tv₄ ω_ex M_ex
  have h12 : tv₁ ≠ tv₂ := pt2_ne1 (by norm_num); have h13 : tv₁ ≠ tv₃ := pt2_ne0 (by norm_num)
  have h14 : tv₁ ≠ tv₄ := pt2_ne0 (by norm_num); have h23 : tv₂ ≠ tv₃ := pt2_ne0 (by norm_num)
  have h24 : tv₂ ≠ tv₄ := pt2_ne0 (by norm_num); have h34 : tv₃ ≠ tv₄ := pt2_ne1 (by norm_num)
  have ht₁_face : ({tv₁, tv₂, tv₃} : Finset (Euc 2)) ∈ K_ex.faces :=
    mem_K_ex_faces.mpr ⟨Or.inl Finset.Subset.rfl, Finset.insert_nonempty _ _⟩
  have ht₂_face : ({tv₂, tv₃, tv₄} : Finset (Euc 2)) ∈ K_ex.faces :=
    mem_K_ex_faces.mpr ⟨Or.inr Finset.Subset.rfl, Finset.insert_nonempty _ _⟩
  have hfaces_fin : K_ex.faces.Finite := by
    refine ({tv₁, tv₂, tv₃, tv₄} : Finset (Euc 2)).powerset.finite_toSet.subset ?_
    intro s hs
    rcases mem_K_ex_faces.mp hs with ⟨hs' | hs', _⟩ <;>
      refine Finset.mem_powerset.mpr (hs'.trans fun v hv ↦ ?_) <;>
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hv ⊢; tauto
  have hspace_eq : K_ex.space =
      {x : Euc 2 | -1 / 4 ≤ x 0 ∧ x 0 ≤ 1 / 4 ∧ -1 / 4 ≤ x 1 ∧ x 1 ≤ 1 / 4} := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.mp hx
      obtain ⟨w, hw0, hw1, rfl⟩ := Finset.mem_convexHull'.mp hxs
      have hbnd : ∀ v ∈ s, -1 / 4 ≤ v 0 ∧ v 0 ≤ 1 / 4 ∧ -1 / 4 ≤ v 1 ∧ v 1 ≤ 1 / 4 := by
        intro v hv
        rcases (mem_K_ex_faces.mp hs).1 with hs' | hs' <;>
          · have hv' := hs' hv; simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
            rcases hv' with rfl | rfl | rfl <;> norm_num [pt2_apply_zero, pt2_apply_one]
      have hbox : ∀ f : Euc 2 → ℝ, (∀ v ∈ s, -1 / 4 ≤ f v ∧ f v ≤ 1 / 4) →
          -1 / 4 ≤ ∑ v ∈ s, w v * f v ∧ ∑ v ∈ s, w v * f v ≤ 1 / 4 := fun f hf ↦
        ⟨(by rw [← Finset.sum_mul, hw1, one_mul] : -1 / 4 = ∑ v ∈ s, w v * (-1 / 4)).trans_le
          (Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hf v hv).1 (hw0 v hv)),
         (Finset.sum_le_sum fun v hv ↦ mul_le_mul_of_nonneg_left (hf v hv).2 (hw0 v hv)).trans_eq
          (by rw [← Finset.sum_mul, hw1, one_mul])⟩
      have h0 := hbox (fun v ↦ v 0) fun v hv ↦ ⟨(hbnd v hv).1, (hbnd v hv).2.1⟩
      have h1 := hbox (fun v ↦ v 1) fun v hv ↦ ⟨(hbnd v hv).2.2.1, (hbnd v hv).2.2.2⟩
      simp only [Set.mem_ofPred_eq, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul]
      exact ⟨by linarith [h0.1], by linarith [h0.2], by linarith [h1.1], by linarith [h1.2]⟩
    · rcases hx with ⟨hx0l, hx0u, hx1l, hx1u⟩
      by_cases hsum : x 0 + x 1 ≤ 0
      · refine SimplicialComplex.convexHull_subset_space ht₁_face
          (tri_combo_props h12 h13 h23 (wa := -2 * (x 0 + x 1))
            (wb := 1 / 2 + 2 * x 1) (wc := 1 / 2 + 2 * x 0)
            (by linarith) (by linarith) (by linarith) (by ring) ?_).1
        ext i; fin_cases i <;> simp [tv₁, tv₂, tv₃] <;> ring
      · push Not at hsum
        refine SimplicialComplex.convexHull_subset_space ht₂_face
          (tri_combo_props h23 h24 h34 (wa := 1 / 2 - 2 * x 0)
            (wb := 1 / 2 - 2 * x 1) (wc := 2 * (x 0 + x 1))
            (by linarith) (by linarith) (by linarith) (by ring) ?_).1
        ext i; fin_cases i <;> simp [tv₂, tv₃, tv₄] <;> ring
  have hconv : Convex ℝ K_ex.space := by
    rw [hspace_eq]; intro x hx y hy a b ha hb _
    simp only [Set.mem_ofPred_eq, WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul]
    exact ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2.1, hy.2.1],
      by nlinarith [hx.2.2.1, hy.2.2.1], by nlinarith [hx.2.2.2, hy.2.2.2]⟩
  have hzero : K_ex.space ∈ nhds (0 : Euc 2) := by
    rw [mem_nhds_iff]
    refine ⟨Metric.ball (0 : Euc 2) (1 / 4), fun x hx ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_zero_right] at hx
    have h0 := abs_lt.mp ((PiLp.norm_apply_le x 0).trans_lt hx)
    have h1 := abs_lt.mp ((PiLp.norm_apply_le x 1).trans_lt hx)
    rw [hspace_eq]; exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hball : K_ex.space ⊆ Metric.ball (0 : Euc 2) 1 := fun x hx ↦ by
    rw [hspace_eq] at hx; rw [Metric.mem_ball, dist_zero_right, EuclideanSpace.norm_eq]
    simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two, Fin.isValue]
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2]
  have hx₁_mem : pt2 0 (-3 / 20) ∈ K_ex.space := by
    rw [hspace_eq]; norm_num [pt2_apply_zero, pt2_apply_one]
  have hx₁_feat :
      smnnExtFeatureVec K_ex 1 ω_ex (pt2 0 (-3 / 20)) = ![3 / 10, 1 / 5, 1 / 2, 0] := by
    have hb := baryCoordComplex_tri h12 h13 h23 ht₁_face (x := pt2 0 (-3 / 20))
      (wa := 3 / 10) (wb := 1 / 5) (wc := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by ext i; fin_cases i <;> simp [tv₁, tv₂, tv₃] <;> norm_num)
    ext t
    have hfe : smnnExtFeatureVec K_ex 1 ω_ex (pt2 0 (-3 / 20)) t =
        baryCoordComplex K_ex (pt2 0 (-3 / 20)) (ω_ex t) :=
      congr_fun (extBaryCoord_eq_of_mem_space K_ex 1 hx₁_mem) (ω_ex t)
    rw [hfe]
    fin_cases t <;> [exact hb.1; exact hb.2.1; exact hb.2.2.1;
      exact hb.2.2.2 tv₄ (by simp [h14.symm, h24.symm, h34.symm])]
  have hx₂_not : pt2 0 (1 / 2) ∉ K_ex.space := by
    rw [hspace_eq]; simp; norm_num
  have hp₂_fr : pt2 0 (1 / 4) ∈ frontier K_ex.space := by
    refine ⟨(isClosed_space_of_finite hfaces_fin).closure_eq.symm ▸ ?_, fun hint ↦ ?_⟩
    · rw [hspace_eq]; norm_num [pt2_apply_zero, pt2_apply_one]
    · obtain ⟨ε, hε, hεsub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hint)
      let δ := min (1 / 2) (ε / 2)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (half_pos hε)
      have hq_ball : pt2 0 (1 / 4 + δ) ∈ Metric.ball (pt2 0 (1 / 4)) ε := by
        rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_two, Fin.isValue, WithLp.ofLp_sub, Pi.sub_apply, pt2_apply_zero,
          pt2_apply_one, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, Real.norm_eq_abs, sq_abs, zero_add, Real.sqrt_sq_eq_abs]
        rw [add_sub_cancel_left, abs_of_pos hδ_pos]
        exact (min_le_right _ _).trans_lt (half_lt_self hε)
      have hq_mem := hεsub hq_ball
      rw [hspace_eq] at hq_mem; simp only [Set.mem_ofPred_eq, pt2_apply_one] at hq_mem
      linarith [hq_mem.2.2.2]
  have hgauge2 : gauge K_ex.space (pt2 0 (1 / 2)) = 2 := by
    have hsm : pt2 0 (1 / 2) = (2 : ℝ) • pt2 0 (1 / 4) := by
      ext i; fin_cases i <;> simp; norm_num
    rw [hsm, gauge_smul_of_nonneg (by norm_num),
      (gauge_eq_one_iff_mem_frontier hconv hzero).mpr hp₂_fr, smul_eq_mul, mul_one]
  have hx₂_feat : smnnExtFeatureVec K_ex 1 ω_ex (pt2 0 (1 / 2)) = ![0, 1 / 3, 0, 1 / 3] := by
    have hnorm_x2 : ‖pt2 0 (1 / 2)‖ = 1 / 2 := by
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Fin.isValue, pt2_apply_zero, pt2_apply_one, Real.norm_eq_abs,
        sq_abs]
      norm_num [show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hrad : (gauge K_ex.space (pt2 0 (1 / 2)))⁻¹ • pt2 0 (1 / 2) = pt2 0 (1 / 4) := by
      rw [hgauge2]; ext i; fin_cases i <;> simp; norm_num
    have hlam : extScaleFactor K_ex 1 (pt2 0 (1 / 2)) = 2 / 3 := by
      have hcone := congr_arg (fun z : Euc 2 ↦ z 1)
        (cone_convexCombination_eq hfaces_fin hconv hzero (by norm_num) hball
          (by rw [Metric.mem_closedBall, dist_zero_right, hnorm_x2]; norm_num) hx₂_not)
      have hsp : (sphereProj 1 (pt2 0 (1 / 2))) 1 = 1 := by
        rw [sphereProj_def, hnorm_x2]; simp
      simp only [WithLp.ofLp_add, Pi.add_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
        hgauge2, hsp, pt2_apply_one] at hcone
      linarith
    have hb := baryCoordComplex_tri h23 h24 h34 ht₂_face (x := pt2 0 (1 / 4))
      (wa := 1 / 2) (wb := 0) (wc := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by ext i; fin_cases i <;> simp [tv₂, tv₃, tv₄] <;> norm_num)
    ext t
    have hfe : smnnExtFeatureVec K_ex 1 ω_ex (pt2 0 (1 / 2)) t =
        extScaleFactor K_ex 1 (pt2 0 (1 / 2)) *
          baryCoordComplex K_ex (pt2 0 (1 / 4)) (ω_ex t) := by
      have h := congr_fun (extBaryCoord_eq_of_notMem_space K_ex 1 hx₂_not) (ω_ex t)
      rw [Pi.smul_apply, smul_eq_mul, hrad] at h
      exact h
    rw [hfe, hlam]
    fin_cases t <;> dsimp [ω_ex]
    · rw [hb.2.2.2 tv₁ (by simp [h12, h13, h14]), mul_zero]
    · rw [hb.1]; norm_num
    · rw [hb.2.1, mul_zero]
    · rw [hb.2.2.1]; norm_num
  refine ⟨hfaces_fin, hconv, hzero, hball, hx₁_feat, ?_, hx₂_feat, ?_⟩
  · rw [smnnPhiU_def, hx₁_feat,
      show M_ex.mulVec ![3 / 10, 1 / 5, 1 / 2, 0] = ![1 / 2, 1 / 2] by
        ext j; fin_cases j <;> simp [M_ex, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; norm_num]
    ext j; fin_cases j <;> simp [softmax_apply, Fin.sum_univ_two, ← two_mul] <;> field_simp
  · rw [smnnPhiU_def, hx₂_feat,
      show M_ex.mulVec ![0, 1 / 3, 0, 1 / 3] = ![1 / 3, 1 / 3] by
        ext j; fin_cases j <;> simp [M_ex, Matrix.mulVec, dotProduct, Fin.sum_univ_four]]
    ext j; fin_cases j <;> simp [softmax_apply, Fin.sum_univ_two, ← two_mul] <;> field_simp

/-- **Explainability distance-vs-contribution witness (Section 5,
lines 707–715)**: at $x = (1/2, 1/2)$ in $\{v^0 = (0, 0), v^1 = (1, 0), v^2 = (0, 2)\}$,
`dist x v₀ = dist x v₁` while $b_{v^0}(x) = 1/4$ and $b_{v^1}(x) = 1/2$ separate
`vertexContribution`. -/
theorem explainability_equal_distance_unequal_contribution :
    let v₀ := pt2 0 0
    let v₁ := pt2 1 0
    let v₂ := pt2 0 2
    let x := pt2 (1 / 2) (1 / 2)
    dist x v₀ = dist x v₁ ∧
    (1 / 4 : ℝ) • v₀ + (1 / 2 : ℝ) • v₁ + (1 / 4 : ℝ) • v₂ = x ∧
    ∀ (P : Matrix (Fin 1) (Fin 3) ℝ) (ξ : Fin 3 → ℝ),
      P 0 0 = 1 → P 0 1 = 1 → ξ 0 = 1 / 4 → ξ 1 = 1 / 2 →
      vertexContribution P ξ 0 0 ≠ vertexContribution P ξ 0 1 := by
  intro v₀ v₁ v₂ x
  refine ⟨?_, ?_, ?_⟩
  · simp only [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.isValue,
      WithLp.ofLp_sub, Pi.sub_apply, x, v₀, v₁, pt2_apply_zero, pt2_apply_one]
    norm_num
  · ext i; fin_cases i <;> simp [v₀, v₁, v₂, x]; norm_num
  · intro P ξ hP0 hP1 hξ0 hξ1; simp [vertexContribution_apply, hP0, hP1, hξ0, hξ1]

/-- **Explainability witness via `smnnFeatureVec` (Section 5)**:
on `K_exp := simplexComplex {v₀, v₁, v₂} _`, `dist x v₀ = dist x v₁` yet
`smnnFeatureVec K_exp ω_exp x` weights `1/4 ≠ 1/2` yield distinct `vertexContribution`s. -/
theorem explainability_smnnFeatureVec_unequal_contribution :
    let v₀ := pt2 0 0
    let v₁ := pt2 1 0
    let v₂ := pt2 0 2
    let x := pt2 (1 / 2) (1 / 2)
    let K_exp := simplexComplex {v₀, v₁, v₂}
      (affineIndependent_tri2 (by
        dsimp only [v₀, v₁, v₂]; norm_num [pt2_apply_zero, pt2_apply_one]))
    let ω_exp : Fin 3 → Euc 2 := ![v₀, v₁, v₂]
    dist x v₀ = dist x v₁ ∧
    smnnFeatureVec K_exp ω_exp x 0 = 1 / 4 ∧
    smnnFeatureVec K_exp ω_exp x 1 = 1 / 2 ∧
    ∀ P : Matrix (Fin 1) (Fin 3) ℝ, P 0 0 = 1 → P 0 1 = 1 →
      vertexContribution P (smnnFeatureVec K_exp ω_exp x) 0 0 ≠
      vertexContribution P (smnnFeatureVec K_exp ω_exp x) 0 1 := by
  intro v₀ v₁ v₂ x K_exp ω_exp
  have h01 : v₀ ≠ v₁ := pt2_ne0 (by norm_num)
  have h02 : v₀ ≠ v₂ := pt2_ne1 (by norm_num)
  have h12 : v₁ ≠ v₂ := pt2_ne0 (by norm_num)
  have hface : ({v₀, v₁, v₂} : Finset (Euc 2)) ∈ K_exp.faces :=
    mem_simplexComplex_faces.mpr ⟨Finset.insert_nonempty _ _, Finset.Subset.rfl⟩
  have hb := baryCoordComplex_tri h01 h02 h12 hface (x := x) (wa := 1 / 4) (wb := 1 / 2)
    (wc := 1 / 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by dsimp only [x]; ext i; fin_cases i <;> simp [v₀, v₁, v₂]; norm_num)
  have hf0 : smnnFeatureVec K_exp ω_exp x 0 = 1 / 4 := hb.1
  have hf1 : smnnFeatureVec K_exp ω_exp x 1 = 1 / 2 := hb.2.1
  refine ⟨?_, hf0, hf1, fun P hP0 hP1 ↦ ?_⟩
  · simp only [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.isValue,
      WithLp.ofLp_sub, Pi.sub_apply, x, v₀, v₁, pt2_apply_zero, pt2_apply_one]
    norm_num
  · simp [vertexContribution_apply, hP0, hP1, hf0, hf1]

end WorkedExampleAndExplainability

end Papers.arxiv_2306_00010
