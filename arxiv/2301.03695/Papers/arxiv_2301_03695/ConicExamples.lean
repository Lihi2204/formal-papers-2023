module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajeev D. S. Raizada, "A simpler
   explanation of the reflective properties of conic sections, by following light rays along
   local isosceles paths", arXiv:2301.03695 (v2), https://arxiv.org/abs/2301.03695. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2301_03695.IsoscelesReflection
public import Papers.arxiv_2301_03695.EllipseReflection
public import Papers.arxiv_2301_03695.ParabolaReflection
public import Papers.arxiv_2301_03695.HyperbolaReflection

import Mathlib.Geometry.Euclidean.Angle.Unoriented.Affine

/-!
# Concrete Plane Witnesses for Isosceles Reflection and Conic Sections

Provides joint, non-degenerate witnesses in `EuclideanSpace ℝ (Fin 2)` verifying simultaneous
satisfiability of all theorem hypotheses in `Papers.arxiv_2301_03695`:
1. **Non-degenerate isosceles triangle** `A = (-1, 0)`, `B = (1, 0)`, `C = (0, 2)`: satisfies
   `dist A C = dist B C`, `A ≠ B`, `A ≠ C`, `¬ Collinear ℝ {A, B, C}`, orthogonal projection
   symmetry `isosceles_orthog_proj_eq`, and reflected-ray uniqueness
   `isosceles_reflected_ray_along_leg` for `r = B - C`.
2. **Ellipse** `x^2 / 25 + y^2 / 9 = 1` with foci `F₁ = (-4, 0)`, `F₂ = (4, 0)` at `E = (0, 3)`:
   satisfies `dist E F₁ + dist E F₂ = 10`, `u₁ + u₂ ≠ 0`, strict finite-step overshoot for
   `δ = 1` (`10 < dist (E₂ 1) F₁ + dist (E₂ 1) F₂`), and `∠ F₁ E T₁ = ∠ F₂ E T₂`.
3. **Parabola** `y = x^2 / 4` with focus `F = (0, 1)`, directrix `{y = -1}` (`d₀ = (0, -1)`,
   `n = (0, 1)`) at `P = (2, 1)`: satisfies `‖n‖ = 1`, `dist P F = ⟪P - d₀, n⟫ = 2`,
   `⟪F - d₀, n⟫ ≠ 0`, and `∠ (P + n) P T₁ = ∠ F P T₂`.
4. **Hyperbola** `x^2 / 9 - y^2 / 16 = 1` with foci `F₁ = (-5, 0)`, `F₂ = (5, 0)` at
   `H = (5, 16 / 3)`: satisfies `dist H F₁ - dist H F₂ = 6`, `u₁ - u₂ ≠ 0`, and
   `∠ F₁ H T₁ = ∠ (H + (H - F₂)) H T₂`.

## Main declarations

- `Papers.arxiv_2301_03695.isosceles_plane_witness`
- `Papers.arxiv_2301_03695.euclidean_plane_conic_examples`

## Source correspondence

- `raj_conics_v3_Feb2.tex` (`arXiv:2301.03695v2`): Figs. 1–5 (isosceles reflection,
  ellipse, orthogonal projections, parabola, and hyperbola).
-/

public section

open scoped EuclideanGeometry RealInnerProductSpace

namespace Papers.arxiv_2301_03695

section ConcretePlaneExamples

/-- Constructor for points in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def r2Pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

@[simp] private lemma r2Pt_apply_zero (x y : ℝ) : r2Pt x y 0 = x := by
  simp [r2Pt]

@[simp] private lemma r2Pt_apply_one (x y : ℝ) : r2Pt x y 1 = y := by
  simp [r2Pt]

private lemma r2Pt_dist (x₁ y₁ x₂ y₂ : ℝ) :
    dist (r2Pt x₁ y₁) (r2Pt x₂ y₂) = Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq]
  simp [r2Pt, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private lemma r2Pt_inner (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪r2Pt x₁ y₁, r2Pt x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [r2Pt, dotProduct, Fin.sum_univ_two]
  ring

/-- Non-vacuous joint witness for the non-degenerate isosceles reflection theorems
(`isosceles_four_angles_eq`, `isosceles_reflected_ray_along_leg`, `isosceles_orthog_proj_eq`)
on `A = (-1, 0)`, `B = (1, 0)`, `C = (0, 2)` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isosceles_plane_witness :
    let A := r2Pt (-1) 0
    let B := r2Pt 1 0
    let C := r2Pt 0 2
    let r := B - C
    dist A C = dist B C ∧ A ≠ B ∧ A ≠ C ∧
      ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      r ≠ 0 ∧ r ∈ Submodule.span ℝ ({A - C, B - C} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      0 ≤ ⟪r, (A - C) + (B - C)⟫ ∧
      InnerProductGeometry.angle r (B - A) = ∠ (C + (A - B)) C A ∧
      (∃ t : ℝ, 0 < t ∧ r = t • (B - C)) ∧
      ‖(ℝ ∙ (A - C)).starProjection (B - C)‖ =
        ‖(ℝ ∙ (B - C)).starProjection (A - C)‖ := by
  intro A B C r
  have h_iso : dist A C = dist B C := by
    rw [r2Pt_dist, r2Pt_dist]
    norm_num
  have hAB : A ≠ B := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    simp [A, B, r2Pt] at h0
    norm_num at h0
  have hAC : A ≠ C := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
    simp [A, C, r2Pt] at h0
  have hBC : B ≠ C := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
    simp [B, C, r2Pt] at h0
  have h_not_col : ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
    intro hcol
    rw [collinear_iff_exists_forall_eq_smul_vadd] at hcol
    obtain ⟨p₀, v, hv⟩ := hcol
    have hpA := hv A (by simp)
    have hpB := hv B (by simp)
    have hpC := hv C (by simp)
    rcases hpA with ⟨tA, hA⟩
    rcases hpB with ⟨tB, hB⟩
    rcases hpC with ⟨tC, hC⟩
    have hBA : B - A = (tB - tA) • v := by
      rw [hB, hA, vadd_eq_add, vadd_eq_add, add_sub_add_right_eq_sub, ← sub_smul]
    have hCA : C - A = (tC - tA) • v := by
      rw [hC, hA, vadd_eq_add, vadd_eq_add, add_sub_add_right_eq_sub, ← sub_smul]
    have hv0 : v 1 = 0 := by
      have h_eq := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hBA
      have h_lhs : (B - A) 1 = 0 := by simp [A, B]
      have htne : tB - tA ≠ 0 := by
        intro ht0
        apply hAB
        have ht_eq : tB = tA := sub_eq_zero.mp ht0
        rw [hA, hB, ht_eq]
      rw [h_lhs, PiLp.smul_apply, smul_eq_mul] at h_eq
      exact (mul_eq_zero.mp h_eq.symm).resolve_left htne
    have hCA1 : (C - A) 1 = 2 := by
      simp [A, C]
    have hCA_rhs := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) hCA
    rw [hCA1, PiLp.smul_apply, smul_eq_mul, hv0, mul_zero] at hCA_rhs
    norm_num at hCA_rhs
  have hr_ne : r ≠ 0 := sub_ne_zero.mpr hBC
  have hr_span : r ∈ Submodule.span ℝ ({A - C, B - C} : Set (EuclideanSpace ℝ (Fin 2))) :=
    Submodule.subset_span (by simp [r])
  have hr_side : 0 ≤ ⟪r, (A - C) + (B - C)⟫ := by
    have hr_vec : r = r2Pt 1 (-2) := by
      ext i; fin_cases i <;> simp [r, B, C]
    have hs_vec : (A - C) + (B - C) = r2Pt 0 (-4) := by
      ext i; fin_cases i <;> simp [A, B, C]; norm_num
    rw [hr_vec, hs_vec, r2Pt_inner]
    norm_num
  have hr_law : InnerProductGeometry.angle r (B - A) = ∠ (C + (A - B)) C A := by
    have hfour := isosceles_four_angles_eq h_iso
    have h1 : ∠ (C + (B - A)) C B = InnerProductGeometry.angle r (B - A) := by
      simp only [EuclideanGeometry.angle, r, vsub_eq_sub, add_sub_cancel_left,
        InnerProductGeometry.angle_comm]
    linarith [hfour.1, hfour.2.1, hfour.2.2, h1]
  have h_uniq := isosceles_reflected_ray_along_leg h_iso hAB hAC h_not_col hr_ne hr_span
    hr_side hr_law
  have h_proj := (isosceles_orthog_proj_eq h_iso).2.2
  exact ⟨h_iso, hAB, hAC, h_not_col, hr_ne, hr_span, hr_side, hr_law, h_uniq, h_proj⟩

/-- Non-vacuous joint witness in `EuclideanSpace ℝ (Fin 2)` verifying all hypotheses simultaneously
on concrete non-degenerate conics:
1. **Ellipse** `x^2 / 25 + y^2 / 9 = 1` with foci `F₁ = (-4, 0)`, `F₂ = (4, 0)`, major-axis sum
   `2a = 10`, and point `E = (0, 3)`: satisfies `dist E F₁ + dist E F₂ = 10`, non-collinearity
   `u₁ + u₂ ≠ 0`, strict off-curve finite-`δ` step (`10 < dist (E₂ 1) F₁ + dist (E₂ 1) F₂`), and
   reflective equality `∠ F₁ E T₁ = ∠ F₂ E T₂`.
2. **Parabola** `y = x^2 / 4` with focus `F = (0, 1)`, directrix `{y = -1}` (`d₀ = (0, -1)`,
   `n = (0, 1)`) at `P = (2, 1)`: satisfies `dist P F = ⟪P - d₀, n⟫ = 2`, `‖n‖ = 1`,
   `⟪F - d₀, n⟫ ≠ 0`, and reflective equality `∠ (P + n) P T₁ = ∠ F P T₂`.
3. **Hyperbola** `x^2 / 9 - y^2 / 16 = 1` with foci `F₁ = (-5, 0)`, `F₂ = (5, 0)`, difference
   `2a = 6`, and point `H = (5, 16 / 3)`: satisfies `dist H F₁ - dist H F₂ = 6`, `u₁ - u₂ ≠ 0`,
   and reflective equality `∠ F₁ H T₁ = ∠ (H + (H - F₂)) H T₂`. -/
theorem euclidean_plane_conic_examples :
    let EF₁ := r2Pt (-4) 0
    let EF₂ := r2Pt 4 0
    let E := r2Pt 0 3
    let PF := r2Pt 0 1
    let Pd₀ := r2Pt 0 (-1)
    let Pn := r2Pt 0 1
    let P := r2Pt 2 1
    let HF₁ := r2Pt (-5) 0
    let HF₂ := r2Pt 5 0
    let H := r2Pt 5 (16 / 3)
    (dist E EF₁ + dist E EF₂ = 10 ∧
      unitDir EF₁ E + unitDir EF₂ E ≠ 0 ∧
      10 < dist (ellipseTwoStepEndpoint EF₁ EF₂ E 1) EF₁ +
        dist (ellipseTwoStepEndpoint EF₁ EF₂ E 1) EF₂ ∧
      ∠ EF₁ E (E - (unitDir EF₁ E - unitDir EF₂ E)) =
        ∠ EF₂ E (E + (unitDir EF₁ E - unitDir EF₂ E))) ∧
    (‖Pn‖ = 1 ∧ dist P PF = ⟪P - Pd₀, Pn⟫ ∧ ⟪PF - Pd₀, Pn⟫ ≠ 0 ∧
      ∠ (P + Pn) P (P - (-Pn - unitDir PF P)) =
        ∠ PF P (P + (-Pn - unitDir PF P))) ∧
    (dist H HF₁ - dist H HF₂ = 6 ∧
      unitDir HF₁ H - unitDir HF₂ H ≠ 0 ∧
      ∠ HF₁ H (H - (unitDir HF₁ H + unitDir HF₂ H)) =
        ∠ (H + (H - HF₂)) H (H + (unitDir HF₁ H + unitDir HF₂ H))) := by
  intro EF₁ EF₂ E PF Pd₀ Pn P HF₁ HF₂ H
  have hEF₁_ne : E ≠ EF₁ := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
    simp [E, EF₁] at h0
  have hEF₂_ne : E ≠ EF₂ := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
    simp [E, EF₂] at h0
  have hdE₁ : dist E EF₁ = 5 := by
    rw [r2Pt_dist, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have hdE₂ : dist E EF₂ = 5 := by
    rw [r2Pt_dist, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have h_ellipse_on : dist E EF₁ + dist E EF₂ = 10 := by linarith
  have h_ellipse_nondeg : unitDir EF₁ E + unitDir EF₂ E ≠ 0 := by
    intro h0
    have h_val := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h0
    have hn1 : ‖E - EF₁‖ = 5 := by simpa only [dist_eq_norm] using hdE₁
    have hn2 : ‖E - EF₂‖ = 5 := by simpa only [dist_eq_norm] using hdE₂
    rw [PiLp.zero_apply, PiLp.add_apply, unitDir_def, unitDir_def, PiLp.smul_apply,
      PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hn1, hn2] at h_val
    simp only [PiLp.sub_apply, E, EF₁, EF₂, r2Pt_apply_one, sub_zero] at h_val
    norm_num at h_val
  have h_ellipse_off :
      10 < dist (ellipseTwoStepEndpoint EF₁ EF₂ E 1) EF₁ +
        dist (ellipseTwoStepEndpoint EF₁ EF₂ E 1) EF₂ := by
    have hn1 : ‖E - EF₁‖ = 5 := by simpa only [dist_eq_norm] using hdE₁
    have hn2 : ‖E - EF₂‖ = 5 := by simpa only [dist_eq_norm] using hdE₂
    have h_step : ellipseTwoStepEndpoint EF₁ EF₂ E 1 = r2Pt (8 / 5) 3 := by
      ext i
      fin_cases i
      · simp only [ellipseTwoStepEndpoint_def, one_smul, PiLp.add_apply, PiLp.sub_apply,
          unitDir_def, PiLp.smul_apply, smul_eq_mul, hn1, hn2, E, EF₁, EF₂]
        norm_num
      · simp only [ellipseTwoStepEndpoint_def, one_smul, PiLp.add_apply, PiLp.sub_apply,
          unitDir_def, PiLp.smul_apply, smul_eq_mul, hn1, hn2, E, EF₁, EF₂]
        norm_num
    rw [h_step, r2Pt_dist, r2Pt_dist]
    have h1 : (31 : ℝ) / 5 < Real.sqrt ((8 / 5 - (-4)) ^ 2 + (3 - 0) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    have h2 : (19 : ℝ) / 5 < Real.sqrt ((8 / 5 - 4) ^ 2 + (3 - 0) ^ 2) := by
      rw [Real.lt_sqrt (by norm_num)]
      norm_num
    linarith
  have h_ellipse_ref := (ellipse_reflective_property hEF₁_ne hEF₂_ne).2.2.2
  have hPn_norm : ‖Pn‖ = 1 := by
    have hd : dist Pn (r2Pt 0 0) = 1 := by
      rw [r2Pt_dist, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
      norm_num
    simpa only [dist_eq_norm, show r2Pt 0 0 = (0 : EuclideanSpace ℝ (Fin 2)) by
      ext i; fin_cases i <;> simp [r2Pt], sub_zero] using hd
  have hPF_ne : P ≠ PF := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    simp [P, PF] at h0
  have hdP : dist P PF = 2 := by
    rw [r2Pt_dist, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have h_par_in : ⟪P - Pd₀, Pn⟫ = 2 := by
    have h_sub : P - Pd₀ = r2Pt 2 2 := by
      ext i
      fin_cases i <;> simp [P, Pd₀]; norm_num
    rw [h_sub, r2Pt_inner]
    norm_num
  have h_par_on : dist P PF = ⟪P - Pd₀, Pn⟫ := hdP.trans h_par_in.symm
  have h_par_nondeg : ⟪PF - Pd₀, Pn⟫ ≠ 0 := by
    have h_sub : PF - Pd₀ = r2Pt 0 2 := by
      ext i
      fin_cases i <;> simp [PF, Pd₀]; norm_num
    rw [h_sub, r2Pt_inner]
    norm_num
  have h_par_ref := (parabola_reflective_property hPn_norm hPF_ne).2.2.2
  have hHF₁_ne : H ≠ HF₁ := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h
    simp [H, HF₁] at h0
    norm_num at h0
  have hHF₂_ne : H ≠ HF₂ := by
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 1) h
    simp [H, HF₂] at h0
  have hdH₁ : dist H HF₁ = 34 / 3 := by
    rw [r2Pt_dist, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have hdH₂ : dist H HF₂ = 16 / 3 := by
    rw [r2Pt_dist, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have h_hyp_on : dist H HF₁ - dist H HF₂ = 6 := by linarith
  have h_hyp_nondeg : unitDir HF₁ H - unitDir HF₂ H ≠ 0 := by
    intro h0
    have h_val := congrArg (fun p : EuclideanSpace ℝ (Fin 2) => p 0) h0
    have hn1 : ‖H - HF₁‖ = 34 / 3 := by simpa only [dist_eq_norm] using hdH₁
    have hn2 : ‖H - HF₂‖ = 16 / 3 := by simpa only [dist_eq_norm] using hdH₂
    rw [PiLp.zero_apply, PiLp.sub_apply, unitDir_def, unitDir_def, PiLp.smul_apply,
      PiLp.smul_apply, smul_eq_mul, smul_eq_mul, hn1, hn2] at h_val
    simp only [PiLp.sub_apply, H, HF₁, HF₂, r2Pt_apply_zero] at h_val
    norm_num at h_val
  have h_hyp_ref := (hyperbola_reflective_property hHF₁_ne hHF₂_ne).2.2.2
  exact ⟨⟨h_ellipse_on, h_ellipse_nondeg, h_ellipse_off, h_ellipse_ref⟩,
    ⟨hPn_norm, h_par_on, h_par_nondeg, h_par_ref⟩,
    ⟨h_hyp_on, h_hyp_nondeg, h_hyp_ref⟩⟩

end ConcretePlaneExamples

end Papers.arxiv_2301_03695
