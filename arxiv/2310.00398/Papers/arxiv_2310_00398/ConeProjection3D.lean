module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyubin Park, Jiwoo Choi, Da Hoon Jeong, and
   Jong-Han Kim, "Optimal Impact Angle Guidance via First-Order Optimization under Nonconvex
   Constraints", arXiv:2310.00398 (2023-09-30), https://arxiv.org/abs/2310.00398.
   Original paper copyright (c) 2023 Gyubin Park, Jiwoo Choi, Da Hoon Jeong, and Jong-Han Kim,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00398.AngleProjection

/-!
# Global Optimality, Stagewise ADMM Iteration, and 3D Cross-Product Extension

Completion of Section 3 (`\label{sec:projection}`, `\eqref{eq20}`–`\eqref{eq28}`, and the
three-dimensional cross-product plane extension on line 669) together with the full single-step
ADMM iteration (`\eqref{eq11}`–`\eqref{eq15}`) of Gyubin Park, Jiwoo Choi, Da Hoon Jeong, and
Jong-Han Kim, *"Optimal Impact Angle Guidance via First-Order Optimization under Nonconvex
Constraints"* (`arXiv:2310.00398`, `large-divert.tex`).

## Main declarations

- **Global optimality of `projOrthoPair` (`\eqref{eq20}`, `\eqref{eq22a}`)**:
  - `OptimalGuidance.projOrthoPair_isMin`: for any real inner product space `V`, any query
    `(α, β) : V × V`, and any orthogonal competitor `(zα, zβ) ∈ angleConeEq V (π / 2)`,
    `‖α - (projOrthoPair α β).1‖² + ‖β - (projOrthoPair α β).2‖² ≤ ‖α - zα‖² + ‖β - zβ‖²`.
- **Stagewise ADMM `z₃`-projection and full ADMM iteration (`\eqref{eq11}`–`\eqref{eq15}`)**:
  - `OptimalGuidance.projOrthoPairStagewise`, `OptimalGuidance.projOrthoPairStagewise_isMin`,
    `OptimalGuidance.admmIterStep`, `OptimalGuidance.admmIterStep_subproblems_isMin`,
    `OptimalGuidance.admmIterStep_fixed_point_kkt`: stagewise closed-form solver for the nonconvex
    `z₃`-subproblem `(14)`, complete five-block ADMM step `(11)`–`(15)`, global optimality of each
    subproblem update, and KKT stationarity at fixed points.
- **Three-dimensional cross-product plane extension (`large-divert.tex:669`)**:
  - `OptimalGuidance.crossProduct3`, `OptimalGuidance.crossProduct3_eq_zero_iff_orthComplProj`,
    `OptimalGuidance.projOrthoPair_mem_span`, `OptimalGuidance.inner_projOrthoPair_crossProduct3`,
    `OptimalGuidance.projOrthoPair_fin3_isMin`: Euclidean cross product `α_t × β_t` in
    `EuclideanSpace ℝ (Fin 3)`, proof that `projOrthoPair α β` lies in the plane spanned by
    `(α, β)` with normal `α × β`, and global optimality in `ℝ³`.
- **Constructive counterexamples for Section 3 errata (`\eqref{eq22b}`–`\eqref{eq28}`)**:
  - `OptimalGuidance.exists_projAngleGamma_eq_zero`,
    `OptimalGuidance.exists_arctan_neg_and_maximizes_of_gamma_neg`,
    `OptimalGuidance.exists_wide_eq22b_ne_eq28`.

## Source correspondence

In `large-divert.tex` (`arXiv:2310.00398`):
- `\eqref{eq11}`–`\eqref{eq15}`: `OptimalGuidance.admmIterStep`,
  `OptimalGuidance.admmIterStep_subproblems_isMin`, `OptimalGuidance.admmIterStep_fixed_point_kkt`.
- `\eqref{eq14}`, `\eqref{eq20}`–`\eqref{eq22}`: `OptimalGuidance.projOrthoPair_isMin`,
  `OptimalGuidance.projOrthoPairStagewise`, `OptimalGuidance.projOrthoPairStagewise_isMin`.
- Line 669 (`\alpha_t \times \beta_t` 3D extension): `OptimalGuidance.crossProduct3`,
  `OptimalGuidance.crossProduct3_eq_zero_iff_orthComplProj`,
  `OptimalGuidance.projOrthoPair_mem_span`, `OptimalGuidance.inner_projOrthoPair_crossProduct3`,
  `OptimalGuidance.projOrthoPair_fin3_isMin`.
-/

namespace Papers.arxiv_2310_00398

namespace OptimalGuidance

@[expose] public section

open scoped RealInnerProductSpace Matrix

/-! ### Global Euclidean optimality of `projOrthoPair` (`\eqref{eq20}`, `\eqref{eq22a}`) -/

section GlobalOptimality

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma sq_le_quad_abs_of_abs_le {A B r s : ℝ} (hAB : |A| ≤ B) :
    A ^ 2 ≤ (r - A) ^ 2 + (s - B) ^ 2 + 2 * |r * s| := by
  have hleA : A ≤ B := (le_abs_self A).trans hAB
  have hgeA : -B ≤ A := by linarith [neg_le_abs A]
  rcases le_total 0 r with hr | hr
  · have habs := le_abs_self (r * s)
    have hid : (r - A) ^ 2 + (s - B) ^ 2 + 2 * (r * s) - A ^ 2 =
        (r + s - B) ^ 2 + 2 * (B - A) * r := by ring
    nlinarith [sq_nonneg (r + s - B)]
  · have habs := neg_le_abs (r * s)
    have hid : (r - A) ^ 2 + (s - B) ^ 2 - 2 * (r * s) - A ^ 2 =
        (r - s + B) ^ 2 + 2 * (-A - B) * r := by ring
    nlinarith [sq_nonneg (r - s + B)]

private lemma min_sq_le_quad_abs (A B r s : ℝ) :
    min (A ^ 2) (B ^ 2) ≤ (r - A) ^ 2 + (s - B) ^ 2 + 2 * |r * s| := by
  rcases le_total (A ^ 2) (B ^ 2) with hAB | hBA
  · rw [min_eq_left hAB]
    have habs : |A| ≤ |B| := sq_le_sq.mp hAB
    rcases le_total 0 B with hB | hB
    · exact sq_le_quad_abs_of_abs_le (by rwa [abs_of_nonneg hB] at habs)
    · have habs' : |-A| ≤ -B := by rw [abs_neg]; rwa [abs_of_nonpos hB] at habs
      have hquad := sq_le_quad_abs_of_abs_le (r := -r) (s := -s) habs'
      have hsym : (-r - -A) ^ 2 + (-s - -B) ^ 2 + 2 * |-r * -s| =
          (r - A) ^ 2 + (s - B) ^ 2 + 2 * |r * s| := by
        rw [neg_mul_neg]; ring_nf
      linarith
  · rw [min_eq_right hBA]
    have habs : |B| ≤ |A| := sq_le_sq.mp hBA
    have hswapped : B ^ 2 ≤ (s - B) ^ 2 + (r - A) ^ 2 + 2 * |s * r| := by
      rcases le_total 0 A with hA | hA
      · exact sq_le_quad_abs_of_abs_le (by rwa [abs_of_nonneg hA] at habs)
      · have habs' : |-B| ≤ -A := by rw [abs_neg]; rwa [abs_of_nonpos hA] at habs
        have hquad := sq_le_quad_abs_of_abs_le (r := -s) (s := -r) habs'
        have hsym : (-s - -B) ^ 2 + (-r - -A) ^ 2 + 2 * |-s * -r| =
            (s - B) ^ 2 + (r - A) ^ 2 + 2 * |s * r| := by
          rw [neg_mul_neg]; ring_nf
        linarith
    rw [mul_comm s r] at hswapped
    linarith

private lemma inner_orthCompl_unit_eq_zero {e x : V} (he : ‖e‖ = 1) :
    ⟪e, x - ⟪e, x⟫ • e⟫ = 0 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he, one_pow, mul_one,
    sub_self]

private lemma inner_frame_combo {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    (a₁ a₂ b₁ b₂ : ℝ) :
    ⟪a₁ • e₁ + a₂ • e₂, b₁ • e₁ + b₂ • e₂⟫ = a₁ * b₁ + a₂ * b₂ := by
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, h12]
  have h11 : ⟪e₁, e₁⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h22 : ⟪e₂, e₂⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he₂, one_pow]
  rw [inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
    real_inner_smul_right, real_inner_smul_right, h11, h12, h21, h22]
  ring

private lemma inner_smul_eq_zero_left {c : ℝ} {x y : V} (h : ⟪x, y⟫ = 0) : ⟪c • x, y⟫ = 0 := by
  rw [real_inner_smul_left, h, mul_zero]

private lemma inner_smul_eq_zero_right {c : ℝ} {x y : V} (h : ⟪x, y⟫ = 0) : ⟪x, c • y⟫ = 0 := by
  rw [real_inner_smul_right, h, mul_zero]

private lemma inner_orth_frame_left {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (z : V) :
    ⟪e₁, z - (⟪e₁, z⟫ • e₁ + ⟪e₂, z⟫ • e₂)⟫ = 0 := by
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he₁, h12]; ring

private lemma inner_orth_frame_right {e₁ e₂ : V} (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0) (z : V) :
    ⟪e₂, z - (⟪e₁, z⟫ • e₁ + ⟪e₂, z⟫ • e₂)⟫ = 0 := by
  have h21 : ⟪e₂, e₁⟫ = 0 := by rw [real_inner_comm, h12]
  rw [inner_sub_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he₂, h21]; ring

private lemma norm_sq_frame_combo {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (h12 : ⟪e₁, e₂⟫ = 0)
    (a₁ a₂ : ℝ) :
    ‖a₁ • e₁ + a₂ • e₂‖ ^ 2 = a₁ ^ 2 + a₂ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_frame_combo he₁ he₂ h12]; ring

private lemma polar_plane_ortho_bound (na b₁ b₂ x₁ x₂ y₁ y₂ : ℝ) :
    ∃ ψ : ℝ,
      min ((na * Real.cos ψ) ^ 2) ((b₁ * Real.cos ψ + b₂ * Real.sin ψ) ^ 2) +
          na ^ 2 * Real.sin ψ ^ 2 ≤
        (na - x₁) ^ 2 + x₂ ^ 2 + (b₁ - y₁) ^ 2 + (b₂ - y₂) ^ 2 + 2 * |x₁ * y₁ + x₂ * y₂| := by
  let z : ℂ := ⟨x₁, x₂⟩
  refine ⟨z.arg, ?_⟩
  set r := ‖z‖
  set ψ := z.arg
  have hx1 : x₁ = r * Real.cos ψ := (Complex.norm_mul_cos_arg z).symm
  have hx2 : x₂ = r * Real.sin ψ := (Complex.norm_mul_sin_arg z).symm
  set s := y₁ * Real.cos ψ + y₂ * Real.sin ψ
  set t := -y₁ * Real.sin ψ + y₂ * Real.cos ψ
  set A := na * Real.cos ψ
  set B := b₁ * Real.cos ψ + b₂ * Real.sin ψ
  set C := -b₁ * Real.sin ψ + b₂ * Real.cos ψ
  have hcs := Real.cos_sq_add_sin_sq ψ
  have hy1 : y₁ = s * Real.cos ψ - t * Real.sin ψ := by
    dsimp only [s, t]; linear_combination (-y₁) * hcs
  have hy2 : y₂ = s * Real.sin ψ + t * Real.cos ψ := by
    dsimp only [s, t]; linear_combination (-y₂) * hcs
  have hdot : x₁ * y₁ + x₂ * y₂ = r * s := by
    rw [hx1, hx2, hy1, hy2]; linear_combination (r * s) * hcs
  have hquad1 : (na - x₁) ^ 2 + x₂ ^ 2 = (r - A) ^ 2 + na ^ 2 * Real.sin ψ ^ 2 := by
    rw [hx1, hx2]; dsimp only [A]; linear_combination (r ^ 2 - na ^ 2) * hcs
  have hquad2 : (b₁ - y₁) ^ 2 + (b₂ - y₂) ^ 2 = (s - B) ^ 2 + (t - C) ^ 2 := by
    rw [hy1, hy2]; dsimp only [B, C]; linear_combination (-b₁ ^ 2 - b₂ ^ 2 + s ^ 2 + t ^ 2) * hcs
  rw [hdot]
  have hmin := min_sq_le_quad_abs A B r s
  have ht_nn : 0 ≤ (t - C) ^ 2 := sq_nonneg _
  dsimp only [A, B] at hmin
  linarith

/-- **Global Euclidean optimality of `projOrthoPair` (`\eqref{eq20}`, `\eqref{eq22a}`)**: for any
real inner product space `V`, any query `(α, β) : V × V`, and any orthogonal competitor
`(zα, zβ) ∈ angleConeEq V (π / 2)`, `projOrthoPair α β` attains the global minimum squared
Euclidean distance `‖α - zα‖² + ‖β - zβ‖²`. -/
theorem projOrthoPair_isMin (α β : V) {zα zβ : V}
    (hz : (zα, zβ) ∈ angleConeEq V (Real.pi / 2)) :
    ‖α - (projOrthoPair α β).1‖ ^ 2 + ‖β - (projOrthoPair α β).2‖ ^ 2 ≤
      ‖α - zα‖ ^ 2 + ‖β - zβ‖ ^ 2 := by
  have horth : ⟪zα, zβ⟫ = 0 := mem_angleConeEq_pi_div_two_iff_inner.mp hz
  by_cases hα : α = 0
  · subst hα
    rw [projOrthoPair_of_left_zero, sub_self, sub_self, norm_zero, zero_pow two_ne_zero, zero_add]
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · set e₁ := ‖α‖⁻¹ • α
    have hnα : 0 < ‖α‖ := norm_pos_iff.mpr hα
    have he₁ : ‖e₁‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnα.le), inv_mul_cancel₀ hnα.ne']
    have hα_eq : α = ‖α‖ • e₁ := by
      dsimp only [e₁]; rw [smul_smul, mul_inv_cancel₀ hnα.ne', one_smul]
    by_cases hbp : EuclideanGeometry.orthComplProj α β = 0
    · set b₁ := ⟪e₁, β⟫
      have hβ_eq : β = b₁ • e₁ := by
        have hproj := EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one he₁ β
        have hbp_eq : EuclideanGeometry.orthComplProj e₁ β = 0 := by
          rw [EuclideanGeometry.orthComplProj_smul_left (inv_ne_zero hnα.ne') α, hbp]
        rw [hbp_eq, add_zero] at hproj
        exact hproj.symm
      have hb₁_sq : b₁ ^ 2 = ‖β‖ ^ 2 := by
        have hnsq := EuclideanGeometry.norm_sq_eq_inner_sq_add_norm_orthComplProj_sq he₁ β
        rw [EuclideanGeometry.orthComplProj_smul_left (inv_ne_zero hnα.ne') α, hbp, norm_zero]
          at hnsq
        dsimp only [b₁]
        linarith
      have hmin_lhs : ‖α - (projOrthoPair α β).1‖ ^ 2 + ‖β - (projOrthoPair α β).2‖ ^ 2 =
          min (‖α‖ ^ 2) (b₁ ^ 2) := by
        rw [projOrthoPair_of_collinear hα hbp, hb₁_sq]
        split_ifs with hle
        · have hsq : ‖α‖ ^ 2 ≤ ‖β‖ ^ 2 := sq_le_sq₀ (norm_nonneg α) (norm_nonneg β) |>.mpr hle
          rw [min_eq_left hsq, sub_zero, sub_self, norm_zero, zero_pow two_ne_zero, add_zero]
        · push Not at hle
          have hsq : ‖β‖ ^ 2 ≤ ‖α‖ ^ 2 := sq_le_sq₀ (norm_nonneg β) (norm_nonneg α) |>.mpr hle.le
          rw [min_eq_right hsq, sub_self, sub_zero, norm_zero, zero_pow two_ne_zero, zero_add]
      set x₁ := ⟪e₁, zα⟫
      set y₁ := ⟪e₁, zβ⟫
      set rα := zα - x₁ • e₁
      set rβ := zβ - y₁ • e₁
      have herα : ⟪e₁, rα⟫ = 0 := inner_orthCompl_unit_eq_zero he₁
      have herβ : ⟪e₁, rβ⟫ = 0 := inner_orthCompl_unit_eq_zero he₁
      have hdecomp1 : ‖α - zα‖ ^ 2 = (‖α‖ - x₁) ^ 2 + ‖rα‖ ^ 2 := by
        have h1 : α - zα = (‖α‖ - x₁) • e₁ - rα := by
          rw [congrArg (· - zα) hα_eq]; dsimp only [rα]; rw [sub_smul]; abel
        have horth1 : ⟪(‖α‖ - x₁) • e₁, rα⟫ = 0 := inner_smul_eq_zero_left herα
        rw [h1, norm_sub_sq_real, horth1, mul_zero, sub_zero, norm_smul, Real.norm_eq_abs,
          he₁, mul_one, sq_abs]
      have hdecomp2 : ‖β - zβ‖ ^ 2 = (b₁ - y₁) ^ 2 + ‖rβ‖ ^ 2 := by
        have h2 : β - zβ = (b₁ - y₁) • e₁ - rβ := by
          rw [congrArg (· - zβ) hβ_eq]; dsimp only [rβ]; rw [sub_smul]; abel
        have horth2 : ⟪(b₁ - y₁) • e₁, rβ⟫ = 0 := inner_smul_eq_zero_left herβ
        rw [h2, norm_sub_sq_real, horth2, mul_zero, sub_zero, norm_smul, Real.norm_eq_abs,
          he₁, mul_one, sq_abs]
      have hdot : x₁ * y₁ + ⟪rα, rβ⟫ = 0 := by
        have hzα : zα = x₁ • e₁ + rα := by dsimp only [rα]; abel
        have hzβ : zβ = y₁ • e₁ + rβ := by dsimp only [rβ]; abel
        have horth_xr : ⟪x₁ • e₁, rβ⟫ = 0 := inner_smul_eq_zero_left herβ
        have horth_ry : ⟪rα, y₁ • e₁⟫ = 0 :=
          inner_smul_eq_zero_right (by rw [real_inner_comm, herα])
        have hxe_ye : ⟪x₁ • e₁, y₁ • e₁⟫ = x₁ * y₁ := by
          rw [real_inner_smul_left, real_inner_smul_right,
            real_inner_self_eq_norm_sq e₁, he₁]
          ring
        rw [hzα, hzβ, inner_add_left (x₁ • e₁), inner_add_right (x₁ • e₁),
          inner_add_right rα, hxe_ye, horth_xr, horth_ry] at horth
        linarith
      have habs_le : 2 * |x₁ * y₁| ≤ ‖rα‖ ^ 2 + ‖rβ‖ ^ 2 := by
        have heq : |x₁ * y₁| = |⟪rα, rβ⟫| := by
          rw [show x₁ * y₁ = -⟪rα, rβ⟫ by linarith, abs_neg]
        have hcs : |⟪rα, rβ⟫| ≤ ‖rα‖ * ‖rβ‖ := abs_real_inner_le_norm rα rβ
        nlinarith [sq_nonneg (‖rα‖ - ‖rβ‖)]
      rw [hmin_lhs, hdecomp1, hdecomp2]
      linarith [min_sq_le_quad_abs ‖α‖ b₁ x₁ y₁]
    · set bp := EuclideanGeometry.orthComplProj α β
      set e₂ := ‖bp‖⁻¹ • bp
      set phi := InnerProductGeometry.angle α β
      have hnbp : 0 < ‖bp‖ := norm_pos_iff.mpr hbp
      have he₂ : ‖e₂‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnbp.le), inv_mul_cancel₀ hnbp.ne']
      have h12 : ⟪e₁, e₂⟫ = 0 := by
        dsimp only [e₁, e₂, bp]
        rw [real_inner_smul_left, real_inner_smul_right,
          EuclideanGeometry.inner_orthComplProj_right, mul_zero, mul_zero]
      set b₁ := ⟪e₁, β⟫
      set b₂ := ‖bp‖
      have hβ_eq : β = b₁ • e₁ + b₂ • e₂ := by
        have hproj := EuclideanGeometry.inner_smul_add_orthComplProj_of_norm_eq_one he₁ β
        have hbp_eq : EuclideanGeometry.orthComplProj e₁ β = bp :=
          EuclideanGeometry.orthComplProj_smul_left (inv_ne_zero hnα.ne') α ▸ rfl
        have he₂_smul : b₂ • e₂ = bp := by
          dsimp only [b₂, e₂]; rw [smul_smul, mul_inv_cancel₀ hnbp.ne', one_smul]
        rw [hbp_eq, ← he₂_smul] at hproj
        exact hproj.symm
      have hb1_cos : b₁ = ‖β‖ * Real.cos phi := by
        dsimp only [b₁, e₁, phi]
        rw [real_inner_smul_left, ← InnerProductGeometry.cos_angle_mul_norm_mul_norm]
        field_simp [hnα.ne']
      have hb2_sin : b₂ = ‖β‖ * Real.sin phi := by
        have hnb_sq : ‖β‖ ^ 2 = b₁ ^ 2 + b₂ ^ 2 := by
          have hp := EuclideanGeometry.norm_sq_eq_inner_sq_add_norm_orthComplProj_sq he₁ β
          rwa [EuclideanGeometry.orthComplProj_smul_left (inv_ne_zero hnα.ne') α] at hp
        have hsin_sq : (‖β‖ * Real.sin phi) ^ 2 = b₂ ^ 2 := by
          have hcs := Real.cos_sq_add_sin_sq phi
          calc
            (‖β‖ * Real.sin phi) ^ 2 = ‖β‖ ^ 2 * (1 - Real.cos phi ^ 2) := by
              rw [show 1 - Real.cos phi ^ 2 = Real.sin phi ^ 2 by linarith [hcs]]; ring
            _ = ‖β‖ ^ 2 - (‖β‖ * Real.cos phi) ^ 2 := by ring
            _ = b₂ ^ 2 := by rw [← hb1_cos, hnb_sq]; ring
        exact ((sq_eq_sq₀ (mul_nonneg (norm_nonneg β) (InnerProductGeometry.sin_angle_nonneg α β))
          hnbp.le).mp hsin_sq).symm
      set x₁ := ⟪e₁, zα⟫
      set x₂ := ⟪e₂, zα⟫
      set y₁ := ⟪e₁, zβ⟫
      set y₂ := ⟪e₂, zβ⟫
      set pα := x₁ • e₁ + x₂ • e₂
      set pβ := y₁ • e₁ + y₂ • e₂
      set rα := zα - pα
      set rβ := zβ - pβ
      have herα1 : ⟪e₁, rα⟫ = 0 := inner_orth_frame_left he₁ h12 zα
      have herα2 : ⟪e₂, rα⟫ = 0 := inner_orth_frame_right he₂ h12 zα
      have herβ1 : ⟪e₁, rβ⟫ = 0 := inner_orth_frame_left he₁ h12 zβ
      have herβ2 : ⟪e₂, rβ⟫ = 0 := inner_orth_frame_right he₂ h12 zβ
      have hdecomp1 : ‖α - zα‖ ^ 2 = (‖α‖ - x₁) ^ 2 + x₂ ^ 2 + ‖rα‖ ^ 2 := by
        have h1 : α - zα = ((‖α‖ - x₁) • e₁ + (-x₂) • e₂) - rα := by
          rw [congrArg (· - zα) hα_eq]; dsimp only [rα, pα]; rw [sub_smul, neg_smul]; abel
        have horth1 : ⟪(‖α‖ - x₁) • e₁ + (-x₂) • e₂, rα⟫ = 0 := by
          rw [inner_add_left, inner_smul_eq_zero_left herα1, inner_smul_eq_zero_left herα2,
            add_zero]
        rw [h1, norm_sub_sq_real, horth1, mul_zero, sub_zero,
          norm_sq_frame_combo he₁ he₂ h12]
        ring
      have hdecomp2 : ‖β - zβ‖ ^ 2 = (b₁ - y₁) ^ 2 + (b₂ - y₂) ^ 2 + ‖rβ‖ ^ 2 := by
        have h2 : β - zβ = ((b₁ - y₁) • e₁ + (b₂ - y₂) • e₂) - rβ := by
          rw [congrArg (· - zβ) hβ_eq]; dsimp only [rβ, pβ]; rw [sub_smul, sub_smul]; abel
        have horth2 : ⟪(b₁ - y₁) • e₁ + (b₂ - y₂) • e₂, rβ⟫ = 0 := by
          rw [inner_add_left, inner_smul_eq_zero_left herβ1, inner_smul_eq_zero_left herβ2,
            add_zero]
        rw [h2, norm_sub_sq_real, horth2, mul_zero, sub_zero,
          norm_sq_frame_combo he₁ he₂ h12]
      have hdot : (x₁ * y₁ + x₂ * y₂) + ⟪rα, rβ⟫ = 0 := by
        have hzα : zα = pα + rα := by dsimp only [rα]; abel
        have hzβ : zβ = pβ + rβ := by dsimp only [rβ]; abel
        have hpα_rβ : ⟪pα, rβ⟫ = 0 := by
          dsimp only [pα]
          rw [inner_add_left, inner_smul_eq_zero_left herβ1, inner_smul_eq_zero_left herβ2,
            add_zero]
        have hrα_pβ : ⟪rα, pβ⟫ = 0 := by
          dsimp only [pβ]
          rw [inner_add_right, inner_smul_eq_zero_right (by rw [real_inner_comm, herα1]),
            inner_smul_eq_zero_right (by rw [real_inner_comm, herα2]), add_zero]
        rw [hzα, hzβ, inner_add_left pα rα, inner_add_right pα pβ rβ,
          inner_add_right rα pβ rβ, inner_frame_combo he₁ he₂ h12, hpα_rβ, hrα_pβ] at horth
        linarith
      have habs_le : 2 * |x₁ * y₁ + x₂ * y₂| ≤ ‖rα‖ ^ 2 + ‖rβ‖ ^ 2 := by
        have heq : |x₁ * y₁ + x₂ * y₂| = |⟪rα, rβ⟫| := by
          rw [show x₁ * y₁ + x₂ * y₂ = -⟪rα, rβ⟫ by linarith, abs_neg]
        have hcs : |⟪rα, rβ⟫| ≤ ‖rα‖ * ‖rβ‖ := abs_real_inner_le_norm rα rβ
        nlinarith [sq_nonneg (‖rα‖ - ‖rβ‖)]
      obtain ⟨ψ, hψ⟩ := polar_plane_ortho_bound ‖α‖ b₁ b₂ x₁ x₂ y₁ y₂
      have hnb_sq : ‖β‖ ^ 2 = b₁ ^ 2 + b₂ ^ 2 := by
        have hp := EuclideanGeometry.norm_sq_eq_inner_sq_add_norm_orthComplProj_sq he₁ β
        rwa [EuclideanGeometry.orthComplProj_smul_left (inv_ne_zero hnα.ne') α] at hp
      have hbranch :
          ‖α - (projOrthoPair α β).1‖ ^ 2 + ‖β - (projOrthoPair α β).2‖ ^ 2 ≤
            min ((‖α‖ * Real.cos ψ) ^ 2) ((b₁ * Real.cos ψ + b₂ * Real.sin ψ) ^ 2) +
              ‖α‖ ^ 2 * Real.sin ψ ^ 2 := by
        rcases le_total ((‖α‖ * Real.cos ψ) ^ 2) ((b₁ * Real.cos ψ + b₂ * Real.sin ψ) ^ 2) with
          hleft | hright
        · rw [min_eq_left hleft, projOrthoPair_dist_sq_eq α β]
          have hcos_sq := Real.cos_sq_add_sin_sq ψ
          have hval : (‖α‖ * Real.cos ψ) ^ 2 + ‖α‖ ^ 2 * Real.sin ψ ^ 2 = ‖α‖ ^ 2 := by
            calc
              (‖α‖ * Real.cos ψ) ^ 2 + ‖α‖ ^ 2 * Real.sin ψ ^ 2
                  = ‖α‖ ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) := by ring
              _ = ‖α‖ ^ 2 := by rw [hcos_sq, mul_one]
          have hdisc : (‖β‖ ^ 2 - ‖α‖ ^ 2) ^ 2 ≤
              (‖α‖ ^ 2 - b₁ ^ 2 + b₂ ^ 2) ^ 2 + (-2 * b₁ * b₂) ^ 2 := by
            rw [hnb_sq]
            have hid : (‖α‖ ^ 2 - b₁ ^ 2 + b₂ ^ 2) ^ 2 + (-2 * b₁ * b₂) ^ 2 -
                (b₁ ^ 2 + b₂ ^ 2 - ‖α‖ ^ 2) ^ 2 = 4 * ‖α‖ ^ 2 * b₂ ^ 2 := by ring
            have hnonneg : 0 ≤ 4 * ‖α‖ ^ 2 * b₂ ^ 2 := by positivity
            linarith
          have hsqrt : ‖β‖ ^ 2 - ‖α‖ ^ 2 ≤
              √((‖α‖ ^ 2 - b₁ ^ 2 + b₂ ^ 2) ^ 2 + (-2 * b₁ * b₂) ^ 2) := by
            calc
              ‖β‖ ^ 2 - ‖α‖ ^ 2 ≤ |‖β‖ ^ 2 - ‖α‖ ^ 2| := le_abs_self _
              _ = √((‖β‖ ^ 2 - ‖α‖ ^ 2) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
              _ ≤ √((‖α‖ ^ 2 - b₁ ^ 2 + b₂ ^ 2) ^ 2 + (-2 * b₁ * b₂) ^ 2) :=
                  Real.sqrt_le_sqrt hdisc
          dsimp only [b₁, b₂, e₁, bp] at hsqrt
          linarith
        · rw [min_eq_right hright, projOrthoPair_eq_coneProjPairNarr hα hbp,
            coneProjPairNarr_dist_sq hα hbp]
          have hopt := projAngleObj_projAngleStar_le ‖α‖ ‖β‖ (phi - Real.pi / 2) ψ
          rw [projAngleObj_def ‖α‖ ‖β‖ (phi - Real.pi / 2) ψ] at hopt
          have hB_eq : b₁ * Real.cos ψ + b₂ * Real.sin ψ =
              -‖β‖ * Real.sin (phi - Real.pi / 2 - ψ) := by
            rw [hb1_cos, hb2_sin, show phi - Real.pi / 2 - ψ = (phi - ψ) - Real.pi / 2 by ring,
              Real.sin_sub, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.cos_sub]
            ring
          rw [hB_eq]
          linarith [show (-‖β‖ * Real.sin (phi - Real.pi / 2 - ψ)) ^ 2 =
            ‖β‖ ^ 2 * Real.sin (phi - Real.pi / 2 - ψ) ^ 2 by ring]
      rw [hdecomp1, hdecomp2]
      linarith

end GlobalOptimality

/-! ### Stagewise ADMM `z₃`-projection (`\eqref{eq14}`) and full ADMM step
(`\eqref{eq11}`–`\eqref{eq15}`) -/

section AdmmStep

private lemma mem_admmLiftedFeasibleSet_admmZLift_iff {N : ℕ} (uUb : ℝ)
    (z₁ : Fin N → EuclideanSpace ℝ (Fin 2)) (z₂ : ℝ)
    (z₃ : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    admmZLift z₁ z₂ z₃ ∈ admmLiftedFeasibleSet N uUb ↔
      z₁ ∈ controlBoundSet N uUb ∧ z₂ ∈ terminalVelYNonnegSet ∧ z₃ ∈ orthoPairSet N := by
  simp [admmLiftedFeasibleSet_def, admmZLift_def, and_assoc]

/-- Stagewise closed-form Euclidean projection onto `orthoPairSet N` (`\eqref{eq14}`,
`\eqref{eq20}`–`\eqref{eq28}`). -/
noncomputable def projOrthoPairStagewise {N : ℕ}
    (η : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2)) :=
  (fun t ↦ (projOrthoPair (η.1 t) (η.2 t)).1, fun t ↦ (projOrthoPair (η.1 t) (η.2 t)).2)

theorem projOrthoPairStagewise_mem_orthoPairSet {N : ℕ}
    (η : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    projOrthoPairStagewise η ∈ orthoPairSet N :=
  fun t ↦ projOrthoPair_mem_angleConeEq (η.1 t) (η.2 t)

theorem projOrthoPairStagewise_of_mem_orthoPairSet {N : ℕ}
    {η : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))}
    (hη : η ∈ orthoPairSet N) :
    projOrthoPairStagewise η = η := by
  ext t i <;>
  · have ht := projOrthoPair_of_mem_angleConeEq (hη t)
    simp [projOrthoPairStagewise, ht]

/-- **Global optimality of `projOrthoPairStagewise` for the nonconvex `z₃`-subproblem `(14)`**:
for `0 < ρ` and any `η = G u^{(k+1)} - h + w_3^{(k)}`, `projOrthoPairStagewise η` globally
minimizes `z3SubproblemObj ρ η` over all `z₃`. -/
theorem projOrthoPairStagewise_isMin {N : ℕ} {ρ : ℝ} (hρ : 0 < ρ)
    (η : (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) :
    ∀ z₃', z3SubproblemObj ρ η (projOrthoPairStagewise η) ≤ z3SubproblemObj ρ η z₃' :=
  (isMin_z3Subproblem_iff_stagewise hρ η (projOrthoPairStagewise η)).mpr fun t ↦
    ⟨projOrthoPair_mem_angleConeEq (η.1 t) (η.2 t),
      fun _ _ hz ↦ projOrthoPair_isMin (η.1 t) (η.2 t) hz⟩

/-- Complete single-step ADMM update `(u^{(k+1)}, z₁^{(k+1)}, z₂^{(k+1)}, z₃^{(k+1)}, w^{(k+1)})`
executing equations `\eqref{eq11}`, `\eqref{eq12}`, `\eqref{eq13}`, `\eqref{eq14}`, and
`\eqref{eq15}` from `(z^{(k)}, w^{(k)})`. -/
noncomputable def admmIterStep {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf uUb ρ : ℝ)
    (zPrev wPrev : EuclideanSpace ℝ (AdmmRow N)) :
    (Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2)) × ℝ ×
      ((Fin N → EuclideanSpace ℝ (Fin 2)) × (Fin N → EuclideanSpace ℝ (Fin 2))) ×
      EuclideanSpace ℝ (AdmmRow N) :=
  let uNext := admmUUpdate Δt p₀ v₀ χ₀ ν₀ θf ρ zPrev wPrev
  let z₁Next := projControlBound uUb (uNext + admmBlockCtrl wPrev)
  let z₂Next := projNonnegPart
    (terminalVelYLinOp N Δt uNext - terminalVelYConst v₀ + admmBlockVelY wPrev)
  let z₃Next := projOrthoPairStagewise
    (losStackLinOp N Δt uNext - losStackConst N Δt p₀ v₀ χ₀ ν₀ + admmBlockLos wPrev)
  let zNext := admmZLift z₁Next z₂Next z₃Next
  let wNext := admmWUpdate Δt p₀ v₀ χ₀ ν₀ θf uNext zNext wPrev
  (uNext, z₁Next, z₂Next, z₃Next, wNext)

/-- Every ADMM iterate `admmIterStep` produces a lifted auxiliary variable
`z^{(k+1)} = admmZLift z₁^{(k+1)} z₂^{(k+1)} z₃^{(k+1)}` lying in `admmLiftedFeasibleSet N uUb`
whenever `0 ≤ uUb`. -/
theorem admmIterStep_z_mem_admmLiftedFeasibleSet {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ) {uUb : ℝ} (hu : 0 ≤ uUb) (ρ : ℝ)
    (zPrev wPrev : EuclideanSpace ℝ (AdmmRow N)) :
    let step := admmIterStep Δt p₀ v₀ χ₀ ν₀ θf uUb ρ zPrev wPrev
    admmZLift step.2.1 step.2.2.1 step.2.2.2.1 ∈ admmLiftedFeasibleSet N uUb := by
  intro step
  rw [mem_admmLiftedFeasibleSet_admmZLift_iff]
  exact ⟨projControlBound_mem_controlBoundSet hu _,
    projNonnegPart_mem_terminalVelYNonnegSet _,
    projOrthoPairStagewise_mem_orthoPairSet _⟩

/-- **Global block-wise optimality of `admmIterStep` (`\eqref{eq11}`–`\eqref{eq14}`)**: for
`0 ≤ uUb` and `0 < ρ`, `u^{(k+1)}` globally minimizes the `u`-subproblem objective `(11)` and
`(z₁^{(k+1)}, z₂^{(k+1)}, z₃^{(k+1)})` globally minimizes `guidanceAugLag` jointly in
`(z₁, z₂, z₃)`. -/
theorem admmIterStep_subproblems_isMin {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ) {uUb : ℝ} (hu : 0 ≤ uUb)
    {ρ : ℝ} (hρ : 0 < ρ) (zPrev wPrev : EuclideanSpace ℝ (AdmmRow N)) :
    let step := admmIterStep Δt p₀ v₀ χ₀ ν₀ θf uUb ρ zPrev wPrev
    (∀ u, uSubproblemObj Δt p₀ v₀ χ₀ ν₀ θf ρ zPrev wPrev step.1 ≤
      uSubproblemObj Δt p₀ v₀ χ₀ ν₀ θf ρ zPrev wPrev u) ∧
    (∀ z₁ z₂ z₃, guidanceAugLag Δt p₀ v₀ χ₀ ν₀ θf uUb ρ step.1
        step.2.1 step.2.2.1 step.2.2.2.1 wPrev ≤
      guidanceAugLag Δt p₀ v₀ χ₀ ν₀ θf uUb ρ step.1 z₁ z₂ z₃ wPrev) := by
  intro step
  refine ⟨?_, ?_⟩
  · exact (isMin_uSubproblem_iff_eq_admmUUpdate Δt p₀ v₀ χ₀ ν₀ θf hρ.le zPrev wPrev step.1).mpr rfl
  · intro z₁ z₂ z₃
    rw [guidanceAugLag_eq_sum_subproblems, guidanceAugLag_eq_sum_subproblems]
    have h1 := (isMin_z1Subproblem_iff_eq_projControlBound hu hρ _ step.2.1).mpr rfl z₁
    have h2 := (isMin_z2Subproblem_iff_eq_projNonnegPart hρ _ step.2.2.1).mpr rfl z₂
    have h3 := projOrthoPairStagewise_isMin hρ
      (losStackLinOp N Δt step.1 - losStackConst N Δt p₀ v₀ χ₀ ν₀ + admmBlockLos wPrev) z₃
    exact add_le_add (add_le_add (add_le_add le_rfl h1) h2) h3

/-- **Fixed-point KKT stationarity of `admmIterStep` (`\eqref{eq11}`–`\eqref{eq15}`,
`\eqref{eq30}`)**: if `z^{(k+1)} = z^{(k)}` and `w^{(k+1)} = w^{(k)}` with `0 ≤ uUb` and
`0 < ρ`, then `(u^{(k+1)}, z₁^{(k+1)}, z₂^{(k+1)}, z₃^{(k+1)})` is primal feasible
(`IsFeasibleSplitEq9Weak`), both ADMM residuals `r^{(k+1)}` and `s^{(k+1)}` vanish, and
first-order Lagrangian stationarity `2 u^{(k+1)} + ρ Mᵀ w^{(k+1)} = 0` holds. -/
theorem admmIterStep_fixed_point_kkt {N : ℕ} (Δt : ℝ)
    (p₀ v₀ χ₀ ν₀ : EuclideanSpace ℝ (Fin 2)) (θf : ℝ) {uUb : ℝ} (hu : 0 ≤ uUb)
    {ρ : ℝ} (hρ : 0 < ρ) (zPrev wPrev : EuclideanSpace ℝ (AdmmRow N))
    (hz_fix : let step := admmIterStep Δt p₀ v₀ χ₀ ν₀ θf uUb ρ zPrev wPrev
      admmZLift step.2.1 step.2.2.1 step.2.2.2.1 = zPrev)
    (hw_fix : (admmIterStep Δt p₀ v₀ χ₀ ν₀ θf uUb ρ zPrev wPrev).2.2.2.2 = wPrev) :
    let step := admmIterStep Δt p₀ v₀ χ₀ ν₀ θf uUb ρ zPrev wPrev
    IsFeasibleSplitEq9Weak Δt p₀ v₀ χ₀ ν₀ θf uUb step.1 step.2.1 step.2.2.1 step.2.2.2.1 ∧
      primalResidual Δt p₀ v₀ χ₀ ν₀ θf step.1 zPrev = 0 ∧
      dualResidual Δt θf ρ zPrev zPrev = 0 ∧
      (2 : ℝ) • stackControlLinearEquiv step.1 +
        ρ • WithLp.toLp 2 ((stackedMatrix N Δt θf)ᵀ *ᵥ wPrev.ofLp) = 0 := by
  intro step
  have hpri : primalResidual Δt p₀ v₀ χ₀ ν₀ θf step.1 zPrev = 0 := by
    have hw_eq : wPrev + primalResidual Δt p₀ v₀ χ₀ ν₀ θf step.1 zPrev = wPrev := by
      calc
        wPrev + primalResidual Δt p₀ v₀ χ₀ ν₀ θf step.1 zPrev
            = admmWUpdate Δt p₀ v₀ χ₀ ν₀ θf step.1
                (admmZLift step.2.1 step.2.2.1 step.2.2.2.1) wPrev := by
              rw [hz_fix, admmWUpdate_eq_add_primalResidual]
        _ = step.2.2.2.2 := rfl
        _ = wPrev := hw_fix
    exact add_eq_left.mp hw_eq
  have hdual : dualResidual Δt θf ρ zPrev zPrev = 0 := dualResidual_self Δt θf ρ zPrev
  have hpri_lift :
      primalResidual Δt p₀ v₀ χ₀ ν₀ θf step.1 (admmZLift step.2.1 step.2.2.1 step.2.2.2.1) = 0 := by
    rw [hz_fix]; exact hpri
  obtain ⟨hA, hu1, hv2, hlos⟩ :=
    (primalResidual_admmZLift_eq_zero_iff Δt p₀ v₀ χ₀ ν₀ θf step.1
      step.2.1 step.2.2.1 step.2.2.2.1).mp hpri_lift
  have hmem := admmIterStep_z_mem_admmLiftedFeasibleSet Δt p₀ v₀ χ₀ ν₀ θf hu ρ zPrev wPrev
  rw [mem_admmLiftedFeasibleSet_admmZLift_iff] at hmem
  have hkkt := fixed_point_kkt_of_residuals_eq_zero Δt p₀ v₀ χ₀ ν₀ θf hρ.le zPrev zPrev wPrev
    hpri hdual
  dsimp only at hkkt
  refine ⟨⟨hA, hu1, hmem.1, hv2, hmem.2.1, hlos, hmem.2.2⟩, hpri, hdual, ?_⟩
  rw [hkkt.2.1] at hkkt
  exact hkkt.2.2

end AdmmStep

/-! ### Three-dimensional cross-product plane extension (`large-divert.tex:669`) -/

section CrossProduct3D

/-- Standard Euclidean cross product `a × b` in `EuclideanSpace ℝ (Fin 3)`
(`large-divert.tex:669`). -/
noncomputable def crossProduct3 (a b : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

theorem crossProduct3_def (a b : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3 a b =
      !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := rfl

/-- `crossProduct3 a b` is orthogonal to `a`. -/
theorem inner_left_crossProduct3 (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪a, crossProduct3 a b⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [crossProduct3_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- `crossProduct3 a b` is orthogonal to `b`. -/
theorem inner_right_crossProduct3 (a b : EuclideanSpace ℝ (Fin 3)) :
    ⟪b, crossProduct3 a b⟫ = 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [crossProduct3_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Lagrange's three-dimensional cross-product norm identity
`‖a × b‖² = ‖a‖² ‖b‖² - ⟪a, b⟫²`. -/
theorem norm_sq_crossProduct3 (a b : EuclideanSpace ℝ (Fin 3)) :
    ‖crossProduct3 a b‖ ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
    Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [crossProduct3_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    RCLike.inner_apply, conj_trivial]
  ring

/-- Vanishing of `crossProduct3 a b` characterizes collinearity `a = 0 ∨ orthComplProj a b = 0`. -/
theorem crossProduct3_eq_zero_iff_orthComplProj (a b : EuclideanSpace ℝ (Fin 3)) :
    crossProduct3 a b = 0 ↔ a = 0 ∨ EuclideanGeometry.orthComplProj a b = 0 := by
  rw [← norm_eq_zero, ← sq_eq_zero_iff, norm_sq_crossProduct3]
  by_cases ha : a = 0
  · subst ha; simp
  · have hna_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    have he₁ : ‖‖a‖⁻¹ • a‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hna_pos.le), inv_mul_cancel₀ hna_pos.ne']
    have hpyth := EuclideanGeometry.norm_sq_eq_inner_sq_add_norm_orthComplProj_sq he₁ b
    rw [EuclideanGeometry.orthComplProj_smul_left (inv_ne_zero hna_pos.ne') a,
      real_inner_smul_left] at hpyth
    have hmul : ‖a‖ ^ 2 * ‖EuclideanGeometry.orthComplProj a b‖ ^ 2 =
        ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by
      have hscaled := congrArg (‖a‖ ^ 2 * ·) hpyth
      have hna_ne : ‖a‖ ≠ 0 := hna_pos.ne'
      calc
        ‖a‖ ^ 2 * ‖EuclideanGeometry.orthComplProj a b‖ ^ 2
            = ‖a‖ ^ 2 * (‖b‖ ^ 2 - (‖a‖⁻¹ * ⟪a, b⟫) ^ 2) := by linarith
        _ = ‖a‖ ^ 2 * ‖b‖ ^ 2 - (‖a‖ * ‖a‖⁻¹) ^ 2 * ⟪a, b⟫ ^ 2 := by ring
        _ = ‖a‖ ^ 2 * ‖b‖ ^ 2 - ⟪a, b⟫ ^ 2 := by rw [mul_inv_cancel₀ hna_ne]; ring
    rw [← hmul, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, sq_eq_zero_iff, norm_eq_zero]

/-- In any real inner product space `V`, both components of `projOrthoPair α β` lie in the
subspace `Submodule.span ℝ {α, β}` spanned by `α` and `β`. -/
theorem projOrthoPair_mem_span {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (α β : V) :
    (projOrthoPair α β).1 ∈ Submodule.span ℝ ({α, β} : Set V) ∧
      (projOrthoPair α β).2 ∈ Submodule.span ℝ ({α, β} : Set V) := by
  have hα_mem : α ∈ Submodule.span ℝ ({α, β} : Set V) :=
    Submodule.subset_span (by simp)
  have hβ_mem : β ∈ Submodule.span ℝ ({α, β} : Set V) :=
    Submodule.subset_span (by simp)
  by_cases hα : α = 0
  · subst hα
    rw [projOrthoPair_of_left_zero]
    exact ⟨Submodule.zero_mem _, hβ_mem⟩
  · by_cases hbp : EuclideanGeometry.orthComplProj α β = 0
    · rw [projOrthoPair_of_collinear hα hbp]
      split_ifs
      · exact ⟨Submodule.zero_mem _, hβ_mem⟩
      · exact ⟨hα_mem, Submodule.zero_mem _⟩
    · rw [projOrthoPair_of_noncollinear hα hbp]
      have he₁_mem : ‖α‖⁻¹ • α ∈ Submodule.span ℝ ({α, β} : Set V) :=
        Submodule.smul_mem _ _ hα_mem
      have hbp_mem : EuclideanGeometry.orthComplProj α β ∈ Submodule.span ℝ ({α, β} : Set V) := by
        rw [EuclideanGeometry.orthComplProj_apply]
        exact Submodule.sub_mem _ hβ_mem (Submodule.smul_mem _ _ hα_mem)
      have he₂_mem : ‖EuclideanGeometry.orthComplProj α β‖⁻¹ •
          EuclideanGeometry.orthComplProj α β ∈ Submodule.span ℝ ({α, β} : Set V) :=
        Submodule.smul_mem _ _ hbp_mem
      dsimp only
      refine ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he₁_mem)
          (Submodule.smul_mem _ _ he₂_mem)),
        Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ he₁_mem)
          (Submodule.smul_mem _ _ he₂_mem))⟩

/-- **Three-dimensional plane membership (`large-divert.tex:669`)**: for any
`α, β : EuclideanSpace ℝ (Fin 3)`, both projected vectors `z_α` and `z_β` of `projOrthoPair α β`
are orthogonal to the cross-product plane normal `α × β`. -/
theorem inner_projOrthoPair_crossProduct3 (α β : EuclideanSpace ℝ (Fin 3)) :
    ⟪(projOrthoPair α β).1, crossProduct3 α β⟫ = 0 ∧
      ⟪(projOrthoPair α β).2, crossProduct3 α β⟫ = 0 := by
  have horth_span : ∀ x ∈ Submodule.span ℝ ({α, β} : Set (EuclideanSpace ℝ (Fin 3))),
      ⟪x, crossProduct3 α β⟫ = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with hy | hy
      · rw [hy]; exact inner_left_crossProduct3 α β
      · rw [hy]; exact inner_right_crossProduct3 α β
    | zero => exact inner_zero_left _
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul c u _ hu => rw [real_inner_smul_left, hu, mul_zero]
  obtain ⟨h1, h2⟩ := projOrthoPair_mem_span α β
  exact ⟨horth_span _ h1, horth_span _ h2⟩

/-- **Three-dimensional global optimality (`large-divert.tex:669`)**: in `EuclideanSpace ℝ (Fin 3)`,
`projOrthoPair α β` lies in the plane with normal `α × β` and globally minimizes
`‖α - zα‖² + ‖β - zβ‖²` over all orthogonal pairs `(zα, zβ) ∈ angleConeEq ℝ³ (π / 2)`. -/
theorem projOrthoPair_fin3_isMin (α β : EuclideanSpace ℝ (Fin 3))
    {zα zβ : EuclideanSpace ℝ (Fin 3)}
    (hz : (zα, zβ) ∈ angleConeEq (EuclideanSpace ℝ (Fin 3)) (Real.pi / 2)) :
    ‖α - (projOrthoPair α β).1‖ ^ 2 + ‖β - (projOrthoPair α β).2‖ ^ 2 ≤
      ‖α - zα‖ ^ 2 + ‖β - zβ‖ ^ 2 :=
  projOrthoPair_isMin α β hz

end CrossProduct3D

/-! ### Constructive counterexamples for Section 3 errata (`\eqref{eq22b}`–`\eqref{eq28}`) -/

section Section3Errata

/-- **Erratum witness (zero-denominator `γ = 0` in `\eqref{eq23}`)**: there exist `0 < na`,
`0 < nb`, and `η ∈ (0, π / 2)` such that `projAngleGamma na nb η = 0`. -/
theorem exists_projAngleGamma_eq_zero :
    ∃ (na nb eta : ℝ), 0 < na ∧ 0 < nb ∧ eta ∈ Set.Ioo 0 (Real.pi / 2) ∧
      projAngleGamma na nb eta = 0 := by
  refine ⟨1, Real.sqrt 2, Real.pi / 3, zero_lt_one, Real.sqrt_pos.mpr zero_lt_two,
    ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
  rw [projAngleGamma_def, Real.sq_sqrt zero_le_two,
    show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
    Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

/-- **Erratum witness (negative `γ < 0 < δ` in `\eqref{eq23}`–`\eqref{eq25}`)**: for
`α = !₂[1, 0]`, `β = !₂[-√3, 1]`, and `θ = π / 2`, we have `ϕ = 5π / 6 ∈ (θ, π)` and
`η = ϕ - θ = π / 3 ∈ (0, π / 2)`, yet `γ = -1 < 0` and `δ = 2√3 > 0`, so the principal-branch
formula `ψ_prin = arctan(δ / γ) / 2` is strictly negative (`∉ [0, η]`) and yields a strictly
larger objective value `g(ψ_prin) > g(projAngleStar ‖α‖ ‖β‖ η)`. -/
theorem exists_arctan_neg_and_maximizes_of_gamma_neg :
    let α : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let β : EuclideanSpace ℝ (Fin 2) := !₂[-Real.sqrt 3, 1]
    let eta : ℝ := InnerProductGeometry.angle α β - Real.pi / 2
    let γ : ℝ := projAngleGamma ‖α‖ ‖β‖ eta
    let δ : ℝ := projAngleDelta ‖β‖ eta
    let ψPrin : ℝ := Real.arctan (δ / γ) / 2
    eta = Real.pi / 3 ∧ γ = -1 ∧ δ = 2 * Real.sqrt 3 ∧ ψPrin < 0 ∧
      projAngleObj ‖α‖ ‖β‖ eta (projAngleStar ‖α‖ ‖β‖ eta) <
        projAngleObj ‖α‖ ‖β‖ eta ψPrin := by
  intro α β eta γ δ ψPrin
  have hnα : ‖α‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg α) zero_le_one, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp [α]
  have hnb : ‖β‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg β) zero_le_two, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [β, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hinner : ⟪α, β⟫ = -Real.sqrt 3 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [α, β]
  have hphi : InnerProductGeometry.angle α β = 5 * Real.pi / 6 := by
    rw [InnerProductGeometry.angle]
    have hcos : ⟪α, β⟫ / (‖α‖ * ‖β‖) = Real.cos (5 * Real.pi / 6) := by
      rw [hnα, hnb, hinner, show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_six, one_mul, neg_div]
    rw [hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have heta : eta = Real.pi / 3 := by dsimp only [eta]; rw [hphi]; ring
  have hγ : γ = -1 := by
    dsimp only [γ]; rw [hnα, hnb, heta, projAngleGamma_def,
      show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num
  have hδ : δ = 2 * Real.sqrt 3 := by
    dsimp only [δ]; rw [hnb, heta, projAngleDelta_def,
      show 2 * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
    ring
  have hψPrin_eq : ψPrin = Real.arctan (-(2 * Real.sqrt 3)) / 2 := by
    dsimp only [ψPrin]; rw [hγ, hδ]
    congr 1; ring
  have hψPrin_neg : ψPrin < 0 := by
    rw [hψPrin_eq]
    have hneg : -(2 * Real.sqrt 3) < 0 := by
      have : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    have harctan : Real.arctan (-(2 * Real.sqrt 3)) < 0 := Real.arctan_lt_zero.mpr hneg
    linarith
  have harg_eq : 2 * ψPrin = Real.arctan (-(2 * Real.sqrt 3)) := by rw [hψPrin_eq]; ring
  have hden : 1 + (-(2 * Real.sqrt 3)) ^ 2 = 13 := by
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]
  have hsqrt13_pos : 0 < Real.sqrt 13 := Real.sqrt_pos.mpr (by norm_num)
  have hcos_prin : Real.cos (2 * ψPrin) = 1 / Real.sqrt 13 := by
    rw [harg_eq, Real.cos_arctan, hden]
  have hsin_prin : Real.sin (2 * ψPrin) = -(2 * Real.sqrt 3) / Real.sqrt 13 := by
    rw [harg_eq, Real.sin_arctan, hden]
  have hstar_val : projAngleObj ‖α‖ ‖β‖ eta (projAngleStar ‖α‖ ‖β‖ eta) =
      (5 - Real.sqrt 13) / 2 := by
    rw [projAngleObj_projAngleStar_eq]
    dsimp only [γ, δ] at hγ hδ
    rw [hγ, hδ, hnα, hnb]
    congr 1
    linarith [show √((-1) ^ 2 + (2 * √3) ^ 2) = √13 by congr 1; linarith [hden]]
  have hprin_val : projAngleObj ‖α‖ ‖β‖ eta ψPrin = (5 + Real.sqrt 13) / 2 := by
    rw [projAngleObj_eq_half_sub]
    dsimp only [γ, δ] at hγ hδ
    rw [hγ, hδ, hnα, hnb, hcos_prin, hsin_prin]
    have hsq13 : Real.sqrt 13 * Real.sqrt 13 = 13 := Real.mul_self_sqrt (by norm_num)
    have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
    field_simp [hsqrt13_pos.ne']
    nlinarith
  refine ⟨heta, hγ, hδ, hψPrin_neg, ?_⟩
  rw [hstar_val, hprin_val]
  linarith

/-- **Erratum witness (sign of `ϕ - θ` vs `θ - ϕ` for `\mathcal{C}_\mathrm{wide}` between
`\eqref{eq22b}`–`\eqref{eq23}` and `\eqref{eq28}`)**: for `α = !₂[1, 0]`, `β = !₂[1, 1]`, and
`θ = π / 2`, we have `0 < ϕ = π / 4 < θ`, and substituting the minimizer `ψ_neg` obtained from
`\eqref{eq22b}`–`\eqref{eq23}` with `η = ϕ - θ = -π / 4` into `coneProjPairWide` (`\eqref{eq28}`)
yields a strictly larger squared distance than `projOrthoPair α β`. -/
theorem exists_wide_eq22b_ne_eq28 :
    let α : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let β : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let phi : ℝ := InnerProductGeometry.angle α β
    let ψNeg : ℝ := projAngleStar ‖α‖ ‖β‖ (phi - Real.pi / 2)
    let pBad := coneProjPairWide α β (Real.pi / 2) ψNeg
    phi = Real.pi / 4 ∧
      ‖α - (projOrthoPair α β).1‖ ^ 2 + ‖β - (projOrthoPair α β).2‖ ^ 2 <
        ‖α - pBad.1‖ ^ 2 + ‖β - pBad.2‖ ^ 2 := by
  intro α β phi ψNeg pBad
  have hnα : ‖α‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg α) zero_le_one, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp [α]
  have hnb : ‖β‖ = Real.sqrt 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg β) (Real.sqrt_nonneg 2), ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, Fin.sum_univ_two]
    simp only [β, Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    nlinarith [Real.sq_sqrt zero_le_two]
  have hinner : ⟪α, β⟫ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [α, β]
  have hphi : phi = Real.pi / 4 := by
    dsimp only [phi]
    rw [InnerProductGeometry.angle]
    have hcos : ⟪α, β⟫ / (‖α‖ * ‖β‖) = Real.cos (Real.pi / 4) := by
      rw [hnα, hnb, hinner, Real.cos_pi_div_four]
      have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
      field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
      linarith
    rw [hcos, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hα : α ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hnα; norm_num at hnα
  have hbp : EuclideanGeometry.orthComplProj α β ≠ 0 := by
    intro h0
    have hnsq := EuclideanGeometry.norm_sq_eq_inner_sq_add_norm_orthComplProj_sq
      (show ‖‖α‖⁻¹ • α‖ = 1 by rw [norm_smul, hnα]; norm_num) β
    rw [EuclideanGeometry.orthComplProj_smul_left (by rw [hnα]; exact inv_ne_zero one_ne_zero) α,
      h0, norm_zero, hnα, inv_one, one_smul, hinner, hnb, Real.sq_sqrt zero_le_two] at hnsq
    norm_num at hnsq
  have hgood : ‖α - (projOrthoPair α β).1‖ ^ 2 + ‖β - (projOrthoPair α β).2‖ ^ 2 =
      (3 - Real.sqrt 5) / 2 := by
    rw [projOrthoPair_eq_coneProjPairWide hα hbp (by rw [hinner]; exact zero_le_one),
      coneProjPairWide_dist_sq hα hbp,
      projAngleObj_projAngleStar_eq, projAngleGamma_def, projAngleDelta_def]
    dsimp only [phi] at hphi
    rw [hnα, hnb, hphi, Real.sq_sqrt zero_le_two,
      show 2 * (Real.pi / 2 - Real.pi / 4) = Real.pi / 2 by ring,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  have hγ_neg : projAngleGamma ‖α‖ ‖β‖ (phi - Real.pi / 2) = 1 := by
    rw [projAngleGamma_def, hnα, hnb, hphi, Real.sq_sqrt zero_le_two,
      show 2 * (Real.pi / 4 - Real.pi / 2) = -(Real.pi / 2) by ring,
      Real.cos_neg, Real.cos_pi_div_two]
    norm_num
  have hδ_neg : projAngleDelta ‖β‖ (phi - Real.pi / 2) = -2 := by
    rw [projAngleDelta_def, hnb, hphi, Real.sq_sqrt zero_le_two,
      show 2 * (Real.pi / 4 - Real.pi / 2) = -(Real.pi / 2) by ring,
      Real.sin_neg, Real.sin_pi_div_two]
    norm_num
  have hψNeg_val : ψNeg = Real.arctan (-2) / 2 := by
    rw [show ψNeg = projAngleStar ‖α‖ ‖β‖ (phi - Real.pi / 2) from rfl,
      projAngleStar_eq_arctan_div_two (by linarith), hγ_neg, hδ_neg]
    norm_num
  have hbad_dist : ‖α - pBad.1‖ ^ 2 + ‖β - pBad.2‖ ^ 2 =
      projAngleObj ‖α‖ ‖β‖ (Real.pi / 2 - phi) ψNeg :=
    coneProjPairWide_dist_sq hα hbp (Real.pi / 2) ψNeg
  have hγ_pos : projAngleGamma ‖α‖ ‖β‖ (Real.pi / 2 - phi) = 1 := by
    rw [projAngleGamma_def, hnα, hnb, hphi, Real.sq_sqrt zero_le_two,
      show 2 * (Real.pi / 2 - Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    norm_num
  have hδ_pos : projAngleDelta ‖β‖ (Real.pi / 2 - phi) = 2 := by
    rw [projAngleDelta_def, hnb, hphi, Real.sq_sqrt zero_le_two,
      show 2 * (Real.pi / 2 - Real.pi / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    norm_num
  have hsin_neg : Real.sin (2 * ψNeg) < 0 := by
    rw [hψNeg_val, show 2 * (Real.arctan (-2) / 2) = Real.arctan (-2) by ring,
      Real.sin_arctan]
    exact div_neg_of_neg_of_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))
  have hcos_le : Real.cos (2 * ψNeg) ≤ 1 := Real.cos_le_one _
  have hbad_gt : (3 - Real.sqrt 5) / 2 < projAngleObj ‖α‖ ‖β‖ (Real.pi / 2 - phi) ψNeg := by
    rw [projAngleObj_eq_half_sub, hγ_pos, hδ_pos, hnα, hnb, Real.sq_sqrt zero_le_two]
    have hsqrt5 : 2 < Real.sqrt 5 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact ⟨hphi, by linarith⟩

end Section3Errata

end

end OptimalGuidance

end Papers.arxiv_2310_00398
