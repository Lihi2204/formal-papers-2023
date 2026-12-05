module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florent Balacheff, Gil Solanes, Kroum
   Tzanev, "Projective transformations of convex bodies and volume product", arXiv:2303.17794,
   https://arxiv.org/abs/2303.17794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Extreme
public import Papers.arxiv_2303_17794.PentagonAnalysis
public import Papers.arxiv_2303_17794.VariationalStudy

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Critical Pentagon Deformation and Main Theorems (`th:pentagons`)

This module combines the analytic pentagon family from Section 4 (`PentagonGeometry`,
`PentagonMoments`, `PentagonCurve`, `PentagonAnalysis`) with the variational Hessian analysis from
Section 2 (`VariationalStudy`) to prove Theorem `\label{th:pentagons}` of
Balacheff–Solanes–Tzanev (`arXiv:2303.17794`):

1. **Continuous $1$-parameter deformation (`criticalPentagon`, `continuousOn_criticalPentagon`)**:
   the family $P_q = P_{q, b(q)}$ ($q \in [-1/\sqrt{2}, 1/\sqrt{2}]$) is continuous in the
   Hausdorff metric on `ConvexBody (EuclideanSpace ℝ (Fin 2))`, consists of axially symmetric
   self-dual ($P_q^\circ = -P_q$) origin-interior convex bodies, and degenerates at
   $q = -1/\sqrt{2}$ to the equilateral triangle $\Delta$ of side length $\sqrt{6}$.
2. **Projective criticality (`criticalPentagon_fderiv_zero`, item `i)`)**: for every
   $q \in [-1/\sqrt{2}, 1/\sqrt{2}]$, $D_{(0,0)} \mathcal{F}_{P_q} = 0$.
3. **Saddle point at $q = 0$ (`criticalPentagon_zero_saddle`, item `ii)`)**: at $q = 0$,
   $\det(\mathrm{Hess}_{(0,0)} \mathcal{F}_{P_0}) = 81 |P_0|^4 s(0, b(0)) < 0$, and the $4 \times 4$
   Hessian matrix $\mathrm{Hess}_{(0,0)} \mathcal{F}_{P_0}$ is non-degenerate and indefinite
   (admitting explicit directions of strictly positive and strictly negative second variation).
4. **Trace inequality near the equilateral triangle (`criticalPentagon_trace_gt_equilateral`,
   item `iii)`)**: at $\Delta = P_{-1/\sqrt{2}}$,
   $\mathrm{tr}[\mathrm{cov}(\Delta)\mathrm{cov}(\Delta^\circ)] = 1/8$, while for $q > -1/\sqrt{2}$
   sufficiently close to $-1/\sqrt{2}$,
   $\mathrm{tr}[\mathrm{cov}(P_q)\mathrm{cov}(P_q^\circ)] > 1/8$.
5. **Headline Theorem `\label{th:pentagons}` (`exists_critical_pentagon_deformation`)** and
   **Section 2/4 determinant coefficient erratum counterexample
   (`pentagonS_paper_hessian_coeff_false`)**.

## Main declarations

- `Papers.«arxiv-2303.17794».criticalPentagon`,
  `Papers.«arxiv-2303.17794».coe_criticalPentagon_of_mem`,
  `Papers.«arxiv-2303.17794».continuousOn_criticalPentagon`,
  `Papers.«arxiv-2303.17794».criticalPentagon_neg_inv_sqrt_two_equilateral`.
- `Papers.«arxiv-2303.17794».criticalPentagon_barycenter_zero`,
  `Papers.«arxiv-2303.17794».criticalPentagon_fderiv_zero`.
- `Papers.«arxiv-2303.17794».covarianceMatrix_criticalPentagon`,
  `Papers.«arxiv-2303.17794».det_shiftedPolarHessianMatrix_criticalPentagon`,
  `Papers.«arxiv-2303.17794».criticalPentagon_zero_saddle`,
  `Papers.«arxiv-2303.17794».pentagonS_paper_hessian_coeff_false`.
- `Papers.«arxiv-2303.17794».criticalPentagon_trace_eq`,
  `Papers.«arxiv-2303.17794».criticalPentagon_trace_equilateral`,
  `Papers.«arxiv-2303.17794».criticalPentagon_trace_gt_equilateral`.
- `Papers.«arxiv-2303.17794».exists_critical_pentagon_deformation`.

## Source correspondence

Source paper: `arXiv:2303.17794`, Section 1 (`\label{th:pentagons}`) and Section 4
(`\label{sec:pent}`).

- `\label{th:pentagons}` (item `i)`): `criticalPentagon_fderiv_zero`,
  `exists_critical_pentagon_deformation`.
- `\label{th:pentagons}` (item `ii)`): `det_shiftedPolarHessianMatrix_criticalPentagon`,
  `criticalPentagon_zero_saddle`, `exists_critical_pentagon_deformation`.
- `\label{th:pentagons}` (item `iii)`, Eq. `\label{trace inequality}`):
  `criticalPentagon_trace_equilateral`, `criticalPentagon_trace_gt_equilateral`,
  `exists_critical_pentagon_deformation`.
-/

@[expose] public section

open Set MeasureTheory
open scoped Pointwise Topology RealInnerProductSpace Matrix

namespace Papers.arxiv_2303_17794

open Convex

/-! ### 1. The $1$-parameter deformation $P_q = P_{q, b(q)}$ and Hausdorff continuity -/

/-- The $1$-parameter family of critical pentagons $P_q = P_{q, b(q)}$ for
$q \in [-1/\sqrt{2}, 1/\sqrt{2}]$, extended by the closed unit ball outside the interval. -/
noncomputable def criticalPentagon (q : ℝ) : ConvexBody (EuclideanSpace ℝ (Fin 2)) :=
  if hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2) then
    criticalPentagonBody q (criticalCurve q) (criticalCurve_pos hq)
  else
    ConvexBody.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 zero_le_one

/-- For $q \in [-1/\sqrt{2}, 1/\sqrt{2}]$, the underlying set of `criticalPentagon q` is
`criticalPentagonSet q (criticalCurve q)`. -/
theorem coe_criticalPentagon_of_mem {q : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) =
      criticalPentagonSet q (criticalCurve q) := by
  simp only [criticalPentagon, hq, ↓reduceDIte]
  rfl

/-- For every $q \in [-1/\sqrt{2}, 1/\sqrt{2}]$, $0 \in \mathrm{int}(P_q)$. -/
theorem zero_mem_interior_criticalPentagon {q : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      interior (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_criticalPentagon_of_mem hq]
  exact zero_mem_interior_criticalPentagonSet (criticalCurve_pos hq)
    (mem_Icc_of_mem_criticalCurve_domain hq)

/-- Axial symmetry of $P_q$ with respect to the $x$-axis for all
$q \in [-1/\sqrt{2}, 1/\sqrt{2}]$. -/
theorem mem_criticalPentagon_reflect {q x y : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    planePt x (-y) ∈ (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) ↔
      planePt x y ∈ (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_criticalPentagon_of_mem hq]
  exact mem_criticalPentagonSet_reflect

/-- Self-duality of $P_q$ (set form): $P_q^\circ = -P_q$ for all
$q \in [-1/\sqrt{2}, 1/\sqrt{2}]$. -/
theorem oneSidedPolar_criticalPentagon {q : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    InnerProductSpace.oneSidedPolar
        (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) =
      -(criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [coe_criticalPentagon_of_mem hq]
  exact oneSidedPolar_criticalPentagonSet (criticalCurve_pos hq)
    (mem_Icc_of_mem_criticalCurve_domain hq)

/-- Self-duality of $P_q$ (convex body form): $P_q^\circ = -P_q$ for all
$q \in [-1/\sqrt{2}, 1/\sqrt{2}]$. -/
theorem polarBody_criticalPentagon {q : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    (criticalPentagon q).polarBody (zero_mem_interior_criticalPentagon hq) =
      -(criticalPentagon q) := by
  apply ConvexBody.ext
  rw [ConvexBody.coe_polarBody, ConvexBody.coe_neg]
  exact oneSidedPolar_criticalPentagon hq

/-- At $q = -1/\sqrt{2}$, $P_{-1/\sqrt{2}}$ degenerates to the equilateral triangle $\Delta$
with vertices $(\sqrt{2}, 0)$ and $(-1/\sqrt{2}, \pm\sqrt{3/2})$ and side length $\sqrt{6}$. -/
theorem criticalPentagon_neg_inv_sqrt_two_equilateral :
    let v₁ := planePt (Real.sqrt 2) 0
    let v₂ := planePt (-1 / Real.sqrt 2) (Real.sqrt (3 / 2))
    let v₃ := planePt (-1 / Real.sqrt 2) (-Real.sqrt (3 / 2))
    (criticalPentagon (-1 / Real.sqrt 2) : Set (EuclideanSpace ℝ (Fin 2))) =
        convexHull ℝ {v₁, v₂, v₃} ∧
      dist v₁ v₂ = Real.sqrt 6 ∧ dist v₁ v₃ = Real.sqrt 6 ∧ dist v₂ v₃ = Real.sqrt 6 := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hq : (-1 / Real.sqrt 2 : ℝ) ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2) :=
    ⟨le_rfl, by rw [neg_div]; linarith [div_pos one_pos h2]⟩
  rw [coe_criticalPentagon_of_mem hq, criticalCurve_neg_inv_sqrt_two]
  exact criticalPentagonSet_equilateral

private lemma mem_extremePoints_convexHull_of_strict_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (v : Fin m → E) (i : Fin m) (w : E)
    (hstrict : ∀ j : Fin m, j ≠ i → ⟪w, v j⟫ < ⟪w, v i⟫) :
    v i ∈ Set.extremePoints ℝ (convexHull ℝ (Set.range v)) := by
  have hle_hull : ∀ p ∈ convexHull ℝ (Set.range v), ⟪w, p⟫ ≤ ⟪w, v i⟫ := by
    have hconv : Convex ℝ {p : E | ⟪w, p⟫ ≤ ⟪w, v i⟫} :=
      (convex_Iic ⟪w, v i⟫).linear_preimage (innerSL ℝ w).toLinearMap
    refine convexHull_min ?_ hconv
    rintro _ ⟨j, rfl⟩
    by_cases hji : j = i
    · subst hji; exact (le_rfl : ⟪w, v j⟫ ≤ ⟪w, v j⟫)
    · exact (hstrict j hji).le
  have hunique : ∀ p ∈ convexHull ℝ (Set.range v), ⟪w, p⟫ = ⟪w, v i⟫ → p = v i := by
    classical
    intro p hp heq
    let s : Finset E := Finset.univ.image v
    have hp' : p ∈ convexHull ℝ (s : Set E) := by
      simpa [s, Finset.coe_image, Finset.coe_univ, Set.image_univ] using hp
    rw [Finset.convexHull_eq] at hp'
    obtain ⟨c, hc0, hcsum, rfl⟩ := hp'
    have hle_s : ∀ y ∈ s, ⟪w, y⟫ ≤ ⟪w, v i⟫ := by
      rintro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      by_cases hji : j = i
      · subst hji; exact (le_rfl : ⟪w, v j⟫ ≤ ⟪w, v j⟫)
      · exact (hstrict j hji).le
    have hsum_zero : ∑ y ∈ s, c y * (⟪w, v i⟫ - ⟪w, y⟫) = 0 := by
      have h1 : ⟪w, s.centerMass c id⟫ = ∑ y ∈ s, c y * ⟪w, y⟫ := by
        rw [Finset.centerMass_eq_of_sum_1 s id hcsum, inner_sum]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [inner_smul_right, id_eq]
      have h2 : ∑ y ∈ s, c y * ⟪w, v i⟫ = ⟪w, v i⟫ := by
        rw [← Finset.sum_mul, hcsum, one_mul]
      calc ∑ y ∈ s, c y * (⟪w, v i⟫ - ⟪w, y⟫)
          = (∑ y ∈ s, c y * ⟪w, v i⟫) - ∑ y ∈ s, c y * ⟪w, y⟫ := by
              simp only [mul_sub, Finset.sum_sub_distrib]
        _ = ⟪w, v i⟫ - ⟪w, s.centerMass c id⟫ := by rw [h1, h2]
        _ = 0 := sub_eq_zero.mpr heq.symm
    have hterm_nonneg : ∀ y ∈ s, 0 ≤ c y * (⟪w, v i⟫ - ⟪w, y⟫) := fun y hy ↦
      mul_nonneg (hc0 y hy) (sub_nonneg.mpr (hle_s y hy))
    have hczero : ∀ y ∈ s, y ≠ v i → c y = 0 := by
      intro y hy hyi
      have hprod := (Finset.sum_eq_zero_iff_of_nonneg hterm_nonneg).mp hsum_zero y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      have hji : j ≠ i := fun h ↦ hyi (congrArg v h)
      have hpos : 0 < ⟪w, v i⟫ - ⟪w, v j⟫ := sub_pos.mpr (hstrict j hji)
      exact (mul_eq_zero.mp hprod).resolve_right hpos.ne'
    have hvi_mem : v i ∈ s := Finset.mem_image_of_mem v (Finset.mem_univ i)
    have hci : c (v i) = 1 := by
      rw [← hcsum, Finset.sum_eq_single (v i) (fun y hy hyi ↦ hczero y hy hyi)
        (fun h ↦ absurd hvi_mem h)]
    rw [Finset.centerMass_eq_of_sum_1 s id hcsum,
      Finset.sum_eq_single (v i) (fun y hy hyi ↦ by rw [hczero y hy hyi, zero_smul])
        (fun h ↦ absurd hvi_mem h),
      hci, one_smul, id_eq]
  rw [mem_extremePoints]
  refine ⟨subset_convexHull ℝ _ ⟨i, rfl⟩, fun x₁ hx₁ x₂ hx₂ hmem ↦ ?_⟩
  rcases hmem with ⟨a, b, ha, hb, hab, hx⟩
  have h1 := hle_hull x₁ hx₁
  have h2 := hle_hull x₂ hx₂
  have hlin : a * ⟪w, x₁⟫ + b * ⟪w, x₂⟫ = ⟪w, v i⟫ := by
    rw [← hx, inner_add_right, inner_smul_right, inner_smul_right]
  have hsum_d : a * (⟪w, v i⟫ - ⟪w, x₁⟫) + b * (⟪w, v i⟫ - ⟪w, x₂⟫) = 0 := by
    linear_combination -hlin + ⟪w, v i⟫ * hab
  have ha_nonneg : 0 ≤ a * (⟪w, v i⟫ - ⟪w, x₁⟫) := mul_nonneg ha.le (sub_nonneg.mpr h1)
  have hb_nonneg : 0 ≤ b * (⟪w, v i⟫ - ⟪w, x₂⟫) := mul_nonneg hb.le (sub_nonneg.mpr h2)
  have heq1 : ⟪w, x₁⟫ = ⟪w, v i⟫ := by
    have ha0 : a * (⟪w, v i⟫ - ⟪w, x₁⟫) = 0 := by linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp ha0).resolve_left ha.ne')).symm
  have heq2 : ⟪w, x₂⟫ = ⟪w, v i⟫ := by
    have hb0 : b * (⟪w, v i⟫ - ⟪w, x₂⟫) = 0 := by linarith
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hb0).resolve_left hb.ne')).symm
  exact ⟨hunique x₁ hx₁ heq1, hunique x₂ hx₂ heq2⟩

/-- For every $q \in [-1/\sqrt{2}, 1/\sqrt{2}]$, $P_q$ is the convex hull of its five vertices
`pentagonVerts q (criticalCurve q)`, and on the open interval $(-1/\sqrt{2}, 1/\sqrt{2})$ these
five vertices are pairwise distinct and coincide with the extreme points of $P_q$ (so $P_q$ is a
non-degenerate convex pentagon). -/
theorem criticalPentagon_pentagon_vertices {q : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) =
        convexHull ℝ (Set.range (pentagonVerts q (criticalCurve q))) ∧
      (q ∈ Ioo (-1 / Real.sqrt 2) (1 / Real.sqrt 2) →
        Function.Injective (pentagonVerts q (criticalCurve q)) ∧
        Set.extremePoints ℝ (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) =
          Set.range (pentagonVerts q (criticalCurve q))) := by
  refine ⟨by rw [coe_criticalPentagon_of_mem hq, criticalPentagonSet_def], fun hq_oo ↦ ?_⟩
  set b := criticalCurve q
  have hb_pos : 0 < b := criticalCurve_pos hq
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hq_lo_mem : (-1 / Real.sqrt 2 : ℝ) ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2) :=
    ⟨le_rfl, by rw [neg_div]; linarith [div_pos one_pos h2]⟩
  have hq_hi_mem : (1 / Real.sqrt 2 : ℝ) ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2) :=
    ⟨by rw [neg_div]; linarith [div_pos one_pos h2], le_rfl⟩
  have hb_lt : b < Real.sqrt 2 := by
    rw [← criticalCurve_neg_inv_sqrt_two]
    exact strictAntiOn_criticalCurve hq_lo_mem hq hq_oo.1
  have hb_gt : 1 / Real.sqrt 2 < b := by
    rw [← criticalCurve_inv_sqrt_two]
    exact strictAntiOn_criticalCurve hq hq_hi_mem hq_oo.2
  have hqb : q < b := hq_oo.2.trans hb_gt
  have hbq_gt : -b⁻¹ < q := by
    have hinv : (Real.sqrt 2)⁻¹ < b⁻¹ := (inv_lt_inv₀ h2 hb_pos).mpr hb_lt
    have hneg : -b⁻¹ < -1 / Real.sqrt 2 := by
      rw [show (-1 / Real.sqrt 2 : ℝ) = -(Real.sqrt 2)⁻¹ by ring]; linarith
    exact hneg.trans hq_oo.1
  have h1bq : 0 < 1 + b * q := by
    have h := mul_lt_mul_of_pos_left hbq_gt hb_pos
    rw [mul_neg, mul_inv_cancel₀ hb_pos.ne'] at h; linarith
  have hr_pos : 0 < pentagonR q := pentagonR_pos q
  have hc_pos : 0 < pentagonC q b := div_pos h1bq hr_pos
  have hrc : pentagonR q * pentagonC q b = 1 + b * q := pentagonR_mul_pentagonC q b
  have hr2 : pentagonR q ^ 2 = 1 + q ^ 2 := pentagonR_sq q
  have hc2 : pentagonC q b ^ 2 < 1 + b ^ 2 := by
    rw [pentagonC_def, div_pow, hr2, div_lt_iff₀ (by positivity)]
    have hsq : 0 < (b - q) ^ 2 := sq_pos_of_pos (sub_pos.mpr hqb)
    nlinarith
  have hinj : Function.Injective (pentagonVerts q b) := by
    intro i j hij
    have hx : pentagonVerts q b i 0 = pentagonVerts q b j 0 := congrArg (fun p ↦ p 0) hij
    have hy : pentagonVerts q b i 1 = pentagonVerts q b j 1 := congrArg (fun p ↦ p 1) hij
    fin_cases i <;> fin_cases j <;>
      simp [pentagonVerts_def] at hx hy ⊢ <;>
      linarith
  have hext : Set.extremePoints ℝ (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) =
      Set.range (pentagonVerts q b) := by
    rw [coe_criticalPentagon_of_mem hq, criticalPentagonSet_def]
    refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
    rintro _ ⟨i, rfl⟩
    let v := pentagonVerts q b
    have hv_inner : ∀ k j : Fin 5, ⟪-(v k), v j⟫ ≤ 1 := by
      intro k j
      have hmem : v j ∈ criticalPentagonSet q b :=
        subset_convexHull ℝ _ ⟨j, rfl⟩
      rw [criticalPentagonSet_eq_oneSidedPolar_neg_range hb_pos ⟨hbq_gt.le, hqb.le⟩,
        InnerProductSpace.mem_oneSidedPolar] at hmem
      exact hmem (-(v k)) (Set.neg_mem_neg.mpr ⟨k, rfl⟩)
    have hstrict_pair (k₁ k₂ : Fin 5)
        (heq1 : ⟪-(v k₁), v i⟫ = 1) (heq2 : ⟪-(v k₂), v i⟫ = 1)
        (hlt : ∀ j : Fin 5, j ≠ i → ⟪-(v k₁), v j⟫ < 1 ∨ ⟪-(v k₂), v j⟫ < 1) :
        v i ∈ Set.extremePoints ℝ (convexHull ℝ (Set.range v)) := by
      refine mem_extremePoints_convexHull_of_strict_inner v i (-(v k₁) + -(v k₂)) fun j hji ↦ ?_
      rw [inner_add_left, inner_add_left, heq1, heq2]
      rcases hlt j hji with h | h
      · linarith [hv_inner k₂ j]
      · linarith [hv_inner k₁ j]
    have hqb_div : q * b⁻¹ < 1 := by
      rw [← mul_inv_cancel₀ hb_pos.ne']
      exact mul_lt_mul_of_pos_right hqb (inv_pos.mpr hb_pos)
    have hbb_inv : b * b⁻¹ = 1 := mul_inv_cancel₀ hb_pos.ne'
    have hbinv_pos : 0 < b⁻¹ := inv_pos.mpr hb_pos
    fin_cases i
    · refine hstrict_pair 2 3 ?_ ?_ fun j hji ↦ ?_
      · simp [v, pentagonVerts_def, hbb_inv]
      · simp [v, pentagonVerts_def, hbb_inv]
      · fin_cases j
        · exact absurd rfl hji
        · left; simp [v, pentagonVerts_def]; nlinarith
        · left; simp [v, pentagonVerts_def]; nlinarith
        · left; simp [v, pentagonVerts_def]; nlinarith
        · right; simp [v, pentagonVerts_def]; nlinarith
    · refine hstrict_pair 3 4 ?_ ?_ fun j hji ↦ ?_
      · simp [v, pentagonVerts_def]; linarith
      · simp [v, pentagonVerts_def]; nlinarith
      · fin_cases j
        · right; simp [v, pentagonVerts_def]; linarith
        · exact absurd rfl hji
        · left; simp [v, pentagonVerts_def]; nlinarith
        · left; simp [v, pentagonVerts_def]; nlinarith
        · left; simp [v, pentagonVerts_def]; nlinarith
    · refine hstrict_pair 0 4 ?_ ?_ fun j hji ↦ ?_
      · simp [v, pentagonVerts_def, mul_comm, hbb_inv]
      · simp [v, pentagonVerts_def]; linarith
      · fin_cases j
        · left; simp [v, pentagonVerts_def]; nlinarith
        · left; simp [v, pentagonVerts_def]; linarith
        · exact absurd rfl hji
        · right; simp [v, pentagonVerts_def]; linarith
        · left; simp [v, pentagonVerts_def]; linarith
    · refine hstrict_pair 0 1 ?_ ?_ fun j hji ↦ ?_
      · simp [v, pentagonVerts_def, mul_comm, hbb_inv]
      · simp [v, pentagonVerts_def]; linarith
      · fin_cases j
        · left; simp [v, pentagonVerts_def]; nlinarith
        · left; simp [v, pentagonVerts_def]; linarith
        · right; simp [v, pentagonVerts_def]; linarith
        · exact absurd rfl hji
        · left; simp [v, pentagonVerts_def]; linarith
    · refine hstrict_pair 1 2 ?_ ?_ fun j hji ↦ ?_
      · simp [v, pentagonVerts_def]; nlinarith
      · simp [v, pentagonVerts_def]; linarith
      · fin_cases j
        · left; simp [v, pentagonVerts_def]; linarith
        · left; simp [v, pentagonVerts_def]; nlinarith
        · left; simp [v, pentagonVerts_def]; linarith
        · right; simp [v, pentagonVerts_def]; nlinarith
        · exact absurd rfl hji
  exact ⟨hinj, hext⟩

private lemma dist_le_of_convexHull_range_norm_sub_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {n : ℕ} (K₁ K₂ : ConvexBody E) (v₁ v₂ : Fin n → E)
    (hK₁ : (K₁ : Set E) = convexHull ℝ (Set.range v₁))
    (hK₂ : (K₂ : Set E) = convexHull ℝ (Set.range v₂))
    {δ : ℝ} (hv : ∀ i : Fin n, ‖v₁ i - v₂ i‖ ≤ δ) :
    dist K₁ K₂ ≤ δ := by
  have hhalf (L₁ L₂ : ConvexBody E) (w₁ w₂ : Fin n → E)
      (hL₁ : (L₁ : Set E) = convexHull ℝ (Set.range w₁))
      (hL₂ : (L₂ : Set E) = convexHull ℝ (Set.range w₂))
      (hw : ∀ i : Fin n, ‖w₁ i - w₂ i‖ ≤ δ) (f : StrongDual ℝ E) (hf1 : ‖f‖ ≤ 1) :
      L₁.supportFun f ≤ L₂.supportFun f + δ := by
    rw [L₁.supportFun_le_iff]
    have hconv : Convex ℝ {x : E | f x ≤ L₂.supportFun f + δ} :=
      (convex_Iic (L₂.supportFun f + δ)).linear_preimage f.toLinearMap
    have hsub : Set.range w₁ ⊆ {x : E | f x ≤ L₂.supportFun f + δ} := by
      rintro _ ⟨i, rfl⟩
      have hw₂ : w₂ i ∈ (L₂ : Set E) := hL₂ ▸ subset_convexHull ℝ _ ⟨i, rfl⟩
      have h1 : f (w₂ i) ≤ L₂.supportFun f := L₂.apply_le_supportFun f hw₂
      have h2 : f (w₁ i - w₂ i) ≤ δ := by
        calc f (w₁ i - w₂ i) ≤ ‖f (w₁ i - w₂ i)‖ := le_abs_self _
          _ ≤ ‖f‖ * ‖w₁ i - w₂ i‖ := f.le_opNorm _
          _ ≤ 1 * δ := mul_le_mul hf1 (hw i) (norm_nonneg _) zero_le_one
          _ = δ := one_mul δ
      have heq : f (w₁ i) = f (w₂ i) + f (w₁ i - w₂ i) := by
        rw [← map_add, add_sub_cancel]
      change f (w₁ i) ≤ L₂.supportFun f + δ
      linarith
    intro x hx
    exact hconv.convexHull_subset_iff.mpr hsub (hL₁ ▸ hx)
  rw [ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub]
  refine csSup_le ((Metric.nonempty_closedBall.mpr zero_le_one).image _) ?_
  rintro _ ⟨f, hf, rfl⟩
  dsimp only
  have hf1 : ‖f‖ ≤ 1 := mem_closedBall_zero_iff.mp hf
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · linarith [hhalf K₁ K₂ v₁ v₂ hK₁ hK₂ hv f hf1]
  · linarith [hhalf K₂ K₁ v₂ v₁ hK₂ hK₁ (fun i ↦ by rw [norm_sub_rev]; exact hv i) f hf1]

private lemma continuousOn_planePt {f g : ℝ → ℝ} {s : Set ℝ}
    (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (fun q ↦ planePt (f q) (g q)) s := by
  have hpi : ContinuousOn (fun q ↦ (planePt (f q) (g q)).ofLp) s := by
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · simpa [planePt_zero] using hf
    · simpa [planePt_one] using hg
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp_continuousOn hpi

/-- Hausdorff-metric continuity of $q \mapsto P_q$ on $[-1/\sqrt{2}, 1/\sqrt{2}]$. -/
theorem continuousOn_criticalPentagon :
    ContinuousOn criticalPentagon (Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) := by
  set Iq := Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)
  have hb_cont : ContinuousOn criticalCurve Iq := contDiffOn_criticalCurve.continuousOn
  have hr_cont : ContinuousOn pentagonR Iq := by
    have h : Continuous pentagonR := by
      rw [show pentagonR = fun q ↦ Real.sqrt (1 + q ^ 2) by ext q; exact pentagonR_def q]
      fun_prop
    exact h.continuousOn
  have hc_cont : ContinuousOn (fun q ↦ pentagonC q (criticalCurve q)) Iq := by
    have hnum : ContinuousOn (fun q ↦ 1 + criticalCurve q * q) Iq :=
      continuousOn_const.add (hb_cont.mul continuousOn_id)
    have hden : ContinuousOn (fun q ↦ pentagonR q) Iq := hr_cont
    refine (hnum.div hden fun q _ ↦ (pentagonR_pos q).ne').congr fun q _ ↦ ?_
    rw [pentagonC_def]
    rfl
  have hverts_cont : ∀ i : Fin 5,
      ContinuousOn (fun q ↦ pentagonVerts q (criticalCurve q) i) Iq := by
    intro i
    fin_cases i
    · exact continuousOn_planePt (hb_cont.inv₀ fun q hq ↦ (criticalCurve_pos hq).ne').neg
        continuousOn_const
    · exact continuousOn_planePt continuousOn_id hr_cont.neg
    · exact continuousOn_planePt hb_cont hc_cont.neg
    · exact continuousOn_planePt hb_cont hc_cont
    · exact continuousOn_planePt continuousOn_id hr_cont
  intro q₀ hq₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hev_i : ∀ i : Fin 5, ∀ᶠ q in 𝓝[Iq] q₀,
      dist (pentagonVerts q (criticalCurve q) i)
        (pentagonVerts q₀ (criticalCurve q₀) i) < ε / 2 :=
    fun i ↦ Metric.tendsto_nhds.mp (hverts_cont i q₀ hq₀) (ε / 2) (half_pos hε)
  have hev_all : ∀ᶠ q in 𝓝[Iq] q₀, ∀ i : Fin 5,
      dist (pentagonVerts q (criticalCurve q) i)
        (pentagonVerts q₀ (criticalCurve q₀) i) < ε / 2 := by
    simpa [Filter.eventually_all] using hev_i
  obtain ⟨δ, hδ, hball⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp hev_all
  refine ⟨δ, hδ, fun q hq hqd ↦ ?_⟩
  have hle : dist (criticalPentagon q) (criticalPentagon q₀) ≤ ε / 2 := by
    refine dist_le_of_convexHull_range_norm_sub_le (criticalPentagon q) (criticalPentagon q₀)
      (pentagonVerts q (criticalCurve q)) (pentagonVerts q₀ (criticalCurve q₀))
      (by rw [coe_criticalPentagon_of_mem hq, criticalPentagonSet_def])
      (by rw [coe_criticalPentagon_of_mem hq₀, criticalPentagonSet_def])
      fun i ↦ ?_
    rw [← dist_eq_norm]
    exact (hball ⟨hqd, hq⟩ i).le
  exact hle.trans_lt (half_lt_self hε)

/-! ### 2. Projective criticality (`th:pentagons` item `i)`) -/

/-- For every $q \in [-1/\sqrt{2}, 1/\sqrt{2}]$, both $P_q$ and $P_q^\circ$ have barycenter at the
origin. -/
theorem criticalPentagon_barycenter_zero {q : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    Convex.barycenter (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) = 0 ∧
      Convex.barycenter
        (InnerProductSpace.oneSidedPolar
          (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2)))) = 0 := by
  have hbK : Convex.barycenter (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
    rw [coe_criticalPentagon_of_mem hq,
      barycenter_criticalPentagonSet_eq_zero_iff (criticalCurve_pos hq)
        (mem_Icc_of_mem_criticalCurve_domain hq)]
    exact criticalPoly_criticalCurve_eq_one hq
  refine ⟨hbK, ?_⟩
  rw [oneSidedPolar_criticalPentagon hq, Convex.barycenter_neg, hbK, neg_zero]

/-- **Theorem `\label{th:pentagons}`, item `i)`**: for every $q \in [-1/\sqrt{2}, 1/\sqrt{2}]$,
the functional $\mathcal{F}_{P_q}$ has a critical point at the origin. -/
theorem criticalPentagon_fderiv_zero {q : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    fderiv ℝ (shiftedPolarFunctional (criticalPentagon q)) (0, 0) = 0 := by
  rw [fderiv_shiftedPolarFunctional_zero_eq_zero_iff (criticalPentagon q)
    (zero_mem_interior_criticalPentagon hq)]
  exact criticalPentagon_barycenter_zero hq

/-! ### 3. Covariance matrix, Hessian determinant, and saddle point (`th:pentagons` item `ii)`) -/

private lemma volumeReal_neg_set {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (S : Set E) :
    volume.real (-S) = volume.real S := by
  have h : -S = (-1 : ℝ) • S := by
    ext x
    simp
  rw [Measure.real, Measure.real, h, Measure.addHaar_smul]
  simp

/-- Explicit diagonal form of the covariance matrix of $P_q$ and $P_q^\circ$:
$\mathrm{cov}(P_q) = \mathrm{cov}(P_q^\circ) = |P_q|^{-1}
\mathrm{diag}(I_{xx}(P_q), I_{yy}(P_q))$. -/
theorem covarianceMatrix_criticalPentagon {q : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    covarianceMatrix (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) =
        (pentagonAreaFun q (criticalCurve q))⁻¹ •
          Matrix.diagonal
            ![pentagonIxxFun q (criticalCurve q), pentagonIyyFun q (criticalCurve q)] ∧
      covarianceMatrix
          (InnerProductSpace.oneSidedPolar
            (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2)))) =
        covarianceMatrix (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hb := criticalCurve_pos hq
  have hqb := mem_Icc_of_mem_criticalCurve_domain hq
  have hset := coe_criticalPentagon_of_mem hq
  have hb0 := (criticalPentagon_barycenter_zero hq).1
  have hcov_eq : covarianceMatrix
      (InnerProductSpace.oneSidedPolar
        (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2)))) =
      covarianceMatrix (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hpol : InnerProductSpace.oneSidedPolar
        (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) =
        (-1 : ℝ) • (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [oneSidedPolar_criticalPentagon hq]
      ext x; simp
    ext i j
    rw [covarianceMatrix_apply, covarianceMatrix_apply, hpol,
      Convex.covarianceOp_smul (by norm_num : (-1 : ℝ) ≠ 0)]
    norm_num
  refine ⟨?_, hcov_eq⟩
  have hfin : volume (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) ≠ ⊤ :=
    (criticalPentagon q).isCompact.measure_lt_top.ne
  have hsq : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ 2)
      (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact (criticalPentagon q).isCompact
  have hvol : volume.real (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) =
      pentagonAreaFun q (criticalCurve q) := by
    rw [hset, ← pentagonAreaFun_eq_volumeReal hb hqb]
  have hinert : inertiaMatrix (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) =
      Matrix.diagonal
        ![pentagonIxxFun q (criticalCurve q), pentagonIyyFun q (criticalCurve q)] := by
    rw [hset]
    exact inertiaMatrix_criticalPentagonSet hb hqb
  ext i j
  rw [covarianceMatrix_apply, inner_covarianceOp_apply hfin hsq, hb0]
  simp only [sub_zero, EuclideanSpace.inner_basisFun_real]
  rw [← inertiaMatrix_apply, hvol, hinert]
  rfl

/-- Exact determinant of the $4 \times 4$ Hessian matrix $\mathrm{Hess}_{(0,0)} \mathcal{F}_{P_q}$:
$\det(\mathrm{Hess}_{(0,0)} \mathcal{F}_{P_q}) = 81\,|P_q|^4\,s(q, b(q))$. -/
theorem det_shiftedPolarHessianMatrix_criticalPentagon {q : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    (shiftedPolarHessianMatrix (criticalPentagon q)).det =
      81 * pentagonAreaFun q (criticalCurve q) ^ 4 * pentagonS q (criticalCurve q) := by
  have hb := criticalCurve_pos hq
  have hqb := mem_Icc_of_mem_criticalCurve_domain hq
  have hP0 := zero_mem_interior_criticalPentagon hq
  have hset := coe_criticalPentagon_of_mem hq
  have harea_pos : 0 < pentagonAreaFun q (criticalCurve q) := pentagonAreaFun_pos hb hqb
  have hvol : volume.real (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) =
      pentagonAreaFun q (criticalCurve q) := by
    rw [hset, ← pentagonAreaFun_eq_volumeReal hb hqb]
  have hvp : Convex.polarVolumeProduct (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) =
      pentagonAreaFun q (criticalCurve q) ^ 2 := by
    rw [Convex.polarVolumeProduct_def, oneSidedPolar_criticalPentagon hq, volumeReal_neg_set, hvol,
      sq]
  obtain ⟨hcov, hcov_pol⟩ := covarianceMatrix_criticalPentagon hq
  set a := pentagonAreaFun q (criticalCurve q)
  set D : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal ![pentagonIxxFun q (criticalCurve q), pentagonIyyFun q (criticalCurve q)]
  have hinert : inertiaMatrix (criticalPentagonSet q (criticalCurve q)) = D :=
    inertiaMatrix_criticalPentagonSet hb hqb
  rw [det_shiftedPolarHessianMatrix (criticalPentagon q) hP0, hvp, hcov_pol, hcov]
  simp only [Nat.cast_ofNat]
  have hmat : ((2 + 2 : ℝ) ^ 2) • (((a⁻¹ • D) * (a⁻¹ • D))) - 1 =
      (-(a ^ 2)⁻¹) • ((a ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (16 : ℝ) • (D ^ 2)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, ← sq]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    field_simp [harea_pos.ne']
    ring
  rw [hmat, Matrix.det_smul, Fintype.card_fin]
  have hs : ((a ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (16 : ℝ) • (D ^ 2)).det =
      pentagonS q (criticalCurve q) := by
    rw [pentagonS_eq_det hb hqb, hinert]
  rw [hs]
  have hpow : ((2 + 1 : ℝ) * a ^ 2) ^ (2 * 2) * (-(a ^ 2)⁻¹) ^ 2 = 81 * a ^ 4 := by
    field_simp [harea_pos.ne']
    ring
  calc ((2 + 1 : ℝ) * a ^ 2) ^ (2 * 2) * ((-(a ^ 2)⁻¹) ^ 2 * pentagonS q (criticalCurve q))
      = (((2 + 1 : ℝ) * a ^ 2) ^ (2 * 2) * (-(a ^ 2)⁻¹) ^ 2) * pentagonS q (criticalCurve q) := by
          ring
    _ = 81 * a ^ 4 * pentagonS q (criticalCurve q) := by rw [hpow]

/-- Counterexample to the coefficient $\frac{1}{9}$ stated in Section 4 (line 564) for
$s(q, b) = \frac{1}{9}\det(\mathrm{Hess}_{(0,0)}\mathcal{F}_P)$ (which stems from the exponent-$n$
slip in Eq. `\label{expression det}`): at $q = 0$, the exact ratio is $81 |P_0|^4 \ne 9$. -/
theorem pentagonS_paper_hessian_coeff_false :
    (1 / 9 : ℝ) * (shiftedPolarHessianMatrix (criticalPentagon 0)).det ≠
      pentagonS 0 (criticalCurve 0) := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hq0 : (0 : ℝ) ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2) :=
    ⟨by rw [neg_div]; linarith [div_pos one_pos h2], by positivity⟩
  rw [det_shiftedPolarHessianMatrix_criticalPentagon hq0]
  have hs_neg : pentagonS 0 (criticalCurve 0) < 0 := pentagonS_saddle_neg
  have harea_gt : 1 < pentagonAreaFun 0 (criticalCurve 0) := by
    rw [criticalCurve_zero, pentagonAreaFun_saddle]
    have h3_14 : (1 : ℝ) ≤ (3 : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3) (by norm_num)
    have h3_pos : 0 < Real.sqrt 3 := by positivity
    nlinarith
  have hpow_gt : 1 < pentagonAreaFun 0 (criticalCurve 0) ^ 4 :=
    one_lt_pow₀ harea_gt (by norm_num)
  intro heq
  nlinarith

/-- Counterexample to Eq. `\label{expression det}` of Proposition `\label{prop:equiv}` with
exponent $n$ instead of $2n$: on the critical pentagon $P_0 \subset \mathbb{R}^2$ ($n = 2$),
$\det(\mathrm{Hess}_{(0,0)}\mathcal{F}_{P_0}) \ne (3\,\mathrm{vp}(P_0))^2
\det(16\,\mathrm{cov}(P_0^\circ)\mathrm{cov}(P_0) - I_2)$. -/
theorem det_shiftedPolarHessianMatrix_paper_formula_false :
    (shiftedPolarHessianMatrix (criticalPentagon 0)).det ≠
      ((2 + 1 : ℝ) *
          Convex.polarVolumeProduct (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2)))) ^ 2 *
        (((2 + 2 : ℝ) ^ 2) •
          (covarianceMatrix
              (InnerProductSpace.oneSidedPolar
                (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2)))) *
            covarianceMatrix (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2)))) - 1).det := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hq0 : (0 : ℝ) ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2) :=
    ⟨by rw [neg_div]; linarith [div_pos one_pos h2], by positivity⟩
  have hP0 := zero_mem_interior_criticalPentagon hq0
  have hdet := det_shiftedPolarHessianMatrix (criticalPentagon 0) hP0
  simp only [Nat.cast_ofNat] at hdet
  set d := (((2 + 2 : ℝ) ^ 2) •
    (covarianceMatrix
        (InnerProductSpace.oneSidedPolar
          (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2)))) *
      covarianceMatrix (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2)))) - 1).det
  set c := (2 + 1 : ℝ) *
    Convex.polarVolumeProduct (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2)))
  have harea_pos : 0 < pentagonAreaFun 0 (criticalCurve 0) :=
    pentagonAreaFun_pos (criticalCurve_pos hq0) (mem_Icc_of_mem_criticalCurve_domain hq0)
  have hc_gt : 1 < c := by
    have hvol : volume.real (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2))) =
        pentagonAreaFun 0 (criticalCurve 0) := by
      rw [coe_criticalPentagon_of_mem hq0, ← pentagonAreaFun_eq_volumeReal
        (criticalCurve_pos hq0) (mem_Icc_of_mem_criticalCurve_domain hq0)]
    have hvp : Convex.polarVolumeProduct (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2))) =
        pentagonAreaFun 0 (criticalCurve 0) ^ 2 := by
      rw [Convex.polarVolumeProduct_def, oneSidedPolar_criticalPentagon hq0, volumeReal_neg_set,
        hvol, sq]
    have harea_gt : 1 < pentagonAreaFun 0 (criticalCurve 0) := by
      rw [criticalCurve_zero, pentagonAreaFun_saddle]
      have h3_14 : (1 : ℝ) ≤ (3 : ℝ) ^ ((1 : ℝ) / 4) :=
        Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 3) (by norm_num)
      have h3_pos : 0 < Real.sqrt 3 := by positivity
      nlinarith
    have hvp_gt :
        1 < Convex.polarVolumeProduct (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2))) := by
      rw [hvp]
      nlinarith
    dsimp [c]
    linarith
  have hdet_neg : (shiftedPolarHessianMatrix (criticalPentagon 0)).det < 0 := by
    rw [det_shiftedPolarHessianMatrix_criticalPentagon hq0]
    exact mul_neg_of_pos_of_neg (by positivity) pentagonS_saddle_neg
  have hd_ne : d ≠ 0 := by
    intro hd0
    have heq : (shiftedPolarHessianMatrix (criticalPentagon 0)).det = 0 := by
      rw [hdet, hd0, mul_zero]
    linarith
  intro heq
  have hpow_eq : c ^ (2 * 2) * d = c ^ 2 * d := by
    calc c ^ (2 * 2) * d = (shiftedPolarHessianMatrix (criticalPentagon 0)).det := hdet.symm
      _ = c ^ 2 * d := heq
  have hc_pow : c ^ (2 * 2) = c ^ 2 := mul_right_cancel₀ hd_ne hpow_eq
  have hc2 : 1 < c ^ 2 := one_lt_pow₀ hc_gt (by norm_num)
  nlinarith [show c ^ (2 * 2) = (c ^ 2) ^ 2 by ring]

/-- **Theorem `\label{th:pentagons}`, item `ii)`**: at $q = 0$, the Hessian matrix
$\mathrm{Hess}_{(0,0)} \mathcal{F}_{P_0}$ has strictly negative determinant (hence is
non-degenerate / invertible), admits explicit directions of strictly positive and strictly
negative quadratic form values, and is neither positive semidefinite nor negative semidefinite. -/
theorem criticalPentagon_zero_saddle :
    (shiftedPolarHessianMatrix (criticalPentagon 0)).det < 0 ∧
      IsUnit (shiftedPolarHessianMatrix (criticalPentagon 0)) ∧
      (∃ u v : Fin 2 ⊕ Fin 2 → ℝ,
        0 < u ⬝ᵥ (shiftedPolarHessianMatrix (criticalPentagon 0) *ᵥ u) ∧
        v ⬝ᵥ (shiftedPolarHessianMatrix (criticalPentagon 0) *ᵥ v) < 0) ∧
      ¬ (shiftedPolarHessianMatrix (criticalPentagon 0)).PosSemidef ∧
      ¬ (-(shiftedPolarHessianMatrix (criticalPentagon 0))).PosSemidef := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hq0 : (0 : ℝ) ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2) :=
    ⟨by rw [neg_div]; linarith [div_pos one_pos h2], by positivity⟩
  have hb0 := criticalCurve_pos hq0
  have hqb0 := mem_Icc_of_mem_criticalCurve_domain hq0
  have harea_pos : 0 < pentagonAreaFun 0 (criticalCurve 0) := pentagonAreaFun_pos hb0 hqb0
  have hs_neg : pentagonS 0 (criticalCurve 0) < 0 := pentagonS_saddle_neg
  have hdet_neg : (shiftedPolarHessianMatrix (criticalPentagon 0)).det < 0 := by
    rw [det_shiftedPolarHessianMatrix_criticalPentagon hq0]
    exact mul_neg_of_pos_of_neg (by positivity) hs_neg
  have hunit : IsUnit (shiftedPolarHessianMatrix (criticalPentagon 0)) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hdet_neg.ne
  have hP0 := zero_mem_interior_criticalPentagon hq0
  obtain ⟨hbK, hbK'⟩ := criticalPentagon_barycenter_zero hq0
  obtain ⟨hcov, hcov_pol⟩ := covarianceMatrix_criticalPentagon hq0
  have hvol : volume.real (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2))) =
      pentagonAreaFun 0 (criticalCurve 0) := by
    rw [coe_criticalPentagon_of_mem hq0, ← pentagonAreaFun_eq_volumeReal hb0 hqb0]
  have hvp_pos : 0 < Convex.polarVolumeProduct (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2)))
    :=
    polarVolumeProduct_pos_of_zero_mem_interior _ hP0
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  let e₂ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 1
  let u : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim e₂.ofLp e₂.ofLp
  let v : Fin 2 ⊕ Fin 2 → ℝ := Sum.elim e₁.ofLp e₁.ofLp
  have hcov_e₁ : ⟪Convex.covarianceOp (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2))) e₁,
      e₁⟫ = pentagonIxxFun 0 (criticalCurve 0) / pentagonAreaFun 0 (criticalCurve 0) := by
    rw [← covarianceMatrix_apply, hcov]
    simp [div_eq_inv_mul]
  have hcov_e₂ : ⟪Convex.covarianceOp (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2))) e₂,
      e₂⟫ = pentagonIyyFun 0 (criticalCurve 0) / pentagonAreaFun 0 (criticalCurve 0) := by
    rw [← covarianceMatrix_apply, hcov]
    simp [div_eq_inv_mul]
  have hcov_pol_e₁ : ⟪Convex.covarianceOp
      (InnerProductSpace.oneSidedPolar
        (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2)))) e₁, e₁⟫ =
      pentagonIxxFun 0 (criticalCurve 0) / pentagonAreaFun 0 (criticalCurve 0) := by
    rw [← covarianceMatrix_apply, hcov_pol, covarianceMatrix_apply, hcov_e₁]
  have hcov_pol_e₂ : ⟪Convex.covarianceOp
      (InnerProductSpace.oneSidedPolar
        (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2)))) e₂, e₂⟫ =
      pentagonIyyFun 0 (criticalCurve 0) / pentagonAreaFun 0 (criticalCurve 0) := by
    rw [← covarianceMatrix_apply, hcov_pol, covarianceMatrix_apply, hcov_e₂]
  have he₁_norm : ⟪e₁, e₁⟫ = 1 := by
    simp [e₁]
  have he₂_norm : ⟪e₂, e₂⟫ = 1 := by
    simp [e₂]
  obtain ⟨hf_xx, hf_yy⟩ := pentagonS_saddle_factors
  rw [← criticalCurve_zero] at hf_xx hf_yy
  have hixx_nn : 0 ≤ pentagonIxxFun 0 (criticalCurve 0) := by
    rw [criticalCurve_zero, pentagonIxxFun_saddle]; positivity
  have hiyy_nn : 0 ≤ pentagonIyyFun 0 (criticalCurve 0) := by
    rw [criticalCurve_zero, pentagonIyyFun_saddle]; positivity
  have hu_pos : 0 < u ⬝ᵥ (shiftedPolarHessianMatrix (criticalPentagon 0) *ᵥ u) := by
    change Sum.elim e₂.ofLp e₂.ofLp ⬝ᵥ
      (shiftedPolarHessianMatrix (criticalPentagon 0) *ᵥ Sum.elim e₂.ofLp e₂.ofLp) > 0
    rw [shiftedPolarHessianMatrix_bilinear (criticalPentagon 0) hP0 hbK hbK' (e₂, e₂) (e₂, e₂),
      fderiv_fderiv_shiftedPolarFunctional_zero (criticalPentagon 0) hP0 hbK hbK',
      finrank_euclideanSpace_fin]
    dsimp only
    rw [hcov_pol_e₂, hcov_e₂, he₂_norm]
    have hgt : pentagonAreaFun 0 (criticalCurve 0) < 4 * pentagonIyyFun 0 (criticalCurve 0) := by
      nlinarith
    have hval : ((2 + 1 : ℝ) *
          Convex.polarVolumeProduct (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2)))) *
        ((2 + 2 : ℝ) * (pentagonIyyFun 0 (criticalCurve 0) / pentagonAreaFun 0 (criticalCurve 0)) -
          1 - 1 +
          (2 + 2 : ℝ) *
            (pentagonIyyFun 0 (criticalCurve 0) / pentagonAreaFun 0 (criticalCurve 0))) =
        6 * Convex.polarVolumeProduct (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2))) *
          (4 * pentagonIyyFun 0 (criticalCurve 0) - pentagonAreaFun 0 (criticalCurve 0)) /
          pentagonAreaFun 0 (criticalCurve 0) := by
      field_simp [harea_pos.ne']; ring
    simp only [Nat.cast_ofNat]
    rw [hval]
    exact div_pos (mul_pos (by positivity) (sub_pos.mpr hgt)) harea_pos
  have hv_neg : v ⬝ᵥ (shiftedPolarHessianMatrix (criticalPentagon 0) *ᵥ v) < 0 := by
    change Sum.elim e₁.ofLp e₁.ofLp ⬝ᵥ
      (shiftedPolarHessianMatrix (criticalPentagon 0) *ᵥ Sum.elim e₁.ofLp e₁.ofLp) < 0
    rw [shiftedPolarHessianMatrix_bilinear (criticalPentagon 0) hP0 hbK hbK' (e₁, e₁) (e₁, e₁),
      fderiv_fderiv_shiftedPolarFunctional_zero (criticalPentagon 0) hP0 hbK hbK',
      finrank_euclideanSpace_fin]
    dsimp only
    rw [hcov_pol_e₁, hcov_e₁, he₁_norm]
    have hlt : 4 * pentagonIxxFun 0 (criticalCurve 0) < pentagonAreaFun 0 (criticalCurve 0) := by
      nlinarith
    have hval : ((2 + 1 : ℝ) *
          Convex.polarVolumeProduct (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2)))) *
        ((2 + 2 : ℝ) * (pentagonIxxFun 0 (criticalCurve 0) / pentagonAreaFun 0 (criticalCurve 0)) -
          1 - 1 +
          (2 + 2 : ℝ) *
            (pentagonIxxFun 0 (criticalCurve 0) / pentagonAreaFun 0 (criticalCurve 0))) =
        6 * Convex.polarVolumeProduct (criticalPentagon 0 : Set (EuclideanSpace ℝ (Fin 2))) *
          (4 * pentagonIxxFun 0 (criticalCurve 0) - pentagonAreaFun 0 (criticalCurve 0)) /
          pentagonAreaFun 0 (criticalCurve 0) := by
      field_simp [harea_pos.ne']; ring
    simp only [Nat.cast_ofNat]
    rw [hval]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt)) harea_pos
  refine ⟨hdet_neg, hunit, ⟨u, v, hu_pos, hv_neg⟩, ?_, ?_⟩
  · intro hpsd
    exact not_lt_of_ge (hpsd.dotProduct_mulVec_nonneg v) hv_neg
  · intro hnsd
    have h := hnsd.dotProduct_mulVec_nonneg u
    simp only [Matrix.neg_mulVec, dotProduct_neg, Left.nonneg_neg_iff] at h
    exact not_lt_of_ge h hu_pos

/-! ### 4. Trace of $\mathrm{cov}(P_q)\mathrm{cov}(P_q^\circ)$ (`th:pentagons` item `iii)`) -/

/-- Exact formula for $\mathrm{tr}[\mathrm{cov}(P_q)\mathrm{cov}(P_q^\circ)]$ along the critical
pentagon family:
$$\mathrm{tr}[\mathrm{cov}(P_q)\mathrm{cov}(P_q^\circ)] =
\frac{I_{xx}(P_q)^2 + I_{yy}(P_q)^2}{|P_q|^2}.$$ -/
theorem criticalPentagon_trace_eq {q : ℝ}
    (hq : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) :
    (covarianceMatrix (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) *
      covarianceMatrix
        (InnerProductSpace.oneSidedPolar
          (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))))).trace =
      (pentagonIxxFun q (criticalCurve q) ^ 2 + pentagonIyyFun q (criticalCurve q) ^ 2) /
        pentagonAreaFun q (criticalCurve q) ^ 2 := by
  have hb := criticalCurve_pos hq
  have hqb := mem_Icc_of_mem_criticalCurve_domain hq
  have harea_pos : 0 < pentagonAreaFun q (criticalCurve q) := pentagonAreaFun_pos hb hqb
  obtain ⟨hcov, hcov_pol⟩ := covarianceMatrix_criticalPentagon hq
  rw [hcov_pol, hcov, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, Matrix.trace_smul]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.diagonal_apply, Fin.isValue, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, one_ne_zero, zero_ne_one, mul_zero,
    add_zero, zero_add, smul_eq_mul]
  field_simp [harea_pos.ne']

/-- At the equilateral triangle $\Delta = P_{-1/\sqrt{2}}$,
$\mathrm{tr}[\mathrm{cov}(\Delta)\mathrm{cov}(\Delta^\circ)] = 1/8$. -/
theorem criticalPentagon_trace_equilateral :
    (covarianceMatrix
        (criticalPentagon (-1 / Real.sqrt 2) : Set (EuclideanSpace ℝ (Fin 2))) *
      covarianceMatrix
        (InnerProductSpace.oneSidedPolar
          (criticalPentagon (-1 / Real.sqrt 2) : Set (EuclideanSpace ℝ (Fin 2))))).trace =
      1 / 8 := by
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hq : (-1 / Real.sqrt 2 : ℝ) ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2) :=
    ⟨le_rfl, by rw [neg_div]; linarith [div_pos one_pos h2]⟩
  rw [criticalPentagon_trace_eq hq, criticalCurve_neg_inv_sqrt_two, pentagonAreaFun_equilateral,
    pentagonIxxFun_equilateral, pentagonIyyFun_equilateral]
  have h3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [h3]
  ring

/-- **Theorem `\label{th:pentagons}`, item `iii)` (Eq. `\label{trace inequality}`)**: for
$q > -1/\sqrt{2}$ sufficiently close to $-1/\sqrt{2}$,
$$\mathrm{tr}[\mathrm{cov}(P_q)\mathrm{cov}(P_q^\circ)] >
\mathrm{tr}[\mathrm{cov}(\Delta)\mathrm{cov}(\Delta^\circ)] = \frac{1}{8}.$$ -/
theorem criticalPentagon_trace_gt_equilateral :
    ∃ δ > 0, ∀ q ∈ Ioo (-1 / Real.sqrt 2) (-1 / Real.sqrt 2 + δ),
      (covarianceMatrix
          (criticalPentagon (-1 / Real.sqrt 2) : Set (EuclideanSpace ℝ (Fin 2))) *
        covarianceMatrix
          (InnerProductSpace.oneSidedPolar
            (criticalPentagon (-1 / Real.sqrt 2) : Set (EuclideanSpace ℝ (Fin 2))))).trace <
      (covarianceMatrix (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))) *
        covarianceMatrix
          (InnerProductSpace.oneSidedPolar
            (criticalPentagon q : Set (EuclideanSpace ℝ (Fin 2))))).trace := by
  obtain ⟨δ₀, hδ₀, hneg⟩ := exists_pentagonT_criticalCurve_neg_near_equilateral
  have h2 : 0 < Real.sqrt 2 := by positivity
  refine ⟨min δ₀ (1 / Real.sqrt 2), lt_min hδ₀ (by positivity), fun q hq ↦ ?_⟩
  have hq_ioo : q ∈ Ioo (-1 / Real.sqrt 2) (-1 / Real.sqrt 2 + δ₀) :=
    ⟨hq.1, hq.2.trans_le (by linarith [min_le_left δ₀ (1 / Real.sqrt 2)])⟩
  have hq_icc : q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2) := by
    refine ⟨hq.1.le, ?_⟩
    have hle : q < -1 / Real.sqrt 2 + 1 / Real.sqrt 2 :=
      hq.2.trans_le (by linarith [min_le_right δ₀ (1 / Real.sqrt 2)])
    have hzero : -1 / Real.sqrt 2 + 1 / Real.sqrt 2 = 0 := by ring
    linarith [div_pos one_pos h2]
  have hT_neg : pentagonT q (criticalCurve q) < 0 := hneg q hq_ioo hq_icc
  have harea_pos : 0 < pentagonAreaFun q (criticalCurve q) :=
    pentagonAreaFun_pos (criticalCurve_pos hq_icc) (mem_Icc_of_mem_criticalCurve_domain hq_icc)
  rw [criticalPentagon_trace_equilateral, criticalPentagon_trace_eq hq_icc,
    lt_div_iff₀ (sq_pos_of_pos harea_pos)]
  rw [pentagonT_def] at hT_neg
  linarith

/-! ### 5. Unified statement of Theorem `th:pentagons` -/

/-- **Theorem `\label{th:pentagons}` (Balacheff–Solanes–Tzanev)**: there exists a continuous
$1$-parameter deformation $\{P_q\}_{q \in [-1/\sqrt{2}, 1/\sqrt{2}]}$ of the equilateral triangle
$\Delta = P_{-1/\sqrt{2}}$ by axially symmetric self-dual pentagons in $\mathcal{K}_0^2$ such that:
1. (`item_critical`) for every $q \in [-1/\sqrt{2}, 1/\sqrt{2}]$, $D_{(0,0)} \mathcal{F}_{P_q} = 0$;
2. (`item_saddle`) $\mathrm{Hess}_{(0,0)} \mathcal{F}_{P_0}$ is non-degenerate and indefinite;
3. (`item_counterexample`) for $q$ sufficiently close to $-1/\sqrt{2}$ with $q > -1/\sqrt{2}$,
   $\mathrm{tr}[\mathrm{cov}(P_q)\mathrm{cov}(P_q^\circ)] >
   \mathrm{tr}[\mathrm{cov}(\Delta)\mathrm{cov}(\Delta^\circ)] = 1/8$. -/
theorem exists_critical_pentagon_deformation :
    ∃ P : ℝ → ConvexBody (EuclideanSpace ℝ (Fin 2)),
      ContinuousOn P (Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2)) ∧
      (∀ q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2),
        (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior (P q : Set (EuclideanSpace ℝ (Fin 2))) ∧
        (∀ x y : ℝ,
          planePt x (-y) ∈ (P q : Set (EuclideanSpace ℝ (Fin 2))) ↔
            planePt x y ∈ (P q : Set (EuclideanSpace ℝ (Fin 2)))) ∧
        InnerProductSpace.oneSidedPolar (P q : Set (EuclideanSpace ℝ (Fin 2))) =
          -(P q : Set (EuclideanSpace ℝ (Fin 2))) ∧
        (∃ v : Fin 5 → EuclideanSpace ℝ (Fin 2),
          (P q : Set (EuclideanSpace ℝ (Fin 2))) = convexHull ℝ (Set.range v) ∧
          (q ∈ Ioo (-1 / Real.sqrt 2) (1 / Real.sqrt 2) →
            Function.Injective v ∧
            Set.extremePoints ℝ (P q : Set (EuclideanSpace ℝ (Fin 2))) = Set.range v))) ∧
      (let v₁ := planePt (Real.sqrt 2) 0
       let v₂ := planePt (-1 / Real.sqrt 2) (Real.sqrt (3 / 2))
       let v₃ := planePt (-1 / Real.sqrt 2) (-Real.sqrt (3 / 2))
       (P (-1 / Real.sqrt 2) : Set (EuclideanSpace ℝ (Fin 2))) = convexHull ℝ {v₁, v₂, v₃} ∧
         dist v₁ v₂ = Real.sqrt 6 ∧ dist v₁ v₃ = Real.sqrt 6 ∧ dist v₂ v₃ = Real.sqrt 6) ∧
      (∀ q ∈ Icc (-1 / Real.sqrt 2) (1 / Real.sqrt 2),
        fderiv ℝ (shiftedPolarFunctional (P q)) (0, 0) = 0) ∧
      ((shiftedPolarHessianMatrix (P 0)).det < 0 ∧
        IsUnit (shiftedPolarHessianMatrix (P 0)) ∧
        (∃ u v : Fin 2 ⊕ Fin 2 → ℝ,
          0 < u ⬝ᵥ (shiftedPolarHessianMatrix (P 0) *ᵥ u) ∧
          v ⬝ᵥ (shiftedPolarHessianMatrix (P 0) *ᵥ v) < 0) ∧
        ¬ (shiftedPolarHessianMatrix (P 0)).PosSemidef ∧
        ¬ (-(shiftedPolarHessianMatrix (P 0))).PosSemidef) ∧
      ((covarianceMatrix (P (-1 / Real.sqrt 2) : Set (EuclideanSpace ℝ (Fin 2))) *
          covarianceMatrix
            (InnerProductSpace.oneSidedPolar
              (P (-1 / Real.sqrt 2) : Set (EuclideanSpace ℝ (Fin 2))))).trace = 1 / 8 ∧
        ∃ δ > 0, ∀ q ∈ Ioo (-1 / Real.sqrt 2) (-1 / Real.sqrt 2 + δ),
          (covarianceMatrix (P (-1 / Real.sqrt 2) : Set (EuclideanSpace ℝ (Fin 2))) *
            covarianceMatrix
              (InnerProductSpace.oneSidedPolar
                (P (-1 / Real.sqrt 2) : Set (EuclideanSpace ℝ (Fin 2))))).trace <
          (covarianceMatrix (P q : Set (EuclideanSpace ℝ (Fin 2))) *
            covarianceMatrix
              (InnerProductSpace.oneSidedPolar
                (P q : Set (EuclideanSpace ℝ (Fin 2))))).trace) :=
  ⟨criticalPentagon, continuousOn_criticalPentagon,
    fun q hq ↦ ⟨zero_mem_interior_criticalPentagon hq,
      fun _ _ ↦ mem_criticalPentagon_reflect hq, oneSidedPolar_criticalPentagon hq,
      pentagonVerts q (criticalCurve q), criticalPentagon_pentagon_vertices hq⟩,
    criticalPentagon_neg_inv_sqrt_two_equilateral,
    fun _ hq ↦ criticalPentagon_fderiv_zero hq,
    criticalPentagon_zero_saddle,
    criticalPentagon_trace_equilateral, criticalPentagon_trace_gt_equilateral⟩

end Papers.arxiv_2303_17794
