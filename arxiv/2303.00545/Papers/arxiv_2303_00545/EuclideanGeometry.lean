module

/- Source paper attribution (adapted work): Jack Dalton and Ognian Trifonov,
"Lattice Points Close to a Helix", arXiv:2303.00545 (2023-03-01),
https://arxiv.org/abs/2303.00545. Copyright (c) 2023 Jack Dalton and Ognian Trifonov.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
https://creativecommons.org/licenses/by/4.0/legalcode). Provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors or licensors is implied. -/

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerretMatrix
public import PaperLib.GroupTheory.ArithmeticLattice.EuclideanLattice
public import Mathlib.Geometry.Euclidean.Volume.Def
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Euclidean.Angle.Sphere
import Mathlib.Geometry.Euclidean.Volume.Triangle
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Triangle Area Perturbation, Schinzel's Circle Theorem, and Trigonometric Bounds

This module formalizes the planar and $n$-dimensional Euclidean triangle area machinery, the
standard-lattice area lower bound, Schinzel's theorem on lattice points on circular arcs, and the
elementary trigonometric estimates from Sections 1–2 of Dalton and Trifonov,
*Lattice Points Close to a Helix* (`arXiv:2303.00545`).

## Main declarations

- `Papers.arxiv_2303_00545.triangleArea`: area $\frac{1}{2}\sqrt{\|B-A\|^2\|C-A\|^2 -
  \langle B-A, C-A\rangle^2}$ of a possibly degenerate triangle $\triangle ABC$ in any real inner
  product space, with symmetry, rigid-motion invariance, `Affine.Triangle.volume` agreement, $3$-D
  cross-product formula, $2$-D determinant formula, and circumradius relation $S = abc / (4R)$.
- `Papers.arxiv_2303_00545.one_half_le_triangleArea_stdIntLattice`,
  `Papers.arxiv_2303_00545.one_half_le_triangleArea_stdIntLattice_fin_two`: Lemma `\ref{lem:1}`
  (non-collinear integer lattice triangles in $\mathbb{R}^3$ and $\mathbb{R}^2$ have area
  $\ge 1/2$).
- `Papers.arxiv_2303_00545.two_mul_radius_le_prod_dist_of_cospherical_stdIntLattice`,
  `Papers.arxiv_2303_00545.schinzel_circle_arc_stdIntLattice`: Theorem 1 (Schinzel, Pelczynski's
  proof): an arc of length $\sqrt[3]{2}\,R^{1/3}$ on a circle of radius $R > 0$ contains at most
  two integer lattice points.
- `Papers.arxiv_2303_00545.abs_triangleArea_sub_le`: Lemma `\ref{lem:tri1pt}` (single-vertex
  perturbation bound $|S - S_1| \le \delta |AB| / 2$).
- `Papers.arxiv_2303_00545.abs_triangleArea_sub_triangleArea_le`: Lemma `\ref{lem:4}`
  (three-vertex perturbation bound $|S - S_3| \le (|AB| + |AC| + |BC|)\delta / 2 + 3\delta^2 / 2$).
- `Papers.arxiv_2303_00545.sin_sub_mul_cos_pos_of_mem_Ioo`,
  `Papers.arxiv_2303_00545.sin_sub_mul_cos_lt_cube_div_three`,
  `Papers.arxiv_2303_00545.two_div_pi_mul_le_sin`: Lemma `\ref{lem:2}`
  ($0 < \sin x - x\cos x < x^3/3$ on $(0, \pi)$ and $\sin x \ge \frac{2}{\pi}x$ on $(0, \pi/2]$).
- `Papers.arxiv_2303_00545.sinc_half_sub_sq_le`: Lemma `\ref{T2}`
  ($(\frac{\sin(h_2/2)}{h_2/2} - \frac{\sin(h_1/2)}{h_1/2})^2 \le
  \frac{\max(h_1,h_2)^2}{144}(h_1 - h_2)^2$ on $(0, 2\pi)$).

## Source correspondence

- `main.tex`:
  - Theorem 1 (Schinzel, lines 123–147):
    `Papers.arxiv_2303_00545.two_mul_radius_le_prod_dist_of_cospherical_stdIntLattice`,
    `Papers.arxiv_2303_00545.schinzel_circle_arc_stdIntLattice`.
  - Lemma `\ref{lem:1}` (lines 213–222):
    `Papers.arxiv_2303_00545.one_half_le_triangleArea_stdIntLattice`.
  - Lemma `\ref{lem:tri1pt}` (lines 227–236):
    `Papers.arxiv_2303_00545.abs_triangleArea_sub_le`.
  - Lemma `\ref{lem:4}` (lines 238–263):
    `Papers.arxiv_2303_00545.abs_triangleArea_sub_triangleArea_le`.
  - Lemma `\ref{lem:2}` (lines 268–278):
    `Papers.arxiv_2303_00545.sin_sub_mul_cos_pos_of_mem_Ioo`,
    `Papers.arxiv_2303_00545.sin_sub_mul_cos_lt_cube_div_three`,
    `Papers.arxiv_2303_00545.two_div_pi_mul_le_sin`.
  - Lemma `\ref{T2}` (lines 399–417): `Papers.arxiv_2303_00545.sinc_half_sub_sq_le`.

## Formalization Notes

None for the results formalized in this module.
-/

public section

namespace Papers.arxiv_2303_00545

open InnerProductGeometry Matrix PaperLib Set WithLp
open scoped EuclideanGeometry EuclideanSpace Matrix RealInnerProductSpace

/-! ### Triangle Area in Real Inner Product Spaces -/

section TriangleArea

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The area $\frac{1}{2}\sqrt{\|B-A\|^2\|C-A\|^2 - \langle B-A, C-A\rangle^2}$ of the
possibly degenerate triangle $\triangle ABC$ in a real inner product space `E`. -/
noncomputable def triangleArea (A B C : E) : ℝ :=
  (1 / 2 : ℝ) * √(‖B - A‖ ^ 2 * ‖C - A‖ ^ 2 - ⟪B - A, C - A⟫ ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2303_00545.triangleArea`. -/
theorem triangleArea_def (A B C : E) :
    triangleArea A B C =
      (1 / 2 : ℝ) * √(‖B - A‖ ^ 2 * ‖C - A‖ ^ 2 - ⟪B - A, C - A⟫ ^ 2) := by
  rfl

private lemma triangleArea_radicand_nonneg (u v : E) :
    0 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫ ^ 2 := by
  have hcs := abs_real_inner_le_norm u v
  have hsq : ⟪u, v⟫ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    calc
      ⟪u, v⟫ ^ 2 = |⟪u, v⟫| ^ 2 := (sq_abs _).symm
      _ ≤ (‖u‖ * ‖v‖) ^ 2 := sq_le_sq' (by linarith [abs_nonneg ⟪u, v⟫]) hcs
  linarith [show (‖u‖ * ‖v‖) ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 by ring]

/-- Triangle area is always nonnegative. -/
theorem triangleArea_nonneg (A B C : E) : 0 ≤ triangleArea A B C := by
  rw [triangleArea_def]
  positivity

/-- Swapping the last two vertices preserves `Papers.arxiv_2303_00545.triangleArea`. -/
theorem triangleArea_swap_right (A B C : E) : triangleArea A C B = triangleArea A B C := by
  simp only [triangleArea_def, mul_comm (‖C - A‖ ^ 2), real_inner_comm (C - A) (B - A)]

/-- Cyclic permutation of vertices preserves `Papers.arxiv_2303_00545.triangleArea`:
$\mathrm{Area}(\triangle BCA) = \mathrm{Area}(\triangle ABC)$. -/
theorem triangleArea_cycle (A B C : E) : triangleArea B C A = triangleArea A B C := by
  simp only [triangleArea_def]
  congr 2
  have h1 : C - B = (C - A) - (B - A) := by abel
  have h2 : A - B = -(B - A) := by abel
  rw [h1, h2, norm_neg, inner_sub_left, inner_neg_right, inner_neg_right,
    real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm (C - A) (B - A)]
  ring

/-- Swapping the first two vertices preserves `Papers.arxiv_2303_00545.triangleArea`. -/
theorem triangleArea_swap_left (A B C : E) : triangleArea B A C = triangleArea A B C := by
  rw [← triangleArea_swap_right B A C, triangleArea_cycle A B C]

/-- `Papers.arxiv_2303_00545.triangleArea` vanishes if the first two vertices coincide. -/
@[simp, grind =]
theorem triangleArea_self_left (A C : E) : triangleArea A A C = 0 := by
  simp [triangleArea_def]

/-- `Papers.arxiv_2303_00545.triangleArea` vanishes if the last two vertices coincide. -/
@[simp, grind =]
theorem triangleArea_self_right (A B : E) : triangleArea A B B = 0 := by
  rw [← triangleArea_cycle A B B]
  exact triangleArea_self_left B A

/-- `Papers.arxiv_2303_00545.triangleArea` is invariant under affine rigid motions
$x \mapsto Q(x) + c$ for any linear isometry $Q : E \to_{\mathrm{li}} F$. -/
theorem triangleArea_rigidMotion {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (Q : E →ₗᵢ[ℝ] F) (c : F) (A B C : E) :
    triangleArea (Q A + c) (Q B + c) (Q C + c) = triangleArea A B C := by
  simp only [triangleArea_def, add_sub_add_right_eq_sub, ← map_sub, Q.norm_map, Q.inner_map_map]

/-- For an affinely independent triple `(A, B, C)` forming an `Affine.Triangle ℝ E`,
`Papers.arxiv_2303_00545.triangleArea A B C` agrees with `Affine.Simplex.volume`. -/
theorem triangleArea_eq_simplex_volume (t : Affine.Triangle ℝ E) :
    triangleArea (t.points 0) (t.points 1) (t.points 2) = t.volume := by
  have hvol := t.volume_eq_mul_sin (i₁ := 1) (i₂ := 0) (i₃ := 2) (by decide) (by decide)
    (by decide)
  rw [hvol, dist_comm (t.points 1) (t.points 0)]
  simp only [EuclideanGeometry.angle, vsub_eq_sub]
  have hsin := InnerProductGeometry.sin_angle_mul_norm_mul_norm (t.points 1 - t.points 0)
    (t.points 2 - t.points 0)
  rw [← dist_eq_norm_sub', ← dist_eq_norm_sub', real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← sq] at hsin
  have hsin' :
      Real.sin (InnerProductGeometry.angle (t.points 1 - t.points 0) (t.points 2 - t.points 0)) *
          dist (t.points 1) (t.points 0) * dist (t.points 2) (t.points 0) =
        √(‖t.points 1 - t.points 0‖ ^ 2 * ‖t.points 2 - t.points 0‖ ^ 2 -
          ⟪t.points 1 - t.points 0, t.points 2 - t.points 0⟫ ^ 2) := by
    rw [mul_assoc, dist_comm (t.points 1) (t.points 0), dist_comm (t.points 2) (t.points 0)]
    exact hsin
  rw [triangleArea_def]
  have hcomm :
      2⁻¹ * dist (t.points 0) (t.points 1) * dist (t.points 0) (t.points 2) *
          Real.sin (InnerProductGeometry.angle (t.points 1 - t.points 0)
            (t.points 2 - t.points 0)) =
        2⁻¹ * (Real.sin (InnerProductGeometry.angle (t.points 1 - t.points 0)
          (t.points 2 - t.points 0)) * dist (t.points 1) (t.points 0) *
          dist (t.points 2) (t.points 0)) := by
    rw [dist_comm (t.points 0) (t.points 1), dist_comm (t.points 0) (t.points 2)]
    ring
  rw [hcomm, hsin', one_div]

/-- In any real inner product space, `triangleArea A B C = 0` if and only if `A`, `B`, `C` are
collinear. -/
theorem triangleArea_eq_zero_iff_collinear (A B C : E) :
    triangleArea A B C = 0 ↔ Collinear ℝ ({A, B, C} : Set E) := by
  rw [triangleArea_def, mul_eq_zero, or_iff_right (by norm_num),
    Real.sqrt_eq_zero (triangleArea_radicand_nonneg _ _), sub_eq_zero]
  constructor
  · intro heq
    by_cases hAB : B - A = 0
    · have hBA : A = B := (sub_eq_zero.mp hAB).symm
      rw [hBA, Set.insert_idem]
      exact collinear_pair ℝ B C
    · by_cases hAC : C - A = 0
      · have hCA : A = C := (sub_eq_zero.mp hAC).symm
        have hset : ({A, B, C} : Set E) = {B, C} := by
          ext x; simp [hCA]
        rw [hset]
        exact collinear_pair ℝ B C
      · have hnorm_pos : 0 < ‖B - A‖ * ‖C - A‖ :=
          mul_pos (norm_pos_iff.mpr hAB) (norm_pos_iff.mpr hAC)
        have hdiv : |⟪B - A, C - A⟫ / (‖B - A‖ * ‖C - A‖)| = 1 := by
          rw [abs_div, abs_of_pos hnorm_pos, div_eq_one_iff_eq hnorm_pos.ne']
          refine (sq_eq_sq₀ (abs_nonneg _) hnorm_pos.le).mp ?_
          rw [sq_abs, mul_pow]
          exact heq.symm
        obtain ⟨_, r, _, hr⟩ :=
          (abs_real_inner_div_norm_mul_norm_eq_one_iff (B - A) (C - A)).mp hdiv
        rw [collinear_iff_of_mem (Set.mem_insert A _)]
        refine ⟨B - A, fun x hx ↦ ?_⟩
        rcases hx with rfl | rfl | hx
        · exact ⟨0, by simp⟩
        · exact ⟨1, by simp⟩
        · simp only [Set.mem_singleton_iff] at hx
          subst hx
          refine ⟨r, ?_⟩
          rw [← hr, vadd_eq_add, sub_add_cancel]
  · intro hcol
    rw [collinear_iff_of_mem (Set.mem_insert A _)] at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨rB, hrB⟩ := hv B (by simp)
    obtain ⟨rC, hrC⟩ := hv C (by simp)
    have hBv : B - A = rB • v := by rw [hrB, vadd_eq_add, add_sub_cancel_right]
    have hCv : C - A = rC • v := by rw [hrC, vadd_eq_add, add_sub_cancel_right]
    rw [hBv, hCv, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, real_inner_self_eq_norm_sq, mul_pow, mul_pow,
      sq_abs, sq_abs]
    ring

/-- Strict positivity of `Papers.arxiv_2303_00545.triangleArea` characterizes non-collinearity:
$0 < \mathrm{Area}(\triangle ABC) \iff \neg\mathrm{Collinear}_{\mathbb{R}}\{A, B, C\}$. -/
theorem triangleArea_pos_iff_not_collinear (A B C : E) :
    0 < triangleArea A B C ↔ ¬ Collinear ℝ ({A, B, C} : Set E) := by
  rw [← triangleArea_eq_zero_iff_collinear]
  exact ⟨ne_of_gt, fun hne ↦ lt_of_le_of_ne (triangleArea_nonneg A B C) (Ne.symm hne)⟩

/-! ### Lemma 6 (`lem:tri1pt`) and Lemma 7 (`lem:4`): Vertex Perturbation Bounds -/

/-- **Single-vertex triangle area perturbation bound**: for any points `A B C C₁` in a real inner
product space `E` and `δ : ℝ` with `dist C C₁ ≤ δ`, $|S - S_1| \le \frac{\delta |AB|}{2}$. -/
theorem abs_triangleArea_sub_le (A B C C₁ : E) {δ : ℝ} (hδ : dist C C₁ ≤ δ) :
    |triangleArea A B C - triangleArea A B C₁| ≤ δ * dist A B / 2 := by
  by_cases hAB : B - A = 0
  · have hBA : A = B := (sub_eq_zero.mp hAB).symm
    subst hBA
    simp [dist_self]
  · let u := B - A
    let e := ‖u‖⁻¹ • u
    have hu0 : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hAB
    have he_norm : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hu0]
    have hproj_norm : ∀ P : E,
        triangleArea A B P = (1 / 2 : ℝ) * ‖u‖ * ‖(P - A) - ⟪P - A, e⟫ • e‖ := fun P ↦ by
      rw [triangleArea_def]
      have hsq :
          ‖u‖ ^ 2 * ‖P - A‖ ^ 2 - ⟪u, P - A⟫ ^ 2 =
            (‖u‖ * ‖(P - A) - ⟪P - A, e⟫ • e‖) ^ 2 := by
        have hperp :
            ‖(P - A) - ⟪P - A, e⟫ • e‖ ^ 2 = ‖P - A‖ ^ 2 - ⟪P - A, e⟫ ^ 2 := by
          rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, he_norm, mul_one,
            sq_abs]
          ring
        have hue : ‖u‖ * ⟪P - A, e⟫ = ⟪u, P - A⟫ := by
          rw [real_inner_smul_right, real_inner_comm (P - A) u]
          field_simp [hu0]
        rw [mul_pow, hperp, mul_sub, ← mul_pow, ← hue]
        ring
      rw [hsq, Real.sqrt_sq (by positivity), mul_assoc]
    let proj : E → E := fun v ↦ v - ⟪v, e⟫ • e
    have hproj_sub : proj (C - A) - proj (C₁ - A) = proj (C - C₁) := by
      simp only [proj, inner_sub_left, sub_smul]
      abel
    have hproj_le : ‖proj (C - C₁)‖ ≤ ‖C - C₁‖ := by
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      have hperp : ‖proj (C - C₁)‖ ^ 2 = ‖C - C₁‖ ^ 2 - ⟪C - C₁, e⟫ ^ 2 := by
        simp only [proj]
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, he_norm, mul_one,
          sq_abs]
        ring
      linarith [sq_nonneg ⟪C - C₁, e⟫]
    have hrev : |‖proj (C - A)‖ - ‖proj (C₁ - A)‖| ≤ dist C C₁ := by
      calc
        |‖proj (C - A)‖ - ‖proj (C₁ - A)‖| ≤ ‖proj (C - A) - proj (C₁ - A)‖ :=
            abs_norm_sub_norm_le _ _
        _ = ‖proj (C - C₁)‖ := by rw [hproj_sub]
        _ ≤ ‖C - C₁‖ := hproj_le
        _ = dist C C₁ := (dist_eq_norm C C₁).symm
    rw [hproj_norm C, hproj_norm C₁, ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity), dist_comm A B, dist_eq_norm B A]
    have h1 : (1 / 2 : ℝ) * ‖u‖ * |‖proj (C - A)‖ - ‖proj (C₁ - A)‖| ≤
        (1 / 2 : ℝ) * ‖u‖ * δ :=
      mul_le_mul_of_nonneg_left (hrev.trans hδ) (by positivity)
    change (1 / 2 : ℝ) * ‖u‖ * |‖proj (C - A)‖ - ‖proj (C₁ - A)‖| ≤ δ * ‖u‖ / 2
    linarith

/-- **Three-vertex triangle area perturbation bound**: if `dist A A₁ ≤ δ`, `dist B B₁ ≤ δ`, and
`dist C C₁ ≤ δ` in a real inner product space `E`, then
$|S - S_3| \le \frac{(|AB| + |AC| + |BC|)\delta}{2} + \frac{3\delta^2}{2}$. -/
theorem abs_triangleArea_sub_triangleArea_le (A B C A₁ B₁ C₁ : E) {δ : ℝ}
    (hA : dist A A₁ ≤ δ) (hB : dist B B₁ ≤ δ) (hC : dist C C₁ ≤ δ) :
    |triangleArea A B C - triangleArea A₁ B₁ C₁| ≤
      (dist A B + dist A C + dist B C) * δ / 2 + 3 * δ ^ 2 / 2 := by
  have h1 : |triangleArea A B C - triangleArea A B C₁| ≤ δ * dist A B / 2 :=
    abs_triangleArea_sub_le A B C C₁ hC
  have h2 : |triangleArea A B C₁ - triangleArea A B₁ C₁| ≤ δ * dist A C₁ / 2 := by
    rw [← triangleArea_swap_right A B C₁, ← triangleArea_swap_right A B₁ C₁]
    exact abs_triangleArea_sub_le A C₁ B B₁ hB
  have h3 : |triangleArea A B₁ C₁ - triangleArea A₁ B₁ C₁| ≤ δ * dist B₁ C₁ / 2 := by
    rw [← triangleArea_cycle A B₁ C₁, ← triangleArea_cycle A₁ B₁ C₁]
    exact abs_triangleArea_sub_le B₁ C₁ A A₁ hA
  have htri1 : dist A C₁ ≤ dist A C + δ := (dist_triangle A C C₁).trans (by linarith)
  have htri2 : dist B₁ C₁ ≤ dist B C + 2 * δ := by
    linarith [dist_triangle B₁ B C₁, dist_triangle B C C₁, dist_comm B₁ B]
  have hδ0 : 0 ≤ δ := dist_nonneg.trans hA
  have hsum :
      |triangleArea A B C - triangleArea A₁ B₁ C₁| ≤
        |triangleArea A B C - triangleArea A B C₁| +
          |triangleArea A B C₁ - triangleArea A B₁ C₁| +
          |triangleArea A B₁ C₁ - triangleArea A₁ B₁ C₁| := by
    have hsplit : triangleArea A B C - triangleArea A₁ B₁ C₁ =
        (triangleArea A B C - triangleArea A B C₁) +
          ((triangleArea A B C₁ - triangleArea A B₁ C₁) +
            (triangleArea A B₁ C₁ - triangleArea A₁ B₁ C₁)) := by ring
    rw [hsplit]
    linarith [abs_add_le (triangleArea A B C - triangleArea A B C₁)
      ((triangleArea A B C₁ - triangleArea A B₁ C₁) +
        (triangleArea A B₁ C₁ - triangleArea A₁ B₁ C₁)),
      abs_add_le (triangleArea A B C₁ - triangleArea A B₁ C₁)
        (triangleArea A B₁ C₁ - triangleArea A₁ B₁ C₁)]
  have hcomb :
      δ * dist A B / 2 + δ * dist A C₁ / 2 + δ * dist B₁ C₁ / 2 ≤
        δ * dist A B / 2 + δ * (dist A C + δ) / 2 + δ * (dist B C + 2 * δ) / 2 := by
    nlinarith [hδ0, htri1, htri2]
  linarith

end TriangleArea

/-! ### Formulas in $\mathbb{R}^2$ and $\mathbb{R}^3$, Lemma 5 (`lem:1`), and Schinzel's Theorem -/

section DimensionSpecificAndSchinzel

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- In $\mathbb{R}^3$, triangle area equals half the Euclidean norm of the cross product:
$\mathrm{Area}(\triangle ABC) = \frac{1}{2}\|(B - A) \times (C - A)\|$. -/
theorem triangleArea_eq_half_norm_cross3 (A B C : ℝ³) :
    triangleArea A B C = (1 / 2 : ℝ) * ‖cross3 (B - A) (C - A)‖ := by
  rw [triangleArea_def, ← norm_cross3_sq, Real.sqrt_sq (norm_nonneg _)]

/-- In $\mathbb{R}^2$, triangle area equals half the absolute value of the $3 \times 3$ homogeneous
determinant:
$\mathrm{Area}(\triangle ABC) = \frac{1}{2}\left|\det\begin{pmatrix} x_1 & y_1 & 1 \\
x_2 & y_2 & 1 \\ x_3 & y_3 & 1 \end{pmatrix}\right|$. -/
theorem triangleArea_eq_half_abs_det (A B C : ℝ²) :
    triangleArea A B C =
      (1 / 2 : ℝ) *
        |Matrix.det (Matrix.of
          ![![A.ofLp 0, A.ofLp 1, 1], ![B.ofLp 0, B.ofLp 1, 1],
            ![C.ofLp 0, C.ofLp 1, 1]])| := by
  rw [triangleArea_def]
  have hdet :
      Matrix.det (Matrix.of
        ![![A.ofLp 0, A.ofLp 1, 1], ![B.ofLp 0, B.ofLp 1, 1],
          ![C.ofLp 0, C.ofLp 1, 1]]) =
        (B.ofLp 0 - A.ofLp 0) * (C.ofLp 1 - A.ofLp 1) -
          (C.ofLp 0 - A.ofLp 0) * (B.ofLp 1 - A.ofLp 1) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have hsq :
      ‖B - A‖ ^ 2 * ‖C - A‖ ^ 2 - ⟪B - A, C - A⟫ ^ 2 =
        ((B.ofLp 0 - A.ofLp 0) * (C.ofLp 1 - A.ofLp 1) -
          (C.ofLp 0 - A.ofLp 0) * (B.ofLp 1 - A.ofLp 1)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    simp only [Fin.sum_univ_two, Fin.isValue, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      dotProduct]
    ring
  rw [hdet, hsq, Real.sqrt_sq_eq_abs]

/-- Three distinct points on a circle of positive radius in a real inner product space are not
collinear. -/
theorem not_collinear_of_distinct_mem_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {center A B C : E} {R : ℝ}
    (hA : dist A center = R) (hB : dist B center = R) (hC : dist C center = R)
    (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C) :
    ¬ Collinear ℝ ({A, B, C} : Set E) := by
  intro hcol
  rw [collinear_iff_of_mem (Set.mem_insert A _)] at hcol
  obtain ⟨w, hw⟩ := hcol
  obtain ⟨rB, hrB⟩ := hw B (by simp)
  obtain ⟨rC, hrC⟩ := hw C (by simp)
  have hBv : B - A = rB • w := by rw [hrB, vadd_eq_add, add_sub_cancel_right]
  have hCv : C - A = rC • w := by rw [hrC, vadd_eq_add, add_sub_cancel_right]
  have hrB_ne : rB ≠ 0 := by
    rintro rfl
    rw [zero_smul, sub_eq_zero] at hBv
    exact hAB hBv.symm
  let t : ℝ := rC / rB
  have ht : C - A = t • (B - A) := by
    rw [hBv, hCv, smul_smul, div_mul_cancel₀ rC hrB_ne]
  let u := A - center
  let v := B - A
  have hv0 : v ≠ 0 := sub_ne_zero.mpr hAB.symm
  have hnorm_v : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.mpr hv0) 2
  have hu_sq : ‖u‖ ^ 2 = R ^ 2 := by rw [← dist_eq_norm A center, hA]
  have hB_sq : ‖u + v‖ ^ 2 = R ^ 2 := by
    have : u + v = B - center := by dsimp [u, v]; abel
    rw [this, ← dist_eq_norm B center, hB]
  have hC_sq : ‖u + t • v‖ ^ 2 = R ^ 2 := by
    have : u + t • v = C - center := by dsimp [u, v]; rw [← ht]; abel
    rw [this, ← dist_eq_norm C center, hC]
  have huv : 2 * ⟪u, v⟫ + ‖v‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, hu_sq] at hB_sq
    linarith
  have htv : t * (t - 1) * ‖v‖ ^ 2 = 0 := by
    rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, hu_sq, mul_pow, sq_abs]
      at hC_sq
    linear_combination hC_sq - t * huv
  rcases mul_eq_zero.mp htv with ht01 | hv_sq0
  · rcases mul_eq_zero.mp ht01 with ht0 | ht1
    · rw [ht0, zero_smul] at ht
      exact hAC (sub_eq_zero.mp ht).symm
    · have ht1' : t = 1 := sub_eq_zero.mp ht1
      rw [ht1', one_smul] at ht
      exact hBC (sub_eq_zero.mp
        (by rw [show B - C = (B - A) - (C - A) by abel, ht, sub_self]))
  · linarith

/-- **Heron / circumradius triangle area formula on a planar circle**: if three distinct points
`A B C : ℝ²` lie on a circle of center `center` and radius `R > 0`, then
$\mathrm{Area}(\triangle ABC) = \frac{|AB|\cdot |BC|\cdot |AC|}{4 R}$. -/
theorem triangleArea_eq_prod_dist_div_four_radius {center A B C : ℝ²} {R : ℝ}
    (hR : 0 < R) (hA : dist A center = R) (hB : dist B center = R) (hC : dist C center = R)
    (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C) :
    triangleArea A B C = dist A B * dist B C * dist A C / (4 * R) := by
  have hncol := not_collinear_of_distinct_mem_sphere hA hB hC hAB hBC hAC
  have hind : AffineIndependent ℝ ![A, B, C] :=
    (collinear_iff_not_affineIndependent_set (p₁ := A) (p₂ := B) (p₃ := C)).not_left.mp hncol
  let t : Affine.Triangle ℝ ℝ² := ⟨![A, B, C], hind⟩
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ ℝ² + 1 := by simp
  have hspan : affineSpan ℝ (Set.range t.points) = ⊤ :=
    (t.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one (V := ℝ²)).mpr hcard
  have hcenter_mem : center ∈ affineSpan ℝ (Set.range t.points) := by rw [hspan]; trivial
  have hcirc : R = t.circumradius := t.eq_circumradius_of_dist_eq hcenter_mem fun i ↦ by
    fin_cases i
    · simpa [t, dist_comm] using hA
    · simpa [t, dist_comm] using hB
    · simpa [t, dist_comm] using hC
  have hvol1 : triangleArea A B C = t.volume := triangleArea_eq_simplex_volume t
  have hvol2 :
      t.volume =
        2⁻¹ * dist A B * dist B C * Real.sin (∠ A B C) :=
    t.volume_eq_mul_sin (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  have hsin :
      dist A C / Real.sin (∠ A B C) = 2 * R := by
    rw [hcirc]
    exact t.dist_div_sin_angle_eq_two_mul_circumradius (i₁ := 0) (i₂ := 1) (i₃ := 2)
      (by decide) (by decide) (by decide)
  have hsin_ne : Real.sin (∠ A B C) ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hsin
    linarith
  have hsin_eq : Real.sin (∠ A B C) = dist A C / (2 * R) := by
    field_simp [hsin_ne, hR.ne'] at hsin ⊢
    linarith
  rw [hvol1, hvol2, hsin_eq]
  field_simp [hR.ne']
  ring

/-- The area of a non-collinear integer lattice triangle in $\mathbb{R}^3$ is at least
$\frac{1}{2}$. -/
theorem one_half_le_triangleArea_stdIntLattice {A B C : ℝ³}
    (hA : A ∈ EuclideanLattice.stdIntLattice 3) (hB : B ∈ EuclideanLattice.stdIntLattice 3)
    (hC : C ∈ EuclideanLattice.stdIntLattice 3) (hncol : ¬ Collinear ℝ ({A, B, C} : Set ℝ³)) :
    (1 / 2 : ℝ) ≤ triangleArea A B C := by
  have hpos : 0 < triangleArea A B C := (triangleArea_pos_iff_not_collinear A B C).mpr hncol
  rw [triangleArea_eq_half_norm_cross3] at hpos ⊢
  have hcross_ne : cross3 (B - A) (C - A) ≠ 0 := by
    intro h0
    rw [h0, norm_zero, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  rw [EuclideanLattice.mem_stdIntLattice_iff] at hA hB hC
  have hcoord : ∀ i : Fin 3, ∃ m : ℤ, (cross3 (B - A) (C - A)).ofLp i = m := fun i ↦ by
    obtain ⟨ax, hax⟩ := hA 0
    obtain ⟨ay, hay⟩ := hA 1
    obtain ⟨az, haz⟩ := hA 2
    obtain ⟨bx, hbx⟩ := hB 0
    obtain ⟨by_, hby⟩ := hB 1
    obtain ⟨bz, hbz⟩ := hB 2
    obtain ⟨cx, hcx⟩ := hC 0
    obtain ⟨cy, hcy⟩ := hC 1
    obtain ⟨cz, hcz⟩ := hC 2
    fin_cases i
    · refine ⟨(by_ - ay) * (cz - az) - (bz - az) * (cy - ay), ?_⟩
      dsimp
      rw [cross3_apply_zero]
      push_cast
      simp [PiLp.sub_apply, hay, haz, hby, hbz, hcy, hcz]
    · refine ⟨(bz - az) * (cx - ax) - (bx - ax) * (cz - az), ?_⟩
      dsimp
      rw [cross3_apply_one]
      push_cast
      simp [PiLp.sub_apply, hax, haz, hbx, hbz, hcx, hcz]
    · refine ⟨(bx - ax) * (cy - ay) - (by_ - ay) * (cx - ax), ?_⟩
      dsimp
      rw [cross3_apply_two]
      push_cast
      simp [PiLp.sub_apply, hax, hay, hbx, hby, hcx, hcy]
  have hmem : cross3 (B - A) (C - A) ∈ EuclideanLattice.stdIntLattice 3 :=
    EuclideanLattice.mem_stdIntLattice_iff.mpr hcoord
  have h1 : (1 : ℝ) ≤ ‖cross3 (B - A) (C - A)‖ := by
    rw [← EuclideanLattice.shortestVector_stdIntLattice (k := 3) (by decide)]
    exact EuclideanLattice.shortestVector_le_norm hmem hcross_ne
  linarith

/-- Planar integer lattice triangle lower bound: the area of a non-collinear integer lattice
triangle in $\mathbb{R}^2$ is at least $\frac{1}{2}$. -/
theorem one_half_le_triangleArea_stdIntLattice_fin_two {A B C : ℝ²}
    (hA : A ∈ EuclideanLattice.stdIntLattice 2) (hB : B ∈ EuclideanLattice.stdIntLattice 2)
    (hC : C ∈ EuclideanLattice.stdIntLattice 2) (hncol : ¬ Collinear ℝ ({A, B, C} : Set ℝ²)) :
    (1 / 2 : ℝ) ≤ triangleArea A B C := by
  have hpos : 0 < triangleArea A B C := (triangleArea_pos_iff_not_collinear A B C).mpr hncol
  rw [triangleArea_eq_half_abs_det] at hpos ⊢
  rw [EuclideanLattice.mem_stdIntLattice_iff] at hA hB hC
  obtain ⟨x₁, hx₁⟩ := hA 0
  obtain ⟨y₁, hy₁⟩ := hA 1
  obtain ⟨x₂, hx₂⟩ := hB 0
  obtain ⟨y₂, hy₂⟩ := hB 1
  obtain ⟨x₃, hx₃⟩ := hC 0
  obtain ⟨y₃, hy₃⟩ := hC 1
  let d : ℤ := (x₂ - x₁) * (y₃ - y₁) - (x₃ - x₁) * (y₂ - y₁)
  have hd_eq :
      Matrix.det (Matrix.of ![![A.ofLp 0, A.ofLp 1, 1], ![B.ofLp 0, B.ofLp 1, 1],
        ![C.ofLp 0, C.ofLp 1, 1]]) = (d : ℝ) := by
    rw [Matrix.det_fin_three]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hx1' : A.ofLp 0 = x₁ := hx₁
    have hy1' : A.ofLp 1 = y₁ := hy₁
    have hx2' : B.ofLp 0 = x₂ := hx₂
    have hy2' : B.ofLp 1 = y₂ := hy₂
    have hx3' : C.ofLp 0 = x₃ := hx₃
    have hy3' : C.ofLp 1 = y₃ := hy₃
    rw [hx1', hy1', hx2', hy2', hx3', hy3']
    push_cast [d]
    ring
  rw [hd_eq] at hpos ⊢
  have hd_ne : d ≠ 0 := by
    intro hd0
    simp [hd0] at hpos
  have hd_abs : (1 : ℝ) ≤ |(d : ℝ)| := by
    exact_mod_cast Int.one_le_abs hd_ne
  linarith

/-- **Pelczynski's lattice-chord inequality**: for three distinct integer lattice points
$A, B, C \in \mathbb{Z}^2$ on a circle of radius $R > 0$, $|AB| \cdot |BC| \cdot |AC| \ge 2R$. -/
theorem two_mul_radius_le_prod_dist_of_cospherical_stdIntLattice {center A B C : ℝ²} {R : ℝ}
    (hR : 0 < R) (hA : A ∈ EuclideanLattice.stdIntLattice 2)
    (hB : B ∈ EuclideanLattice.stdIntLattice 2) (hC : C ∈ EuclideanLattice.stdIntLattice 2)
    (hAs : dist A center = R) (hBs : dist B center = R) (hCs : dist C center = R)
    (hAB : A ≠ B) (hBC : B ≠ C) (hAC : A ≠ C) :
    2 * R ≤ dist A B * dist B C * dist A C := by
  have hncol := not_collinear_of_distinct_mem_sphere hAs hBs hCs hAB hBC hAC
  have harea := one_half_le_triangleArea_stdIntLattice_fin_two hA hB hC hncol
  rw [triangleArea_eq_prod_dist_div_four_radius hR hAs hBs hCs hAB hBC hAC] at harea
  have h1 : (1 / 2 : ℝ) * (4 * R) ≤
      (dist A B * dist B C * dist A C / (4 * R)) * (4 * R) :=
    mul_le_mul_of_nonneg_right harea (by positivity)
  rw [div_mul_cancel₀ _ (by positivity)] at h1
  linarith

private lemma exists_three_of_two_lt_encard {α : Type*} {S : Set α}
    (hlt : (2 : ℕ∞) < S.encard) :
    ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, A ≠ B ∧ B ≠ C ∧ A ≠ C := by
  by_cases hfin : S.Finite
  · have hcard : 2 < hfin.toFinset.card := by
      have henc : S.encard = (hfin.toFinset.card : ℕ∞) := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset]
      rw [henc] at hlt
      exact_mod_cast hlt
    obtain ⟨A, hA', B, hB', C, hC', hAB, hAC, hBC⟩ := Finset.two_lt_card.mp hcard
    exact ⟨A, hfin.mem_toFinset.mp hA', B, hfin.mem_toFinset.mp hB',
      C, hfin.mem_toFinset.mp hC', hAB, hBC, hAC⟩
  · obtain ⟨t, htS, hcard⟩ := Set.Infinite.exists_subset_card_eq hfin 3
    obtain ⟨A, hA', B, hB', C, hC', hAB, hAC, hBC⟩ :=
      Finset.two_lt_card.mp (by omega : 2 < t.card)
    exact ⟨A, htS hA', B, htS hB', C, htS hC', hAB, hBC, hAC⟩

/-- **Schinzel's circular-arc lattice bound**: an arc of length $\sqrt[3]{2}\,R^{1/3}$ on a circle
of radius $R > 0$ contains no more than two integer lattice points in $\mathbb{Z}^2$. -/
theorem schinzel_circle_arc_stdIntLattice {center : ℝ²} {R θ₀ θ₁ : ℝ}
    (hR : 0 < R)
    (hlen : R * (θ₁ - θ₀) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) * R ^ ((1 : ℝ) / 3)) :
    let arc : Set ℝ² :=
      (fun θ ↦ center + toLp 2 ![R * Real.cos θ, R * Real.sin θ]) '' Set.Icc θ₀ θ₁
    (arc ∩ (EuclideanLattice.stdIntLattice 2 : Set ℝ²)).encard ≤ 2 := by
  intro arc
  by_contra hgt
  obtain ⟨A, hA, B, hB, C, hC, hAB, hBC, hAC⟩ :=
    exists_three_of_two_lt_encard (lt_of_not_ge hgt)
  obtain ⟨⟨tA, htA, rfl⟩, hAL⟩ := hA
  obtain ⟨⟨tB, htB, rfl⟩, hBL⟩ := hB
  obtain ⟨⟨tC, htC, rfl⟩, hCL⟩ := hC
  let pt : ℝ → ℝ² := fun θ ↦ center + toLp 2 ![R * Real.cos θ, R * Real.sin θ]
  have hdist_sphere : ∀ θ : ℝ, dist (pt θ) center = R := fun θ ↦ by
    rw [dist_eq_norm, add_sub_cancel_left]
    refine (sq_eq_sq₀ (norm_nonneg _) hR.le).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    linear_combination R ^ 2 * Real.cos_sq_add_sin_sq θ
  have hchord : ∀ α β : ℝ, α < β → dist (pt α) (pt β) < R * (β - α) := fun α β hαβ ↦ by
    have hsq : dist (pt α) (pt β) ^ 2 = (2 * R * Real.sin ((β - α) / 2)) ^ 2 := by
      have hdiff_cos :
          dist (pt α) (pt β) ^ 2 =
            R ^ 2 * (2 - 2 * (Real.cos β * Real.cos α + Real.sin β * Real.sin α)) := by
        rw [dist_eq_norm]
        simp only [pt, add_sub_add_left_eq_sub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        linear_combination R ^ 2 * (Real.sin_sq_add_cos_sq α + Real.sin_sq_add_cos_sq β)
      have hcos_half : Real.cos (β - α) = 1 - 2 * Real.sin ((β - α) / 2) ^ 2 := by
        have htm := Real.cos_two_mul ((β - α) / 2)
        have h2 : 2 * ((β - α) / 2) = β - α := by ring
        have hcs : Real.cos ((β - α) / 2) ^ 2 = 1 - Real.sin ((β - α) / 2) ^ 2 := by
          linarith [Real.sin_sq_add_cos_sq ((β - α) / 2)]
        rw [h2, hcs] at htm
        linarith
      rw [hdiff_cos, ← Real.cos_sub β α, hcos_half]
      ring
    have hsin_lt : |Real.sin ((β - α) / 2)| < (β - α) / 2 := by
      have hu : 0 < (β - α) / 2 := by linarith
      by_cases hu1 : (β - α) / 2 ≤ 1
      · by_cases hsin_nonneg : 0 ≤ Real.sin ((β - α) / 2)
        · rw [abs_of_nonneg hsin_nonneg]
          exact Real.sin_lt hu
        · have hlt0 : Real.sin ((β - α) / 2) < 0 := lt_of_not_ge hsin_nonneg
          have hsin_pos : 0 < Real.sin ((β - α) / 2) :=
            Real.sin_pos_of_pos_of_lt_pi hu (by linarith [Real.two_le_pi])
          linarith
      · have hu1' : 1 < (β - α) / 2 := lt_of_not_ge hu1
        exact (Real.abs_sin_le_one _).trans_lt hu1'
    have hdist_eq : dist (pt α) (pt β) = 2 * R * |Real.sin ((β - α) / 2)| := by
      refine (sq_eq_sq₀ dist_nonneg (by positivity)).mp ?_
      rw [hsq, mul_pow, mul_pow, mul_pow, mul_pow, ← sq_abs (Real.sin ((β - α) / 2))]
    rw [hdist_eq]
    calc
      2 * R * |Real.sin ((β - α) / 2)| < 2 * R * ((β - α) / 2) :=
          mul_lt_mul_of_pos_left hsin_lt (by positivity)
      _ = R * (β - α) := by ring
  have hdist_lt_len : ∀ α ∈ Set.Icc θ₀ θ₁, ∀ β ∈ Set.Icc θ₀ θ₁, α ≠ β →
      dist (pt α) (pt β) < (2 : ℝ) ^ ((1 : ℝ) / 3) * R ^ ((1 : ℝ) / 3) := by
    intro α hα β hβ hne
    rcases lt_or_gt_of_ne hne with hlt_ab | hgt_ab
    · calc
        dist (pt α) (pt β) < R * (β - α) := hchord α β hlt_ab
        _ ≤ R * (θ₁ - θ₀) := mul_le_mul_of_nonneg_left (by linarith [hα.1, hβ.2]) hR.le
        _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) * R ^ ((1 : ℝ) / 3) := hlen
    · rw [dist_comm]
      calc
        dist (pt β) (pt α) < R * (α - β) := hchord β α hgt_ab
        _ ≤ R * (θ₁ - θ₀) := mul_le_mul_of_nonneg_left (by linarith [hβ.1, hα.2]) hR.le
        _ ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) * R ^ ((1 : ℝ) / 3) := hlen
  have htAB : tA ≠ tB := fun h ↦ hAB (by simp [h])
  have htBC : tB ≠ tC := fun h ↦ hBC (by simp [h])
  have htAC : tA ≠ tC := fun h ↦ hAC (by simp [h])
  have hd1 := hdist_lt_len tA htA tB htB htAB
  have hd2 := hdist_lt_len tB htB tC htC htBC
  have hd3 := hdist_lt_len tA htA tC htC htAC
  set L : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3) * R ^ ((1 : ℝ) / 3)
  have hprod_lt : dist (pt tA) (pt tB) * dist (pt tB) (pt tC) * dist (pt tA) (pt tC) < L ^ 3 := by
    have hLpos : 0 < L := by positivity
    have hab : dist (pt tA) (pt tB) * dist (pt tB) (pt tC) < L * L :=
      mul_lt_mul hd1 hd2.le (dist_pos.mpr hBC) hLpos.le
    calc
      dist (pt tA) (pt tB) * dist (pt tB) (pt tC) * dist (pt tA) (pt tC)
          < (L * L) * L := mul_lt_mul hab hd3.le (dist_pos.mpr hAC) (mul_pos hLpos hLpos).le
      _ = L ^ 3 := by ring
  have hL3 : L ^ 3 = 2 * R := by
    dsimp [L]
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast, ← Real.rpow_mul hR.le]
    norm_num
  have hpel := two_mul_radius_le_prod_dist_of_cospherical_stdIntLattice hR hAL hBL hCL
    (hdist_sphere tA) (hdist_sphere tB) (hdist_sphere tC) hAB hBC hAC
  linarith

end DimensionSpecificAndSchinzel

section TrigEstimates

open Real
open scoped Real

/-! ### Lemma 8 (`lem:2`) and Lemma 10 (`T2`): Trigonometric Estimates -/

/-- For all $x \in (0, \pi)$, $0 < \sin x - x \cos x$. -/
theorem sin_sub_mul_cos_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Ioo 0 π) :
    0 < sin x - x * cos x := by
  let f : ℝ → ℝ := fun t ↦ sin t - t * cos t
  have hf_cont : ContinuousOn f (Icc 0 π) :=
    (continuous_sin.sub (continuous_id.mul continuous_cos)).continuousOn
  have hf_deriv : ∀ t ∈ Ioo 0 π, HasDerivAt f (t * sin t) t := fun t _ ↦ by
    have h1 := hasDerivAt_sin t
    have h2 := (hasDerivAt_id' t).mul (hasDerivAt_cos t)
    convert h1.sub h2 using 1
    ring
  have hmono : StrictMonoOn f (Icc 0 π) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 π) hf_cont fun t ht ↦ by
      rw [interior_Icc] at ht
      rw [(hf_deriv t ht).deriv]
      exact mul_pos ht.1 (sin_pos_of_pos_of_lt_pi ht.1 ht.2)
  have hf0 : f 0 = 0 := by simp [f]
  rw [← hf0]
  exact hmono (by simp [pi_pos.le]) ⟨hx.1.le, hx.2.le⟩ hx.1

/-- For all $x > 0$, $\sin x - x \cos x < \frac{x^3}{3}$. -/
theorem sin_sub_mul_cos_lt_cube_div_three {x : ℝ} (hx : 0 < x) :
    sin x - x * cos x < x ^ 3 / 3 := by
  let g : ℝ → ℝ := fun t ↦ sin t - t * cos t - t ^ 3 / 3
  have hg_cont : ContinuousOn g (Ici 0) :=
    ((continuous_sin.sub (continuous_id.mul continuous_cos)).sub
      ((continuous_pow 3).div_const 3)).continuousOn
  have hg_deriv : ∀ t ∈ Ioi (0 : ℝ), HasDerivAt g (t * (sin t - t)) t := fun t _ ↦ by
    have h1 := (hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t))
    have h2 := ((hasDerivAt_id' t).pow 3).div_const 3
    convert h1.sub h2 using 1
    ring
  have hanti : StrictAntiOn g (Ici 0) :=
    strictAntiOn_of_deriv_neg (convex_Ici 0) hg_cont fun t ht ↦ by
      rw [interior_Ici] at ht
      rw [(hg_deriv t ht).deriv]
      exact mul_neg_of_pos_of_neg ht (sub_neg.mpr (sin_lt ht))
  have hg0 : g 0 = 0 := by simp [g]
  have hlt := hanti (by simp : (0 : ℝ) ∈ Ici 0) hx.le hx
  rw [hg0] at hlt
  linarith [show g x = sin x - x * cos x - x ^ 3 / 3 from rfl]

/-- Jordan's inequality on $[0, \pi / 2]$: for all $0 \le x \le \pi / 2$,
$\frac{2}{\pi} x \le \sin x$. -/
theorem two_div_pi_mul_le_sin {x : ℝ} (hx0 : 0 ≤ x) (hxpi : x ≤ π / 2) :
    2 / π * x ≤ sin x :=
  mul_le_sin hx0 hxpi

/-- Mean-value bound on sinc differences: for $h_1, h_2 \in (0, 2\pi)$,
$$\left(\frac{\sin(h_2/2)}{h_2/2} - \frac{\sin(h_1/2)}{h_1/2}\right)^2 \le
  \frac{\max(h_1, h_2)^2}{144}(h_1 - h_2)^2.$$ -/
theorem sinc_half_sub_sq_le {h₁ h₂ : ℝ} (hh₁ : h₁ ∈ Ioo 0 (2 * π)) (hh₂ : h₂ ∈ Ioo 0 (2 * π)) :
    (sin (h₂ / 2) / (h₂ / 2) - sin (h₁ / 2) / (h₁ / 2)) ^ 2 ≤
      (max h₁ h₂) ^ 2 / 144 * (h₁ - h₂) ^ 2 := by
  rcases eq_or_ne h₁ h₂ with rfl | hne
  · simp
  · have hbound : ∀ u v : ℝ, u ∈ Ioo 0 (2 * π) → v ∈ Ioo 0 (2 * π) → u < v →
        (sin (v / 2) / (v / 2) - sin (u / 2) / (u / 2)) ^ 2 ≤
          (max u v) ^ 2 / 144 * (u - v) ^ 2 := by
      intro u v hu hv huv
      let a := u / 2
      let b := v / 2
      have hab : a < b := by dsimp [a, b]; linarith
      have ha_mem : a ∈ Ioo 0 π := ⟨by dsimp [a]; linarith [hu.1], by dsimp [a]; linarith [hu.2]⟩
      have hb_mem : b ∈ Ioo 0 π := ⟨by dsimp [b]; linarith [hv.1], by dsimp [b]; linarith [hv.2]⟩
      let φ : ℝ → ℝ := fun x ↦ sin x / x
      have hφ_cont : ContinuousOn φ (Icc a b) :=
        continuousOn_sin.div continuousOn_id fun x hx ↦ (lt_of_lt_of_le ha_mem.1 hx.1).ne'
      have hφ_deriv : ∀ x ∈ Ioo a b, HasDerivAt φ ((x * cos x - sin x) / x ^ 2) x := fun x hx ↦ by
        convert (hasDerivAt_sin x).div (hasDerivAt_id' x) (ha_mem.1.trans hx.1).ne' using 1
        ring
      obtain ⟨ζ, hζ, hslope⟩ := exists_hasDerivAt_eq_slope φ _ hab hφ_cont hφ_deriv
      have hζ_mem : ζ ∈ Ioo 0 π := ⟨ha_mem.1.trans hζ.1, hζ.2.trans hb_mem.2⟩
      have hdiff_eq : φ b - φ a = (b - a) * ((ζ * cos ζ - sin ζ) / ζ ^ 2) := by
        rw [hslope]
        field_simp [sub_ne_zero.mpr hab.ne']
      have hnum_pos : 0 < sin ζ - ζ * cos ζ := sin_sub_mul_cos_pos_of_mem_Ioo hζ_mem
      have hnum_lt : sin ζ - ζ * cos ζ < ζ ^ 3 / 3 :=
        sin_sub_mul_cos_lt_cube_div_three hζ_mem.1
      have hder_abs : |(ζ * cos ζ - sin ζ) / ζ ^ 2| < ζ / 3 := by
        rw [abs_div, abs_of_pos (pow_pos hζ_mem.1 2)]
        have hneg : ζ * cos ζ - sin ζ = -(sin ζ - ζ * cos ζ) := by ring
        rw [hneg, abs_neg, abs_of_pos hnum_pos, div_lt_iff₀ (pow_pos hζ_mem.1 2)]
        linarith [show ζ / 3 * ζ ^ 2 = ζ ^ 3 / 3 by ring]
      have hζ_le : ζ ≤ max u v / 2 := by
        have : b ≤ max u v / 2 := by dsimp [b]; linarith [le_max_right u v]
        linarith [hζ.2]
      have hder_sq : ((ζ * cos ζ - sin ζ) / ζ ^ 2) ^ 2 ≤ (max u v / 2 / 3) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg ((ζ * cos ζ - sin ζ) / ζ ^ 2), hder_abs, hζ_le])
          (hder_abs.le.trans (div_le_div_of_nonneg_right hζ_le (by norm_num)))
      have hmain :
          (φ b - φ a) ^ 2 ≤ (b - a) ^ 2 * (max u v / 2 / 3) ^ 2 := by
        rw [hdiff_eq, mul_pow]
        exact mul_le_mul_of_nonneg_left hder_sq (sq_nonneg _)
      calc
        (sin (v / 2) / (v / 2) - sin (u / 2) / (u / 2)) ^ 2 = (φ b - φ a) ^ 2 := rfl
        _ ≤ ((v / 2) - (u / 2)) ^ 2 * (max u v / 2 / 3) ^ 2 := hmain
        _ = (max u v) ^ 2 / 144 * (u - v) ^ 2 := by ring
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hbound h₁ h₂ hh₁ hh₂ hlt
    · have h := hbound h₂ h₁ hh₂ hh₁ hgt
      rw [max_comm] at h
      have h1 : (sin (h₂ / 2) / (h₂ / 2) - sin (h₁ / 2) / (h₁ / 2)) ^ 2 =
          (sin (h₁ / 2) / (h₁ / 2) - sin (h₂ / 2) / (h₂ / 2)) ^ 2 := by ring
      have h2 : (h₂ - h₁) ^ 2 = (h₁ - h₂) ^ 2 := by ring
      linarith

end TrigEstimates

end Papers.arxiv_2303_00545
