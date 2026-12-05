module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Quadruple Inequalities:
Between Cauchy--Schwarz and Triangle", arXiv:2307.01361, https://arxiv.org/abs/2307.01361.
Original paper copyright (c) 2023-2026 Christof Schötz, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic

import Mathlib.Geometry.Euclidean.Triangle

/-!
# Three- and Four-Point Euclidean Cosine Parametrizations

This module formalizes the 3-point and 4-point Euclidean cosine parametrizations and their
metric-space reconstruction converses from Section 4 (`parametrization.tex`, lines 1–105) of
Christof Schötz, *Quadruple Inequalities: Between Cauchy--Schwarz and Triangle*
(`arXiv:2307.01361`).

## Main declarations

- **3-point Euclidean cosine parametrization**:
  - `exists_isometry_three_point_euclidean`: isometric embedding of any 3 points of a
    pseudometric space into `EuclideanSpace ℝ (Fin 2)`.
  - `three_point_parametrization_of_embedding`: squared-distance cosine formula for an
    explicit 3-point isometric embedding.
  - `three_point_parametrization`: existential 3-point cosine parametrization.
  - `exists_metricSpace_of_three_point_params`: realization of parameters
    $a, b \ge 0$, $s \in [-1, 1]$ by three points in `EuclideanSpace ℝ (Fin 2)`.
- **4-point Euclidean cosine parametrization**:
  - `FourPointTriangleCond`, `fourPointTriangleCond_def`,
    `fourPointTriangleCond_iff`: the three triangle-inequality constraints
    `\eqref{lmm:fourpoint:trianlge}` in the $(a, b, c, r, s, t)$ parameter space.
  - `four_point_parametrization_of_embeddings`: 4-point cosine parametrization relative to
    explicit 3-point Euclidean embeddings.
  - `four_point_parametrization`: existential 4-point cosine parametrization.
  - `exists_metricSpace_of_four_point_params`: realization of valid 4-point parameters via a
    4-point pseudometric space and `SeparationQuotient`.
  - `fourPointTriangleCond_witness`: non-degenerate parameter witness satisfying
    `FourPointTriangleCond`.
  - `exists_metricSpace_of_four_point_params_witness`: unconditional 4-point metric space
    witness with four distinct points.

## Source correspondence

In `parametrization.tex` (lines 1–105):
- `\label{lmm:threepoint}`: `exists_isometry_three_point_euclidean`,
  `three_point_parametrization_of_embedding`, `three_point_parametrization`,
  `exists_metricSpace_of_three_point_params`.
- `\label{lmm:fourpoint}` and `\eqref{lmm:fourpoint:trianlge}`: `FourPointTriangleCond`,
  `fourPointTriangleCond_def`, `fourPointTriangleCond_iff`,
  `four_point_parametrization_of_embeddings`, `four_point_parametrization`,
  `exists_metricSpace_of_four_point_params`, `fourPointTriangleCond_witness`,
  `exists_metricSpace_of_four_point_params_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_01361

open scoped RealInnerProductSpace

/-! ### Private Helpers -/

private lemma dist_euclidean_fin2_param (a₁ a₂ b₁ b₂ : ℝ) :
    dist (!₂[a₁, a₂] : EuclideanSpace ℝ (Fin 2)) !₂[b₁, b₂] =
      Real.sqrt ((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

private noncomputable def threePtCosParam {Q : Type*} [PseudoMetricSpace Q] (p x y : Q) : ℝ :=
  (dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2) / (2 * dist p x * dist p y)

private lemma threePtCosParam_ge_neg_one {Q : Type*} [PseudoMetricSpace Q] (p x y : Q) :
    -1 ≤ threePtCosParam p x y := by
  dsimp [threePtCosParam]
  by_cases h0 : 2 * dist p x * dist p y = 0
  · rw [h0, div_zero]; norm_num
  · rw [le_div_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
    have htri : dist x y ≤ dist p x + dist p y := by
      simpa only [dist_comm x p] using dist_triangle x p y
    nlinarith [(dist_nonneg : 0 ≤ dist x y), sq_nonneg (dist p x + dist p y - dist x y)]

private lemma threePtCosParam_le_one {Q : Type*} [PseudoMetricSpace Q] (p x y : Q) :
    threePtCosParam p x y ≤ 1 := by
  dsimp [threePtCosParam]
  by_cases h0 : 2 * dist p x * dist p y = 0
  · rw [h0, div_zero]; norm_num
  · rw [div_le_iff₀ (lt_of_le_of_ne (by positivity) (Ne.symm h0))]
    have h1 : dist p x ≤ dist p y + dist x y := by
      simpa only [dist_comm y x] using dist_triangle p y x
    nlinarith [dist_triangle p x y, sq_nonneg (dist p x - dist p y)]

private lemma dist_sq_eq_of_threePtCosParam {Q : Type*} [PseudoMetricSpace Q] (p x y : Q) :
    dist x y ^ 2 =
      dist p x ^ 2 + dist p y ^ 2 - 2 * dist p x * dist p y * threePtCosParam p x y := by
  dsimp [threePtCosParam]
  rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := x)) with hpx | hpx
  · have hxy : dist x y = dist p y := le_antisymm
      (by simpa [dist_comm x p, ← hpx] using dist_triangle x p y)
      (by simpa [← hpx] using dist_triangle p x y)
    simp [← hpx, hxy]
  · rcases eq_or_lt_of_le (dist_nonneg (x := p) (y := y)) with hpy | hpy
    · have hxy : dist x y = dist p x := le_antisymm
        (by simpa [dist_comm x p, ← hpy] using dist_triangle x p y)
        (by simpa [← hpy, dist_comm] using dist_triangle p y x)
      simp [← hpy, hxy]
    · have hne : 2 * dist p x * dist p y ≠ 0 := by positivity
      field_simp; ring

private lemma exists_three_point_euclidean_fin2_param {Q : Type*} [PseudoMetricSpace Q]
    (y q p : Q) :
    ∃ (ey eq ep : EuclideanSpace ℝ (Fin 2)),
      dist ey ep = dist y p ∧ dist eq ep = dist q p ∧ dist ey eq = dist y q := by
  let a := dist y p
  let b := dist q p
  let s := threePtCosParam p y q
  have h1s : 0 ≤ 1 - s ^ 2 := by
    nlinarith [threePtCosParam_ge_neg_one p y q, threePtCosParam_le_one p y q]
  refine ⟨!₂[a, 0], !₂[b * s, b * Real.sqrt (1 - s ^ 2)], !₂[0, 0], ?_, ?_, ?_⟩
  · rw [dist_euclidean_fin2_param]; simp [a, dist_nonneg]
  · rw [dist_euclidean_fin2_param]
    have hsq : (b * s - 0) ^ 2 + (b * Real.sqrt (1 - s ^ 2) - 0) ^ 2 = b ^ 2 := by
      calc _ = b ^ 2 * (s ^ 2 + Real.sqrt (1 - s ^ 2) ^ 2) := by ring
        _ = b ^ 2 * (s ^ 2 + (1 - s ^ 2)) := by rw [Real.sq_sqrt h1s]
        _ = b ^ 2 := by ring
    rw [hsq, Real.sqrt_sq dist_nonneg]
  · rw [dist_euclidean_fin2_param]
    have hsq : (a - b * s) ^ 2 + (0 - b * Real.sqrt (1 - s ^ 2)) ^ 2 = dist y q ^ 2 := by
      calc _ = a ^ 2 + b ^ 2 * (s ^ 2 + Real.sqrt (1 - s ^ 2) ^ 2) - 2 * a * b * s := by ring
        _ = a ^ 2 + b ^ 2 * (s ^ 2 + (1 - s ^ 2)) - 2 * a * b * s := by rw [Real.sq_sqrt h1s]
        _ = a ^ 2 + b ^ 2 - 2 * a * b * s := by ring
        _ = dist y q ^ 2 := by
            rw [dist_sq_eq_of_threePtCosParam p y q, dist_comm p y, dist_comm p q]
    rw [hsq, Real.sqrt_sq dist_nonneg]

/-! ### 3-Point Parametrization (`lmm:threepoint`) -/

section ThreePoint

/-- Existence of an isometric 3-point embedding of any triple $y, q, p$ from a pseudometric space
into `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isometry_three_point_euclidean {Q : Type*} [PseudoMetricSpace Q] (y q p : Q) :
    ∃ ι : ({y, q, p} : Set Q) → EuclideanSpace ℝ (Fin 2), Isometry ι := by
  classical
  obtain ⟨ey, eq, ep, hyp, hqp, hyq⟩ := exists_three_point_euclidean_fin2_param y q p
  let ι : ({y, q, p} : Set Q) → EuclideanSpace ℝ (Fin 2) := fun x ↦
    if (x : Q) = y then ey else if (x : Q) = q then eq else ep
  refine ⟨ι, Isometry.of_dist_eq fun x₁ x₂ ↦ ?_⟩
  have hval (x : ({y, q, p} : Set Q)) :
      (x : Q) = y ∧ ι x = ey ∨ (x : Q) = q ∧ ι x = eq ∨ (x : Q) = p ∧ ι x = ep := by
    have hx := x.2
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    by_cases hxy : (x : Q) = y
    · exact Or.inl ⟨hxy, ite_eq_left hxy⟩
    · by_cases hxq : (x : Q) = q
      · exact Or.inr (Or.inl ⟨hxq, (ite_eq_right hxy).trans (ite_eq_left hxq)⟩)
      · have hxp : (x : Q) = p := by
          rcases hx with h | h | h
          · exact absurd h hxy
          · exact absurd h hxq
          · exact h
        exact Or.inr (Or.inr ⟨hxp, (ite_eq_right hxy).trans (ite_eq_right hxq)⟩)
  rcases hval x₁ with ⟨hx1, hi1⟩ | ⟨hx1, hi1⟩ | ⟨hx1, hi1⟩ <;>
    rcases hval x₂ with ⟨hx2, hi2⟩ | ⟨hx2, hi2⟩ | ⟨hx2, hi2⟩ <;>
    simp only [Subtype.dist_eq, hx1, hx2, hi1, hi2, dist_self]
  · exact hyq
  · exact hyp
  · rw [dist_comm eq ey, dist_comm q y]; exact hyq
  · exact hqp
  · rw [dist_comm ep ey, dist_comm p y]; exact hyp
  · rw [dist_comm ep eq, dist_comm p q]; exact hqp

/-- Given any isometric embedding $\iota$ of $\{y, q, p\}$ into `EuclideanSpace ℝ (Fin 2)`, the
parameters $a := d(y, p)$, $b := d(q, p)$, and
$s := \cos \angle(\iota(y) - \iota(p), \iota(q) - \iota(p))$ satisfy $a, b \ge 0$,
$s \in [-1, 1]$, and $d(y, q)^2 = a^2 + b^2 - 2 s a b$. -/
theorem three_point_parametrization_of_embedding {Q : Type*} [PseudoMetricSpace Q]
    (y q p : Q) (ι : ({y, q, p} : Set Q) → EuclideanSpace ℝ (Fin 2)) (hι : Isometry ι) :
    let y' : ({y, q, p} : Set Q) := ⟨y, by simp⟩
    let q' : ({y, q, p} : Set Q) := ⟨q, by simp⟩
    let p' : ({y, q, p} : Set Q) := ⟨p, by simp⟩
    let a : ℝ := dist y p
    let b : ℝ := dist q p
    let s : ℝ := Real.cos (InnerProductGeometry.angle (ι y' - ι p') (ι q' - ι p'))
    0 ≤ a ∧ 0 ≤ b ∧ s ∈ Set.Icc (-1 : ℝ) 1 ∧ dist y q ^ 2 = a ^ 2 + b ^ 2 - 2 * s * a * b := by
  intro y' q' p' a b s
  refine ⟨dist_nonneg, dist_nonneg, ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩, ?_⟩
  have hlaw := EuclideanGeometry.law_cos (ι y') (ι p') (ι q')
  have h_ang : EuclideanGeometry.angle (ι y') (ι p') (ι q') =
      InnerProductGeometry.angle (ι y' - ι p') (ι q' - ι p') := rfl
  rw [h_ang, hι.dist_eq y' q', hι.dist_eq y' p', hι.dist_eq q' p'] at hlaw
  simp only [Subtype.dist_eq] at hlaw
  change dist y q * dist y q = a * a + b * b - 2 * a * b * s at hlaw
  linear_combination hlaw

/-- Existential 3-point cosine parametrization. -/
theorem three_point_parametrization {Q : Type*} [PseudoMetricSpace Q] (y q p : Q) :
    ∃ s ∈ Set.Icc (-1 : ℝ) 1,
      dist y q ^ 2 = dist y p ^ 2 + dist q p ^ 2 - 2 * s * dist y p * dist q p := by
  obtain ⟨ι, hι⟩ := exists_isometry_three_point_euclidean y q p
  have h := three_point_parametrization_of_embedding y q p ι hι
  exact ⟨_, h.2.2.1, h.2.2.2⟩

/-- Converse of the 3-point cosine parametrization: for all
$a, b \ge 0$ and $s \in [-1, 1]$, there exist a metric space $(Q, d)$ and points $y, q, p \in Q$
with $d(y, p) = a$, $d(q, p) = b$, and $d(y, q)^2 = a^2 + b^2 - 2 s a b$. -/
theorem exists_metricSpace_of_three_point_params {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    ∃ (Q : Type) (_ : MetricSpace Q) (y q p : Q),
      dist y p = a ∧ dist q p = b ∧ dist y q ^ 2 = a ^ 2 + b ^ 2 - 2 * s * a * b := by
  have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith [hs.1, hs.2]
  refine ⟨EuclideanSpace ℝ (Fin 2), inferInstance,
    !₂[a, 0], !₂[b * s, b * Real.sqrt (1 - s ^ 2)], !₂[0, 0], ?_, ?_, ?_⟩
  · rw [dist_euclidean_fin2_param]; simp [ha]
  · rw [dist_euclidean_fin2_param]
    have hsq : (b * s - 0) ^ 2 + (b * Real.sqrt (1 - s ^ 2) - 0) ^ 2 = b ^ 2 := by
      calc _ = b ^ 2 * (s ^ 2 + Real.sqrt (1 - s ^ 2) ^ 2) := by ring
        _ = b ^ 2 * (s ^ 2 + (1 - s ^ 2)) := by rw [Real.sq_sqrt h1s]
        _ = b ^ 2 := by ring
    rw [hsq, Real.sqrt_sq hb]
  · rw [dist_euclidean_fin2_param, Real.sq_sqrt (by positivity)]
    calc _ = a ^ 2 + b ^ 2 * (s ^ 2 + Real.sqrt (1 - s ^ 2) ^ 2) - 2 * s * a * b := by ring
      _ = a ^ 2 + b ^ 2 * (s ^ 2 + (1 - s ^ 2)) - 2 * s * a * b := by rw [Real.sq_sqrt h1s]
      _ = a ^ 2 + b ^ 2 - 2 * s * a * b := by ring

end ThreePoint

/-! ### 4-Point Parametrization (`lmm:fourpoint`, `\eqref{lmm:fourpoint:trianlge}`) -/

section FourPoint

/-- The three triangle-inequality constraints for the 4-point cosine parametrization with
parameters $(a, b, c, r, s, t)$. -/
def FourPointTriangleCond (a b c r s t : ℝ) : Prop :=
  -t * a * c ≤
    b ^ 2 - r * a * b - s * c * b +
      Real.sqrt (a ^ 2 - 2 * r * a * b + b ^ 2) * Real.sqrt (c ^ 2 - 2 * s * c * b + b ^ 2) ∧
  -r * a * b ≤
    c ^ 2 - t * a * c - s * c * b +
      Real.sqrt (a ^ 2 - 2 * t * a * c + c ^ 2) * Real.sqrt (c ^ 2 - 2 * s * c * b + b ^ 2) ∧
  -s * c * b ≤
    a ^ 2 - r * a * b - t * a * c +
      Real.sqrt (a ^ 2 - 2 * r * a * b + b ^ 2) * Real.sqrt (a ^ 2 - 2 * t * a * c + c ^ 2)

/-- Definitional equality for `FourPointTriangleCond`. -/
theorem fourPointTriangleCond_def (a b c r s t : ℝ) :
    FourPointTriangleCond a b c r s t =
      (-t * a * c ≤
        b ^ 2 - r * a * b - s * c * b +
          Real.sqrt (a ^ 2 - 2 * r * a * b + b ^ 2) * Real.sqrt (c ^ 2 - 2 * s * c * b + b ^ 2) ∧
      -r * a * b ≤
        c ^ 2 - t * a * c - s * c * b +
          Real.sqrt (a ^ 2 - 2 * t * a * c + c ^ 2) * Real.sqrt (c ^ 2 - 2 * s * c * b + b ^ 2) ∧
      -s * c * b ≤
        a ^ 2 - r * a * b - t * a * c +
          Real.sqrt (a ^ 2 - 2 * r * a * b + b ^ 2) *
            Real.sqrt (a ^ 2 - 2 * t * a * c + c ^ 2)) :=
  rfl

/-- Unfolding characterization of `FourPointTriangleCond`. -/
@[simp, grind =]
theorem fourPointTriangleCond_iff {a b c r s t : ℝ} :
    FourPointTriangleCond a b c r s t ↔
      -t * a * c ≤
        b ^ 2 - r * a * b - s * c * b +
          Real.sqrt (a ^ 2 - 2 * r * a * b + b ^ 2) * Real.sqrt (c ^ 2 - 2 * s * c * b + b ^ 2) ∧
      -r * a * b ≤
        c ^ 2 - t * a * c - s * c * b +
          Real.sqrt (a ^ 2 - 2 * t * a * c + c ^ 2) * Real.sqrt (c ^ 2 - 2 * s * c * b + b ^ 2) ∧
      -s * c * b ≤
        a ^ 2 - r * a * b - t * a * c +
          Real.sqrt (a ^ 2 - 2 * r * a * b + b ^ 2) *
            Real.sqrt (a ^ 2 - 2 * t * a * c + c ^ 2) :=
  Iff.rfl

private lemma fourPointTriangleCond_of_dists {d_yq d_zq d_yz a b c r s t : ℝ}
    (hyq_nn : 0 ≤ d_yq) (hzq_nn : 0 ≤ d_zq) (hyz_nn : 0 ≤ d_yz)
    (hyz_sq : d_yz ^ 2 = a ^ 2 + c ^ 2 - 2 * t * a * c)
    (hyq_sq : d_yq ^ 2 = c ^ 2 + b ^ 2 - 2 * s * c * b)
    (hzq_sq : d_zq ^ 2 = a ^ 2 + b ^ 2 - 2 * r * a * b)
    (h1 : d_yz ≤ d_yq + d_zq) (h2 : d_zq ≤ d_yz + d_yq) (h3 : d_yq ≤ d_yz + d_zq) :
    FourPointTriangleCond a b c r s t := by
  have hyq_eq : d_yq = Real.sqrt (c ^ 2 - 2 * s * c * b + b ^ 2) := by
    rw [show c ^ 2 - 2 * s * c * b + b ^ 2 = d_yq ^ 2 by linarith, Real.sqrt_sq hyq_nn]
  have hzq_eq : d_zq = Real.sqrt (a ^ 2 - 2 * r * a * b + b ^ 2) := by
    rw [show a ^ 2 - 2 * r * a * b + b ^ 2 = d_zq ^ 2 by linarith, Real.sqrt_sq hzq_nn]
  have hyz_eq : d_yz = Real.sqrt (a ^ 2 - 2 * t * a * c + c ^ 2) := by
    rw [show a ^ 2 - 2 * t * a * c + c ^ 2 = d_yz ^ 2 by linarith, Real.sqrt_sq hyz_nn]
  rw [fourPointTriangleCond_iff, ← hyq_eq, ← hzq_eq, ← hyz_eq]
  have hs1 : d_yz ^ 2 ≤ (d_yq + d_zq) ^ 2 := by nlinarith
  have hs2 : d_zq ^ 2 ≤ (d_yz + d_yq) ^ 2 := by nlinarith
  have hs3 : d_yq ^ 2 ≤ (d_yz + d_zq) ^ 2 := by nlinarith
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- 4-point Euclidean cosine parametrization: given arbitrary
isometric 3-point embeddings $\iota_1, \iota_2, \iota_3$ of $\{y, p, q\}$, $\{z, p, q\}$, and
$\{y, p, z\}$ into `EuclideanSpace ℝ (Fin 2)`, setting $a = d(z, p)$, $c = d(y, p)$, $b = d(q, p)$
and $s, r, t$ as the cosines of the embedded angles at $p$ yields all three squared-distance
formulas, parameter bounds, and `FourPointTriangleCond a b c r s t`. -/
theorem four_point_parametrization_of_embeddings {Q : Type*} [PseudoMetricSpace Q]
    (y z q p : Q)
    (ι₁ : ({y, q, p} : Set Q) → EuclideanSpace ℝ (Fin 2)) (hι₁ : Isometry ι₁)
    (ι₂ : ({z, q, p} : Set Q) → EuclideanSpace ℝ (Fin 2)) (hι₂ : Isometry ι₂)
    (ι₃ : ({y, z, p} : Set Q) → EuclideanSpace ℝ (Fin 2)) (hι₃ : Isometry ι₃) :
    let a : ℝ := dist z p
    let c : ℝ := dist y p
    let b : ℝ := dist q p
    let s : ℝ := Real.cos (InnerProductGeometry.angle
      (ι₁ ⟨y, by simp⟩ - ι₁ ⟨p, by simp⟩) (ι₁ ⟨q, by simp⟩ - ι₁ ⟨p, by simp⟩))
    let r : ℝ := Real.cos (InnerProductGeometry.angle
      (ι₂ ⟨z, by simp⟩ - ι₂ ⟨p, by simp⟩) (ι₂ ⟨q, by simp⟩ - ι₂ ⟨p, by simp⟩))
    let t : ℝ := Real.cos (InnerProductGeometry.angle
      (ι₃ ⟨y, by simp⟩ - ι₃ ⟨p, by simp⟩) (ι₃ ⟨z, by simp⟩ - ι₃ ⟨p, by simp⟩))
    dist y z ^ 2 = a ^ 2 + c ^ 2 - 2 * t * a * c ∧
      dist y q ^ 2 = c ^ 2 + b ^ 2 - 2 * s * c * b ∧
      dist z q ^ 2 = a ^ 2 + b ^ 2 - 2 * r * a * b ∧
      0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      r ∈ Set.Icc (-1 : ℝ) 1 ∧ s ∈ Set.Icc (-1 : ℝ) 1 ∧ t ∈ Set.Icc (-1 : ℝ) 1 ∧
      FourPointTriangleCond a b c r s t := by
  intro a c b s r t
  have h1 := three_point_parametrization_of_embedding y q p ι₁ hι₁
  have h2 := three_point_parametrization_of_embedding z q p ι₂ hι₂
  have h3 := three_point_parametrization_of_embedding y z p ι₃ hι₃
  have hyz_sq : dist y z ^ 2 = a ^ 2 + c ^ 2 - 2 * t * a * c := by
    have h3eq := h3.2.2.2; linear_combination h3eq
  have hyq_sq : dist y q ^ 2 = c ^ 2 + b ^ 2 - 2 * s * c * b := h1.2.2.2
  have hzq_sq : dist z q ^ 2 = a ^ 2 + b ^ 2 - 2 * r * a * b := h2.2.2.2
  have htri1 : dist y z ≤ dist y q + dist z q := by
    have ht := dist_triangle y q z; rw [dist_comm q z] at ht; exact ht
  have htri2 : dist z q ≤ dist y z + dist y q := by
    have ht := dist_triangle z y q; rw [dist_comm z y] at ht; exact ht
  exact ⟨hyz_sq, hyq_sq, hzq_sq, dist_nonneg, dist_nonneg, dist_nonneg,
    h2.2.2.1, h1.2.2.1, h3.2.2.1,
    fourPointTriangleCond_of_dists dist_nonneg dist_nonneg dist_nonneg
      hyz_sq hyq_sq hzq_sq htri1 htri2 (dist_triangle y z q)⟩

/-- Existential 4-point cosine parametrization. -/
theorem four_point_parametrization {Q : Type*} [PseudoMetricSpace Q] (y z q p : Q) :
    ∃ r ∈ Set.Icc (-1 : ℝ) 1, ∃ s ∈ Set.Icc (-1 : ℝ) 1, ∃ t ∈ Set.Icc (-1 : ℝ) 1,
      dist y z ^ 2 = dist z p ^ 2 + dist y p ^ 2 - 2 * t * dist z p * dist y p ∧
      dist y q ^ 2 = dist y p ^ 2 + dist q p ^ 2 - 2 * s * dist y p * dist q p ∧
      dist z q ^ 2 = dist z p ^ 2 + dist q p ^ 2 - 2 * r * dist z p * dist q p ∧
      FourPointTriangleCond (dist z p) (dist q p) (dist y p) r s t := by
  obtain ⟨ι₁, hι₁⟩ := exists_isometry_three_point_euclidean y q p
  obtain ⟨ι₂, hι₂⟩ := exists_isometry_three_point_euclidean z q p
  obtain ⟨ι₃, hι₃⟩ := exists_isometry_three_point_euclidean y z p
  have h := four_point_parametrization_of_embeddings y z q p ι₁ hι₁ ι₂ hι₂ ι₃ hι₃
  exact ⟨_, h.2.2.2.2.2.2.1, _, h.2.2.2.2.2.2.2.1, _, h.2.2.2.2.2.2.2.2.1,
    h.1, h.2.1, h.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

private lemma quad_nonneg_of_Icc {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : w ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ u ^ 2 + v ^ 2 - 2 * w * u * v := by
  have h1 : w ≤ 1 := hw.2
  have h2 : 0 ≤ 2 * u * v := by positivity
  nlinarith [sq_nonneg (u - v)]

private lemma sqrt_quad_triangle {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    u ≤ v + Real.sqrt (u ^ 2 + v ^ 2 - 2 * w * u * v) ∧
      v ≤ u + Real.sqrt (u ^ 2 + v ^ 2 - 2 * w * u * v) ∧
      Real.sqrt (u ^ 2 + v ^ 2 - 2 * w * u * v) ≤ u + v := by
  have hq := quad_nonneg_of_Icc hu hv hw
  have h2uv : 0 ≤ 2 * u * v := by positivity
  have h3 : Real.sqrt (u ^ 2 + v ^ 2 - 2 * w * u * v) ≤ u + v := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith [hw.1]
  have h1 : u ≤ v + Real.sqrt (u ^ 2 + v ^ 2 - 2 * w * u * v) := by
    by_cases huv : u ≤ v
    · linarith [Real.sqrt_nonneg (u ^ 2 + v ^ 2 - 2 * w * u * v)]
    · push Not at huv
      have hsub : u - v ≤ Real.sqrt (u ^ 2 + v ^ 2 - 2 * w * u * v) := by
        rw [Real.le_sqrt (by linarith) hq]
        nlinarith [hw.2]
      linarith
  have h2 : v ≤ u + Real.sqrt (u ^ 2 + v ^ 2 - 2 * w * u * v) := by
    by_cases hvu : v ≤ u
    · linarith [Real.sqrt_nonneg (u ^ 2 + v ^ 2 - 2 * w * u * v)]
    · push Not at hvu
      have hsub : v - u ≤ Real.sqrt (u ^ 2 + v ^ 2 - 2 * w * u * v) := by
        rw [Real.le_sqrt (by linarith) hq]
        nlinarith [hw.2]
      linarith
  exact ⟨h1, h2, h3⟩

private def fourPtDist (a b c dyz dyq dzq : ℝ) (i j : Fin 4) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then dyz
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then dyq
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then dzq
  else if (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) then c
  else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then a
  else b

/-- Converse of the 4-point cosine parametrization: for all
$a, b, c \ge 0$ and $r, s, t \in [-1, 1]$ satisfying `FourPointTriangleCond a b c r s t`,
there exist a metric space $(Q, d)$ (constructed as the `SeparationQuotient` of a 4-point
pseudometric space) and $y, z, q, p \in Q$ realizing all six distances. -/
theorem exists_metricSpace_of_four_point_params {a b c r s t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hr : r ∈ Set.Icc (-1 : ℝ) 1) (hs : s ∈ Set.Icc (-1 : ℝ) 1)
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) (hcond : FourPointTriangleCond a b c r s t) :
    ∃ (Q : Type) (_ : MetricSpace Q) (y z q p : Q),
      a = dist z p ∧ c = dist y p ∧ b = dist q p ∧
      dist y z ^ 2 = a ^ 2 + c ^ 2 - 2 * t * a * c ∧
      dist y q ^ 2 = c ^ 2 + b ^ 2 - 2 * s * c * b ∧
      dist z q ^ 2 = a ^ 2 + b ^ 2 - 2 * r * a * b := by
  let dyz : ℝ := Real.sqrt (a ^ 2 + c ^ 2 - 2 * t * a * c)
  let dyq : ℝ := Real.sqrt (c ^ 2 + b ^ 2 - 2 * s * c * b)
  let dzq : ℝ := Real.sqrt (a ^ 2 + b ^ 2 - 2 * r * a * b)
  have hdyz_sq : dyz ^ 2 = a ^ 2 + c ^ 2 - 2 * t * a * c :=
    Real.sq_sqrt (quad_nonneg_of_Icc ha hc ht)
  have hdyq_sq : dyq ^ 2 = c ^ 2 + b ^ 2 - 2 * s * c * b :=
    Real.sq_sqrt (quad_nonneg_of_Icc hc hb hs)
  have hdzq_sq : dzq ^ 2 = a ^ 2 + b ^ 2 - 2 * r * a * b :=
    Real.sq_sqrt (quad_nonneg_of_Icc ha hb hr)
  have hdyz_nn : 0 ≤ dyz := Real.sqrt_nonneg _
  have hdyq_nn : 0 ≤ dyq := Real.sqrt_nonneg _
  have hdzq_nn : 0 ≤ dzq := Real.sqrt_nonneg _
  have htri_yzq : dyz ≤ dyq + dzq ∧ dzq ≤ dyz + dyq ∧ dyq ≤ dyz + dzq := by
    rw [fourPointTriangleCond_iff] at hcond
    have h1 : dyz ^ 2 ≤ (dyq + dzq) ^ 2 := by
      rw [hdyz_sq]
      have hmul : dyq * dzq = Real.sqrt (a ^ 2 - 2 * r * a * b + b ^ 2) *
          Real.sqrt (c ^ 2 - 2 * s * c * b + b ^ 2) := by
        dsimp [dyq, dzq]; rw [mul_comm]; congr 2 <;> ring
      linarith [hcond.1, hdyq_sq, hdzq_sq]
    have h2 : dzq ^ 2 ≤ (dyz + dyq) ^ 2 := by
      rw [hdzq_sq]
      have hmul : dyz * dyq = Real.sqrt (a ^ 2 - 2 * t * a * c + c ^ 2) *
          Real.sqrt (c ^ 2 - 2 * s * c * b + b ^ 2) := by
        dsimp [dyz, dyq]; congr 2 <;> ring
      linarith [hcond.2.1, hdyz_sq, hdyq_sq]
    have h3 : dyq ^ 2 ≤ (dyz + dzq) ^ 2 := by
      rw [hdyq_sq]
      have hmul : dzq * dyz = Real.sqrt (a ^ 2 - 2 * r * a * b + b ^ 2) *
          Real.sqrt (a ^ 2 - 2 * t * a * c + c ^ 2) := by
        dsimp [dzq, dyz]; congr 2 <;> ring
      linarith [hcond.2.2, hdyz_sq, hdyq_sq]
    exact ⟨(sq_le_sq₀ hdyz_nn (add_nonneg hdyq_nn hdzq_nn)).1 h1,
      (sq_le_sq₀ hdzq_nn (add_nonneg hdyz_nn hdyq_nn)).1 h2,
      (sq_le_sq₀ hdyq_nn (add_nonneg hdyz_nn hdzq_nn)).1 h3⟩
  have htri_yqp := sqrt_quad_triangle hc hb hs
  have htri_zqp := sqrt_quad_triangle ha hb hr
  have htri_yzp := sqrt_quad_triangle ha hc ht
  let d := fourPtDist a b c dyz dyq dzq
  have hd_self (i : Fin 4) : d i i = 0 := by fin_cases i <;> simp [d, fourPtDist]
  have hd_symm (i j : Fin 4) : d i j = d j i := by
    fin_cases i <;> fin_cases j <;> simp [d, fourPtDist]
  have hd_tri (i j k : Fin 4) : d i k ≤ d i j + d j k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [d, fourPtDist] <;>
      linarith [ha, hb, hc, hdyz_nn, hdyq_nn, hdzq_nn,
        htri_yzq.1, htri_yzq.2.1, htri_yzq.2.2,
        htri_yqp.1, htri_yqp.2.1, htri_yqp.2.2,
        htri_zqp.1, htri_zqp.2.1, htri_zqp.2.2,
        htri_yzp.1, htri_yzp.2.1, htri_yzp.2.2]
  let pm : PseudoMetricSpace (Fin 4) :=
    { dist := d, dist_self := hd_self, dist_comm := hd_symm, dist_triangle := hd_tri }
  let Q := @SeparationQuotient (Fin 4) pm.toUniformSpace.toTopologicalSpace
  let msQ : MetricSpace Q := @SeparationQuotient.instMetricSpace (Fin 4) pm
  refine ⟨Q, msQ,
    @SeparationQuotient.mk (Fin 4) pm.toUniformSpace.toTopologicalSpace 0,
    @SeparationQuotient.mk (Fin 4) pm.toUniformSpace.toTopologicalSpace 1,
    @SeparationQuotient.mk (Fin 4) pm.toUniformSpace.toTopologicalSpace 2,
    @SeparationQuotient.mk (Fin 4) pm.toUniformSpace.toTopologicalSpace 3,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change a = d 1 3; simp [d, fourPtDist]
  · change c = d 0 3; simp [d, fourPtDist]
  · change b = d 2 3; simp [d, fourPtDist]
  · change d 0 1 ^ 2 = _; simpa [d, fourPtDist] using hdyz_sq
  · change d 0 2 ^ 2 = _; simpa [d, fourPtDist] using hdyq_sq
  · change d 1 2 ^ 2 = _; simpa [d, fourPtDist] using hdzq_sq

/-- Non-degenerate parameter witness satisfying `FourPointTriangleCond` with strictly positive
radicands at $(a, b, c, r, s, t) = (1, 1, 1, 1/2, -1/4, 3/4)$. -/
theorem fourPointTriangleCond_witness :
    FourPointTriangleCond 1 1 1 (1 / 2) (-1 / 4) (3 / 4) := by
  rw [fourPointTriangleCond_iff]
  have hr1 : (1 : ℝ) ^ 2 - 2 * (1 / 2) * 1 * 1 + 1 ^ 2 = 1 := by norm_num
  have hr2 : (1 : ℝ) ^ 2 - 2 * (-1 / 4) * 1 * 1 + 1 ^ 2 = 5 / 2 := by norm_num
  have hr3 : (1 : ℝ) ^ 2 - 2 * (3 / 4) * 1 * 1 + 1 ^ 2 = 1 / 2 := by norm_num
  have hsqrt1 : Real.sqrt ((1 : ℝ) ^ 2 - 2 * (1 / 2) * 1 * 1 + 1 ^ 2) = 1 := by
    rw [hr1, Real.sqrt_one]
  have hsqrt3 : 1 / 2 ≤ Real.sqrt ((1 : ℝ) ^ 2 - 2 * (3 / 4) * 1 * 1 + 1 ^ 2) := by
    rw [hr3, Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hnn2 : 0 ≤ Real.sqrt ((1 : ℝ) ^ 2 - 2 * (-1 / 4) * 1 * 1 + 1 ^ 2) := Real.sqrt_nonneg _
  have hnn3 : 0 ≤ Real.sqrt ((1 : ℝ) ^ 2 - 2 * (3 / 4) * 1 * 1 + 1 ^ 2) := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · rw [hsqrt1]
    linarith
  · linarith [mul_nonneg hnn3 hnn2]
  · rw [hsqrt1]
    linarith

/-- Unconditional non-degenerate witness for `exists_metricSpace_of_four_point_params` at
$(a, b, c, r, s, t) = (1, 1, 1, 1/2, -1/4, 3/4)$ producing four distinct points in a metric
space. -/
theorem exists_metricSpace_of_four_point_params_witness :
    ∃ (Q : Type) (_ : MetricSpace Q) (y z q p : Q),
      Function.Injective ![y, z, q, p] ∧
        dist z p = 1 ∧ dist y p = 1 ∧ dist q p = 1 ∧
        dist y z ^ 2 = 1 / 2 ∧ dist y q ^ 2 = 5 / 2 ∧ dist z q ^ 2 = 1 := by
  obtain ⟨Q, msQ, y, z, q, p, hzp, hyp, hqp, hyz, hyq, hzq⟩ :=
    exists_metricSpace_of_four_point_params
      (a := 1) (b := 1) (c := 1) (r := 1 / 2) (s := -1 / 4) (t := 3 / 4)
      zero_le_one zero_le_one zero_le_one
      ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      fourPointTriangleCond_witness
  have hyz_ne : y ≠ z := fun h ↦ by
    have h0 : dist y z = 0 := dist_eq_zero.mpr h
    rw [h0] at hyz
    norm_num at hyz
  have hyq_ne : y ≠ q := fun h ↦ by
    have h0 : dist y q = 0 := dist_eq_zero.mpr h
    rw [h0] at hyq
    norm_num at hyq
  have hyp_ne : y ≠ p := fun h ↦ by
    have h0 : dist y p = 0 := dist_eq_zero.mpr h
    linarith
  have hzq_ne : z ≠ q := fun h ↦ by
    have h0 : dist z q = 0 := dist_eq_zero.mpr h
    rw [h0] at hzq
    norm_num at hzq
  have hzp_ne : z ≠ p := fun h ↦ by
    have h0 : dist z p = 0 := dist_eq_zero.mpr h
    linarith
  have hqp_ne : q ≠ p := fun h ↦ by
    have h0 : dist q p = 0 := dist_eq_zero.mpr h
    linarith
  refine ⟨Q, msQ, y, z, q, p, ?_, hzp.symm, hyp.symm, hqp.symm, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact absurd hij hyz_ne
      | exact absurd hij hyq_ne
      | exact absurd hij hyp_ne
      | exact absurd hij hzq_ne
      | exact absurd hij hzp_ne
      | exact absurd hij hqp_ne
      | exact absurd hij.symm hyz_ne
      | exact absurd hij.symm hyq_ne
      | exact absurd hij.symm hyp_ne
      | exact absurd hij.symm hzq_ne
      | exact absurd hij.symm hzp_ne
      | exact absurd hij.symm hqp_ne
  · linarith
  · linarith
  · linarith

end FourPoint

end Papers.arxiv_2307_01361
