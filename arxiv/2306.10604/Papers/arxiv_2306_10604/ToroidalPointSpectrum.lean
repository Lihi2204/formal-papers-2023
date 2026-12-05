module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivana Pultarova, "Generalized spectrum of
   second order differential operators: 3D problems", arXiv:2306.10604,
   https://arxiv.org/abs/2306.10604. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10604.OperatorSetup

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Pointwise Essential Spectrum via Toroidal Test Functions

This module formalizes Lemma 2.2 (`\label{lem22}`) of Ivana Pultarova,
*Generalized spectrum of second order differential operators: 3D problems* (`arXiv:2306.10604`).

Given a bounded open domain `Ω ⊆ ℝ³`, a measurable essentially bounded diagonal conductivity
`K(x) = diag(κ 0 x, κ 1 x, κ 2 x)`, an index `i : Fin 3`, and an interior point `x₀ ∈ Ω` at
which `κ i` is continuous, we construct Pultarová's family of toroidal cutoff functions `v_r`
supported in an `r²`-neighborhood `R_r` of the 2D disc `D_r` centered at `x₀` in the plane
orthogonal to coordinate `i`, and deduce `κ i x₀ ∈ sp(ℒ⁻¹ 𝒜)` via the approximate eigenvalue
criterion.

## Main declarations

* `Papers.«arxiv-2306.10604».otherCoord1`, `Papers.«arxiv-2306.10604».otherCoord2`:
  the two coordinate indices in `Fin 3` complementary to a given coordinate `i : Fin 3`.
* `Papers.«arxiv-2306.10604».toroidalRad`, `Papers.«arxiv-2306.10604».toroidalExcess`,
  `Papers.«arxiv-2306.10604».toroidalDist`: Euclidean distance to the 2D disc `D_r` orthogonal
  to coordinate `i`.
* `Papers.«arxiv-2306.10604».toroidalTestFun`: the compactly supported Lipschitz toroidal
  test function `v_r(x) = max 0 (1 - δ_r(x) / r²)`.
* `Papers.«arxiv-2306.10604».diagCoeff_mem_spectrum_of_continuousAt`: Lemma 2.2 of the source
  paper, showing `algebraMap ℝ ℂ (κ i x₀) ∈ spectrum ℂ (preconditionedOpC Ω hΩ hκ)`.

## Source correspondence

* `main.tex` lines 219–306 (`\label{lem22}`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10604

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal

/-! ### Coordinate splitting in `ℝ³` -/

/-- First coordinate index in `Fin 3` distinct from `i`. -/
def otherCoord1 (i : Fin 3) : Fin 3 :=
  match i with
  | 0 => 1
  | 1 => 0
  | 2 => 0

/-- Second coordinate index in `Fin 3` distinct from `i` and `otherCoord1 i`. -/
def otherCoord2 (i : Fin 3) : Fin 3 :=
  match i with
  | 0 => 2
  | 1 => 2
  | 2 => 1

theorem otherCoord1_ne (i : Fin 3) : otherCoord1 i ≠ i := by
  fin_cases i <;> decide

theorem otherCoord2_ne (i : Fin 3) : otherCoord2 i ≠ i := by
  fin_cases i <;> decide

theorem otherCoord1_ne_otherCoord2 (i : Fin 3) : otherCoord1 i ≠ otherCoord2 i := by
  fin_cases i <;> decide

theorem sum_fin3_eq_diag_add_others (i : Fin 3) (f : Fin 3 → ℝ) :
    ∑ k : Fin 3, f k = f i + f (otherCoord1 i) + f (otherCoord2 i) := by
  fin_cases i <;> simp [otherCoord1, otherCoord2, Fin.sum_univ_three] <;> ring

private def reassembleCoord (i : Fin 3) (s : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : Euclid3 :=
  WithLp.toLp 2 (fun k : Fin 3 ↦
    if k = i then s else if k = otherCoord1 i then y 0 else y 1)

private theorem reassembleCoord_apply_self (i : Fin 3) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    reassembleCoord i s y i = s := by
  simp [reassembleCoord]

private theorem reassembleCoord_apply_other1 (i : Fin 3) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    reassembleCoord i s y (otherCoord1 i) = y 0 := by
  simp [reassembleCoord, otherCoord1_ne i]

private theorem reassembleCoord_apply_other2 (i : Fin 3) (s : ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    reassembleCoord i s y (otherCoord2 i) = y 1 := by
  simp [reassembleCoord, otherCoord2_ne i, (otherCoord1_ne_otherCoord2 i).symm]

/-- Orthogonal projection onto the 2D plane complementary to coordinate `i`. -/
def orthoPlaneProj (i : Fin 3) (x : Euclid3) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x (otherCoord1 i), x (otherCoord2 i)]

@[simp]
theorem orthoPlaneProj_apply_zero (i : Fin 3) (x : Euclid3) :
    orthoPlaneProj i x 0 = x (otherCoord1 i) := by
  simp [orthoPlaneProj]

@[simp]
theorem orthoPlaneProj_apply_one (i : Fin 3) (x : Euclid3) :
    orthoPlaneProj i x 1 = x (otherCoord2 i) := by
  simp [orthoPlaneProj]

private def coordSplitEquiv (i : Fin 3) :
    Euclid3 ≃ₗᵢ[ℝ] WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2)) where
  toFun x := WithLp.toLp 2 (x i, orthoPlaneProj i x)
  invFun p := reassembleCoord i (WithLp.ofLp p).1 (WithLp.ofLp p).2
  left_inv x := by
    ext k
    fin_cases i <;> fin_cases k <;>
      simp [reassembleCoord, orthoPlaneProj, otherCoord1, otherCoord2]
  right_inv p := by
    rcases p with ⟨⟨s, y⟩⟩
    refine congrArg (WithLp.toLp 2) (Prod.ext ?_ ?_)
    · exact reassembleCoord_apply_self i s y
    · ext m
      fin_cases m
      · simp [reassembleCoord_apply_other1]
      · simp [reassembleCoord_apply_other2]
  map_add' x y := by
    refine congrArg (WithLp.toLp 2) (Prod.ext rfl ?_)
    ext m
    fin_cases m <;> simp
  map_smul' c x := by
    refine congrArg (WithLp.toLp 2) (Prod.ext rfl ?_)
    ext m
    fin_cases m <;> simp
  norm_map' x := by
    change ‖WithLp.toLp 2 (x i, orthoPlaneProj i x)‖ = ‖x‖
    have h1 : ‖WithLp.toLp 2 (x i, orthoPlaneProj i x)‖ ^ 2 =
        ‖x i‖ ^ 2 + ‖orthoPlaneProj i x‖ ^ 2 := by
      simp [WithLp.prod_norm_sq_eq_of_L2]
    have h2 : ‖orthoPlaneProj i x‖ ^ 2 =
        ‖x (otherCoord1 i)‖ ^ 2 + ‖x (otherCoord2 i)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    have h3 : ‖x‖ ^ 2 =
        ‖x i‖ ^ 2 + ‖x (otherCoord1 i)‖ ^ 2 + ‖x (otherCoord2 i)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact sum_fin3_eq_diag_add_others i (fun k ↦ ‖x k‖ ^ 2)
    have hsq : ‖WithLp.toLp 2 (x i, orthoPlaneProj i x)‖ ^ 2 = ‖x‖ ^ 2 := by
      linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 (x i, orthoPlaneProj i x)), norm_nonneg x]

private def coordSplitMeasEquiv (i : Fin 3) :
    Euclid3 ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  (coordSplitEquiv i).toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.toLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))).symm

private theorem coordSplitMeasEquiv_apply (i : Fin 3) (x : Euclid3) :
    coordSplitMeasEquiv i x = (x i, orthoPlaneProj i x) :=
  rfl

private theorem measurePreserving_coordSplitMeasEquiv (i : Fin 3) :
    MeasurePreserving (coordSplitMeasEquiv i) volume volume :=
  (coordSplitEquiv i).measurePreserving.trans
    (WithLp.volume_preserving_symm_measurableEquiv_toLp_prod ℝ (EuclideanSpace ℝ (Fin 2)))

/-! ### Toroidal distance and Lipschitz cutoff functions -/

/-- Radial distance from `x₀` in the 2D plane orthogonal to coordinate `i`. -/
def toroidalRad (i : Fin 3) (x₀ x : Euclid3) : ℝ :=
  Real.sqrt ((x (otherCoord1 i) - x₀ (otherCoord1 i)) ^ 2 +
    (x (otherCoord2 i) - x₀ (otherCoord2 i)) ^ 2)

/-- Radial excess `max (ρ(x) - r) 0` beyond radius `r` in the orthogonal plane. -/
def toroidalExcess (i : Fin 3) (x₀ : Euclid3) (r : ℝ) (x : Euclid3) : ℝ :=
  max (toroidalRad i x₀ x - r) 0

/-- Euclidean distance from `x` to the 2D disc `D_r` centered at `x₀` of radius `r`
in the plane orthogonal to coordinate `i`. -/
def toroidalDist (i : Fin 3) (x₀ : Euclid3) (r : ℝ) (x : Euclid3) : ℝ :=
  Real.sqrt ((x i - x₀ i) ^ 2 + toroidalExcess i x₀ r x ^ 2)

/-- Piecewise-linear toroidal test function `v_r(x) = max 0 (1 - δ_r(x) / r²)`. -/
def toroidalTestFun (i : Fin 3) (x₀ : Euclid3) (r : ℝ) (x : Euclid3) : ℝ :=
  max 0 (1 - toroidalDist i x₀ r x / r ^ 2)

theorem toroidalRad_nonneg (i : Fin 3) (x₀ x : Euclid3) :
    0 ≤ toroidalRad i x₀ x :=
  Real.sqrt_nonneg _

theorem toroidalRad_sq (i : Fin 3) (x₀ x : Euclid3) :
    toroidalRad i x₀ x ^ 2 =
      (x (otherCoord1 i) - x₀ (otherCoord1 i)) ^ 2 +
        (x (otherCoord2 i) - x₀ (otherCoord2 i)) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem toroidalRad_eq_dist_orthoPlaneProj (i : Fin 3) (x₀ x : Euclid3) :
    toroidalRad i x₀ x = dist (orthoPlaneProj i x) (orthoPlaneProj i x₀) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [toroidalRad, Real.norm_eq_abs, sq_abs]

theorem toroidalExcess_nonneg (i : Fin 3) (x₀ : Euclid3) (r : ℝ) (x : Euclid3) :
    0 ≤ toroidalExcess i x₀ r x :=
  le_max_right _ _

theorem toroidalDist_nonneg (i : Fin 3) (x₀ : Euclid3) (r : ℝ) (x : Euclid3) :
    0 ≤ toroidalDist i x₀ r x :=
  Real.sqrt_nonneg _

theorem toroidalDist_sq (i : Fin 3) (x₀ : Euclid3) (r : ℝ) (x : Euclid3) :
    toroidalDist i x₀ r x ^ 2 = (x i - x₀ i) ^ 2 + toroidalExcess i x₀ r x ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem abs_sqrt_sum_sq_sub_le (a₁ b₁ a₂ b₂ : ℝ) :
    |Real.sqrt (a₁ ^ 2 + b₁ ^ 2) - Real.sqrt (a₂ ^ 2 + b₂ ^ 2)| ≤
      Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
  have hle : ∀ u₁ v₁ u₂ v₂ : ℝ,
      Real.sqrt (u₁ ^ 2 + v₁ ^ 2) ≤
        Real.sqrt (u₂ ^ 2 + v₂ ^ 2) + Real.sqrt ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) := by
    intro u₁ v₁ u₂ v₂
    set s₁ := Real.sqrt (u₁ ^ 2 + v₁ ^ 2)
    set s₂ := Real.sqrt (u₂ ^ 2 + v₂ ^ 2)
    set s₃ := Real.sqrt ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2)
    have hs₁ : s₁ ^ 2 = u₁ ^ 2 + v₁ ^ 2 := Real.sq_sqrt (by positivity)
    have hs₂ : s₂ ^ 2 = u₂ ^ 2 + v₂ ^ 2 := Real.sq_sqrt (by positivity)
    have hs₃ : s₃ ^ 2 = (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 := Real.sq_sqrt (by positivity)
    have hdot : (u₂ * (u₁ - u₂) + v₂ * (v₁ - v₂)) ^ 2 ≤ (s₂ * s₃) ^ 2 := by
      have hid : (u₂ ^ 2 + v₂ ^ 2) * ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) -
          (u₂ * (u₁ - u₂) + v₂ * (v₁ - v₂)) ^ 2 =
          (u₂ * (v₁ - v₂) - v₂ * (u₁ - u₂)) ^ 2 := by ring
      have hsq_nonneg : 0 ≤ (u₂ * (v₁ - v₂) - v₂ * (u₁ - u₂)) ^ 2 := sq_nonneg _
      have hmul_sq : (s₂ * s₃) ^ 2 = (u₂ ^ 2 + v₂ ^ 2) * ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) := by
        calc
          (s₂ * s₃) ^ 2 = s₂ ^ 2 * s₃ ^ 2 := by ring
          _ = (u₂ ^ 2 + v₂ ^ 2) * ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) := by rw [hs₂, hs₃]
      linarith
    have hprod_nonneg : 0 ≤ s₂ * s₃ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hlin : u₂ * (u₁ - u₂) + v₂ * (v₁ - v₂) ≤ s₂ * s₃ := by
      nlinarith
    have hsq_le : s₁ ^ 2 ≤ (s₂ + s₃) ^ 2 := by
      have hexp : u₁ ^ 2 + v₁ ^ 2 =
          (u₂ ^ 2 + v₂ ^ 2) + ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) +
            2 * (u₂ * (u₁ - u₂) + v₂ * (v₁ - v₂)) := by ring
      linarith
    have hs₁_nonneg : 0 ≤ s₁ := Real.sqrt_nonneg _
    have hs₂₃_nonneg : 0 ≤ s₂ + s₃ := add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  rw [abs_le]
  constructor
  · have h2 := hle a₂ b₂ a₁ b₁
    have hsym : Real.sqrt ((a₂ - a₁) ^ 2 + (b₂ - b₁) ^ 2) =
        Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) := by
      congr 1; ring
    linarith
  · linarith [hle a₁ b₁ a₂ b₂]

theorem lipschitzWith_toroidalDist (i : Fin 3) (x₀ : Euclid3) (r : ℝ) :
    LipschitzWith 1 (toroidalDist i x₀ r) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq]
  have h1 : |toroidalDist i x₀ r x - toroidalDist i x₀ r y| ≤
      Real.sqrt (((x i - x₀ i) - (y i - x₀ i)) ^ 2 +
        (toroidalExcess i x₀ r x - toroidalExcess i x₀ r y) ^ 2) :=
    abs_sqrt_sum_sq_sub_le _ _ _ _
  have hexcess : |toroidalExcess i x₀ r x - toroidalExcess i x₀ r y| ≤
      |toroidalRad i x₀ x - toroidalRad i x₀ y| := by
    simp only [toroidalExcess]
    have hsub : |(toroidalRad i x₀ x - r) - (toroidalRad i x₀ y - r)| =
        |toroidalRad i x₀ x - toroidalRad i x₀ y| := by
      congr 1; ring
    rw [← hsub]
    rcases le_total (toroidalRad i x₀ x - r) 0 with hx | hx <;>
      rcases le_total (toroidalRad i x₀ y - r) 0 with hy | hy
    · simp [max_eq_right hx, max_eq_right hy]
    · rw [max_eq_right hx, max_eq_left hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left hx, max_eq_left hy]
  have hrad : |toroidalRad i x₀ x - toroidalRad i x₀ y| ≤
      Real.sqrt ((x (otherCoord1 i) - y (otherCoord1 i)) ^ 2 +
        (x (otherCoord2 i) - y (otherCoord2 i)) ^ 2) := by
    calc
      |toroidalRad i x₀ x - toroidalRad i x₀ y|
        ≤ Real.sqrt (((x (otherCoord1 i) - x₀ (otherCoord1 i)) -
            (y (otherCoord1 i) - x₀ (otherCoord1 i))) ^ 2 +
          ((x (otherCoord2 i) - x₀ (otherCoord2 i)) -
            (y (otherCoord2 i) - x₀ (otherCoord2 i))) ^ 2) :=
          abs_sqrt_sum_sq_sub_le _ _ _ _
      _ = Real.sqrt ((x (otherCoord1 i) - y (otherCoord1 i)) ^ 2 +
            (x (otherCoord2 i) - y (otherCoord2 i)) ^ 2) := by
          congr 2 <;> ring
  have hexcess_sq : (toroidalExcess i x₀ r x - toroidalExcess i x₀ r y) ^ 2 ≤
      (x (otherCoord1 i) - y (otherCoord1 i)) ^ 2 +
        (x (otherCoord2 i) - y (otherCoord2 i)) ^ 2 := by
    have hle : |toroidalExcess i x₀ r x - toroidalExcess i x₀ r y| ≤
        Real.sqrt ((x (otherCoord1 i) - y (otherCoord1 i)) ^ 2 +
          (x (otherCoord2 i) - y (otherCoord2 i)) ^ 2) := hexcess.trans hrad
    have hsq := mul_self_le_mul_self (abs_nonneg _) hle
    simp_rw [← sq, sq_abs] at hsq
    rwa [Real.sq_sqrt (by positivity)] at hsq
  have hdist_eq : dist x y =
      Real.sqrt ((x i - y i) ^ 2 +
        ((x (otherCoord1 i) - y (otherCoord1 i)) ^ 2 +
          (x (otherCoord2 i) - y (otherCoord2 i)) ^ 2)) := by
    rw [dist_eq_norm, EuclideanSpace.norm_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
    rw [sum_fin3_eq_diag_add_others i (fun k ↦ (x k - y k) ^ 2), add_assoc]
  rw [hdist_eq]
  refine h1.trans (Real.sqrt_le_sqrt ?_)
  have hxi : ((x i - x₀ i) - (y i - x₀ i)) ^ 2 = (x i - y i) ^ 2 := by ring
  linarith

theorem lipschitzWith_toroidalTestFun (i : Fin 3) (x₀ : Euclid3) (r : ℝ) :
    LipschitzWith (Real.toNNReal (1 / r ^ 2)) (toroidalTestFun i x₀ r) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [toroidalTestFun, Real.dist_eq]
  have hmax : |max (0 : ℝ) (1 - toroidalDist i x₀ r x / r ^ 2) -
      max (0 : ℝ) (1 - toroidalDist i x₀ r y / r ^ 2)| ≤
      |(1 - toroidalDist i x₀ r x / r ^ 2) - (1 - toroidalDist i x₀ r y / r ^ 2)| := by
    rcases le_total (1 - toroidalDist i x₀ r x / r ^ 2) 0 with hx | hx <;>
      rcases le_total (1 - toroidalDist i x₀ r y / r ^ 2) 0 with hy | hy
    · simp [max_eq_left hx, max_eq_left hy]
    · rw [max_eq_left hx, max_eq_right hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_right hx, max_eq_right hy]
  have hlin : |(1 - toroidalDist i x₀ r x / r ^ 2) - (1 - toroidalDist i x₀ r y / r ^ 2)| =
      (1 / r ^ 2) * |toroidalDist i x₀ r x - toroidalDist i x₀ r y| := by
    have hdiff : (1 - toroidalDist i x₀ r x / r ^ 2) - (1 - toroidalDist i x₀ r y / r ^ 2) =
        -(1 / r ^ 2) * (toroidalDist i x₀ r x - toroidalDist i x₀ r y) := by ring
    rw [hdiff, abs_mul, abs_neg, abs_of_nonneg (by positivity)]
  have hdist := (lipschitzWith_toroidalDist i x₀ r).dist_le_mul x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hdist
  have hcoe : ((Real.toNNReal (1 / r ^ 2) : ℝ≥0) : ℝ) = 1 / r ^ 2 :=
    Real.coe_toNNReal _ (by positivity)
  rw [hcoe]
  calc
    |max (0 : ℝ) (1 - toroidalDist i x₀ r x / r ^ 2) -
        max (0 : ℝ) (1 - toroidalDist i x₀ r y / r ^ 2)|
      ≤ (1 / r ^ 2) * |toroidalDist i x₀ r x - toroidalDist i x₀ r y| := hmax.trans_eq hlin
    _ ≤ (1 / r ^ 2) * dist x y := mul_le_mul_of_nonneg_left hdist (by positivity)

/-! ### Geometric regions: disc neighborhood `R_r`, cylinder `C_r`, and ambient ball `K_r` -/

/-- The `r²`-neighborhood `R_r = {x ∈ ℝ³ | δ_r(x) ≤ r²}` of the 2D disc `D_r`. -/
def torusSet (i : Fin 3) (x₀ : Euclid3) (r : ℝ) : Set Euclid3 :=
  {x : Euclid3 | toroidalDist i x₀ r x ≤ r ^ 2}

/-- Positive half of the open cylinder `C_r \ D_r` where `0 < x_i - x_{0,i} < r²`. -/
def cylPos (i : Fin 3) (x₀ : Euclid3) (r : ℝ) : Set Euclid3 :=
  {x : Euclid3 | x₀ i < x i ∧ x i < x₀ i + r ^ 2 ∧ toroidalRad i x₀ x < r}

/-- Negative half of the open cylinder `C_r \ D_r` where `-r² < x_i - x_{0,i} < 0`. -/
def cylNeg (i : Fin 3) (x₀ : Euclid3) (r : ℝ) : Set Euclid3 :=
  {x : Euclid3 | x₀ i - r ^ 2 < x i ∧ x i < x₀ i ∧ toroidalRad i x₀ x < r}

/-- Punctured open cylinder `C_r \ D_r = cylPos ∪ cylNeg`. -/
def cylPunct (i : Fin 3) (x₀ : Euclid3) (r : ℝ) : Set Euclid3 :=
  cylPos i x₀ r ∪ cylNeg i x₀ r

private def cylFull (i : Fin 3) (x₀ : Euclid3) (r : ℝ) : Set Euclid3 :=
  {x : Euclid3 | |x i - x₀ i| < r ^ 2 ∧ toroidalRad i x₀ x < r}

private def outerCyl (i : Fin 3) (x₀ : Euclid3) (r : ℝ) : Set Euclid3 :=
  {x : Euclid3 | |x i - x₀ i| ≤ r ^ 2 ∧ toroidalRad i x₀ x ≤ r + r ^ 2}

theorem isClosed_torusSet (i : Fin 3) (x₀ : Euclid3) (r : ℝ) :
    IsClosed (torusSet i x₀ r) :=
  isClosed_le (lipschitzWith_toroidalDist i x₀ r).continuous continuous_const

private theorem continuous_toroidalRad (i : Fin 3) (x₀ : Euclid3) :
    Continuous (toroidalRad i x₀) := by
  have hproj : Continuous (orthoPlaneProj i) := by
    unfold orthoPlaneProj
    fun_prop
  have heq : toroidalRad i x₀ = fun x ↦ dist (orthoPlaneProj i x) (orthoPlaneProj i x₀) := by
    ext x
    exact toroidalRad_eq_dist_orthoPlaneProj i x₀ x
  rw [heq]
  exact hproj.dist continuous_const

theorem isOpen_cylPos (i : Fin 3) (x₀ : Euclid3) (r : ℝ) :
    IsOpen (cylPos i x₀ r) := by
  have h1 : IsOpen {x : Euclid3 | x₀ i < x i} :=
    isOpen_lt continuous_const (EuclideanSpace.proj i).continuous
  have h2 : IsOpen {x : Euclid3 | x i < x₀ i + r ^ 2} :=
    isOpen_lt (EuclideanSpace.proj i).continuous continuous_const
  have h3 : IsOpen {x : Euclid3 | toroidalRad i x₀ x < r} :=
    isOpen_lt (continuous_toroidalRad i x₀) continuous_const
  exact h1.inter (h2.inter h3)

theorem isOpen_cylNeg (i : Fin 3) (x₀ : Euclid3) (r : ℝ) :
    IsOpen (cylNeg i x₀ r) := by
  have h1 : IsOpen {x : Euclid3 | x₀ i - r ^ 2 < x i} :=
    isOpen_lt continuous_const (EuclideanSpace.proj i).continuous
  have h2 : IsOpen {x : Euclid3 | x i < x₀ i} :=
    isOpen_lt (EuclideanSpace.proj i).continuous continuous_const
  have h3 : IsOpen {x : Euclid3 | toroidalRad i x₀ x < r} :=
    isOpen_lt (continuous_toroidalRad i x₀) continuous_const
  exact h1.inter (h2.inter h3)

theorem isOpen_cylPunct (i : Fin 3) (x₀ : Euclid3) (r : ℝ) :
    IsOpen (cylPunct i x₀ r) :=
  (isOpen_cylPos i x₀ r).union (isOpen_cylNeg i x₀ r)

theorem torusSet_subset_closedBall (i : Fin 3) (x₀ : Euclid3) {r : ℝ} (hr : 0 ≤ r) :
    torusSet i x₀ r ⊆ Metric.closedBall x₀ (r + r ^ 2) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm, EuclideanSpace.norm_eq]
  simp_rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply]
  rw [sum_fin3_eq_diag_add_others i (fun k ↦ (x k - x₀ k) ^ 2), add_assoc,
    ← toroidalRad_sq i x₀ x]
  have hdist_sq : (x i - x₀ i) ^ 2 + toroidalExcess i x₀ r x ^ 2 ≤ (r ^ 2) ^ 2 := by
    rw [← toroidalDist_sq]
    have hmul := mul_self_le_mul_self (toroidalDist_nonneg i x₀ r x) hx
    simpa only [← sq] using hmul
  have hrad_nonneg := toroidalRad_nonneg i x₀ x
  have hsum_sq : (x i - x₀ i) ^ 2 + toroidalRad i x₀ x ^ 2 ≤ (r + r ^ 2) ^ 2 := by
    rcases le_total (toroidalRad i x₀ x) r with hle | hge
    · have hrad_sq : toroidalRad i x₀ x ^ 2 ≤ r ^ 2 := by
        simpa only [← sq] using mul_self_le_mul_self hrad_nonneg hle
      nlinarith [sq_nonneg r, sq_nonneg (r ^ 2)]
    · have hex : toroidalExcess i x₀ r x = toroidalRad i x₀ x - r :=
        max_eq_left (sub_nonneg.mpr hge)
      rw [hex] at hdist_sq
      have hex_sq : (toroidalRad i x₀ x - r) ^ 2 ≤ (r ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (x i - x₀ i)]
      have hex_le : toroidalRad i x₀ x - r ≤ r ^ 2 := by
        nlinarith [sub_nonneg.mpr hge, sq_nonneg r]
      nlinarith
  calc
    Real.sqrt ((x i - x₀ i) ^ 2 + toroidalRad i x₀ x ^ 2)
      ≤ Real.sqrt ((r + r ^ 2) ^ 2) := Real.sqrt_le_sqrt hsum_sq
    _ = r + r ^ 2 := Real.sqrt_sq (by positivity)

private theorem torusSet_subset_outerCyl (i : Fin 3) (x₀ : Euclid3) (r : ℝ) :
    torusSet i x₀ r ⊆ outerCyl i x₀ r := by
  intro x hx
  have hdist_sq : (x i - x₀ i) ^ 2 + toroidalExcess i x₀ r x ^ 2 ≤ (r ^ 2) ^ 2 := by
    rw [← toroidalDist_sq]
    have hmul := mul_self_le_mul_self (toroidalDist_nonneg i x₀ r x) hx
    simpa only [← sq] using hmul
  refine ⟨?_, ?_⟩
  · have hxi_sq : |x i - x₀ i| ^ 2 ≤ (r ^ 2) ^ 2 := by
      rw [sq_abs]
      nlinarith [sq_nonneg (toroidalExcess i x₀ r x)]
    nlinarith [abs_nonneg (x i - x₀ i), sq_nonneg r]
  · have hex_sq : toroidalExcess i x₀ r x ^ 2 ≤ (r ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (x i - x₀ i)]
    have hex_le : toroidalExcess i x₀ r x ≤ r ^ 2 := by
      nlinarith [toroidalExcess_nonneg i x₀ r x, sq_nonneg r]
    have hsub_le : toroidalRad i x₀ x - r ≤ r ^ 2 :=
      (le_max_left _ _).trans hex_le
    linarith

theorem cylPunct_subset_torusSet (i : Fin 3) (x₀ : Euclid3) (r : ℝ) :
    cylPunct i x₀ r ⊆ torusSet i x₀ r := by
  intro x hx
  have habs : |x i - x₀ i| < r ^ 2 ∧ toroidalRad i x₀ x < r := by
    rcases hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨abs_lt.mpr ⟨by linarith [sq_nonneg r], by linarith⟩, h3⟩
    · exact ⟨abs_lt.mpr ⟨by linarith, by linarith [sq_nonneg r]⟩, h3⟩
  have hex : toroidalExcess i x₀ r x = 0 :=
    max_eq_right (sub_nonpos.mpr habs.2.le)
  have hdist : toroidalDist i x₀ r x = |x i - x₀ i| := by
    simp [toroidalDist, hex, Real.sqrt_sq_eq_abs]
  change toroidalDist i x₀ r x ≤ r ^ 2
  rw [hdist]
  exact habs.1.le

theorem toroidalTestFun_eq_zero_of_notMem_torusSet (i : Fin 3) (x₀ : Euclid3) {r : ℝ}
    (hr : 0 < r) {x : Euclid3} (hx : x ∉ torusSet i x₀ r) :
    toroidalTestFun i x₀ r x = 0 := by
  have hgt : r ^ 2 < toroidalDist i x₀ r x := lt_of_not_ge hx
  have hdiv : 1 < toroidalDist i x₀ r x / r ^ 2 :=
    (one_lt_div (sq_pos_of_pos hr)).mpr hgt
  exact max_eq_left (by linarith)

theorem toroidalTestFun_eq_zero_of_notMem_closedBall (i : Fin 3) (x₀ : Euclid3) {r : ℝ}
    (hr : 0 < r) {x : Euclid3} (hx : x ∉ Metric.closedBall x₀ (r + r ^ 2)) :
    toroidalTestFun i x₀ r x = 0 :=
  toroidalTestFun_eq_zero_of_notMem_torusSet i x₀ hr fun hmem ↦
    hx (torusSet_subset_closedBall i x₀ hr.le hmem)

/-! ### Exact gradient formulas on `cylPunct` and outside `torusSet` -/

private theorem gradient_apply_eq_fderiv_single (f : Euclid3 → ℝ) (x : Euclid3) (k : Fin 3) :
    (_root_.gradient f x) k = fderiv ℝ f x (EuclideanSpace.single k 1) := by
  have hinner : ⟪_root_.gradient f x, EuclideanSpace.single k 1⟫_ℝ = (_root_.gradient f x) k := by
    rw [EuclideanSpace.inner_single_right]
    simp
  rw [← hinner]
  simp [gradient]

theorem gradient_toroidalTestFun_eq_zero_of_notMem_torusSet (i : Fin 3) (x₀ : Euclid3)
    {r : ℝ} (hr : 0 < r) {x : Euclid3} (hx : x ∉ torusSet i x₀ r) :
    _root_.gradient (toroidalTestFun i x₀ r) x = 0 := by
  have hev : toroidalTestFun i x₀ r =ᶠ[nhds x] 0 := by
    filter_upwards [(isClosed_torusSet i x₀ r).isOpen_compl.mem_nhds hx] with y hy
    exact toroidalTestFun_eq_zero_of_notMem_torusSet i x₀ hr hy
  have hfd : fderiv ℝ (toroidalTestFun i x₀ r) x = 0 := by
    rw [Filter.EventuallyEq.fderiv_eq hev]
    simp
  simp [gradient, hfd]

theorem gradient_toroidalTestFun_on_cylPos (i : Fin 3) (x₀ : Euclid3) {r : ℝ} (hr : 0 < r)
    {x : Euclid3} (hx : x ∈ cylPos i x₀ r) :
    (_root_.gradient (toroidalTestFun i x₀ r) x) i = -(1 / r ^ 2) ∧
      ∀ k : Fin 3, k ≠ i → (_root_.gradient (toroidalTestFun i x₀ r) x) k = 0 := by
  let g : Euclid3 → ℝ := fun y ↦ 1 - (y i - x₀ i) / r ^ 2
  have hev : toroidalTestFun i x₀ r =ᶠ[nhds x] g := by
    filter_upwards [(isOpen_cylPos i x₀ r).mem_nhds hx] with y hy
    have hex : toroidalExcess i x₀ r y = 0 := max_eq_right (sub_nonpos.mpr hy.2.2.le)
    have hdist : toroidalDist i x₀ r y = y i - x₀ i := by
      simp [toroidalDist, hex, Real.sqrt_sq (sub_nonneg.mpr hy.1.le)]
    have hle : (y i - x₀ i) / r ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hr)).mpr (by linarith [hy.2.1])
    simp [toroidalTestFun, g, hdist, max_eq_right (sub_nonneg.mpr hle)]
  let projCLM : Euclid3 →L[ℝ] ℝ := (EuclideanSpace.proj i).toContinuousLinearMap
  let L : Euclid3 →L[ℝ] ℝ := (-(1 / r ^ 2)) • projCLM
  have hg_deriv : HasFDerivAt g L x := by
    have hsub : HasFDerivAt (fun y : Euclid3 ↦ projCLM y - x₀ i) projCLM x :=
      projCLM.hasFDerivAt.sub_const (x₀ i)
    have hdiv : HasFDerivAt (fun y : Euclid3 ↦ (r ^ 2)⁻¹ * (projCLM y - x₀ i))
        ((r ^ 2)⁻¹ • projCLM) x :=
      hsub.const_mul (r ^ 2)⁻¹
    convert (hasFDerivAt_const (1 : ℝ) x).sub hdiv using 1
    · ext y
      simp [g, projCLM, div_eq_inv_mul]
    · ext w
      simp [L, projCLM]
  have hfd : fderiv ℝ (toroidalTestFun i x₀ r) x = L := by
    rw [Filter.EventuallyEq.fderiv_eq hev]
    exact hg_deriv.fderiv
  refine ⟨?_, ?_⟩
  · rw [gradient_apply_eq_fderiv_single, hfd]
    simp [L, projCLM]
  · intro k hk
    rw [gradient_apply_eq_fderiv_single, hfd]
    simp [L, projCLM, hk.symm]

theorem gradient_toroidalTestFun_on_cylNeg (i : Fin 3) (x₀ : Euclid3) {r : ℝ} (hr : 0 < r)
    {x : Euclid3} (hx : x ∈ cylNeg i x₀ r) :
    (_root_.gradient (toroidalTestFun i x₀ r) x) i = 1 / r ^ 2 ∧
      ∀ k : Fin 3, k ≠ i → (_root_.gradient (toroidalTestFun i x₀ r) x) k = 0 := by
  let g : Euclid3 → ℝ := fun y ↦ 1 - (x₀ i - y i) / r ^ 2
  have hev : toroidalTestFun i x₀ r =ᶠ[nhds x] g := by
    filter_upwards [(isOpen_cylNeg i x₀ r).mem_nhds hx] with y hy
    have hex : toroidalExcess i x₀ r y = 0 := max_eq_right (sub_nonpos.mpr hy.2.2.le)
    have hdist : toroidalDist i x₀ r y = x₀ i - y i := by
      have hsq : (y i - x₀ i) ^ 2 = (x₀ i - y i) ^ 2 := by ring
      simp [toroidalDist, hex, hsq, Real.sqrt_sq (sub_nonneg.mpr hy.2.1.le)]
    have hle : (x₀ i - y i) / r ^ 2 ≤ 1 :=
      (div_le_one (sq_pos_of_pos hr)).mpr (by linarith [hy.1])
    simp [toroidalTestFun, g, hdist, max_eq_right (sub_nonneg.mpr hle)]
  let projCLM : Euclid3 →L[ℝ] ℝ := (EuclideanSpace.proj i).toContinuousLinearMap
  let L : Euclid3 →L[ℝ] ℝ := (1 / r ^ 2) • projCLM
  have hg_deriv : HasFDerivAt g L x := by
    have hsub : HasFDerivAt (fun y : Euclid3 ↦ x₀ i - projCLM y) (-projCLM) x := by
      convert (hasFDerivAt_const (x₀ i) x).sub projCLM.hasFDerivAt using 1
      ext w
      simp
    have hdiv : HasFDerivAt (fun y : Euclid3 ↦ (r ^ 2)⁻¹ * (x₀ i - projCLM y))
        ((r ^ 2)⁻¹ • (-projCLM)) x :=
      hsub.const_mul (r ^ 2)⁻¹
    convert (hasFDerivAt_const (1 : ℝ) x).sub hdiv using 1
    · ext y
      simp [g, projCLM, div_eq_inv_mul]
    · ext w
      simp [L, projCLM]
  have hfd : fderiv ℝ (toroidalTestFun i x₀ r) x = L := by
    rw [Filter.EventuallyEq.fderiv_eq hev]
    exact hg_deriv.fderiv
  refine ⟨?_, ?_⟩
  · rw [gradient_apply_eq_fderiv_single, hfd]
    simp [L, projCLM]
  · intro k hk
    rw [gradient_apply_eq_fderiv_single, hfd]
    simp [L, projCLM, hk.symm]

theorem gradient_toroidalTestFun_sq_on_cylPunct (i : Fin 3) (x₀ : Euclid3) {r : ℝ} (hr : 0 < r)
    {x : Euclid3} (hx : x ∈ cylPunct i x₀ r) :
    ((_root_.gradient (toroidalTestFun i x₀ r) x) i) ^ 2 = (1 / r ^ 2) ^ 2 ∧
      ∀ k : Fin 3, k ≠ i → (_root_.gradient (toroidalTestFun i x₀ r) x) k = 0 := by
  rcases hx with hpos | hneg
  · obtain ⟨hi, hk⟩ := gradient_toroidalTestFun_on_cylPos i x₀ hr hpos
    exact ⟨by rw [hi]; ring, hk⟩
  · obtain ⟨hi, hk⟩ := gradient_toroidalTestFun_on_cylNeg i x₀ hr hneg
    exact ⟨by rw [hi], hk⟩

theorem gradient_toroidalTestFun_coord_sq_le (i : Fin 3) (x₀ : Euclid3) (r : ℝ)
    (x : Euclid3) (k : Fin 3) :
    ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2 ≤ (1 / r ^ 2) ^ 2 := by
  have hlip := lipschitzWith_toroidalTestFun i x₀ r
  have hnorm_g : ‖_root_.gradient (toroidalTestFun i x₀ r) x‖ ≤ 1 / r ^ 2 := by
    have hcoe : ((Real.toNNReal (1 / r ^ 2) : ℝ≥0) : ℝ) = 1 / r ^ 2 :=
      Real.coe_toNNReal _ (by positivity)
    rw [← hcoe]
    change ‖(InnerProductSpace.toDual ℝ Euclid3).symm
      (fderiv ℝ (toroidalTestFun i x₀ r) x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz (𝕜 := ℝ) hlip
  have hcoord : |(_root_.gradient (toroidalTestFun i x₀ r) x) k| ≤
      ‖_root_.gradient (toroidalTestFun i x₀ r) x‖ := by
    simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (_root_.gradient (toroidalTestFun i x₀ r) x) k
  have habs_le : |(_root_.gradient (toroidalTestFun i x₀ r) x) k| ≤ 1 / r ^ 2 :=
    hcoord.trans hnorm_g
  have hsq := mul_self_le_mul_self (abs_nonneg _) habs_le
  simp_rw [← sq, sq_abs] at hsq
  exact hsq

/-! ### Volume estimates for `cylPunct` and `torusSet \ cylPunct` -/

private theorem volume_cylFull (i : Fin 3) (x₀ : Euclid3) {r : ℝ} (hr : 0 < r) :
    volume (cylFull i x₀ r) = ENNReal.ofReal (2 * Real.pi * r ^ 4) := by
  have hpre : cylFull i x₀ r =
      (coordSplitMeasEquiv i) ⁻¹'
        (Metric.ball (x₀ i) (r ^ 2) ×ˢ Metric.ball (orthoPlaneProj i x₀) r) := by
    ext x
    simp [cylFull, coordSplitMeasEquiv_apply, Metric.mem_ball, Real.dist_eq,
      toroidalRad_eq_dist_orthoPlaneProj]
  rw [hpre, (measurePreserving_coordSplitMeasEquiv i).measure_preimage
    (measurableSet_ball.prod measurableSet_ball).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_ball,
    EuclideanSpace.volume_ball_fin_two]
  have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
  have hr0 : 0 ≤ r := hr.le
  rw [← ENNReal.ofReal_pow hr0, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem volume_cylPunct (i : Fin 3) (x₀ : Euclid3) {r : ℝ} (hr : 0 < r) :
    volume (cylPunct i x₀ r) = ENNReal.ofReal (2 * Real.pi * r ^ 4) := by
  have hsub : cylPunct i x₀ r ⊆ cylFull i x₀ r := by
    intro x hx
    rcases hx with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact ⟨abs_lt.mpr ⟨by linarith [sq_pos_of_pos hr], by linarith⟩, h3⟩
    · exact ⟨abs_lt.mpr ⟨by linarith, by linarith [sq_pos_of_pos hr]⟩, h3⟩
  have hdiff_sub : cylFull i x₀ r \ cylPunct i x₀ r ⊆
      (coordSplitMeasEquiv i) ⁻¹' ({x₀ i} ×ˢ Set.univ) := by
    intro x ⟨hx_full, hx_not⟩
    simp only [Set.mem_preimage, coordSplitMeasEquiv_apply, Set.mem_prod, Set.mem_singleton_iff,
      Set.mem_univ, and_true]
    by_contra hne
    rcases lt_trichotomy (x i) (x₀ i) with hlt | heq | hgt
    · apply hx_not
      right
      refine ⟨?_, hlt, hx_full.2⟩
      linarith [(abs_lt.mp hx_full.1).1]
    · exact hne heq
    · apply hx_not
      left
      refine ⟨hgt, ?_, hx_full.2⟩
      linarith [(abs_lt.mp hx_full.1).2]
  have hzero : volume (cylFull i x₀ r \ cylPunct i x₀ r) = 0 := by
    refine measure_mono_null hdiff_sub ?_
    rw [(measurePreserving_coordSplitMeasEquiv i).measure_preimage
      ((measurableSet_singleton _).prod MeasurableSet.univ).nullMeasurableSet,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have heq : volume (cylFull i x₀ r) = volume (cylPunct i x₀ r) := by
    have hunion : cylPunct i x₀ r ∪ (cylFull i x₀ r \ cylPunct i x₀ r) = cylFull i x₀ r :=
      Set.union_sdiff_cancel hsub
    rw [← hunion]
    refine le_antisymm ?_ (measure_mono Set.subset_union_left)
    calc
      volume (cylPunct i x₀ r ∪ (cylFull i x₀ r \ cylPunct i x₀ r))
        ≤ volume (cylPunct i x₀ r) + volume (cylFull i x₀ r \ cylPunct i x₀ r) :=
          measure_union_le _ _
      _ = volume (cylPunct i x₀ r) := by rw [hzero, add_zero]
  rw [← heq, volume_cylFull i x₀ hr]

private theorem volume_outerCyl (i : Fin 3) (x₀ : Euclid3) {r : ℝ} (hr : 0 < r) :
    volume (outerCyl i x₀ r) = ENNReal.ofReal (2 * Real.pi * r ^ 2 * (r + r ^ 2) ^ 2) := by
  have hpre : outerCyl i x₀ r =
      (coordSplitMeasEquiv i) ⁻¹'
        (Metric.closedBall (x₀ i) (r ^ 2) ×ˢ
          Metric.closedBall (orthoPlaneProj i x₀) (r + r ^ 2)) := by
    ext x
    simp [outerCyl, coordSplitMeasEquiv_apply, Metric.mem_closedBall, Real.dist_eq,
      toroidalRad_eq_dist_orthoPlaneProj]
  rw [hpre, (measurePreserving_coordSplitMeasEquiv i).measure_preimage
    (measurableSet_closedBall.prod measurableSet_closedBall).nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall,
    EuclideanSpace.volume_closedBall_fin_two]
  have hr_sum : 0 ≤ r + r ^ 2 := add_nonneg hr.le (sq_nonneg r)
  rw [← ENNReal.ofReal_pow hr_sum, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem volume_torusSet_diff_cylPunct_le (i : Fin 3) (x₀ : Euclid3) {r : ℝ} (hr : 0 < r) :
    volume (torusSet i x₀ r \ cylPunct i x₀ r) ≤
      ENNReal.ofReal (2 * Real.pi * r ^ 5 * (2 + r)) := by
  have hsub1 : torusSet i x₀ r \ cylPunct i x₀ r ⊆ outerCyl i x₀ r \ cylPunct i x₀ r :=
    Set.sdiff_subset_sdiff_left (torusSet_subset_outerCyl i x₀ r)
  have hsub2 : cylPunct i x₀ r ⊆ outerCyl i x₀ r :=
    (cylPunct_subset_torusSet i x₀ r).trans (torusSet_subset_outerCyl i x₀ r)
  have hmeas_cyl : NullMeasurableSet (cylPunct i x₀ r) volume :=
    (isOpen_cylPunct i x₀ r).measurableSet.nullMeasurableSet
  have hfin_cyl : volume (cylPunct i x₀ r) ≠ ⊤ := by
    rw [volume_cylPunct i x₀ hr]
    exact ENNReal.ofReal_ne_top
  calc
    volume (torusSet i x₀ r \ cylPunct i x₀ r)
      ≤ volume (outerCyl i x₀ r \ cylPunct i x₀ r) := measure_mono hsub1
    _ = volume (outerCyl i x₀ r) - volume (cylPunct i x₀ r) :=
        measure_sdiff hsub2 hmeas_cyl hfin_cyl
    _ = ENNReal.ofReal (2 * Real.pi * r ^ 2 * (r + r ^ 2) ^ 2) -
          ENNReal.ofReal (2 * Real.pi * r ^ 4) := by
        rw [volume_outerCyl i x₀ hr, volume_cylPunct i x₀ hr]
    _ = ENNReal.ofReal (2 * Real.pi * r ^ 2 * (r + r ^ 2) ^ 2 - 2 * Real.pi * r ^ 4) :=
        (ENNReal.ofReal_sub _ (by positivity)).symm
    _ = ENNReal.ofReal (2 * Real.pi * r ^ 5 * (2 + r)) := by
        congr 1
        ring

/-! ### Gradient integral bounds for the embedded test functions `u_r ∈ H₀¹(Ω)` -/

private theorem integrable_gradient_testFun_coord_sq (Ω : Opens Euclid3) (i : Fin 3)
    (x₀ : Euclid3) {r : ℝ} (hr : 0 < r) (k : Fin 3) :
    Integrable (fun x ↦ ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2)
      (volume.restrict (Ω : Set Euclid3)) := by
  have hfd_meas : AEStronglyMeasurable (fderiv ℝ (toroidalTestFun i x₀ r)) volume :=
    (measurable_fderiv (𝕜 := ℝ) (f := toroidalTestFun i x₀ r)).aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable (_root_.gradient (toroidalTestFun i x₀ r)) volume :=
    (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp_aestronglyMeasurable hfd_meas
  have hk_meas : AEStronglyMeasurable
      (fun x ↦ ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2) volume :=
    ((EuclideanSpace.proj k).continuous.pow 2).comp_aestronglyMeasurable hg_meas
  have hK : IsCompact (Metric.closedBall x₀ (r + r ^ 2)) := isCompact_closedBall x₀ _
  have hbound : ∀ x, ‖((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2‖ ≤ (1 / r ^ 2) ^ 2 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact gradient_toroidalTestFun_coord_sq_le i x₀ r x k
  have h_on_K : IntegrableOn (fun x ↦ ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2)
      (Metric.closedBall x₀ (r + r ^ 2)) volume :=
    IntegrableOn.of_bound hK.measure_lt_top hk_meas.restrict ((1 / r ^ 2) ^ 2)
      (Filter.Eventually.of_forall hbound)
  have hsupp : ∀ x ∉ Metric.closedBall x₀ (r + r ^ 2),
      ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2 = 0 := by
    intro x hx
    have hnot : x ∉ torusSet i x₀ r := fun hm ↦ hx (torusSet_subset_closedBall i x₀ hr.le hm)
    simp [gradient_toroidalTestFun_eq_zero_of_notMem_torusSet i x₀ hr hnot]
  have hind : (Metric.closedBall x₀ (r + r ^ 2)).indicator
      (fun x ↦ ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2) =
      fun x ↦ ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2 := by
    ext x
    by_cases hx : x ∈ Metric.closedBall x₀ (r + r ^ 2)
    · simp [hx]
    · simp [hx, hsupp x hx]
  have hvol : Integrable (fun x ↦ ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2) volume := by
    rw [← hind]
    exact (integrable_indicator_iff hK.measurableSet).mpr h_on_K
  exact hvol.integrableOn

private theorem integral_gradient_testFun_shell_le (i : Fin 3)
    (x₀ : Euclid3) {r : ℝ} (hr : 0 < r) (k : Fin 3) :
    ∫ x in (torusSet i x₀ r \ cylPunct i x₀ r),
      ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2 ≤
      2 * Real.pi * r * (2 + r) := by
  set shell := torusSet i x₀ r \ cylPunct i x₀ r
  have hmeas_shell : MeasurableSet shell :=
    (isClosed_torusSet i x₀ r).measurableSet.diff (isOpen_cylPunct i x₀ r).measurableSet
  have hvol_le := volume_torusSet_diff_cylPunct_le i x₀ hr
  have hfin_shell : volume shell < ⊤ := lt_of_le_of_lt hvol_le ENNReal.ofReal_lt_top
  have hint_shell : IntegrableOn
      (fun x ↦ ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2) shell volume := by
    have hfd_meas : AEStronglyMeasurable (fderiv ℝ (toroidalTestFun i x₀ r)) volume :=
      (measurable_fderiv (𝕜 := ℝ) (f := toroidalTestFun i x₀ r)).aestronglyMeasurable
    have hg_meas : AEStronglyMeasurable (_root_.gradient (toroidalTestFun i x₀ r)) volume :=
      (InnerProductSpace.toDual ℝ Euclid3).symm.continuous.comp_aestronglyMeasurable hfd_meas
    have hk_meas : AEStronglyMeasurable
        (fun x ↦ ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2) volume :=
      ((EuclideanSpace.proj k).continuous.pow 2).comp_aestronglyMeasurable hg_meas
    exact IntegrableOn.of_bound hfin_shell hk_meas.restrict ((1 / r ^ 2) ^ 2)
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact gradient_toroidalTestFun_coord_sq_le i x₀ r x k)
  have hmono : ∫ x in shell, ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2 ≤
      ∫ _ in shell, ((1 / r ^ 2) ^ 2 : ℝ) :=
    setIntegral_mono_on hint_shell (integrableOn_const (hs := hfin_shell.ne))
      hmeas_shell fun x _ ↦ gradient_toroidalTestFun_coord_sq_le i x₀ r x k
  rw [setIntegral_const, smul_eq_mul, Measure.real] at hmono
  have htoReal_le : (volume shell).toReal ≤ 2 * Real.pi * r ^ 5 * (2 + r) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_le
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  calc
    ∫ x in shell, ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2
      ≤ (volume shell).toReal * (1 / r ^ 2) ^ 2 := hmono
    _ ≤ (2 * Real.pi * r ^ 5 * (2 + r)) * (1 / r ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_right htoReal_le (by positivity)
    _ = 2 * Real.pi * r * (2 + r) := by
        have hr_ne : r ≠ 0 := hr.ne'
        field_simp [hr_ne]

private theorem integral_omega_gradient_testFun_decomp (Ω : Opens Euclid3) (i : Fin 3)
    (x₀ : Euclid3) {r : ℝ} (hr : 0 < r)
    (hballΩ : Metric.closedBall x₀ (r + r ^ 2) ⊆ (Ω : Set Euclid3)) (k : Fin 3) :
    ∫ x in (Ω : Set Euclid3), ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2 =
      (∫ x in cylPunct i x₀ r, ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2) +
        (∫ x in (torusSet i x₀ r \ cylPunct i x₀ r),
          ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2) := by
  have htorusΩ : torusSet i x₀ r ⊆ (Ω : Set Euclid3) :=
    (torusSet_subset_closedBall i x₀ hr.le).trans hballΩ
  have hcyl_torus : cylPunct i x₀ r ⊆ torusSet i x₀ r := cylPunct_subset_torusSet i x₀ r
  have hint_Ω : IntegrableOn
      (fun x ↦ ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2)
      (Ω : Set Euclid3) volume :=
    integrable_gradient_testFun_coord_sq Ω i x₀ hr k
  have h1 : ∫ x in (Ω : Set Euclid3), ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2 =
      ∫ x in torusSet i x₀ r, ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2 := by
    rw [← integral_indicator Ω.isOpen.measurableSet,
      ← integral_indicator (isClosed_torusSet i x₀ r).measurableSet]
    congr 1
    ext x
    by_cases hxt : x ∈ torusSet i x₀ r
    · simp [hxt, htorusΩ hxt]
    · simp [hxt, gradient_toroidalTestFun_eq_zero_of_notMem_torusSet i x₀ hr hxt]
  have h2 : ∫ x in torusSet i x₀ r, ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2 =
      (∫ x in cylPunct i x₀ r, ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2) +
        (∫ x in (torusSet i x₀ r \ cylPunct i x₀ r),
          ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2) := by
    have hunion : cylPunct i x₀ r ∪ (torusSet i x₀ r \ cylPunct i x₀ r) = torusSet i x₀ r :=
      Set.union_sdiff_cancel hcyl_torus
    have hint_torus : IntegrableOn
        (fun x ↦ ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2)
        (torusSet i x₀ r) volume :=
      hint_Ω.mono_set htorusΩ
    have hdiff_id : (cylPunct i x₀ r ∪ (torusSet i x₀ r \ cylPunct i x₀ r)) \ cylPunct i x₀ r =
        torusSet i x₀ r \ cylPunct i x₀ r := by
      ext x
      simp only [Set.mem_sdiff, Set.mem_union]
      tauto
    rw [← hunion] at hint_torus ⊢
    rw [setIntegral_union disjoint_sdiff_self_right
      ((isClosed_torusSet i x₀ r).measurableSet.diff (isOpen_cylPunct i x₀ r).measurableSet)
      (hint_torus.mono_set Set.subset_union_left)
      (hint_torus.mono_set Set.subset_union_right), hdiff_id]
  rw [h1, h2]

private theorem integral_cylPunct_diag (i : Fin 3) (x₀ : Euclid3) {r : ℝ} (hr : 0 < r) :
    ∫ x in cylPunct i x₀ r, ((_root_.gradient (toroidalTestFun i x₀ r) x) i) ^ 2 =
      2 * Real.pi := by
  have hcongr : Set.EqOn
      (fun x ↦ ((_root_.gradient (toroidalTestFun i x₀ r) x) i) ^ 2)
      (fun _ ↦ ((1 / r ^ 2) ^ 2 : ℝ))
      (cylPunct i x₀ r) := fun x hx ↦
    (gradient_toroidalTestFun_sq_on_cylPunct i x₀ hr hx).1
  rw [setIntegral_congr_fun (isOpen_cylPunct i x₀ r).measurableSet hcongr,
    setIntegral_const, smul_eq_mul, Measure.real, volume_cylPunct i x₀ hr,
    ENNReal.toReal_ofReal (by positivity)]
  have hr_ne : r ≠ 0 := hr.ne'
  field_simp [hr_ne]

private theorem integral_cylPunct_other (i : Fin 3) (x₀ : Euclid3) {r : ℝ} (hr : 0 < r)
    {k : Fin 3} (hk : k ≠ i) :
    ∫ x in cylPunct i x₀ r, ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2 = 0 := by
  have hcongr : Set.EqOn
      (fun x ↦ ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2)
      (fun _ ↦ (0 : ℝ))
      (cylPunct i x₀ r) := fun x hx ↦ by
    dsimp only
    rw [(gradient_toroidalTestFun_sq_on_cylPunct i x₀ hr hx).2 k hk, sq, zero_mul]
  rw [setIntegral_congr_fun (isOpen_cylPunct i x₀ r).measurableSet hcongr]
  simp

private theorem integral_add_fun {μ : Measure Euclid3} {f₀ f₁ : Euclid3 → ℝ}
    (h₀ : Integrable f₀ μ) (h₁ : Integrable f₁ μ) :
    ∫ x, (f₀ x + f₁ x) ∂μ = (∫ x, f₀ x ∂μ) + (∫ x, f₁ x ∂μ) :=
  integral_add h₀ h₁

private theorem integral_add3_fun {μ : Measure Euclid3} {f₀ f₁ f₂ : Euclid3 → ℝ}
    (h₀ : Integrable f₀ μ) (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) :
    ∫ x, (f₀ x + f₁ x + f₂ x) ∂μ = (∫ x, f₀ x ∂μ) + (∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ) :=
  (integral_add_fun (h₀.add h₁) h₂).trans (congrArg (· + ∫ x, f₂ x ∂μ) (integral_add_fun h₀ h₁))

/-! ### Embedded test sequence, energy bounds, and proof of Lemma 2.2 -/

/-- Embedded toroidal test function `v_r ∈ H₀¹(Ω)` supported in `closedBall x₀ (r + r²) ⊆ Ω`. -/
def toroidalH01 (Ω : Opens Euclid3) (i : Fin 3) (x₀ : Euclid3) {r : ℝ} (hr : 0 < r)
    (hballΩ : Metric.closedBall x₀ (r + r ^ 2) ⊆ (Ω : Set Euclid3)) : H01 Ω :=
  ofLipschitzCompactSupport Ω (toroidalTestFun i x₀ r)
    (lipschitzWith_toroidalTestFun i x₀ r)
    (isCompact_closedBall x₀ (r + r ^ 2)) hballΩ
    (fun _ hx ↦ toroidalTestFun_eq_zero_of_notMem_closedBall i x₀ hr hx)

theorem toroidalH01_gradient_ae (Ω : Opens Euclid3) (i : Fin 3) (x₀ : Euclid3)
    {r : ℝ} (hr : 0 < r) (hballΩ : Metric.closedBall x₀ (r + r ^ 2) ⊆ (Ω : Set Euclid3)) :
    TauCeti.W1p.gradient (toroidalH01 Ω i x₀ hr hballΩ).toW1p
      =ᵐ[volume.restrict (Ω : Set Euclid3)] _root_.gradient (toroidalTestFun i x₀ r) :=
  gradient_ofLipschitzCompactSupport_ae Ω (toroidalTestFun i x₀ r)
    (lipschitzWith_toroidalTestFun i x₀ r)
    (isCompact_closedBall x₀ (r + r ^ 2)) hballΩ
    (fun _ hx ↦ toroidalTestFun_eq_zero_of_notMem_closedBall i x₀ hr hx)

theorem integral_toroidalH01_grad_sq_diag_le (Ω : Opens Euclid3) (i : Fin 3)
    (x₀ : Euclid3) {r : ℝ} (hr : 0 < r)
    (hballΩ : Metric.closedBall x₀ (r + r ^ 2) ⊆ (Ω : Set Euclid3)) :
    ∫ x in (Ω : Set Euclid3),
      ((TauCeti.W1p.gradient (toroidalH01 Ω i x₀ hr hballΩ).toW1p x) i) ^ 2 ≤
      2 * Real.pi + 2 * Real.pi * r * (2 + r) := by
  have hcongr : (fun x ↦ ((TauCeti.W1p.gradient (toroidalH01 Ω i x₀ hr hballΩ).toW1p x) i) ^ 2)
      =ᵐ[volume.restrict (Ω : Set Euclid3)]
      (fun x ↦ ((_root_.gradient (toroidalTestFun i x₀ r) x) i) ^ 2) := by
    filter_upwards [toroidalH01_gradient_ae Ω i x₀ hr hballΩ] with x hx
    rw [hx]
  rw [integral_congr_ae hcongr, integral_omega_gradient_testFun_decomp Ω i x₀ hr hballΩ i,
    integral_cylPunct_diag i x₀ hr]
  linarith [integral_gradient_testFun_shell_le i x₀ hr i]

theorem integral_toroidalH01_grad_sq_other_le (Ω : Opens Euclid3) (i : Fin 3)
    (x₀ : Euclid3) {r : ℝ} (hr : 0 < r)
    (hballΩ : Metric.closedBall x₀ (r + r ^ 2) ⊆ (Ω : Set Euclid3))
    {k : Fin 3} (hk : k ≠ i) :
    ∫ x in (Ω : Set Euclid3),
      ((TauCeti.W1p.gradient (toroidalH01 Ω i x₀ hr hballΩ).toW1p x) k) ^ 2 ≤
      2 * Real.pi * r * (2 + r) := by
  have hcongr : (fun x ↦ ((TauCeti.W1p.gradient (toroidalH01 Ω i x₀ hr hballΩ).toW1p x) k) ^ 2)
      =ᵐ[volume.restrict (Ω : Set Euclid3)]
      (fun x ↦ ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2) := by
    filter_upwards [toroidalH01_gradient_ae Ω i x₀ hr hballΩ] with x hx
    rw [hx]
  rw [integral_congr_ae hcongr, integral_omega_gradient_testFun_decomp Ω i x₀ hr hballΩ k,
    integral_cylPunct_other i x₀ hr hk, zero_add]
  exact integral_gradient_testFun_shell_le i x₀ hr k

theorem sqrt_two_pi_le_dirichletNorm_toroidalH01 (Ω : Opens Euclid3) (i : Fin 3)
    (x₀ : Euclid3) {r : ℝ} (hr : 0 < r)
    (hballΩ : Metric.closedBall x₀ (r + r ^ 2) ⊆ (Ω : Set Euclid3)) :
    Real.sqrt (2 * Real.pi) ≤ dirichletNorm Ω (toroidalH01 Ω i x₀ hr hballΩ) := by
  have hsq : 2 * Real.pi ≤ dirichletNorm Ω (toroidalH01 Ω i x₀ hr hballΩ) ^ 2 := by
    rw [dirichletNorm_sq, dirichletInner_def, laplacianOp_apply]
    have hcongr : (fun x ↦
        ⟪TauCeti.W1p.gradient (toroidalH01 Ω i x₀ hr hballΩ).toW1p x,
          TauCeti.W1p.gradient (toroidalH01 Ω i x₀ hr hballΩ).toW1p x⟫_ℝ)
        =ᵐ[volume.restrict (Ω : Set Euclid3)]
        (fun x ↦
          ((_root_.gradient (toroidalTestFun i x₀ r) x) i) ^ 2 +
            ((_root_.gradient (toroidalTestFun i x₀ r) x) (otherCoord1 i)) ^ 2 +
            ((_root_.gradient (toroidalTestFun i x₀ r) x) (otherCoord2 i)) ^ 2) := by
      filter_upwards [toroidalH01_gradient_ae Ω i x₀ hr hballΩ] with x hx
      rw [hx, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [dotProduct, star_trivial]
      have hsq_coord (k : Fin 3) :
          (_root_.gradient (toroidalTestFun i x₀ r) x k) *
            (_root_.gradient (toroidalTestFun i x₀ r) x k) =
          (_root_.gradient (toroidalTestFun i x₀ r) x k) ^ 2 := (sq _).symm
      simp_rw [hsq_coord]
      exact sum_fin3_eq_diag_add_others i
        (fun k ↦ ((_root_.gradient (toroidalTestFun i x₀ r) x) k) ^ 2)
    have hi0 := integrable_gradient_testFun_coord_sq Ω i x₀ hr i
    have hi1 := integrable_gradient_testFun_coord_sq Ω i x₀ hr (otherCoord1 i)
    have hi2 := integrable_gradient_testFun_coord_sq Ω i x₀ hr (otherCoord2 i)
    rw [integral_congr_ae hcongr, integral_add3_fun hi0 hi1 hi2,
      integral_omega_gradient_testFun_decomp Ω i x₀ hr hballΩ i,
      integral_cylPunct_diag i x₀ hr]
    have hnonneg1 : 0 ≤ ∫ x in (torusSet i x₀ r \ cylPunct i x₀ r),
        ((_root_.gradient (toroidalTestFun i x₀ r) x) i) ^ 2 :=
      setIntegral_nonneg
        ((isClosed_torusSet i x₀ r).measurableSet.diff (isOpen_cylPunct i x₀ r).measurableSet)
        (fun _ _ ↦ sq_nonneg _)
    have hnonneg2 : 0 ≤ ∫ x in (Ω : Set Euclid3),
        ((_root_.gradient (toroidalTestFun i x₀ r) x) (otherCoord1 i)) ^ 2 :=
      setIntegral_nonneg Ω.isOpen.measurableSet (fun _ _ ↦ sq_nonneg _)
    have hnonneg3 : 0 ≤ ∫ x in (Ω : Set Euclid3),
        ((_root_.gradient (toroidalTestFun i x₀ r) x) (otherCoord2 i)) ^ 2 :=
      setIntegral_nonneg Ω.isOpen.measurableSet (fun _ _ ↦ sq_nonneg _)
    linarith
  calc
    Real.sqrt (2 * Real.pi) ≤ Real.sqrt (dirichletNorm Ω (toroidalH01 Ω i x₀ hr hballΩ) ^ 2) :=
      Real.sqrt_le_sqrt hsq
    _ = dirichletNorm Ω (toroidalH01 Ω i x₀ hr hballΩ) :=
      Real.sqrt_sq (dirichletNorm_nonneg Ω _)

private theorem integral_abs_mul_le_sqrt_mul_sqrt {μ : Measure Euclid3} {f g : Euclid3 → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ∫ x, |f x * g x| ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hconj : Real.HolderConjugate 2 2 := by constructor <;> norm_num
  have hf2 : MemLp f (ENNReal.ofReal 2) μ := by convert hf; norm_num
  have hg2 : MemLp g (ENNReal.ofReal 2) μ := by convert hg; norm_num
  have hmul := integral_mul_norm_le_Lp_mul_Lq hconj hf2 hg2
  have hL : ∫ x, ‖f x‖ * ‖g x‖ ∂μ = ∫ x, |f x * g x| ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp [Real.norm_eq_abs, abs_mul]
  have hf_eq : (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = Real.sqrt (∫ x, f x ^ 2 ∂μ) := by
    simp_rw [Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow]
  have hg_eq : (∫ x, ‖g x‖ ^ (2 : ℝ) ∂μ) ^ (1 / 2 : ℝ) = Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
    simp_rw [Real.norm_eq_abs, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow]
  rwa [hL, hf_eq, hg_eq] at hmul

private theorem memLp_gradient_coord_h01 {Ω : Opens Euclid3} (u : H01 Ω) (k : Fin 3) :
    MemLp (fun x ↦ TauCeti.W1p.gradient u.toW1p x k) 2 (volume.restrict (Ω : Set Euclid3)) := by
  have hgu := Lp.memLp (TauCeti.W1p.gradient u.toW1p)
  have hmeas : AEStronglyMeasurable (fun x ↦ TauCeti.W1p.gradient u.toW1p x k)
      (volume.restrict (Ω : Set Euclid3)) :=
    (EuclideanSpace.proj k).continuous.comp_aestronglyMeasurable hgu.aestronglyMeasurable
  exact hgu.norm.mono' hmeas (Filter.Eventually.of_forall fun x ↦ by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (TauCeti.W1p.gradient u.toW1p x) k)

private theorem sum_integral_gradient_sq_eq_dirichletNorm_sq {Ω : Opens Euclid3} (v : H01 Ω)
    (i : Fin 3) :
    (∫ x in (Ω : Set Euclid3), (TauCeti.W1p.gradient v.toW1p x i) ^ 2) +
      (∫ x in (Ω : Set Euclid3), (TauCeti.W1p.gradient v.toW1p x (otherCoord1 i)) ^ 2) +
      (∫ x in (Ω : Set Euclid3), (TauCeti.W1p.gradient v.toW1p x (otherCoord2 i)) ^ 2) =
      dirichletNorm Ω v ^ 2 := by
  rw [dirichletNorm_sq, dirichletInner_def, laplacianOp_apply]
  have hi0 := (memLp_gradient_coord_h01 v i).integrable_sq
  have hi1 := (memLp_gradient_coord_h01 v (otherCoord1 i)).integrable_sq
  have hi2 := (memLp_gradient_coord_h01 v (otherCoord2 i)).integrable_sq
  rw [← integral_add3_fun hi0 hi1 hi2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
  have hsq_coord (k : Fin 3) :
      (TauCeti.W1p.gradient v.toW1p x k) * (TauCeti.W1p.gradient v.toW1p x k) =
      (TauCeti.W1p.gradient v.toW1p x k) ^ 2 := (sq _).symm
  simp_rw [hsq_coord]
  exact (sum_fin3_eq_diag_add_others i (fun k ↦ (TauCeti.W1p.gradient v.toW1p x k) ^ 2)).symm

private theorem cauchy_schwarz_three (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    a₀ * b₀ + a₁ * b₁ + a₂ * b₂ ≤
      Real.sqrt (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2) := by
  set S₁ := Real.sqrt (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2)
  set S₂ := Real.sqrt (b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2)
  have hS₁ : S₁ ^ 2 = a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hS₂ : S₂ ^ 2 = b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hsq : (a₀ * b₀ + a₁ * b₁ + a₂ * b₂) ^ 2 ≤ (S₁ * S₂) ^ 2 := by
    have hid : (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) * (b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2) -
        (a₀ * b₀ + a₁ * b₁ + a₂ * b₂) ^ 2 =
        (a₀ * b₁ - a₁ * b₀) ^ 2 + (a₀ * b₂ - a₂ * b₀) ^ 2 + (a₁ * b₂ - a₂ * b₁) ^ 2 := by ring
    have hnonneg : 0 ≤ (a₀ * b₁ - a₁ * b₀) ^ 2 + (a₀ * b₂ - a₂ * b₀) ^ 2 +
        (a₁ * b₂ - a₂ * b₁) ^ 2 := by positivity
    have hmul : (S₁ * S₂) ^ 2 = (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) * (b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2) := by
      calc
        (S₁ * S₂) ^ 2 = S₁ ^ 2 * S₂ ^ 2 := by ring
        _ = (a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2) * (b₀ ^ 2 + b₁ ^ 2 + b₂ ^ 2) := by rw [hS₁, hS₂]
    linarith
  have hprod : 0 ≤ S₁ * S₂ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith

private theorem residual_dirichletNorm_toroidalH01_le (Ω : Opens Euclid3)
    (hΩ : Bornology.IsBounded (Ω : Set Euclid3)) {κ : Fin 3 → Euclid3 → ℝ}
    (hκ : IsEssBoundedDiagCoeff Ω κ) (i : Fin 3) (x₀ : Euclid3) {r : ℝ} (hr : 0 < r)
    (hballΩ : Metric.closedBall x₀ (r + r ^ 2) ⊆ (Ω : Set Euclid3))
    (hosc_ball : ∀ x ∈ Metric.closedBall x₀ (r + r ^ 2), |κ i x₀ - κ i x| ≤ 1) :
    let osc := sSup ((fun x ↦ |κ i x₀ - κ i x|) '' Metric.closedBall x₀ (r + r ^ 2))
    let B1 := |κ i x₀| + (eLpNorm (κ (otherCoord1 i)) ∞ (volume.restrict (Ω : Set Euclid3))).toReal
    let B2 := |κ i x₀| + (eLpNorm (κ (otherCoord2 i)) ∞ (volume.restrict (Ω : Set Euclid3))).toReal
    dirichletNorm Ω
      ((κ i x₀ • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedOp Ω hΩ hκ)
        (toroidalH01 Ω i x₀ hr hballΩ)) ≤
      Real.sqrt
        (osc ^ 2 * (2 * Real.pi + 2 * Real.pi * r * (2 + r)) +
          (B1 ^ 2 + B2 ^ 2) * (2 * Real.pi * r * (2 + r))) := by
  intro osc B1 B2
  have hκ' : ∀ k : Fin 3, MemLp (κ k) ∞ (volume.restrict (Ω : Set Euclid3)) :=
    (isEssBoundedDiagCoeff_iff Ω κ).mp hκ
  set u := toroidalH01 Ω i x₀ hr hballΩ
  set lam0 := κ i x₀
  set M := Real.sqrt
    (osc ^ 2 * (2 * Real.pi + 2 * Real.pi * r * (2 + r)) +
      (B1 ^ 2 + B2 ^ 2) * (2 * Real.pi * r * (2 + r)))
  have hbdd : BddAbove ((fun x ↦ |lam0 - κ i x|) '' Metric.closedBall x₀ (r + r ^ 2)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hosc_ball x hx
  have hae_κ_bound (k : Fin 3) : ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3),
      |lam0 - κ k x| ≤ |lam0| + (eLpNorm (κ k) ∞ (volume.restrict (Ω : Set Euclid3))).toReal := by
    filter_upwards [ae_le_eLpNormEssSup (f := κ k) (μ := volume.restrict (Ω : Set Euclid3))]
      with x hx
    have hx' : ENNReal.ofReal |κ k x| ≤ eLpNorm (κ k) ∞ (volume.restrict (Ω : Set Euclid3)) := by
      rw [eLpNorm_exponent_top (hκ' k).aestronglyMeasurable, ← Real.eNorm_eq_ofReal_abs]
      exact hx
    have hκ_le : |κ k x| ≤ (eLpNorm (κ k) ∞ (volume.restrict (Ω : Set Euclid3))).toReal :=
      (ENNReal.ofReal_le_iff_le_toReal (hκ' k).eLpNorm_ne_top).mp hx'
    calc
      |lam0 - κ k x| ≤ |lam0| + |κ k x| := abs_sub _ _
      _ ≤ |lam0| + (eLpNorm (κ k) ∞ (volume.restrict (Ω : Set Euclid3))).toReal := by linarith
  refine dirichletNorm_sub_smul_preconditionedOp_le hΩ hκ lam0 u (Real.sqrt_nonneg _) fun v ↦ ?_
  have hform : lam0 * dirichletInner Ω u v - weightedOp Ω hκ u v =
      ∫ x in (Ω : Set Euclid3),
        ((lam0 - κ i x) *
            (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i) +
          (lam0 - κ (otherCoord1 i) x) *
            (TauCeti.W1p.gradient u.toW1p x (otherCoord1 i) *
              TauCeti.W1p.gradient v.toW1p x (otherCoord1 i)) +
          (lam0 - κ (otherCoord2 i) x) *
            (TauCeti.W1p.gradient u.toW1p x (otherCoord2 i) *
              TauCeti.W1p.gradient v.toW1p x (otherCoord2 i))) := by
    rw [dirichletInner_eq_inner_gradient, L2.inner_def, weightedOp_apply, ← integral_const_mul]
    have hint_l : Integrable
        (fun x ↦ lam0 * ⟪TauCeti.W1p.gradient u.toW1p x, TauCeti.W1p.gradient v.toW1p x⟫_ℝ)
        (volume.restrict (Ω : Set Euclid3)) := by
      have hterm (k : Fin 3) : Integrable
          (fun x ↦ TauCeti.W1p.gradient v.toW1p x k * TauCeti.W1p.gradient u.toW1p x k)
          (volume.restrict (Ω : Set Euclid3)) :=
        (memLp_gradient_coord_h01 v k).integrable_mul (memLp_gradient_coord_h01 u k)
      have hinner_int : Integrable
          (fun x ↦ ⟪TauCeti.W1p.gradient u.toW1p x, TauCeti.W1p.gradient v.toW1p x⟫_ℝ)
          (volume.restrict (Ω : Set Euclid3)) := by
        simp_rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
          Fin.sum_univ_three]
        exact ((hterm 0).add (hterm 1)).add (hterm 2)
      exact hinner_int.const_mul lam0
    have hint_r : Integrable
        (fun x ↦ ∑ k : Fin 3,
          κ k x * (TauCeti.W1p.gradient u.toW1p x k * TauCeti.W1p.gradient v.toW1p x k))
        (volume.restrict (Ω : Set Euclid3)) := by
      simp_rw [Fin.sum_univ_three]
      have hterm (k : Fin 3) : Integrable
          (fun x ↦ κ k x * (TauCeti.W1p.gradient u.toW1p x k * TauCeti.W1p.gradient v.toW1p x k))
          (volume.restrict (Ω : Set Euclid3)) :=
        (hκ' k).integrable_mul (memLp_one_iff_integrable.mpr
          ((memLp_gradient_coord_h01 u k).integrable_mul (memLp_gradient_coord_h01 v k)))
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    rw [← integral_sub hint_l hint_r]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial]
    rw [sum_fin3_eq_diag_add_others i
      (fun k ↦ TauCeti.W1p.gradient v.toW1p x k * TauCeti.W1p.gradient u.toW1p x k),
      sum_fin3_eq_diag_add_others i
      (fun k ↦ κ k x * (TauCeti.W1p.gradient u.toW1p x k * TauCeti.W1p.gradient v.toW1p x k))]
    ring
  have hmem_fk (k : Fin 3) : MemLp
      (fun x ↦ (lam0 - κ k x) * TauCeti.W1p.gradient u.toW1p x k) 2
      (volume.restrict (Ω : Set Euclid3)) := by
    have hgu_k := memLp_gradient_coord_h01 u k
    have hmeas : AEStronglyMeasurable
        (fun x ↦ (lam0 - κ k x) * TauCeti.W1p.gradient u.toW1p x k)
        (volume.restrict (Ω : Set Euclid3)) :=
      (aestronglyMeasurable_const.sub (hκ' k).aestronglyMeasurable).mul
        hgu_k.aestronglyMeasurable
    refine (hgu_k.const_mul
      (|lam0| + (eLpNorm (κ k) ∞ (volume.restrict (Ω : Set Euclid3))).toReal)).mono hmeas ?_
    filter_upwards [hae_κ_bound k] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg)]
    exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hint_prod_k (k : Fin 3) : Integrable
      (fun x ↦
        (lam0 - κ k x) * (TauCeti.W1p.gradient u.toW1p x k * TauCeti.W1p.gradient v.toW1p x k))
      (volume.restrict (Ω : Set Euclid3)) := by
    have hrew : (fun x ↦
        (lam0 - κ k x) * (TauCeti.W1p.gradient u.toW1p x k * TauCeti.W1p.gradient v.toW1p x k)) =
        (fun x ↦
          ((lam0 - κ k x) * TauCeti.W1p.gradient u.toW1p x k) *
            TauCeti.W1p.gradient v.toW1p x k) := by
      ext x; ring
    rw [hrew]
    exact (hmem_fk k).integrable_mul (memLp_gradient_coord_h01 v k)
  have hterm_le (k : Fin 3) :
      |∫ x in (Ω : Set Euclid3),
        (lam0 - κ k x) * (TauCeti.W1p.gradient u.toW1p x k * TauCeti.W1p.gradient v.toW1p x k)| ≤
      Real.sqrt (∫ x in (Ω : Set Euclid3),
        ((lam0 - κ k x) * TauCeti.W1p.gradient u.toW1p x k) ^ 2) *
      Real.sqrt (∫ x in (Ω : Set Euclid3),
        (TauCeti.W1p.gradient v.toW1p x k) ^ 2) := by
    have hrew : (fun x ↦
        (lam0 - κ k x) * (TauCeti.W1p.gradient u.toW1p x k * TauCeti.W1p.gradient v.toW1p x k)) =
        (fun x ↦
          ((lam0 - κ k x) * TauCeti.W1p.gradient u.toW1p x k) *
            TauCeti.W1p.gradient v.toW1p x k) := by
      ext x; ring
    rw [hrew]
    calc
      |∫ x in (Ω : Set Euclid3),
          ((lam0 - κ k x) * TauCeti.W1p.gradient u.toW1p x k) *
            TauCeti.W1p.gradient v.toW1p x k|
        ≤ ∫ x in (Ω : Set Euclid3),
            |((lam0 - κ k x) * TauCeti.W1p.gradient u.toW1p x k) *
              TauCeti.W1p.gradient v.toW1p x k| :=
          abs_integral_le_integral_abs
      _ ≤ Real.sqrt (∫ x in (Ω : Set Euclid3),
            ((lam0 - κ k x) * TauCeti.W1p.gradient u.toW1p x k) ^ 2) *
          Real.sqrt (∫ x in (Ω : Set Euclid3),
            (TauCeti.W1p.gradient v.toW1p x k) ^ 2) :=
          integral_abs_mul_le_sqrt_mul_sqrt (hmem_fk k) (memLp_gradient_coord_h01 v k)
  have ha0_sq :
      ∫ x in (Ω : Set Euclid3), ((lam0 - κ i x) * TauCeti.W1p.gradient u.toW1p x i) ^ 2 ≤
        osc ^ 2 * (2 * Real.pi + 2 * Real.pi * r * (2 + r)) := by
    have hae_i : ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3),
        ((lam0 - κ i x) * TauCeti.W1p.gradient u.toW1p x i) ^ 2 ≤
          osc ^ 2 * (TauCeti.W1p.gradient u.toW1p x i) ^ 2 := by
      filter_upwards [toroidalH01_gradient_ae Ω i x₀ hr hballΩ] with x hx
      by_cases hxt : x ∈ torusSet i x₀ r
      · have hxball : x ∈ Metric.closedBall x₀ (r + r ^ 2) :=
          torusSet_subset_closedBall i x₀ hr.le hxt
        have hosc_le : |lam0 - κ i x| ≤ osc := le_csSup hbdd ⟨x, hxball, rfl⟩
        have hosc_sq : (lam0 - κ i x) ^ 2 ≤ osc ^ 2 := by
          have hsq := mul_self_le_mul_self (abs_nonneg _) hosc_le
          simp_rw [← sq, sq_abs] at hsq
          exact hsq
        calc
          ((lam0 - κ i x) * TauCeti.W1p.gradient u.toW1p x i) ^ 2
            = (lam0 - κ i x) ^ 2 * (TauCeti.W1p.gradient u.toW1p x i) ^ 2 := by ring
          _ ≤ osc ^ 2 * (TauCeti.W1p.gradient u.toW1p x i) ^ 2 :=
              mul_le_mul_of_nonneg_right hosc_sq (sq_nonneg _)
      · have hzero : TauCeti.W1p.gradient u.toW1p x i = 0 := by
          rw [hx, gradient_toroidalTestFun_eq_zero_of_notMem_torusSet i x₀ hr hxt]
          simp
        simp [hzero]
    calc
      ∫ x in (Ω : Set Euclid3), ((lam0 - κ i x) * TauCeti.W1p.gradient u.toW1p x i) ^ 2
        ≤ ∫ x in (Ω : Set Euclid3), osc ^ 2 * (TauCeti.W1p.gradient u.toW1p x i) ^ 2 :=
          integral_mono_ae (hmem_fk i).integrable_sq
            ((memLp_gradient_coord_h01 u i).integrable_sq.const_mul _) hae_i
      _ = osc ^ 2 * ∫ x in (Ω : Set Euclid3), (TauCeti.W1p.gradient u.toW1p x i) ^ 2 :=
          integral_const_mul _ _
      _ ≤ osc ^ 2 * (2 * Real.pi + 2 * Real.pi * r * (2 + r)) :=
          mul_le_mul_of_nonneg_left (integral_toroidalH01_grad_sq_diag_le Ω i x₀ hr hballΩ)
            (sq_nonneg _)
  have ha_other_sq (k : Fin 3) (hk : k ≠ i) :
      ∫ x in (Ω : Set Euclid3), ((lam0 - κ k x) * TauCeti.W1p.gradient u.toW1p x k) ^ 2 ≤
        (|lam0| + (eLpNorm (κ k) ∞ (volume.restrict (Ω : Set Euclid3))).toReal) ^ 2 *
          (2 * Real.pi * r * (2 + r)) := by
    set Bk := |lam0| + (eLpNorm (κ k) ∞ (volume.restrict (Ω : Set Euclid3))).toReal
    have hae_k : ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3),
        ((lam0 - κ k x) * TauCeti.W1p.gradient u.toW1p x k) ^ 2 ≤
          Bk ^ 2 * (TauCeti.W1p.gradient u.toW1p x k) ^ 2 := by
      filter_upwards [hae_κ_bound k] with x hx
      have hsq : (lam0 - κ k x) ^ 2 ≤ Bk ^ 2 := by
        have hmul := mul_self_le_mul_self (abs_nonneg _) hx
        simp_rw [← sq, sq_abs] at hmul
        exact hmul
      calc
        ((lam0 - κ k x) * TauCeti.W1p.gradient u.toW1p x k) ^ 2
          = (lam0 - κ k x) ^ 2 * (TauCeti.W1p.gradient u.toW1p x k) ^ 2 := by ring
        _ ≤ Bk ^ 2 * (TauCeti.W1p.gradient u.toW1p x k) ^ 2 :=
            mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    calc
      ∫ x in (Ω : Set Euclid3), ((lam0 - κ k x) * TauCeti.W1p.gradient u.toW1p x k) ^ 2
        ≤ ∫ x in (Ω : Set Euclid3), Bk ^ 2 * (TauCeti.W1p.gradient u.toW1p x k) ^ 2 :=
          integral_mono_ae (hmem_fk k).integrable_sq
            ((memLp_gradient_coord_h01 u k).integrable_sq.const_mul _) hae_k
      _ = Bk ^ 2 * ∫ x in (Ω : Set Euclid3), (TauCeti.W1p.gradient u.toW1p x k) ^ 2 :=
          integral_const_mul _ _
      _ ≤ Bk ^ 2 * (2 * Real.pi * r * (2 + r)) :=
          mul_le_mul_of_nonneg_left
            (integral_toroidalH01_grad_sq_other_le Ω i x₀ hr hballΩ hk) (sq_nonneg _)
  let a (k : Fin 3) : ℝ := Real.sqrt
    (∫ x in (Ω : Set Euclid3), ((lam0 - κ k x) * TauCeti.W1p.gradient u.toW1p x k) ^ 2)
  let b (k : Fin 3) : ℝ := Real.sqrt
    (∫ x in (Ω : Set Euclid3), (TauCeti.W1p.gradient v.toW1p x k) ^ 2)
  have ha_sq (k : Fin 3) : a k ^ 2 =
      ∫ x in (Ω : Set Euclid3), ((lam0 - κ k x) * TauCeti.W1p.gradient u.toW1p x k) ^ 2 :=
    Real.sq_sqrt (setIntegral_nonneg Ω.isOpen.measurableSet (fun _ _ ↦ sq_nonneg _))
  have hb_sq (k : Fin 3) : b k ^ 2 =
      ∫ x in (Ω : Set Euclid3), (TauCeti.W1p.gradient v.toW1p x k) ^ 2 :=
    Real.sq_sqrt (setIntegral_nonneg Ω.isOpen.measurableSet (fun _ _ ↦ sq_nonneg _))
  have hb_sum : Real.sqrt (b i ^ 2 + b (otherCoord1 i) ^ 2 + b (otherCoord2 i) ^ 2) =
      dirichletNorm Ω v := by
    rw [hb_sq, hb_sq, hb_sq, sum_integral_gradient_sq_eq_dirichletNorm_sq v i,
      Real.sqrt_sq (dirichletNorm_nonneg Ω v)]
  have ha_sum : Real.sqrt (a i ^ 2 + a (otherCoord1 i) ^ 2 + a (otherCoord2 i) ^ 2) ≤ M := by
    refine Real.sqrt_le_sqrt ?_
    rw [ha_sq i, ha_sq (otherCoord1 i), ha_sq (otherCoord2 i)]
    have h1 := ha_other_sq (otherCoord1 i) (otherCoord1_ne i)
    have h2 := ha_other_sq (otherCoord2 i) (otherCoord2_ne i)
    dsimp only [B1, B2, osc, lam0] at ha0_sq h1 h2 ⊢
    linarith
  have hi0 := hint_prod_k i
  have hi1 := hint_prod_k (otherCoord1 i)
  have hi2 := hint_prod_k (otherCoord2 i)
  rw [hform, integral_add3_fun hi0 hi1 hi2]
  have habs_add :
      |(∫ x in (Ω : Set Euclid3),
          (lam0 - κ i x) *
            (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i)) +
        (∫ x in (Ω : Set Euclid3),
          (lam0 - κ (otherCoord1 i) x) *
            (TauCeti.W1p.gradient u.toW1p x (otherCoord1 i) *
              TauCeti.W1p.gradient v.toW1p x (otherCoord1 i))) +
        (∫ x in (Ω : Set Euclid3),
          (lam0 - κ (otherCoord2 i) x) *
            (TauCeti.W1p.gradient u.toW1p x (otherCoord2 i) *
              TauCeti.W1p.gradient v.toW1p x (otherCoord2 i)))| ≤
      a i * b i + a (otherCoord1 i) * b (otherCoord1 i) +
        a (otherCoord2 i) * b (otherCoord2 i) := by
    have ht0 := hterm_le i
    have ht1 := hterm_le (otherCoord1 i)
    have ht2 := hterm_le (otherCoord2 i)
    have htri1 := abs_add_le
      ((∫ x in (Ω : Set Euclid3),
          (lam0 - κ i x) *
            (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i)) +
        (∫ x in (Ω : Set Euclid3),
          (lam0 - κ (otherCoord1 i) x) *
            (TauCeti.W1p.gradient u.toW1p x (otherCoord1 i) *
              TauCeti.W1p.gradient v.toW1p x (otherCoord1 i))))
      (∫ x in (Ω : Set Euclid3),
        (lam0 - κ (otherCoord2 i) x) *
          (TauCeti.W1p.gradient u.toW1p x (otherCoord2 i) *
            TauCeti.W1p.gradient v.toW1p x (otherCoord2 i)))
    have htri2 := abs_add_le
      (∫ x in (Ω : Set Euclid3),
        (lam0 - κ i x) *
          (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i))
      (∫ x in (Ω : Set Euclid3),
        (lam0 - κ (otherCoord1 i) x) *
          (TauCeti.W1p.gradient u.toW1p x (otherCoord1 i) *
            TauCeti.W1p.gradient v.toW1p x (otherCoord1 i)))
    dsimp only [a, b]
    linarith
  calc
    |(∫ x in (Ω : Set Euclid3),
          (lam0 - κ i x) *
            (TauCeti.W1p.gradient u.toW1p x i * TauCeti.W1p.gradient v.toW1p x i)) +
        (∫ x in (Ω : Set Euclid3),
          (lam0 - κ (otherCoord1 i) x) *
            (TauCeti.W1p.gradient u.toW1p x (otherCoord1 i) *
              TauCeti.W1p.gradient v.toW1p x (otherCoord1 i))) +
        (∫ x in (Ω : Set Euclid3),
          (lam0 - κ (otherCoord2 i) x) *
            (TauCeti.W1p.gradient u.toW1p x (otherCoord2 i) *
              TauCeti.W1p.gradient v.toW1p x (otherCoord2 i)))|
      ≤ a i * b i + a (otherCoord1 i) * b (otherCoord1 i) +
          a (otherCoord2 i) * b (otherCoord2 i) := habs_add
    _ ≤ Real.sqrt (a i ^ 2 + a (otherCoord1 i) ^ 2 + a (otherCoord2 i) ^ 2) *
          Real.sqrt (b i ^ 2 + b (otherCoord1 i) ^ 2 + b (otherCoord2 i) ^ 2) :=
          cauchy_schwarz_three _ _ _ _ _ _
    _ ≤ M * dirichletNorm Ω v := by
          rw [hb_sum]
          exact mul_le_mul_of_nonneg_right ha_sum (dirichletNorm_nonneg Ω v)

/-- **Lemma 2.2** (`\label{lem22}` of `arXiv:2306.10604`): if `κ i` is continuous at an interior
point `x₀ ∈ Ω`, then `κ i x₀` belongs to the spectrum `sp(ℒ⁻¹ 𝒜)`. -/
theorem diagCoeff_mem_spectrum_of_continuousAt
    (Ω : Opens Euclid3) (hΩ : Bornology.IsBounded (Ω : Set Euclid3))
    {κ : Fin 3 → Euclid3 → ℝ} (hκ : IsEssBoundedDiagCoeff Ω κ)
    (i : Fin 3) {x₀ : Euclid3} (hx₀ : x₀ ∈ (Ω : Set Euclid3))
    (hcont : ContinuousAt (κ i) x₀) :
    algebraMap ℝ ℂ (κ i x₀) ∈ spectrum ℂ (preconditionedOpC Ω hΩ hκ) := by
  obtain ⟨ε₁, hε₁_pos, hball₁⟩ := Metric.isOpen_iff.mp Ω.isOpen x₀ hx₀
  obtain ⟨ε₂, hε₂_pos, hball₂⟩ := Metric.continuousAt_iff.mp hcont 1 zero_lt_one
  let r₀ : ℝ := min (1 / 2) (min (ε₁ / 3) (ε₂ / 3))
  have hr₀_pos : 0 < r₀ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hr₀_le_half : r₀ ≤ 1 / 2 := min_le_left _ _
  have hr₀_le_eps1 : r₀ ≤ ε₁ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₀_le_eps2 : r₀ ≤ ε₂ / 3 := (min_le_right _ _).trans (min_le_right _ _)
  let rSeq : ℕ → ℝ := fun n ↦ r₀ / ((n : ℝ) + 1)
  have hrSeq_pos : ∀ n : ℕ, 0 < rSeq n := fun n ↦ div_pos hr₀_pos (by positivity)
  have hrSeq_le : ∀ n : ℕ, rSeq n ≤ r₀ := fun n ↦
    div_le_self hr₀_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hballSeq : ∀ n : ℕ,
      Metric.closedBall x₀ (rSeq n + rSeq n ^ 2) ⊆ (Ω : Set Euclid3) := by
    intro n x hx
    apply hball₁
    rw [Metric.mem_ball]
    have h1 : dist x x₀ ≤ rSeq n + rSeq n ^ 2 := Metric.mem_closedBall.mp hx
    have h2 : rSeq n + rSeq n ^ 2 ≤ r₀ + r₀ ^ 2 := by nlinarith [hrSeq_pos n, hrSeq_le n]
    have h3 : r₀ ^ 2 ≤ r₀ := by nlinarith
    linarith
  have hoscSeq_ball : ∀ n : ℕ, ∀ x ∈ Metric.closedBall x₀ (rSeq n + rSeq n ^ 2),
      |κ i x₀ - κ i x| ≤ 1 := by
    intro n x hx
    have h1 : dist x x₀ ≤ rSeq n + rSeq n ^ 2 := Metric.mem_closedBall.mp hx
    have h2 : rSeq n + rSeq n ^ 2 ≤ r₀ + r₀ ^ 2 := by nlinarith [hrSeq_pos n, hrSeq_le n]
    have h3 : r₀ ^ 2 ≤ r₀ := by nlinarith
    have hlt : dist x x₀ < ε₂ := by linarith
    have hdist := hball₂ hlt
    rw [Real.dist_eq, abs_sub_comm] at hdist
    exact hdist.le
  let uSeq : ℕ → H01 Ω := fun n ↦ toroidalH01 Ω i x₀ (hrSeq_pos n) (hballSeq n)
  let oscSeq : ℕ → ℝ := fun n ↦
    sSup ((fun x ↦ |κ i x₀ - κ i x|) '' Metric.closedBall x₀ (rSeq n + rSeq n ^ 2))
  let B1 : ℝ :=
    |κ i x₀| + (eLpNorm (κ (otherCoord1 i)) ∞ (volume.restrict (Ω : Set Euclid3))).toReal
  let B2 : ℝ :=
    |κ i x₀| + (eLpNorm (κ (otherCoord2 i)) ∞ (volume.restrict (Ω : Set Euclid3))).toReal
  have hrSeq_tendsto : Filter.Tendsto rSeq Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hradSeq_tendsto : Filter.Tendsto (fun n ↦ rSeq n + rSeq n ^ 2) Filter.atTop (nhds 0) := by
    simpa using hrSeq_tendsto.add (hrSeq_tendsto.pow 2)
  have hoscSeq_tendsto : Filter.Tendsto oscSeq Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (half_pos hε)
    rw [Metric.tendsto_atTop] at hradSeq_tendsto
    obtain ⟨N, hN⟩ := hradSeq_tendsto δ hδ_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hrad_n : rSeq n + rSeq n ^ 2 < δ := by
      have hdist_r := hN n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist_r
      exact hdist_r
    have hbdd :
        BddAbove ((fun x ↦ |κ i x₀ - κ i x|) '' Metric.closedBall x₀ (rSeq n + rSeq n ^ 2)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hoscSeq_ball n x hx
    have hx0 : x₀ ∈ Metric.closedBall x₀ (rSeq n + rSeq n ^ 2) :=
      Metric.mem_closedBall.mpr (by rw [dist_self]; positivity)
    have hnonneg : 0 ≤ oscSeq n := by
      have h0 : |κ i x₀ - κ i x₀| ≤ oscSeq n := le_csSup hbdd ⟨x₀, hx0, rfl⟩
      simpa using h0
    have hle_half : oscSeq n ≤ ε / 2 := by
      refine csSup_le ⟨|κ i x₀ - κ i x₀|, x₀, hx0, rfl⟩ ?_
      rintro _ ⟨x, hx, rfl⟩
      have hlt : dist x x₀ < δ := (Metric.mem_closedBall.mp hx).trans_lt hrad_n
      have hd := hδ hlt
      rw [Real.dist_eq, abs_sub_comm] at hd
      exact hd.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith
  let MSeq : ℕ → ℝ := fun n ↦
    Real.sqrt
      (oscSeq n ^ 2 * (2 * Real.pi + 2 * Real.pi * rSeq n * (2 + rSeq n)) +
        (B1 ^ 2 + B2 ^ 2) * (2 * Real.pi * rSeq n * (2 + rSeq n)))
  have hMSeq_tendsto : Filter.Tendsto MSeq Filter.atTop (nhds 0) := by
    have hshell_tendsto :
        Filter.Tendsto (fun n ↦ 2 * Real.pi * rSeq n * (2 + rSeq n)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n ↦ 2 * Real.pi * rSeq n) Filter.atTop (nhds 0) := by
        simpa using hrSeq_tendsto.const_mul (2 * Real.pi)
      have h2 : Filter.Tendsto (fun n ↦ 2 + rSeq n) Filter.atTop (nhds 2) := by
        simpa using tendsto_const_nhds.add hrSeq_tendsto
      simpa using h1.mul h2
    have hinner_tendsto :
        Filter.Tendsto
          (fun n ↦ oscSeq n ^ 2 * (2 * Real.pi + 2 * Real.pi * rSeq n * (2 + rSeq n)) +
            (B1 ^ 2 + B2 ^ 2) * (2 * Real.pi * rSeq n * (2 + rSeq n)))
          Filter.atTop (nhds 0) := by
      have ht1 : Filter.Tendsto
          (fun n ↦ oscSeq n ^ 2 * (2 * Real.pi + 2 * Real.pi * rSeq n * (2 + rSeq n)))
          Filter.atTop (nhds 0) := by
        have ha : Filter.Tendsto (fun n ↦ oscSeq n ^ 2) Filter.atTop (nhds 0) := by
          simpa using hoscSeq_tendsto.pow 2
        have hb : Filter.Tendsto
            (fun n ↦ 2 * Real.pi + 2 * Real.pi * rSeq n * (2 + rSeq n))
            Filter.atTop (nhds (2 * Real.pi)) := by
          simpa using tendsto_const_nhds.add hshell_tendsto
        simpa using ha.mul hb
      have ht2 : Filter.Tendsto
          (fun n ↦ (B1 ^ 2 + B2 ^ 2) * (2 * Real.pi * rSeq n * (2 + rSeq n)))
          Filter.atTop (nhds 0) := by
        simpa using hshell_tendsto.const_mul (B1 ^ 2 + B2 ^ 2)
      simpa using ht1.add ht2
    have hsqrt0 : Filter.Tendsto Real.sqrt (nhds 0) (nhds 0) := by
      simpa using Real.continuous_sqrt.tendsto 0
    exact hsqrt0.comp hinner_tendsto
  have hres_tendsto :
      Filter.Tendsto
        (fun n ↦ dirichletNorm Ω
          ((κ i x₀ • (1 : H01 Ω →L[ℝ] H01 Ω) - preconditionedOp Ω hΩ hκ) (uSeq n)))
        Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hMSeq_tendsto
      (fun _ ↦ dirichletNorm_nonneg Ω _)
      (fun n ↦ residual_dirichletNorm_toroidalH01_le Ω hΩ hκ i x₀
        (hrSeq_pos n) (hballSeq n) (hoscSeq_ball n))
  exact mem_spectrum_preconditionedOpC_of_approx_eigenseq hΩ hκ (κ i x₀) uSeq
    (Real.sqrt_pos.mpr (by positivity))
    (fun n ↦ sqrt_two_pi_le_dirichletNorm_toroidalH01 Ω i x₀ (hrSeq_pos n) (hballSeq n))
    hres_tendsto

end Papers.arxiv_2306_10604

end
