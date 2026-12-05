module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Kisfaludi-Bak, Geert van Wordragen,
   "A Quadtree, a Steiner Spanner, and Approximate Nearest Neighbours in Hyperbolic Space",
   arXiv:2305.01356, https://arxiv.org/abs/2305.01356, DOI:
   https://doi.org/10.20382/jocg.v16i2a5. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Arsinh

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.MetricSpace.Infsep

/-!
# Hyperbolic Space in the Poincaré Half-Space Model

This module formalizes the `d`-dimensional hyperbolic space `HypSpace d` in the Poincaré
half-space model (Section 2 of `main.tex`, `arXiv:2305.01356`),
proving its metric-space axioms directly by reduction to Mathlib's canonical `UpperHalfPlane` (`ℍ`),
together with its isometric similarity group `T_{σ,τ}`, the distance-to-hyperplane lemma
(Lemma `lem:planepoint`), and the Euclidean characterization of hyperbolic balls.

## Main definitions

* `HypSpace d`: `d`-dimensional hyperbolic space `ℍ^d` in the Poincaré half-space model,
  consisting of points `(x, z) ∈ ℝ^{d-1} × ℝ₊`, equipped with its canonical hyperbolic
  `MetricSpace` instance.
* `HypSpace.coord`: the `k`-th horizontal coordinate `x_k` of a point `(x, z)`.
* `HypSpace.similarityTransform`: isometric scaling-and-translation maps
  `T_{σ,τ}(x, z) = (σ x + τ, σ z)` (`main.tex:160-162`).
* `HypSpace.isoUpperHalfPlane`: isometric equivalence `HypSpace 2 ≃ᵢ UpperHalfPlane` with
  Mathlib's hyperbolic upper half-plane `ℍ`.

## Main results

* `HypSpace.dist_eq`: exact hyperbolic distance formula
  `dist (x, z) (x', z') = 2 * arsinh (1/2 * √((‖x - x'‖² + (z - z')²) / (z * z')))`
  (`main.tex:153`).
* `HypSpace.dist_of_horiz_eq`: vertical distance reduction `|log (z / z')|` (`main.tex:156`).
* `HypSpace.dist_to_coordHyperplane`: Lemma `lem:planepoint` (`main.tex:175-182`), proving that the
  distance from `(x, z)` to the hyperplane `x_k = 0` is `arsinh (|x_k| / z)`.
* `HypSpace.mem_closedBall_iff`, `HypSpace.mem_ball_iff`, `HypSpace.diam_closedBall`,
  `HypSpace.diam_ball`: Euclidean characterization and hyperbolic diameter of balls in `ℍ^d`.
-/

public section

open Metric Set
open scoped UpperHalfPlane

noncomputable section

namespace Papers.arxiv_2305_01356

/-- The `d`-dimensional hyperbolic space `ℍ^d` in the Poincaré half-space model
(`main.tex:150-156`), whose points are pairs `(x, z)` with `x ∈ EuclideanSpace ℝ (Fin (d - 1))`
and `z > 0`. -/
@[ext]
structure HypSpace (d : ℕ) where
  /-- Horizontal coordinates `x ∈ ℝ^{d-1}`. -/
  horiz : EuclideanSpace ℝ (Fin (d - 1))
  /-- Vertical coordinate `z ∈ ℝ₊`. -/
  height : ℝ
  /-- Positivity of the vertical coordinate `z`. -/
  height_pos : 0 < height

namespace HypSpace

section Basic

variable {d : ℕ}

/-- The `k`-th horizontal coordinate `x_k ∈ ℝ` of a point `(x, z)` in `HypSpace d`. -/
def coord (p : HypSpace d) (k : Fin (d - 1)) : ℝ :=
  p.horiz.ofLp k

@[simp]
theorem horiz_mk (x : EuclideanSpace ℝ (Fin (d - 1))) (z : ℝ) (hz : 0 < z) :
    (mk x z hz).horiz = x :=
  rfl

@[simp]
theorem height_mk (x : EuclideanSpace ℝ (Fin (d - 1))) (z : ℝ) (hz : 0 < z) :
    (mk x z hz).height = z :=
  rfl

@[simp]
theorem coord_mk (x : EuclideanSpace ℝ (Fin (d - 1))) (z : ℝ) (hz : 0 < z) (k : Fin (d - 1)) :
    (mk x z hz).coord k = x.ofLp k := by
  rfl

@[simp]
theorem mk_horiz_height (p : HypSpace d) :
    mk p.horiz p.height p.height_pos = p :=
  rfl

theorem coord_eq_iff {p q : HypSpace d} :
    p.horiz = q.horiz ↔ ∀ k, p.coord k = q.coord k := by
  constructor
  · intro h k; simp [coord, h]
  · intro h
    ext k
    exact h k

/-- Every coordinate difference is bounded by the Euclidean norm of the horizontal difference. -/
theorem abs_coord_sub_le_norm (p q : HypSpace d) (k : Fin (d - 1)) :
    |p.coord k - q.coord k| ≤ ‖p.horiz - q.horiz‖ := by
  simpa [coord, Real.norm_eq_abs] using PiLp.norm_apply_le (p.horiz - q.horiz) k

/-- The squared Euclidean norm of `p.horiz - q.horiz` is the sum of squared coordinate
differences. -/
theorem norm_horiz_sub_sq_eq (p q : HypSpace d) :
    ‖p.horiz - q.horiz‖ ^ 2 = ∑ k : Fin (d - 1), (p.coord k - q.coord k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [coord, Real.norm_eq_abs]

/-- The closed-form Poincaré half-space hyperbolic distance (`main.tex:153`). -/
def hypDist (p q : HypSpace d) : ℝ :=
  2 * Real.arsinh
    ((1 / 2 : ℝ) *
      √((‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) / (p.height * q.height)))

private lemma hypDist_eq_uhp_dist (p q : HypSpace d) (a b : ℝ)
    (hab : |a - b| = ‖p.horiz - q.horiz‖) :
    hypDist p q =
      dist (UpperHalfPlane.mk ⟨a, p.height⟩ p.height_pos)
           (UpperHalfPlane.mk ⟨b, q.height⟩ q.height_pos) := by
  rw [hypDist, UpperHalfPlane.dist_eq]
  congr 2
  set zp : ℍ := UpperHalfPlane.mk ⟨a, p.height⟩ p.height_pos
  set zq : ℍ := UpperHalfPlane.mk ⟨b, q.height⟩ q.height_pos
  have hzp_im : zp.im = p.height := rfl
  have hzq_im : zq.im = q.height := rfl
  have hdist_c : dist (zp : ℂ) (zq : ℂ) =
      √(‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) := by
    rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
    have hre : ((zp : ℂ) - (zq : ℂ)).re = a - b := rfl
    have him : ((zp : ℂ) - (zq : ℂ)).im = p.height - q.height := rfl
    rw [hre, him, ← sq, ← sq, ← sq_abs (a - b), hab]
  rw [hdist_c, hzp_im, hzq_im,
    Real.sqrt_div (by positivity), one_div, inv_mul_eq_div, div_div, mul_comm 2]

/-- Reflexivity of `hypDist`. -/
theorem hypDist_self (p : HypSpace d) : hypDist p p = 0 := by
  simp [hypDist]

/-- Symmetry of `hypDist`. -/
theorem hypDist_comm (p q : HypSpace d) : hypDist p q = hypDist q p := by
  simp only [hypDist]
  rw [norm_sub_rev p.horiz q.horiz, mul_comm p.height q.height,
    show (p.height - q.height) ^ 2 = (q.height - p.height) ^ 2 by ring]

/-- Triangle inequality for `hypDist`, proved by 2D reduction to Mathlib's `UpperHalfPlane`. -/
theorem hypDist_triangle (p q r : HypSpace d) :
    hypDist p r ≤ hypDist p q + hypDist q r := by
  set a : ℝ := ‖p.horiz - q.horiz‖
  set b : ℝ := ‖q.horiz - r.horiz‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  let zp : ℍ := UpperHalfPlane.mk ⟨0, p.height⟩ p.height_pos
  let zq : ℍ := UpperHalfPlane.mk ⟨a, q.height⟩ q.height_pos
  let zr : ℍ := UpperHalfPlane.mk ⟨a + b, r.height⟩ r.height_pos
  have hpq : hypDist p q = dist zp zq :=
    hypDist_eq_uhp_dist p q 0 a (by rw [zero_sub, abs_neg, abs_of_nonneg ha])
  have hqr : hypDist q r = dist zq zr :=
    hypDist_eq_uhp_dist q r a (a + b) (by rw [sub_add_cancel_left, abs_neg, abs_of_nonneg hb])
  have hnorm_pr : ‖p.horiz - r.horiz‖ ≤ a + b := by
    calc ‖p.horiz - r.horiz‖ = ‖(p.horiz - q.horiz) + (q.horiz - r.horiz)‖ := by abel_nf
      _ ≤ ‖p.horiz - q.horiz‖ + ‖q.horiz - r.horiz‖ := norm_add_le _ _
  have hpr_le : hypDist p r ≤ dist zp zr := by
    rw [hypDist, UpperHalfPlane.dist_eq]
    have hzp_im : zp.im = p.height := rfl
    have hzr_im : zr.im = r.height := rfl
    have hdist_c : dist (zp : ℂ) (zr : ℂ) =
        √((a + b) ^ 2 + (p.height - r.height) ^ 2) := by
      rw [Complex.dist_eq, Complex.norm_def, Complex.normSq_apply]
      have hre : ((zp : ℂ) - (zr : ℂ)).re = -(a + b) := by
        change (0 : ℝ) - (a + b) = -(a + b); ring
      have him : ((zp : ℂ) - (zr : ℂ)).im = p.height - r.height := rfl
      rw [hre, him, ← sq, ← sq, neg_sq]
    rw [hdist_c, hzp_im, hzr_im, Real.sqrt_div (by positivity), one_div, inv_mul_eq_div, div_div,
      mul_comm (√(p.height * r.height)) 2]
    gcongr
  rw [hpq, hqr]
  exact hpr_le.trans (UpperHalfPlane.dist_triangle zp zq zr)

/-- Separation axiom for `hypDist`. -/
theorem eq_of_hypDist_eq_zero {p q : HypSpace d} (h : hypDist p q = 0) : p = q := by
  have hp := p.height_pos
  have hq := q.height_pos
  have harsinh : Real.arsinh
      ((1 / 2 : ℝ) *
        √((‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) / (p.height * q.height))) = 0 := by
    unfold hypDist at h; linarith
  have harg : (1 / 2 : ℝ) *
      √((‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) / (p.height * q.height)) = 0 := by
    have := congrArg Real.sinh harsinh
    simpa [Real.sinh_arsinh] using this
  have hsqrt : √((‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) / (p.height * q.height)) =
      0 := by linarith
  have hquot : (‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) / (p.height * q.height) = 0 :=
    (Real.sqrt_eq_zero (by positivity)).mp hsqrt
  have hsum : ‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2 = 0 :=
    (div_eq_zero_iff.mp hquot).resolve_right (mul_pos hp hq).ne'
  have hnorm0 : ‖p.horiz - q.horiz‖ = 0 := by
    have : ‖p.horiz - q.horiz‖ ^ 2 = 0 := by nlinarith [sq_nonneg (p.height - q.height)]
    exact sq_eq_zero_iff.mp this
  have hz0 : p.height - q.height = 0 := by
    have : (p.height - q.height) ^ 2 = 0 := by nlinarith [sq_nonneg ‖p.horiz - q.horiz‖]
    exact sq_eq_zero_iff.mp this
  exact HypSpace.ext (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)) (sub_eq_zero.mp hz0)

/-- The canonical hyperbolic `MetricSpace` structure on `HypSpace d`, induced by the Poincaré
half-space metric (`main.tex:153`). -/
instance instMetricSpace : MetricSpace (HypSpace d) where
  dist := hypDist
  dist_self := hypDist_self
  dist_comm := hypDist_comm
  dist_triangle := hypDist_triangle
  eq_of_dist_eq_zero := eq_of_hypDist_eq_zero

/-- Closed-form hyperbolic distance in the Poincaré half-space model (`main.tex:153`):
`dist (x, z) (x', z') = 2 * arsinh (1/2 * √((‖x - x'‖² + (z - z')²) / (z * z')))`. -/
theorem dist_eq (p q : HypSpace d) :
    dist p q =
      2 * Real.arsinh
        ((1 / 2 : ℝ) *
          √((‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) /
            (p.height * q.height))) := by
  rfl

/-- Isometric equivalence `HypSpace 2 ≃ᵢ ℍ` with Mathlib's canonical `UpperHalfPlane`. -/
def isoUpperHalfPlane : HypSpace 2 ≃ᵢ ℍ where
  toFun p := UpperHalfPlane.mk ⟨p.coord ⟨0, by omega⟩, p.height⟩ p.height_pos
  invFun z := mk (WithLp.toLp 2 (fun _ : Fin 1 ↦ z.re)) z.im z.im_pos
  left_inv p := by
    ext k
    · fin_cases k; rfl
    · rfl
  right_inv z := by
    apply UpperHalfPlane.ext
    apply Complex.ext <;> rfl
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro p q
    change dist (UpperHalfPlane.mk ⟨p.coord ⟨0, by omega⟩, p.height⟩ p.height_pos)
      (UpperHalfPlane.mk ⟨q.coord ⟨0, by omega⟩, q.height⟩ q.height_pos) = hypDist p q
    symm
    refine hypDist_eq_uhp_dist p q (p.coord ⟨0, by omega⟩) (q.coord ⟨0, by omega⟩) ?_
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin 1, ‖(p.horiz - q.horiz).ofLp i‖ ^ 2 =
        (p.coord ⟨0, by omega⟩ - q.coord ⟨0, by omega⟩) ^ 2 := by
      rw [Fin.sum_univ_one]
      simp [coord, Real.norm_eq_abs]
    rw [hsum, Real.sqrt_sq_eq_abs]

/-- Equivalent distance formula in terms of `sinh (dist p q / 2)`. -/
theorem sinh_half_dist (p q : HypSpace d) :
    Real.sinh (dist p q / 2) =
      (1 / 2 : ℝ) *
        √((‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) /
          (p.height * q.height)) := by
  rw [dist_eq, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]

/-- Equivalent distance formula in terms of `sinh (dist p q / 2) ^ 2`. -/
theorem sinh_half_dist_sq (p q : HypSpace d) :
    Real.sinh (dist p q / 2) ^ 2 =
      (‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) /
        (4 * p.height * q.height) := by
  have hpq : 0 ≤ p.height * q.height := mul_nonneg p.height_pos.le q.height_pos.le
  rw [sinh_half_dist, mul_pow, Real.sq_sqrt (div_nonneg (by positivity) hpq)]
  ring

/-- Equivalent distance formula in terms of `cosh (dist p q)`. -/
theorem cosh_dist (p q : HypSpace d) :
    Real.cosh (dist p q) =
      1 + (‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) /
        (2 * p.height * q.height) := by
  have h2 : Real.cosh (dist p q) = 1 + 2 * Real.sinh (dist p q / 2) ^ 2 := by
    have := Real.cosh_two_mul (dist p q / 2)
    have hsq := Real.cosh_sq (dist p q / 2)
    rw [mul_div_cancel₀ _ two_ne_zero] at this
    linarith
  rw [h2, sinh_half_dist_sq]
  ring

/-- Monotonicity comparison for hyperbolic distance via `sinh (r / 2)`. -/
theorem dist_le_iff_le_sinh {p q : HypSpace d} {r : ℝ} :
    dist p q ≤ r ↔
      (1 / 2 : ℝ) *
        √((‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) /
          (p.height * q.height)) ≤ Real.sinh (r / 2) := by
  rw [← sinh_half_dist]
  constructor
  · intro h; exact Real.sinh_strictMono.monotone (by linarith)
  · intro h; linarith [Real.sinh_le_sinh.mp h]

/-- When `x = x'`, the hyperbolic distance reduces to `|log (z / z')|` (`main.tex:156`). -/
theorem dist_of_horiz_eq {p q : HypSpace d} (h : p.horiz = q.horiz) :
    dist p q = |Real.log (p.height / q.height)| := by
  have hp := p.height_pos
  have hq := q.height_pos
  apply Real.sinh_injective
  have hhalf : Real.sinh (|Real.log (p.height / q.height)| / 2) =
      |p.height - q.height| / (2 * √(p.height * q.height)) := by
    have hdiv : 0 < p.height / q.height := div_pos hp hq
    rw [Real.sinh_eq]
    rcases le_total q.height p.height with hle | hle
    · have hlog : 0 ≤ Real.log (p.height / q.height) :=
        Real.log_nonneg ((one_le_div hq).mpr hle)
      rw [abs_of_nonneg hlog, abs_of_nonneg (sub_nonneg.mpr hle)]
      have he1 : Real.exp (Real.log (p.height / q.height) / 2) = √(p.height / q.height) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiv]; ring_nf
      have he2 : Real.exp (-(Real.log (p.height / q.height) / 2)) =
          (√(p.height / q.height))⁻¹ := by
        rw [Real.exp_neg, he1]
      rw [he1, he2, Real.sqrt_div hp.le, Real.sqrt_mul hp.le]
      field_simp [(Real.sqrt_pos.mpr hp).ne', (Real.sqrt_pos.mpr hq).ne']
      rw [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
    · have hlog : Real.log (p.height / q.height) ≤ 0 :=
        Real.log_nonpos hdiv.le ((div_le_one hq).mpr hle)
      rw [abs_of_nonpos hlog, abs_of_nonpos (sub_nonpos.mpr hle)]
      have hneg : -Real.log (p.height / q.height) = Real.log (q.height / p.height) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg]
      have hdiv' : 0 < q.height / p.height := div_pos hq hp
      have he1 : Real.exp (Real.log (q.height / p.height) / 2) = √(q.height / p.height) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hdiv']; ring_nf
      have he2 : Real.exp (-(Real.log (q.height / p.height) / 2)) =
          (√(q.height / p.height))⁻¹ := by
        rw [Real.exp_neg, he1]
      rw [he1, he2, Real.sqrt_div hq.le, Real.sqrt_mul hp.le]
      field_simp [(Real.sqrt_pos.mpr hp).ne', (Real.sqrt_pos.mpr hq).ne']
      rw [Real.sq_sqrt hp.le, Real.sq_sqrt hq.le]
      ring
  have h1 : Real.sinh (dist p q / 2) = Real.sinh (|Real.log (p.height / q.height)| / 2) := by
    rw [sinh_half_dist, h, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq_eq_abs, hhalf]
    ring
  have h2 := Real.sinh_injective h1
  have h3 : dist p q = |Real.log (p.height / q.height)| := by linarith
  rw [h3]

/-- Vertical logarithmic separation lower-bounds hyperbolic distance:
`|log (z / z')| ≤ dist (x, z) (x', z')`. -/
theorem abs_log_div_le_dist (p q : HypSpace d) :
    |Real.log (p.height / q.height)| ≤ dist p q := by
  let q' : HypSpace d := mk p.horiz q.height q.height_pos
  have hv : dist p q' = |Real.log (p.height / q.height)| := dist_of_horiz_eq (p := p) (q := q') rfl
  have hpq : 0 ≤ p.height * q.height := mul_nonneg p.height_pos.le q.height_pos.le
  rw [← hv, dist_le_iff_le_sinh, sinh_half_dist]
  gcongr
  have hsub : ‖p.horiz - q'.horiz‖ = 0 := by simp [q']
  rw [hsub]
  exact norm_nonneg _

/-- Horizontal separation lower-bounds hyperbolic distance via `2 * arsinh`:
`2 * arsinh (‖x - x'‖ / (2 * √(z * z'))) ≤ dist (x, z) (x', z')`. -/
theorem two_mul_arsinh_horiz_le_dist (p q : HypSpace d) :
    2 * Real.arsinh (‖p.horiz - q.horiz‖ / (2 * √(p.height * q.height))) ≤ dist p q := by
  have hpq : 0 ≤ p.height * q.height := mul_nonneg p.height_pos.le q.height_pos.le
  rw [dist_eq]
  gcongr
  have h1 : ‖p.horiz - q.horiz‖ / (2 * √(p.height * q.height)) =
      (1 / 2 : ℝ) * √(‖p.horiz - q.horiz‖ ^ 2 / (p.height * q.height)) := by
    rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    ring
  rw [h1]
  gcongr
  linarith [sq_nonneg (p.height - q.height)]

end Basic

/-! ### Isometric similarity transformations `T_{σ,τ}` (`main.tex:160-162`) -/

section Similarity

variable {d : ℕ}

/-- The hyperbolic isometry `T_{σ,τ}(x, z) = (σ x + τ, σ z)` (`main.tex:160-162`). -/
def similarityTransform (σ : ℝ) (hσ : 0 < σ)
    (τ : EuclideanSpace ℝ (Fin (d - 1))) : HypSpace d ≃ᵢ HypSpace d where
  toFun p := mk (σ • p.horiz + τ) (σ * p.height) (mul_pos hσ p.height_pos)
  invFun p := mk (σ⁻¹ • (p.horiz - τ)) (σ⁻¹ * p.height) (mul_pos (inv_pos.mpr hσ) p.height_pos)
  left_inv p := by
    ext
    · simp [smul_smul, inv_mul_cancel₀ hσ.ne']
    · simp [← mul_assoc, inv_mul_cancel₀ hσ.ne']
  right_inv p := by
    ext
    · simp [smul_smul, mul_inv_cancel₀ hσ.ne']
    · simp [← mul_assoc, mul_inv_cancel₀ hσ.ne']
  isometry_toFun := by
    rw [isometry_iff_dist_eq]
    intro p q
    simp only [dist_eq]
    congr 4
    have hdiff : (σ • p.horiz + τ) - (σ • q.horiz + τ) = σ • (p.horiz - q.horiz) := by
      rw [add_sub_add_right_eq_sub, smul_sub]
    change (‖(σ • p.horiz + τ) - (σ • q.horiz + τ)‖ ^ 2 +
        (σ * p.height - σ * q.height) ^ 2) / (σ * p.height * (σ * q.height)) = _
    rw [hdiff, norm_smul, Real.norm_of_nonneg hσ.le]
    have hnum : (σ * ‖p.horiz - q.horiz‖) ^ 2 + (σ * p.height - σ * q.height) ^ 2 =
        σ ^ 2 * (‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) := by ring
    have hden : σ * p.height * (σ * q.height) = σ ^ 2 * (p.height * q.height) := by ring
    rw [hnum, hden, mul_div_mul_left _ _ (pow_ne_zero 2 hσ.ne')]

@[simp]
theorem horiz_similarityTransform (σ : ℝ) (hσ : 0 < σ)
    (τ : EuclideanSpace ℝ (Fin (d - 1))) (p : HypSpace d) :
    (similarityTransform σ hσ τ p).horiz = σ • p.horiz + τ := by
  rfl

@[simp]
theorem height_similarityTransform (σ : ℝ) (hσ : 0 < σ)
    (τ : EuclideanSpace ℝ (Fin (d - 1))) (p : HypSpace d) :
    (similarityTransform σ hσ τ p).height = σ * p.height := by
  rfl

@[simp]
theorem coord_similarityTransform (σ : ℝ) (hσ : 0 < σ)
    (τ : EuclideanSpace ℝ (Fin (d - 1))) (p : HypSpace d) (k : Fin (d - 1)) :
    (similarityTransform σ hσ τ p).coord k = σ * p.coord k + τ.ofLp k := by
  rfl

theorem similarityTransform_symm (σ : ℝ) (hσ : 0 < σ)
    (τ : EuclideanSpace ℝ (Fin (d - 1))) :
    (similarityTransform σ hσ τ).symm =
      similarityTransform σ⁻¹ (inv_pos.mpr hσ) (-(σ⁻¹ • τ)) := by
  apply IsometryEquiv.ext
  intro p
  apply (similarityTransform σ hσ τ).injective
  rw [IsometryEquiv.apply_symm_apply]
  ext
  · simp [smul_add, smul_smul, mul_inv_cancel₀ hσ.ne']
  · simp [← mul_assoc, mul_inv_cancel₀ hσ.ne']

end Similarity

/-! ### Lemma `lem:planepoint`: distance to a coordinate hyperplane (`main.tex:175-182`) -/

section PlanePoint

/-- Coordinate hyperplane `{ q ∈ ℍ^d | q_k = 0 }`. -/
def coordHyperplane {d : ℕ} (k : Fin (d - 1)) : Set (HypSpace d) :=
  { q | q.coord k = 0 }

/-- Algebraic lower bound: if two points in `HypSpace d` differ by at least `s ≥ 0` in horizontal
coordinate `k`, then their hyperbolic distance is at least `arsinh (s / z)`. -/
theorem arsinh_le_dist_of_coord_sub {d : ℕ} {p q : HypSpace d} {k : Fin (d - 1)} {s : ℝ}
    (hs : 0 ≤ s) (hk : s ≤ |p.coord k - q.coord k|) :
    Real.arsinh (s / p.height) ≤ dist p q := by
  have hp := p.height_pos
  have hq := q.height_pos
  have hcoord : s ^ 2 ≤ ‖p.horiz - q.horiz‖ ^ 2 := by
    have hle : |p.coord k - q.coord k| ≤ ‖p.horiz - q.horiz‖ := by
      have h1 := PiLp.norm_apply_le (p.horiz - q.horiz) k
      simpa [coord, Real.norm_eq_abs] using h1
    nlinarith [abs_nonneg (p.coord k - q.coord k)]
  have hsinh_nonneg : 0 ≤ Real.sinh (Real.arsinh (s / p.height) / 2) := by
    apply Real.sinh_nonneg_iff.mpr
    have : 0 ≤ Real.arsinh (s / p.height) := by
      rw [← Real.arsinh_zero]
      exact Real.arsinh_strictMono.monotone (div_nonneg hs hp.le)
    linarith
  have hsinh_sq : Real.sinh (Real.arsinh (s / p.height) / 2) ^ 2 =
      (√(1 + (s / p.height) ^ 2) - 1) / 2 := by
    have h2 := Real.cosh_two_mul (Real.arsinh (s / p.height) / 2)
    have hcs := Real.cosh_sq (Real.arsinh (s / p.height) / 2)
    rw [mul_div_cancel₀ _ two_ne_zero, Real.cosh_arsinh] at h2
    linarith
  have hamgm : 2 * √(p.height ^ 2 + s ^ 2) ≤ (p.height ^ 2 + s ^ 2) / q.height + q.height := by
    have hnn : 0 ≤ (√(p.height ^ 2 + s ^ 2) - q.height) ^ 2 := sq_nonneg _
    have hsq : √(p.height ^ 2 + s ^ 2) ^ 2 = p.height ^ 2 + s ^ 2 :=
      Real.sq_sqrt (by positivity)
    have hmul : 2 * √(p.height ^ 2 + s ^ 2) * q.height ≤ p.height ^ 2 + s ^ 2 + q.height ^ 2 := by
      nlinarith
    have hdiv := (div_le_div_iff_of_pos_right hq).mpr hmul
    rw [mul_div_cancel_right₀ _ hq.ne', add_div] at hdiv
    have hq_sq : q.height ^ 2 / q.height = q.height := by field_simp [hq.ne']
    linarith
  have hsqrt_scale : √(p.height ^ 2 + s ^ 2) / p.height = √(1 + (s / p.height) ^ 2) := by
    have h1 : 1 + (s / p.height) ^ 2 = (p.height ^ 2 + s ^ 2) / p.height ^ 2 := by
      field_simp [hp.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hp.le]
  have hbound_sq : Real.sinh (Real.arsinh (s / p.height) / 2) ^ 2 ≤
      Real.sinh (dist p q / 2) ^ 2 := by
    rw [hsinh_sq, sinh_half_dist_sq]
    have hstep1 : (s ^ 2 + (p.height - q.height) ^ 2) / (4 * p.height * q.height) ≤
        (‖p.horiz - q.horiz‖ ^ 2 + (p.height - q.height) ^ 2) / (4 * p.height * q.height) := by
      gcongr
    have hstep2 : (√(1 + (s / p.height) ^ 2) - 1) / 2 ≤
        (s ^ 2 + (p.height - q.height) ^ 2) / (4 * p.height * q.height) := by
      rw [← hsqrt_scale]
      have hrew : (s ^ 2 + (p.height - q.height) ^ 2) / (4 * p.height * q.height) =
          (((p.height ^ 2 + s ^ 2) / q.height + q.height) / p.height - 2) / 4 := by
        field_simp [hp.ne', hq.ne']
        ring
      rw [hrew]
      have hdiv_p := div_le_div_of_nonneg_right hamgm hp.le
      rw [mul_div_assoc] at hdiv_p
      linarith
    exact hstep2.trans hstep1
  have hdist_nonneg : 0 ≤ Real.sinh (dist p q / 2) :=
    Real.sinh_nonneg_iff.mpr (by linarith [dist_nonneg (x := p) (y := q)])
  have hsinh_le : Real.sinh (Real.arsinh (s / p.height) / 2) ≤ Real.sinh (dist p q / 2) := by
    nlinarith
  linarith [Real.sinh_le_sinh.mp hsinh_le]

/-- **Lemma `lem:planepoint` (`main.tex:175-182`)**: The hyperbolic distance from `(x, z) ∈ ℍ^d`
to the hyperplane `x_k = 0` is `arsinh (|x_k| / z)`. -/
theorem dist_to_coordHyperplane {d : ℕ} (p : HypSpace d) (k : Fin (d - 1)) :
    Metric.infDist p (coordHyperplane k) = Real.arsinh (|p.coord k| / p.height) := by
  have hp := p.height_pos
  let xProj : EuclideanSpace ℝ (Fin (d - 1)) :=
    WithLp.toLp 2 (fun i ↦ if i = k then 0 else p.coord i)
  let zProj : ℝ := √(p.coord k ^ 2 + p.height ^ 2)
  have hzProj : 0 < zProj := Real.sqrt_pos.mpr (by positivity)
  let proj : HypSpace d := mk xProj zProj hzProj
  have hproj_mem : proj ∈ coordHyperplane k := by
    simp [coordHyperplane, proj, xProj]
  have hnorm_diff : ‖p.horiz - proj.horiz‖ ^ 2 = p.coord k ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ i : Fin (d - 1),
        ‖(p.horiz - proj.horiz).ofLp i‖ ^ 2 = if i = k then p.coord k ^ 2 else 0 := by
      intro i
      by_cases hi : i = k
      · subst hi
        simp [proj, xProj, coord, Real.norm_eq_abs, sq_abs]
      · simp [proj, xProj, hi, coord]
    calc ∑ i : Fin (d - 1), ‖(p.horiz - proj.horiz).ofLp i‖ ^ 2
        = ∑ i : Fin (d - 1), (if i = k then p.coord k ^ 2 else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hterm i
      _ = p.coord k ^ 2 := by simp
  have hdist_proj : dist p proj = Real.arsinh (|p.coord k| / p.height) := by
    apply Real.sinh_injective
    have h1 : Real.sinh (dist p proj / 2) ^ 2 =
        Real.sinh (Real.arsinh (|p.coord k| / p.height) / 2) ^ 2 := by
      rw [sinh_half_dist_sq, hnorm_diff]
      have h2 := Real.cosh_two_mul (Real.arsinh (|p.coord k| / p.height) / 2)
      have hcs := Real.cosh_sq (Real.arsinh (|p.coord k| / p.height) / 2)
      rw [mul_div_cancel₀ _ two_ne_zero, Real.cosh_arsinh] at h2
      have hsinh_sq : Real.sinh (Real.arsinh (|p.coord k| / p.height) / 2) ^ 2 =
          (√(1 + (|p.coord k| / p.height) ^ 2) - 1) / 2 := by linarith
      rw [hsinh_sq]
      have hsq : zProj ^ 2 = p.coord k ^ 2 + p.height ^ 2 := Real.sq_sqrt (by positivity)
      have hscale : √(1 + (|p.coord k| / p.height) ^ 2) = zProj / p.height := by
        rw [div_pow, sq_abs]
        have h1' : 1 + p.coord k ^ 2 / p.height ^ 2 =
            (p.coord k ^ 2 + p.height ^ 2) / p.height ^ 2 := by
          field_simp [hp.ne']; ring
        rw [h1', Real.sqrt_div (by positivity), Real.sqrt_sq hp.le]
      rw [hscale]
      have hproj_h : proj.height = zProj := rfl
      rw [hproj_h]
      field_simp [hp.ne', hzProj.ne']
      nlinarith
    have ha : 0 ≤ Real.sinh (dist p proj / 2) :=
      Real.sinh_nonneg_iff.mpr (by linarith [dist_nonneg (x := p) (y := proj)])
    have hb : 0 ≤ Real.sinh (Real.arsinh (|p.coord k| / p.height) / 2) := by
      apply Real.sinh_nonneg_iff.mpr
      have : 0 ≤ Real.arsinh (|p.coord k| / p.height) := by
        rw [← Real.arsinh_zero]
        exact Real.arsinh_strictMono.monotone (by positivity)
      linarith
    have heq : Real.sinh (dist p proj / 2) =
        Real.sinh (Real.arsinh (|p.coord k| / p.height) / 2) := by nlinarith
    have heq' := Real.sinh_injective heq
    rw [show dist p proj = Real.arsinh (|p.coord k| / p.height) by linarith]
  apply le_antisymm
  · exact (Metric.infDist_le_dist_of_mem hproj_mem).trans_eq hdist_proj
  · rw [Metric.le_infDist ⟨proj, hproj_mem⟩]
    intro q hq
    have hk : |p.coord k| ≤ |p.coord k - q.coord k| := by
      change q.coord k = 0 at hq
      rw [hq, sub_zero]
    exact arsinh_le_dist_of_coord_sub (abs_nonneg _) hk

/-- Specialization of `dist_to_coordHyperplane` to the first horizontal coordinate `x₁ = 0` when
`2 ≤ d` (`main.tex:175-177`). -/
theorem dist_to_firstHyperplane {d : ℕ} (hd : 2 ≤ d) (p : HypSpace d) :
    Metric.infDist p (coordHyperplane ⟨0, by omega⟩) =
      Real.arsinh (|p.coord ⟨0, by omega⟩| / p.height) :=
  dist_to_coordHyperplane p ⟨0, by omega⟩

end PlanePoint

/-! ### Hyperbolic balls in the Poincaré half-space model -/

section Balls

variable {d : ℕ}

/-- A closed hyperbolic ball `closedBall m r` (with `r ≥ 0`) in `HypSpace d` is the Euclidean
closed ball centered at `(m.horiz, m.height * cosh r)` of Euclidean radius `m.height * sinh r`. -/
theorem mem_closedBall_iff {m p : HypSpace d} {r : ℝ} (hr : 0 ≤ r) :
    p ∈ Metric.closedBall m r ↔
      ‖p.horiz - m.horiz‖ ^ 2 + (p.height - m.height * Real.cosh r) ^ 2 ≤
        (m.height * Real.sinh r) ^ 2 := by
  have hp := p.height_pos
  have hm := m.height_pos
  rw [Metric.mem_closedBall, dist_comm]
  have hcosh : dist m p ≤ r ↔ Real.cosh (dist m p) ≤ Real.cosh r := by
    constructor
    · intro h; exact Real.cosh_le_cosh.mpr (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hr])
    · intro h
      have h' := Real.cosh_le_cosh.mp h
      rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hr] at h'
  rw [hcosh, cosh_dist]
  have hdenom : 0 < 2 * m.height * p.height := by positivity
  have hrew : 1 + (‖m.horiz - p.horiz‖ ^ 2 + (m.height - p.height) ^ 2) /
      (2 * m.height * p.height) ≤ Real.cosh r ↔
      ‖m.horiz - p.horiz‖ ^ 2 + (m.height - p.height) ^ 2 ≤
        2 * m.height * p.height * (Real.cosh r - 1) := by
    constructor
    · intro h
      have h1 : (‖m.horiz - p.horiz‖ ^ 2 + (m.height - p.height) ^ 2) /
          (2 * m.height * p.height) ≤ Real.cosh r - 1 := by linarith
      have h2 := (div_le_iff₀ hdenom).mp h1
      linarith
    · intro h
      have h1 : (‖m.horiz - p.horiz‖ ^ 2 + (m.height - p.height) ^ 2) /
          (2 * m.height * p.height) ≤ Real.cosh r - 1 :=
        (div_le_iff₀ hdenom).mpr (by linarith)
      linarith
  rw [hrew, norm_sub_rev m.horiz p.horiz]
  have hcs := Real.cosh_sq_sub_sinh_sq r
  have hid : (p.height - m.height * Real.cosh r) ^ 2 - (m.height * Real.sinh r) ^ 2 =
      (m.height - p.height) ^ 2 - 2 * m.height * p.height * (Real.cosh r - 1) := by
    calc (p.height - m.height * Real.cosh r) ^ 2 - (m.height * Real.sinh r) ^ 2
        = p.height ^ 2 - 2 * m.height * p.height * Real.cosh r +
            m.height ^ 2 * (Real.cosh r ^ 2 - Real.sinh r ^ 2) := by ring
      _ = p.height ^ 2 - 2 * m.height * p.height * Real.cosh r + m.height ^ 2 * 1 := by rw [hcs]
      _ = (m.height - p.height) ^ 2 - 2 * m.height * p.height * (Real.cosh r - 1) := by ring
  constructor <;> intro h <;> linarith

/-- An open hyperbolic ball `ball m r` (with `r > 0`) in `HypSpace d` is the Euclidean open ball
centered at `(m.horiz, m.height * cosh r)` of Euclidean radius `m.height * sinh r`. -/
theorem mem_ball_iff {m p : HypSpace d} {r : ℝ} (hr : 0 < r) :
    p ∈ Metric.ball m r ↔
      ‖p.horiz - m.horiz‖ ^ 2 + (p.height - m.height * Real.cosh r) ^ 2 <
        (m.height * Real.sinh r) ^ 2 := by
  have hp := p.height_pos
  have hm := m.height_pos
  rw [Metric.mem_ball, dist_comm]
  have hcosh : dist m p < r ↔ Real.cosh (dist m p) < Real.cosh r := by
    constructor
    · intro h
      exact Real.cosh_lt_cosh.mpr (by rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hr.le])
    · intro h
      have h' := Real.cosh_lt_cosh.mp h
      rwa [abs_of_nonneg dist_nonneg, abs_of_nonneg hr.le] at h'
  rw [hcosh, cosh_dist]
  have hdenom : 0 < 2 * m.height * p.height := by positivity
  have hrew : 1 + (‖m.horiz - p.horiz‖ ^ 2 + (m.height - p.height) ^ 2) /
      (2 * m.height * p.height) < Real.cosh r ↔
      ‖m.horiz - p.horiz‖ ^ 2 + (m.height - p.height) ^ 2 <
        2 * m.height * p.height * (Real.cosh r - 1) := by
    constructor
    · intro h
      have h1 : (‖m.horiz - p.horiz‖ ^ 2 + (m.height - p.height) ^ 2) /
          (2 * m.height * p.height) < Real.cosh r - 1 := by linarith
      have h2 := (div_lt_iff₀ hdenom).mp h1
      linarith
    · intro h
      have h1 : (‖m.horiz - p.horiz‖ ^ 2 + (m.height - p.height) ^ 2) /
          (2 * m.height * p.height) < Real.cosh r - 1 :=
        (div_lt_iff₀ hdenom).mpr (by linarith)
      linarith
  rw [hrew, norm_sub_rev m.horiz p.horiz]
  have hcs := Real.cosh_sq_sub_sinh_sq r
  have hid : (p.height - m.height * Real.cosh r) ^ 2 - (m.height * Real.sinh r) ^ 2 =
      (m.height - p.height) ^ 2 - 2 * m.height * p.height * (Real.cosh r - 1) := by
    calc (p.height - m.height * Real.cosh r) ^ 2 - (m.height * Real.sinh r) ^ 2
        = p.height ^ 2 - 2 * m.height * p.height * Real.cosh r +
            m.height ^ 2 * (Real.cosh r ^ 2 - Real.sinh r ^ 2) := by ring
      _ = p.height ^ 2 - 2 * m.height * p.height * Real.cosh r + m.height ^ 2 * 1 := by rw [hcs]
      _ = (m.height - p.height) ^ 2 - 2 * m.height * p.height * (Real.cosh r - 1) := by ring
  constructor <;> intro h <;> linarith

/-- The hyperbolic diameter of a closed ball of radius `r ≥ 0` in `HypSpace d` is `2 * r`
(achieved by its lowest point `(m.horiz, m.height * exp (-r))` and highest point
`(m.horiz, m.height * exp r)`, `main.tex:422`). -/
theorem diam_closedBall (m : HypSpace d) {r : ℝ} (hr : 0 ≤ r) :
    Metric.diam (Metric.closedBall m r) = 2 * r := by
  apply le_antisymm
  · exact Metric.diam_closedBall hr
  · let pLo : HypSpace d := mk m.horiz (m.height * Real.exp (-r))
      (mul_pos m.height_pos (Real.exp_pos _))
    let pHi : HypSpace d := mk m.horiz (m.height * Real.exp r)
      (mul_pos m.height_pos (Real.exp_pos _))
    have hLo : pLo ∈ Metric.closedBall m r := by
      rw [Metric.mem_closedBall, dist_of_horiz_eq (p := pLo) (q := m) rfl]
      change |Real.log (m.height * Real.exp (-r) / m.height)| ≤ r
      rw [mul_div_cancel_left₀ _ m.height_pos.ne', Real.log_exp, abs_neg, abs_of_nonneg hr]
    have hHi : pHi ∈ Metric.closedBall m r := by
      rw [Metric.mem_closedBall, dist_of_horiz_eq (p := pHi) (q := m) rfl]
      change |Real.log (m.height * Real.exp r / m.height)| ≤ r
      rw [mul_div_cancel_left₀ _ m.height_pos.ne', Real.log_exp, abs_of_nonneg hr]
    have hdist : dist pLo pHi = 2 * r := by
      rw [dist_of_horiz_eq (p := pLo) (q := pHi) rfl]
      change |Real.log (m.height * Real.exp (-r) / (m.height * Real.exp r))| = 2 * r
      rw [mul_div_mul_left _ _ m.height_pos.ne', ← Real.exp_sub, Real.log_exp]
      have : -r - r = -(2 * r) := by ring
      rw [this, abs_neg, abs_of_nonneg (by linarith)]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem Metric.isBounded_closedBall hLo hHi

/-- The hyperbolic diameter of an open ball of radius `r > 0` in `HypSpace d` is `2 * r`. -/
theorem diam_ball (m : HypSpace d) {r : ℝ} (hr : 0 < r) :
    Metric.diam (Metric.ball m r) = 2 * r := by
  apply le_antisymm
  · exact Metric.diam_ball hr.le
  · apply le_of_forall_pos_le_add
    intro ε hε
    set r' : ℝ := max 0 (r - ε / 4)
    have hr'_nonneg : 0 ≤ r' := le_max_left _ _
    have hr'_lt : r' < r := max_lt hr (by linarith)
    have hsub : Metric.closedBall m r' ⊆ Metric.ball m r :=
      Metric.closedBall_subset_ball hr'_lt
    have hmono : Metric.diam (Metric.closedBall m r') ≤ Metric.diam (Metric.ball m r) :=
      Metric.diam_mono hsub Metric.isBounded_ball
    rw [diam_closedBall m hr'_nonneg] at hmono
    have hr'_ge : r - ε / 4 ≤ r' := le_max_right _ _
    linarith

end Balls

end HypSpace

end Papers.arxiv_2305_01356
