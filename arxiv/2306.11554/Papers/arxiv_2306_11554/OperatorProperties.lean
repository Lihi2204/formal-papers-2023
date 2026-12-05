module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lingwei Ma, Yahong Guo, Zhenqiu Zhang,
   "Radial symmetry and Liouville theorem for master equations", arXiv:2306.11554,
   https://arxiv.org/abs/2306.11554. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11554.Definitions
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Scaling, Covariance, Gaussian Reduction, and Cutoff Estimates for $(\partial_t - \Delta)^s$

Establishes the fundamental analytical properties of the fully fractional heat operator
$(\partial_t - \Delta)^s$ and the left Marchaud fractional derivative $D_{\mathrm{left}}^s$
needed in Sections 1–4 of Lingwei Ma, Yahong Guo, and Zhenqiu Zhang,
*Radial symmetry and Liouville theorem for master equations* (`arXiv:2306.11554`):

## Main declarations

- `Papers.arxiv_2306_11554.timeCutoff`, `Papers.arxiv_2306_11554.spaceCutoff`: standard
  compactly supported smooth cutoff functions on $\mathbb{R}$ and $\mathbb{R}^n$.
- `Papers.arxiv_2306_11554.marchaudLeftDeriv_rescale`,
  `Papers.arxiv_2306_11554.fractionalHeatOp_rescale`: parabolic scaling identities under
  $(x,t) \mapsto ((x - x^0)/r, (t - t_0)/r^2)$.
- `Papers.arxiv_2306_11554.lemma_2_1_marchaud_cutoff_bound`,
  `Papers.arxiv_2306_11554.lemma_2_2_fractionalHeat_cutoff_bound`: uniform $O(r^{-2s})$
  bounds for parabolically rescaled compactly supported smooth cutoff functions (Lemmas 2.1, 2.2).
- `Papers.arxiv_2306_11554.fractionalHeatOp_zero`,
  `Papers.arxiv_2306_11554.fractionalHeatOp_sub`,
  `Papers.arxiv_2306_11554.fractionalHeatOp_const_smul`,
  `Papers.arxiv_2306_11554.fractionalHeatOp_add`: linearity of $(\partial_t - \Delta)^s$.
- `Papers.arxiv_2306_11554.fractionalHeatOp_time_translate`,
  `Papers.arxiv_2306_11554.fractionalHeatOp_reflectAcross`: time-translation and hyperplane
  reflection covariance of $(\partial_t - \Delta)^s$.
- `Papers.arxiv_2306_11554.integral_gaussian_euclidean`,
  `Papers.arxiv_2306_11554.fractionalHeatOp_time_only`: Gaussian spatial integral on
  $\mathbb{R}^n$ and reduction $(\partial_t - \Delta)^s u(t) = D_{\mathrm{left}}^s u(t)$ for
  spatially independent functions.

## Source correspondence

- `main.tex` (`arXiv:2306.11554`):
  - Section 1: `fractionalHeatOp_time_only`, `fractionalHeatOp_reflectAcross`.
  - Section 2: `lemma_2_1_marchaud_cutoff_bound`,
    `lemma_2_2_fractionalHeat_cutoff_bound`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_11554

open MeasureTheory Metric Set Real

/-! ### Standard Smooth Bump Cutoffs and Compact-Support Boundedness -/

/-- Canonical smooth temporal bump specification supported in $[-1, 1]$ and equal to $1$ on
$[-1/2, 1/2]$. -/
def timeBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Standard compactly supported smooth cutoff $\eta \in C_0^\infty((-1,1))$ with
$0 \le \eta \le 1$, $\eta \equiv 1$ on $[-1/2, 1/2]$, and $\eta(t) = 0$ for $|t| \ge 1$. -/
def timeCutoff (t : ℝ) : ℝ := timeBump t

theorem timeCutoff_nonneg (t : ℝ) : 0 ≤ timeCutoff t := timeBump.nonneg
theorem timeCutoff_le_one (t : ℝ) : timeCutoff t ≤ 1 := timeBump.le_one

theorem timeCutoff_eq_one {t : ℝ} (ht : |t| ≤ 1 / 2) : timeCutoff t = 1 := by
  refine timeBump.one_of_mem_closedBall ?_
  dsimp [timeBump]
  simpa [Real.dist_eq] using ht

theorem timeCutoff_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : timeCutoff t = 0 := by
  refine timeBump.zero_of_le_dist ?_
  dsimp [timeBump]
  simpa [Real.dist_eq] using ht

theorem contDiff_timeCutoff : ContDiff ℝ (⊤ : ℕ∞) timeCutoff := timeBump.contDiff

theorem hasCompactSupport_timeCutoff : HasCompactSupport timeCutoff := timeBump.hasCompactSupport

/-- Canonical smooth spatial bump specification on $\mathbb{R}^n$ supported in $\overline{B_1(0)}$
and equal to $1$ on $\overline{B_{1/2}(0)}$. -/
def spaceBump (n : ℕ) : ContDiffBump (0 : EuclideanSpace ℝ (Fin n)) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Standard compactly supported smooth spatial cutoff $\phi \in C_0^\infty(B_1(0))$ on
$\mathbb{R}^n$ with $0 \le \phi \le 1$, $\phi(0) = 1$, and $\phi(x) = 0$ for $\|x\| \ge 1$. -/
def spaceCutoff (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ := spaceBump n x

theorem spaceCutoff_nonneg (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ spaceCutoff n x :=
  (spaceBump n).nonneg

theorem spaceCutoff_le_one (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) : spaceCutoff n x ≤ 1 :=
  (spaceBump n).le_one

theorem spaceCutoff_zero (n : ℕ) : spaceCutoff n 0 = 1 :=
  (spaceBump n).one_of_mem_closedBall (by simp [spaceBump])

theorem spaceCutoff_eq_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} (hx : 1 ≤ ‖x‖) :
    spaceCutoff n x = 0 := by
  refine (spaceBump n).zero_of_le_dist ?_
  dsimp [spaceBump]
  simpa [dist_zero_right] using hx

theorem contDiff_spaceCutoff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (spaceCutoff n) :=
  (spaceBump n).contDiff

theorem hasCompactSupport_spaceCutoff (n : ℕ) : HasCompactSupport (spaceCutoff n) :=
  (spaceBump n).hasCompactSupport

/-- Any continuous function with compact support on a normed space is globally norm-bounded. -/
private lemma exists_norm_bound_of_hasCompactSupport
    {E F : Type*} [TopologicalSpace E] [NormedAddCommGroup F]
    {f : E → F} (hcont : Continuous f) (hsupp : HasCompactSupport f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : E, ‖f x‖ ≤ B := by
  obtain ⟨M, hM⟩ := hsupp.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact le_trans (hM x hx) (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact le_max_right M 0

/-! ### Reflection Isometry and Measure Preservation -/

/-- Orthogonal linear reflection $x \mapsto x - 2\langle x, \nu \rangle \nu$ across the hyperplane
through the origin perpendicular to a unit vector $\nu$. -/
def reflectLinearIsometryEquiv {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun := reflectAcross ν 0
  invFun := reflectAcross ν 0
  left_inv := reflectAcross_involutive hν 0
  right_inv := reflectAcross_involutive hν 0
  map_add' x y := by
    simp only [reflectAcross_def, inner_add_left, sub_zero]
    module
  map_smul' c x := by
    simp only [reflectAcross_def, inner_smul_left, RCLike.conj_to_real, sub_zero, RingHom.id_apply]
    module
  norm_map' := norm_reflectAcross_zero hν

/-- Reflection across any unit hyperplane $T_{\nu,\lambda}$ preserves Lebesgue measure on
$\mathbb{R}^n$. -/
theorem measurePreserving_reflectAcross {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (lam : ℝ) :
    MeasurePreserving (reflectAcross ν lam) volume volume := by
  have heq : reflectAcross ν lam =
      (fun y ↦ y + (2 * lam) • ν) ∘ reflectLinearIsometryEquiv hν := by
    funext x
    change reflectAcross ν lam x = reflectAcross ν 0 x + (2 * lam) • ν
    simp only [reflectAcross_def, sub_zero]
    module
  rw [heq]
  exact (measurePreserving_add_right volume ((2 * lam) • ν)).comp
    (reflectLinearIsometryEquiv hν).measurePreserving

/-! ### Linearity and Covariance of $(\partial_t - \Delta)^s$ -/

/-- $(\partial_t - \Delta)^s 0 = 0$. -/
@[simp] theorem fractionalHeatOp_zero (n : ℕ) (s : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    fractionalHeatOp n s (fun _ _ ↦ 0) x t = 0 := by
  simp [fractionalHeatOp_def]

/-- Scalar multiplication law:
$(\partial_t - \Delta)^s (c u)(x,t) = c (\partial_t - \Delta)^s u(x,t)$. -/
theorem fractionalHeatOp_const_smul (n : ℕ) (s c : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    fractionalHeatOp n s (fun y τ ↦ c * u y τ) x t =
      c * fractionalHeatOp n s u x t := by
  simp only [fractionalHeatOp_def]
  have h1 : ∀ τ : ℝ, (∫ y : EuclideanSpace ℝ (Fin n),
      (c * u x t - c * u y τ) * fractionalHeatKernel n s x t y τ) =
      c * ∫ y : EuclideanSpace ℝ (Fin n),
        (u x t - u y τ) * fractionalHeatKernel n s x t y τ := by
    intro τ
    rw [← integral_const_mul]
    congr 1; ext y; ring
  simp_rw [h1, integral_const_mul]
  ring

/-- Linearity of $(\partial_t - \Delta)^s$ under addition when both spatial and temporal integrals
are integrable. -/
theorem fractionalHeatOp_add (n : ℕ) (s : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hu_y : ∀ τ ∈ Set.Iio t, Integrable
      (fun y ↦ (u x t - u y τ) * fractionalHeatKernel n s x t y τ))
    (hv_y : ∀ τ ∈ Set.Iio t, Integrable
      (fun y ↦ (v x t - v y τ) * fractionalHeatKernel n s x t y τ))
    (hu_t : IntegrableOn (fun τ ↦ ∫ y, (u x t - u y τ) * fractionalHeatKernel n s x t y τ)
      (Set.Iio t))
    (hv_t : IntegrableOn (fun τ ↦ ∫ y, (v x t - v y τ) * fractionalHeatKernel n s x t y τ)
      (Set.Iio t)) :
    fractionalHeatOp n s (fun y τ ↦ u y τ + v y τ) x t =
      fractionalHeatOp n s u x t + fractionalHeatOp n s v x t := by
  simp only [fractionalHeatOp_def]
  have h1 : ∀ τ ∈ Set.Iio t,
      (∫ y : EuclideanSpace ℝ (Fin n),
        ((u x t + v x t) - (u y τ + v y τ)) * fractionalHeatKernel n s x t y τ) =
      (∫ y, (u x t - u y τ) * fractionalHeatKernel n s x t y τ) +
      (∫ y, (v x t - v y τ) * fractionalHeatKernel n s x t y τ) := by
    intro τ hτ
    have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
        ((u x t + v x t) - (u y τ + v y τ)) * fractionalHeatKernel n s x t y τ) =
        (fun y ↦ (u x t - u y τ) * fractionalHeatKernel n s x t y τ +
          (v x t - v y τ) * fractionalHeatKernel n s x t y τ) := by
      ext y; ring
    rw [heq, integral_add (hu_y τ hτ) (hv_y τ hτ)]
  rw [setIntegral_congr_fun measurableSet_Iio h1, integral_add hu_t hv_t]
  ring

/-- Linearity of $(\partial_t - \Delta)^s$ under subtraction. -/
theorem fractionalHeatOp_sub (n : ℕ) (s : ℝ)
    (u v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (hu_y : ∀ τ ∈ Set.Iio t, Integrable
      (fun y ↦ (u x t - u y τ) * fractionalHeatKernel n s x t y τ))
    (hv_y : ∀ τ ∈ Set.Iio t, Integrable
      (fun y ↦ (v x t - v y τ) * fractionalHeatKernel n s x t y τ))
    (hu_t : IntegrableOn (fun τ ↦ ∫ y, (u x t - u y τ) * fractionalHeatKernel n s x t y τ)
      (Set.Iio t))
    (hv_t : IntegrableOn (fun τ ↦ ∫ y, (v x t - v y τ) * fractionalHeatKernel n s x t y τ)
      (Set.Iio t)) :
    fractionalHeatOp n s (fun y τ ↦ u y τ - v y τ) x t =
      fractionalHeatOp n s u x t - fractionalHeatOp n s v x t := by
  have hv_neg_y : ∀ τ ∈ Set.Iio t, Integrable
      (fun y ↦ (-1 * v x t - -1 * v y τ) * fractionalHeatKernel n s x t y τ) := by
    intro τ hτ
    have : (fun y ↦ (-1 * v x t - -1 * v y τ) * fractionalHeatKernel n s x t y τ) =
        (fun y ↦ (-1 : ℝ) * ((v x t - v y τ) * fractionalHeatKernel n s x t y τ)) := by
      ext y; ring
    rw [this]; exact (hv_y τ hτ).const_mul (-1)
  have hv_neg_t : IntegrableOn
      (fun τ ↦ ∫ y, (-1 * v x t - -1 * v y τ) * fractionalHeatKernel n s x t y τ) (Set.Iio t) := by
    have : (fun τ ↦ ∫ y, (-1 * v x t - -1 * v y τ) * fractionalHeatKernel n s x t y τ) =
        (fun τ ↦ (-1 : ℝ) * ∫ y, (v x t - v y τ) * fractionalHeatKernel n s x t y τ) := by
      ext τ; rw [← integral_const_mul]; congr 1; ext y; ring
    rw [this]; exact hv_t.const_mul (-1)
  have hsub : (fun y τ ↦ u y τ - v y τ) = (fun y τ ↦ u y τ + (-1 : ℝ) * v y τ) := by
    ext y τ; ring
  rw [hsub, fractionalHeatOp_add n s u (fun y τ ↦ -1 * v y τ) x t hu_y hv_neg_y hu_t hv_neg_t,
    fractionalHeatOp_const_smul]
  ring

/-- Time-translation covariance of $(\partial_t - \Delta)^s$. -/
theorem fractionalHeatOp_time_translate (n : ℕ) (s h : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    fractionalHeatOp n s (fun y τ ↦ u y (τ + h)) x t =
      fractionalHeatOp n s u x (t + h) := by
  simp only [fractionalHeatOp_def]
  congr 1
  rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Iio]
  rw [← integral_add_right_eq_self
    (fun τ : ℝ ↦ (Set.Iio (t + h)).indicator
      (fun r ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        (u x (t + h) - u y r) * fractionalHeatKernel n s x (t + h) y r) τ) h]
  congr 1; ext τ
  by_cases hτ : τ < t
  · have hτ' : τ + h < t + h := by linarith
    simp only [Set.mem_Iio, hτ, hτ', Set.indicator_of_mem]
    congr 1; ext y
    simp only [fractionalHeatKernel_def, show (t + h) - (τ + h) = t - τ by ring]
  · have hτ' : ¬ (τ + h < t + h) := by linarith
    simp only [Set.mem_Iio, hτ, hτ', not_false_eq_true, Set.indicator_of_notMem]

/-- Measurable embedding of reflection across a unit hyperplane. -/
theorem measurableEmbedding_reflectAcross {n : ℕ} {ν : EuclideanSpace ℝ (Fin n)}
    (hν : ‖ν‖ = 1) (lam : ℝ) :
    MeasurableEmbedding (reflectAcross ν lam) := by
  have heq : reflectAcross ν lam =
      (fun y ↦ y + (2 * lam) • ν) ∘ reflectLinearIsometryEquiv hν := by
    funext x
    change reflectAcross ν lam x = reflectAcross ν 0 x + (2 * lam) • ν
    simp only [reflectAcross_def, sub_zero]
    module
  rw [heq]
  exact (Homeomorph.addRight ((2 * lam) • ν)).measurableEmbedding.comp
    (reflectLinearIsometryEquiv hν).toHomeomorph.measurableEmbedding

/-- Hyperplane reflection covariance:
$(\partial_t - \Delta)^s (u \circ R_{\nu,\lambda})(x,t) =
((\partial_t - \Delta)^s u)(x^{\nu,\lambda}, t)$. -/
theorem fractionalHeatOp_reflectAcross {n : ℕ} (s : ℝ)
    {ν : EuclideanSpace ℝ (Fin n)} (hν : ‖ν‖ = 1) (lam : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    fractionalHeatOp n s (reflectedFn ν lam u) x t =
      fractionalHeatOp n s u (reflectAcross ν lam x) t := by
  simp only [fractionalHeatOp_def, reflectedFn_def]
  congr 1
  refine setIntegral_congr_fun measurableSet_Iio fun τ _ ↦ ?_
  have hmp := measurePreserving_reflectAcross hν lam
  have hemb := measurableEmbedding_reflectAcross hν lam
  rw [← hmp.integral_comp hemb]
  congr 1; ext y
  have hdist : ‖x - reflectAcross ν lam y‖ = ‖reflectAcross ν lam x - y‖ := by
    have h := (isometry_reflectAcross hν lam).dist_eq x (reflectAcross ν lam y)
    simp only [dist_eq_norm, reflectAcross_involutive hν] at h
    exact h.symm
  simp only [fractionalHeatKernel_def, hdist, reflectAcross_involutive hν]

/-! ### Gaussian Spatial Integral and Reduction to Marchaud Left Derivative -/

/-- Exact $n$-dimensional Gaussian integral on `EuclideanSpace ℝ (Fin n)`:
$\int_{\mathbb{R}^n} \exp(-a \|x - y\|^2)\,dy = (\pi / a)^{n/2}$ for $a > 0$. -/
theorem integral_gaussian_euclidean (n : ℕ) {a : ℝ} (ha : 0 < a)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∫ y : EuclideanSpace ℝ (Fin n), Real.exp (-a * ‖x - y‖ ^ 2) =
      (Real.pi / a) ^ ((n : ℝ) / 2) := by
  have hshift :
      (∫ y : EuclideanSpace ℝ (Fin n), Real.exp (-a * ‖x - y‖ ^ 2)) =
      ∫ y : EuclideanSpace ℝ (Fin n), Real.exp (-a * ‖y‖ ^ 2) := by
    have h1 : ∀ y : EuclideanSpace ℝ (Fin n),
        Real.exp (-a * ‖x - y‖ ^ 2) = Real.exp (-a * ‖y - x‖ ^ 2) := by
      intro y; rw [norm_sub_rev]
    simp_rw [h1]
    exact (measurePreserving_sub_right volume x).integral_comp
      (Homeomorph.subRight x).measurableEmbedding
      (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖y‖ ^ 2))
  rw [hshift, ← (PiLp.volume_preserving_toLp (Fin n)).integral_comp
    (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
    (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖y‖ ^ 2))]
  have hprod : (fun z : Fin n → ℝ ↦ Real.exp (-a * ‖WithLp.toLp 2 z‖ ^ 2)) =
      fun z : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-a * (z i) ^ 2) := by
    ext z
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum]
  rw [hprod, volume_pi,
    integral_fintype_prod_eq_prod (fun (_ : Fin n) (t : ℝ) ↦ Real.exp (-a * t ^ 2))]
  have h1d : (∏ _ : Fin n, ∫ t : ℝ, Real.exp (-a * t ^ 2)) =
      ∏ _ : Fin n, Real.sqrt (Real.pi / a) :=
    Finset.prod_congr rfl fun _ _ ↦ integral_gaussian a
  rw [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpi_nonneg : 0 ≤ Real.pi / a := div_nonneg Real.pi_pos.le ha.le
  rw [Real.sqrt_eq_rpow,
    ← Real.rpow_natCast ((Real.pi / a) ^ (1 / 2 : ℝ)) n,
    ← Real.rpow_mul hpi_nonneg (1 / 2 : ℝ) (n : ℝ),
    show (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) / 2 by ring]

/-- When $u(x,t) = \tilde{u}(t)$ depends only on time $t$, the fully fractional heat operator
reduces identically to the left Marchaud fractional derivative:
$(\partial_t - \Delta)^s u(x,t) = D_{\mathrm{left}}^s \tilde{u}(t)$. -/
theorem fractionalHeatOp_time_only (n : ℕ) (s : ℝ) (u : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    fractionalHeatOp n s (fun _ τ ↦ u τ) x t = marchaudLeftDeriv s u t := by
  simp only [fractionalHeatOp_def, marchaudLeftDeriv_def, fractionalHeatConst_def]
  have hinner : ∀ τ ∈ Set.Iio t,
      (∫ y : EuclideanSpace ℝ (Fin n),
        (u t - u τ) * fractionalHeatKernel n s x t y τ) =
      (4 * Real.pi) ^ ((n : ℝ) / 2) * ((u t - u τ) / (t - τ) ^ (1 + s)) := by
    intro τ hτ
    have hdt : 0 < t - τ := sub_pos.mpr hτ
    have ha : 0 < 1 / (4 * (t - τ)) := by positivity
    have hkern : (fun y : EuclideanSpace ℝ (Fin n) ↦
        (u t - u τ) * fractionalHeatKernel n s x t y τ) =
        fun y ↦ ((u t - u τ) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) := by
      ext y
      simp only [fractionalHeatKernel_def]
      have hexp : -‖x - y‖ ^ 2 / (4 * (t - τ)) = -(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2 := by ring
      rw [hexp]; ring
    rw [hkern, integral_const_mul, integral_gaussian_euclidean n ha x]
    have hpi : Real.pi / (1 / (4 * (t - τ))) = (4 * Real.pi) * (t - τ) := by field_simp
    rw [hpi, Real.mul_rpow (by positivity) hdt.le]
    have hpow : (t - τ) ^ ((n : ℝ) / 2 + 1 + s) =
        (t - τ) ^ ((n : ℝ) / 2) * (t - τ) ^ (1 + s) := by
      rw [← Real.rpow_add hdt]; ring_nf
    rw [hpow]
    have hne : (t - τ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
    field_simp
  rw [setIntegral_congr_fun measurableSet_Iio hinner, integral_const_mul]
  have hpi_ne : (4 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  field_simp

/-! ### Parabolic Scaling and Cutoff Estimates (Lemmas 2.1 and 2.2) -/

/-- Exact parabolic scaling of the left Marchaud derivative:
for $\eta_r(t) = \eta((t - t_0)/r^2)$ with $r > 0$,
$D_{\mathrm{left}}^s \eta_r(t) = r^{-2s} (D_{\mathrm{left}}^s \eta)((t - t_0)/r^2)$. -/
theorem marchaudLeftDeriv_rescale {s t₀ r : ℝ} (hr : 0 < r) (η : ℝ → ℝ) (t : ℝ) :
    marchaudLeftDeriv s (fun τ ↦ η ((τ - t₀) / r ^ 2)) t =
      r ^ (-2 * s) * marchaudLeftDeriv s η ((t - t₀) / r ^ 2) := by
  simp only [marchaudLeftDeriv_def]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hmp : MeasurePreserving (fun τ : ℝ ↦ (τ - t₀) / r ^ 2)
      volume (ENNReal.ofReal (r ^ 2) • volume) := by
    have h1 := measurePreserving_sub_right volume t₀
    have h2 : MeasurePreserving (fun u : ℝ ↦ (r ^ 2)⁻¹ • u)
        volume (ENNReal.ofReal (r ^ 2) • volume) := by
      refine ⟨measurable_const_smul _, ?_⟩
      rw [Measure.map_addHaar_smul volume (inv_ne_zero hr2.ne'),
        Module.finrank_self, pow_one, inv_inv, abs_of_pos hr2]
    have hcomp : (fun τ : ℝ ↦ (τ - t₀) / r ^ 2) =
        (fun u : ℝ ↦ (r ^ 2)⁻¹ • u) ∘ (fun τ : ℝ ↦ τ - t₀) := by
      ext τ; simp [div_eq_inv_mul]
    rw [hcomp]; exact h2.comp h1
  have hemb : MeasurableEmbedding (fun τ : ℝ ↦ (τ - t₀) / r ^ 2) := by
    have hcomp : (fun τ : ℝ ↦ (τ - t₀) / r ^ 2) =
        (fun u : ℝ ↦ (r ^ 2)⁻¹ * u) ∘ (fun τ : ℝ ↦ τ - t₀) := by
      ext τ; simp [div_eq_inv_mul]
    rw [hcomp]
    exact (Homeomorph.mulLeft₀ (r ^ 2)⁻¹ (inv_ne_zero hr2.ne')).measurableEmbedding.comp
      (measurableEmbedding_subRight t₀)
  have hpre : (fun τ : ℝ ↦ (τ - t₀) / r ^ 2) ⁻¹' Set.Iio ((t - t₀) / r ^ 2) = Set.Iio t := by
    ext τ; simp only [Set.mem_preimage, Set.mem_Iio]
    constructor
    · intro h; have := (div_lt_div_iff_of_pos_right hr2).mp h; linarith
    · intro h; exact (div_lt_div_iff_of_pos_right hr2).mpr (by linarith)
  have hcongr : ∀ τ ∈ Set.Iio t,
      (η ((t - t₀) / r ^ 2) - η ((τ - t₀) / r ^ 2)) / (t - τ) ^ (1 + s) =
      r ^ (-2 * s) * ((r ^ 2)⁻¹ *
        ((η ((t - t₀) / r ^ 2) - η ((τ - t₀) / r ^ 2)) /
          ((t - t₀) / r ^ 2 - (τ - t₀) / r ^ 2) ^ (1 + s))) := by
    intro τ hτ
    have hdt : 0 < t - τ := sub_pos.mpr hτ
    have hsub : (t - t₀) / r ^ 2 - (τ - t₀) / r ^ 2 = (t - τ) / r ^ 2 := by ring
    have hr2_rpow : (r ^ 2) ^ (1 + s) = r ^ 2 * r ^ (2 * s) := by
      rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le, ← Real.rpow_add hr]
      congr 1; simp; ring
    have hexp2 : r ^ (-2 * s) * r ^ (2 * s) = 1 := by
      rw [← Real.rpow_add hr]; norm_num
    rw [hsub, Real.div_rpow hdt.le hr2.le, hr2_rpow]
    have hne1 : r ^ 2 ≠ 0 := hr2.ne'
    have hne2 : r ^ (2 * s) ≠ 0 := (Real.rpow_pos_of_pos hr _).ne'
    have hne3 : (t - τ) ^ (1 + s) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
    calc (η ((t - t₀) / r ^ 2) - η ((τ - t₀) / r ^ 2)) / (t - τ) ^ (1 + s)
        = (r ^ (-2 * s) * r ^ (2 * s)) *
            ((η ((t - t₀) / r ^ 2) - η ((τ - t₀) / r ^ 2)) / (t - τ) ^ (1 + s)) := by
          rw [hexp2, one_mul]
      _ = r ^ (-2 * s) * ((r ^ 2)⁻¹ *
            ((η ((t - t₀) / r ^ 2) - η ((τ - t₀) / r ^ 2)) /
              ((t - τ) ^ (1 + s) / (r ^ 2 * r ^ (2 * s))))) := by
          field_simp
  rw [setIntegral_congr_fun measurableSet_Iio hcongr,
    integral_const_mul, integral_const_mul, ← hpre,
    hmp.setIntegral_preimage_emb hemb
      (fun u : ℝ ↦ (η ((t - t₀) / r ^ 2) - η u) / ((t - t₀) / r ^ 2 - u) ^ (1 + s))
      (Set.Iio ((t - t₀) / r ^ 2)),
    Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hr2.le, smul_eq_mul]
  have hr2_ne : r ^ 2 ≠ 0 := hr2.ne'
  field_simp

/-- Uniform bound on $|D_{\mathrm{left}}^s \eta(t)|$ for any compactly supported $C^1$ profile
$\eta : \mathbb{R} \to \mathbb{R}$ (`0 < s < 1`). -/
theorem abs_marchaudLeftDeriv_le_of_contDiff {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {η : ℝ → ℝ} (hη_diff : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |marchaudLeftDeriv s η t| ≤ C := by
  obtain ⟨B₀, hB₀_nonneg, hB₀⟩ :=
    exists_norm_bound_of_hasCompactSupport hη_diff.continuous hη_supp
  obtain ⟨B₁, hB₁_nonneg, hB₁⟩ :=
    exists_norm_bound_of_hasCompactSupport
      (hη_diff.continuous_deriv le_rfl) hη_supp.deriv
  have hM₀' : ∀ t : ℝ, |η t| ≤ B₀ := fun t ↦ by simpa [Real.norm_eq_abs] using hB₀ t
  have hM₁' : ∀ t : ℝ, |deriv η t| ≤ B₁ := fun t ↦ by simpa [Real.norm_eq_abs] using hB₁ t
  set C₀ : ℝ := (1 / |Real.Gamma (-s)|) * (B₁ / (1 - s) + 2 * B₀ / s)
  refine ⟨C₀, by positivity [abs_gamma_neg_pos hs0 hs1], fun t ↦ ?_⟩
  rw [marchaudLeftDeriv_def, abs_mul, abs_of_pos (one_div_pos.mpr (abs_gamma_neg_pos hs0 hs1))]
  refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.mpr (abs_gamma_neg_pos hs0 hs1)).le
  have hmp_sub : MeasurePreserving (fun τ : ℝ ↦ t - τ) volume volume :=
    Measure.measurePreserving_sub_left volume t
  have hmeas_int : AEStronglyMeasurable
      (fun τ : ℝ ↦ (η t - η τ) / (t - τ) ^ (1 + s)) volume :=
    ((measurable_const.sub hη_diff.continuous.measurable).div
      ((measurable_const.sub measurable_id).pow_const _)).aestronglyMeasurable
  have hint_near : IntegrableOn (fun τ : ℝ ↦ B₁ * (t - τ) ^ (-s)) (Set.Ioo (t - 1) t) := by
    have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (t - 1) t := by
      ext τ; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    rw [← hpre]
    exact (hmp_sub.integrableOn_comp_preimage (measurableEmbedding_subLeft t)).mpr
      (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul B₁)
  have hint_far : IntegrableOn (fun τ : ℝ ↦ 2 * B₀ * (t - τ) ^ (-1 - s)) (Set.Iic (t - 1)) := by
    have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ici (1 : ℝ) = Set.Iic (t - 1) := by
      ext τ; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    rw [← hpre]
    exact (hmp_sub.integrableOn_comp_preimage (measurableEmbedding_subLeft t)).mpr
      (((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).congr_set_ae
        Ioi_ae_eq_Ici.symm).const_mul (2 * B₀))
  have hdom_near : IntegrableOn (fun τ : ℝ ↦ (η t - η τ) / (t - τ) ^ (1 + s))
      (Set.Ioo (t - 1) t) := by
    refine hint_near.mono' hmeas_int.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    have hdt : 0 < t - τ := sub_pos.mpr hτ.2
    have hmvt : |η t - η τ| ≤ B₁ * |t - τ| := by
      simpa [Real.dist_eq] using Convex.norm_image_sub_le_of_norm_deriv_le
        (fun z _ ↦ hη_diff.differentiable one_ne_zero z) (fun z _ ↦ hM₁' z) (convex_Icc τ t)
        (Set.left_mem_Icc.mpr hτ.2.le) (Set.right_mem_Icc.mpr hτ.2.le)
    rw [abs_of_pos hdt] at hmvt
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hdt _)]
    calc |η t - η τ| / (t - τ) ^ (1 + s)
        ≤ (B₁ * (t - τ)) / (t - τ) ^ (1 + s) :=
          div_le_div_of_nonneg_right hmvt (Real.rpow_pos_of_pos hdt _).le
      _ = B₁ * (t - τ) ^ (-s) := by
          have hpow : (t - τ) ^ (1 + s) = (t - τ) * (t - τ) ^ s := by
            rw [Real.rpow_add hdt, Real.rpow_one]
          rw [hpow, Real.rpow_neg hdt.le]
          field_simp
  have hdom_far : IntegrableOn (fun τ : ℝ ↦ (η t - η τ) / (t - τ) ^ (1 + s))
      (Set.Iic (t - 1)) := by
    refine hint_far.mono' hmeas_int.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with τ hτ
    simp only [Set.mem_Iic] at hτ
    have hdt : 0 < t - τ := by linarith
    have hnum : |η t - η τ| ≤ 2 * B₀ := by
      calc |η t - η τ| ≤ |η t| + |η τ| := abs_sub _ _
        _ ≤ B₀ + B₀ := add_le_add (hM₀' t) (hM₀' τ)
        _ = 2 * B₀ := by ring
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hdt _)]
    calc |η t - η τ| / (t - τ) ^ (1 + s)
        ≤ (2 * B₀) / (t - τ) ^ (1 + s) :=
          div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hdt _).le
      _ = 2 * B₀ * (t - τ) ^ (-1 - s) := by
          have hexp : (-1 - s : ℝ) = -(1 + s) := by ring
          rw [hexp, Real.rpow_neg hdt.le, div_eq_mul_inv]
  have hsplit : Set.Iio t = Set.Iic (t - 1) ∪ Set.Ioo (t - 1) t := by
    ext τ; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Iic, Set.mem_Ioo]
    constructor
    · intro h
      by_cases h1 : τ ≤ t - 1
      · exact Or.inl h1
      · exact Or.inr ⟨by linarith, h⟩
    · rintro (h | ⟨_, h⟩) <;> linarith
  have hdisj : Disjoint (Set.Iic (t - 1)) (Set.Ioo (t - 1) t) := by
    rw [Set.disjoint_left]; intro τ h1 h2
    simp only [Set.mem_Iic, Set.mem_Ioo] at h1 h2
    linarith
  have hval_near : (∫ τ in Set.Ioo (t - 1) t, B₁ * (t - τ) ^ (-s)) = B₁ / (1 - s) := by
    have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (t - 1) t := by
      ext τ; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    rw [← hpre, hmp_sub.setIntegral_preimage_emb (measurableEmbedding_subLeft t)
      (fun u : ℝ ↦ B₁ * u ^ (-s)) (Set.Ioo (0 : ℝ) 1),
      integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith))]
    simp only [zero_rpow (by linarith : (-s : ℝ) + 1 ≠ 0), one_rpow, sub_zero]
    rw [show (-s : ℝ) + 1 = 1 - s by ring]; ring
  have hval_far : (∫ τ in Set.Iic (t - 1), 2 * B₀ * (t - τ) ^ (-1 - s)) = 2 * B₀ / s := by
    have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ici (1 : ℝ) = Set.Iic (t - 1) := by
      ext τ; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    rw [← hpre, hmp_sub.setIntegral_preimage_emb (measurableEmbedding_subLeft t)
      (fun u : ℝ ↦ 2 * B₀ * u ^ (-1 - s)) (Set.Ici (1 : ℝ)),
      integral_const_mul, MeasureTheory.integral_Ici_eq_integral_Ioi,
      integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
    simp only [one_rpow, show (-1 - s : ℝ) + 1 = -s by ring]
    field_simp
  calc |∫ τ in Set.Iio t, (η t - η τ) / (t - τ) ^ (1 + s)|
      ≤ ∫ τ in Set.Iio t, |(η t - η τ) / (t - τ) ^ (1 + s)| :=
        abs_integral_le_integral_abs
    _ = (∫ τ in Set.Iic (t - 1), |(η t - η τ) / (t - τ) ^ (1 + s)|) +
          (∫ τ in Set.Ioo (t - 1) t, |(η t - η τ) / (t - τ) ^ (1 + s)|) := by
        rw [hsplit, setIntegral_union hdisj measurableSet_Ioo hdom_far.abs hdom_near.abs]
    _ ≤ (∫ τ in Set.Iic (t - 1), 2 * B₀ * (t - τ) ^ (-1 - s)) +
          (∫ τ in Set.Ioo (t - 1) t, B₁ * (t - τ) ^ (-s)) := by
        refine add_le_add
          (setIntegral_mono_on hdom_far.abs hint_far measurableSet_Iic fun τ hτ ↦ ?_)
          (setIntegral_mono_on hdom_near.abs hint_near measurableSet_Ioo fun τ hτ ↦ ?_)
        · simp only [Set.mem_Iic] at hτ
          have hdt : 0 < t - τ := by linarith
          have hnum : |η t - η τ| ≤ 2 * B₀ := by
            calc |η t - η τ| ≤ |η t| + |η τ| := abs_sub _ _
              _ ≤ B₀ + B₀ := add_le_add (hM₀' t) (hM₀' τ)
              _ = 2 * B₀ := by ring
          rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hdt _)]
          calc |η t - η τ| / (t - τ) ^ (1 + s)
              ≤ (2 * B₀) / (t - τ) ^ (1 + s) :=
                div_le_div_of_nonneg_right hnum (Real.rpow_pos_of_pos hdt _).le
            _ = 2 * B₀ * (t - τ) ^ (-1 - s) := by
                have hexp : (-1 - s : ℝ) = -(1 + s) := by ring
                rw [hexp, Real.rpow_neg hdt.le, div_eq_mul_inv]
        · have hdt : 0 < t - τ := sub_pos.mpr hτ.2
          have hmvt : |η t - η τ| ≤ B₁ * |t - τ| := by
            simpa [Real.dist_eq] using Convex.norm_image_sub_le_of_norm_deriv_le
              (fun z _ ↦ hη_diff.differentiable one_ne_zero z) (fun z _ ↦ hM₁' z) (convex_Icc τ t)
              (Set.left_mem_Icc.mpr hτ.2.le) (Set.right_mem_Icc.mpr hτ.2.le)
          rw [abs_of_pos hdt] at hmvt
          rw [abs_div, abs_of_pos (Real.rpow_pos_of_pos hdt _)]
          calc |η t - η τ| / (t - τ) ^ (1 + s)
              ≤ (B₁ * (t - τ)) / (t - τ) ^ (1 + s) :=
                div_le_div_of_nonneg_right hmvt (Real.rpow_pos_of_pos hdt _).le
            _ = B₁ * (t - τ) ^ (-s) := by
                have hpow : (t - τ) ^ (1 + s) = (t - τ) * (t - τ) ^ s := by
                  rw [Real.rpow_add hdt, Real.rpow_one]
                rw [hpow, Real.rpow_neg hdt.le]
                field_simp
    _ = B₁ / (1 - s) + 2 * B₀ / s := by rw [hval_far, hval_near]; ring

/-- **Lemma 2.1**: for any compactly supported smooth cutoff profile $\eta$,
the parabolically rescaled cutoff $\eta_r(t) = \eta((t - t_0)/r^2)$ ($r > 0$) satisfies
$|D_{\mathrm{left}}^s \eta_r(t)| \le C / r^{2s}$ uniformly on $\mathbb{R}$. -/
theorem lemma_2_1_marchaud_cutoff_bound {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {η : ℝ → ℝ} (hη_diff : ContDiff ℝ 1 η) (hη_supp : HasCompactSupport η) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t₀ r : ℝ), 0 < r → ∀ t : ℝ,
      |marchaudLeftDeriv s (fun τ ↦ η ((τ - t₀) / r ^ 2)) t| ≤ C / r ^ (2 * s) := by
  obtain ⟨C, hC0, hC⟩ := abs_marchaudLeftDeriv_le_of_contDiff hs0 hs1 hη_diff hη_supp
  refine ⟨C, hC0, fun t₀ r hr t ↦ ?_⟩
  rw [marchaudLeftDeriv_rescale hr, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _),
    show (-2 * s : ℝ) = -(2 * s) by ring, Real.rpow_neg hr.le, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hC ((t - t₀) / r ^ 2)) (Real.rpow_nonneg hr.le _)

/-- Exact parabolic scaling of the fully fractional heat operator:
for $\phi_r(x,t) = \phi((x - x^0)/r, (t - t_0)/r^2)$ ($r > 0$),
$(\partial_t - \Delta)^s \phi_r(x,t) = r^{-2s} ((\partial_t - \Delta)^s \phi)((x - x^0)/r,
(t - t_0)/r^2)$. -/
theorem fractionalHeatOp_rescale {n : ℕ} {s : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ r : ℝ} (hr : 0 < r)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    fractionalHeatOp n s (fun y τ ↦ φ (r⁻¹ • (y - x₀)) ((τ - t₀) / r ^ 2)) x t =
      r ^ (-2 * s) *
        fractionalHeatOp n s φ (r⁻¹ • (x - x₀)) ((t - t₀) / r ^ 2) := by
  simp only [fractionalHeatOp_def]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hpre : (fun τ : ℝ ↦ (τ - t₀) / r ^ 2) ⁻¹' Set.Iio ((t - t₀) / r ^ 2) = Set.Iio t := by
    ext τ; simp only [Set.mem_preimage, Set.mem_Iio]
    constructor
    · intro h; have := (div_lt_div_iff_of_pos_right hr2).mp h; linarith
    · intro h; exact (div_lt_div_iff_of_pos_right hr2).mpr (by linarith)
  have hmpt : MeasurePreserving (fun τ : ℝ ↦ (τ - t₀) / r ^ 2)
      volume (ENNReal.ofReal (r ^ 2) • volume) := by
    have h1 := measurePreserving_sub_right volume t₀
    have h2 : MeasurePreserving (fun u : ℝ ↦ (r ^ 2)⁻¹ • u)
        volume (ENNReal.ofReal (r ^ 2) • volume) := by
      refine ⟨measurable_const_smul _, ?_⟩
      rw [Measure.map_addHaar_smul volume (inv_ne_zero hr2.ne'),
        Module.finrank_self, pow_one, inv_inv, abs_of_pos hr2]
    have hcomp : (fun τ : ℝ ↦ (τ - t₀) / r ^ 2) =
        (fun u : ℝ ↦ (r ^ 2)⁻¹ • u) ∘ (fun τ : ℝ ↦ τ - t₀) := by
      ext τ; simp [div_eq_inv_mul]
    rw [hcomp]; exact h2.comp h1
  have hemb : MeasurableEmbedding (fun τ : ℝ ↦ (τ - t₀) / r ^ 2) := by
    have hcomp : (fun τ : ℝ ↦ (τ - t₀) / r ^ 2) =
        (fun u : ℝ ↦ (r ^ 2)⁻¹ * u) ∘ (fun τ : ℝ ↦ τ - t₀) := by
      ext τ; simp [div_eq_inv_mul]
    rw [hcomp]
    exact (Homeomorph.mulLeft₀ (r ^ 2)⁻¹ (inv_ne_zero hr2.ne')).measurableEmbedding.comp
      (measurableEmbedding_subRight t₀)
  have hmpx : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin n) ↦ r⁻¹ • (y - x₀))
      volume (ENNReal.ofReal (r ^ n) • volume) := by
    have h1 := measurePreserving_sub_right volume x₀
    have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    have h2 : MeasurePreserving (fun z : EuclideanSpace ℝ (Fin n) ↦ r⁻¹ • z)
        volume (ENNReal.ofReal (r ^ n) • volume) := by
      refine ⟨measurable_const_smul _, ?_⟩
      rw [Measure.map_addHaar_smul volume (inv_ne_zero hr.ne'), hfin, inv_pow, inv_inv,
        abs_of_pos (pow_pos hr n)]
    exact h2.comp h1
  have hembx : MeasurableEmbedding (fun y : EuclideanSpace ℝ (Fin n) ↦ r⁻¹ • (y - x₀)) :=
    (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')).measurableEmbedding.comp
      (Homeomorph.subRight x₀).measurableEmbedding
  have hcongr : ∀ τ ∈ Set.Iio t,
      (∫ y : EuclideanSpace ℝ (Fin n),
        (φ (r⁻¹ • (x - x₀)) ((t - t₀) / r ^ 2) - φ (r⁻¹ • (y - x₀)) ((τ - t₀) / r ^ 2)) *
          fractionalHeatKernel n s x t y τ) =
      r ^ (-2 * s) * ((r ^ 2)⁻¹ *
        (∫ y' : EuclideanSpace ℝ (Fin n),
          (φ (r⁻¹ • (x - x₀)) ((t - t₀) / r ^ 2) - φ y' ((τ - t₀) / r ^ 2)) *
            fractionalHeatKernel n s (r⁻¹ • (x - x₀)) ((t - t₀) / r ^ 2) y'
              ((τ - t₀) / r ^ 2))) := by
    intro τ hτ
    have hdt : 0 < t - τ := sub_pos.mpr hτ
    have hsubt : (t - t₀) / r ^ 2 - (τ - t₀) / r ^ 2 = (t - τ) / r ^ 2 := by ring
    have hkern : ∀ y : EuclideanSpace ℝ (Fin n),
        fractionalHeatKernel n s x t y τ =
        r ^ (-((n : ℝ) + 2 + 2 * s)) *
          fractionalHeatKernel n s (r⁻¹ • (x - x₀)) ((t - t₀) / r ^ 2)
            (r⁻¹ • (y - x₀)) ((τ - t₀) / r ^ 2) := by
      intro y
      simp only [fractionalHeatKernel_def, hsubt]
      have hdiffx : r⁻¹ • (x - x₀) - r⁻¹ • (y - x₀) = r⁻¹ • (x - y) := by
        rw [← smul_sub]; congr 1; abel
      rw [hdiffx, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      have hexp : -(r⁻¹ * ‖x - y‖) ^ 2 / (4 * ((t - τ) / r ^ 2)) =
          -‖x - y‖ ^ 2 / (4 * (t - τ)) := by field_simp
      rw [hexp, Real.div_rpow hdt.le hr2.le, ← Real.rpow_natCast r 2, ← Real.rpow_mul hr.le]
      simp only [Nat.cast_ofNat]
      have hexp2 : (2 : ℝ) * ((n : ℝ) / 2 + 1 + s) = (n : ℝ) + 2 + 2 * s := by ring
      rw [hexp2, Real.rpow_neg hr.le]
      field_simp
    have hrewrite :
        (∫ y : EuclideanSpace ℝ (Fin n),
          (φ (r⁻¹ • (x - x₀)) ((t - t₀) / r ^ 2) - φ (r⁻¹ • (y - x₀)) ((τ - t₀) / r ^ 2)) *
            fractionalHeatKernel n s x t y τ) =
        r ^ (-((n : ℝ) + 2 + 2 * s)) *
          ∫ y : EuclideanSpace ℝ (Fin n),
            (φ (r⁻¹ • (x - x₀)) ((t - t₀) / r ^ 2) - φ (r⁻¹ • (y - x₀)) ((τ - t₀) / r ^ 2)) *
              fractionalHeatKernel n s (r⁻¹ • (x - x₀)) ((t - t₀) / r ^ 2)
                (r⁻¹ • (y - x₀)) ((τ - t₀) / r ^ 2) := by
      rw [← integral_const_mul]
      congr 1; ext y; rw [hkern y]; ring
    rw [hrewrite, hmpx.integral_comp hembx
      (fun y' : EuclideanSpace ℝ (Fin n) ↦
        (φ (r⁻¹ • (x - x₀)) ((t - t₀) / r ^ 2) - φ y' ((τ - t₀) / r ^ 2)) *
          fractionalHeatKernel n s (r⁻¹ • (x - x₀)) ((t - t₀) / r ^ 2) y' ((τ - t₀) / r ^ 2))]
    rw [integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hr.le n), ← Real.rpow_natCast r n]
    have hpow_comb : r ^ (-((n : ℝ) + 2 + 2 * s)) * r ^ (n : ℝ) =
        r ^ (-2 * s) * r ^ (-2 : ℝ) := by
      rw [← Real.rpow_add hr, ← Real.rpow_add hr]
      congr 1; ring
    have hinv2 : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
      rw [← Real.rpow_natCast r 2, Real.rpow_neg hr.le]
      norm_num
    rw [smul_eq_mul, ← mul_assoc, hpow_comb, hinv2, mul_assoc]
  rw [setIntegral_congr_fun measurableSet_Iio hcongr,
    integral_const_mul, integral_const_mul, ← hpre,
    hmpt.setIntegral_preimage_emb hemb
      (fun u : ℝ ↦ ∫ y' : EuclideanSpace ℝ (Fin n),
        (φ (r⁻¹ • (x - x₀)) ((t - t₀) / r ^ 2) - φ y' u) *
          fractionalHeatKernel n s (r⁻¹ • (x - x₀)) ((t - t₀) / r ^ 2) y' u)
      (Set.Iio ((t - t₀) / r ^ 2)),
    Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal hr2.le, smul_eq_mul]
  have hr2_ne : r ^ 2 ≠ 0 := hr2.ne'
  field_simp

/-- Uniform bound on $|(\partial_t - \Delta)^s \phi(x,t)|$ for any compactly supported $C^2$
profile $\phi : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$ (`0 < s < 1`). -/
theorem abs_fractionalHeatOp_le_of_contDiff {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hφ_diff : ContDiff ℝ 2 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      |fractionalHeatOp n s φ x t| ≤ C := by
  obtain ⟨B₀, hB₀_nonneg, hB₀_raw⟩ :=
    exists_norm_bound_of_hasCompactSupport hφ_diff.continuous hφ_supp
  have h12 : (1 : WithTop ℕ∞) + 1 ≤ 2 := le_rfl
  have hD1_cont : Continuous (fderiv ℝ (Function.uncurry φ)) :=
    hφ_diff.continuous_fderiv (by decide : (2 : WithTop ℕ∞) ≠ 0)
  have hD1_supp : HasCompactSupport (fderiv ℝ (Function.uncurry φ)) := hφ_supp.fderiv (𝕜 := ℝ)
  have hD2_cont : Continuous (fderiv ℝ (fderiv ℝ (Function.uncurry φ))) :=
    (hφ_diff.fderiv_right h12).continuous_fderiv (by decide : (1 : WithTop ℕ∞) ≠ 0)
  have hD2_supp : HasCompactSupport (fderiv ℝ (fderiv ℝ (Function.uncurry φ))) :=
    hD1_supp.fderiv (𝕜 := ℝ)
  obtain ⟨B₁, hB₁_nonneg, hB₁⟩ := exists_norm_bound_of_hasCompactSupport hD1_cont hD1_supp
  obtain ⟨B₂, hB₂_nonneg, hB₂⟩ := exists_norm_bound_of_hasCompactSupport hD2_cont hD2_supp
  have hB₀ : ∀ p, |Function.uncurry φ p| ≤ B₀ :=
    fun p ↦ by simpa [Real.norm_eq_abs] using hB₀_raw p
  have hC_const := fractionalHeatConst_pos n hs0 hs1
  set C_tot : ℝ := fractionalHeatConst n s *
    ((4 * Real.pi) ^ ((n : ℝ) / 2) * (B₁ / (1 - s) + 2 * B₀ / s) +
      8 * (8 * Real.pi) ^ ((n : ℝ) / 2) * B₂ / (1 - s))
  refine ⟨C_tot, by positivity, fun x t ↦ ?_⟩
  rw [fractionalHeatOp_def, abs_mul, abs_of_pos hC_const]
  refine mul_le_mul_of_nonneg_left ?_ hC_const.le
  have hspatial_near : ∀ τ ∈ Set.Ioo (t - 1) t,
      |∫ y : EuclideanSpace ℝ (Fin n),
        (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ| ≤
      ((4 * Real.pi) ^ ((n : ℝ) / 2) * B₁ +
        8 * (8 * Real.pi) ^ ((n : ℝ) / 2) * B₂) * (t - τ) ^ (-s) := by
    intro τ hτ
    have hdt : 0 < t - τ := sub_pos.mpr hτ.2
    have ha4 : 0 < 1 / (4 * (t - τ)) := by positivity
    have ha8 : 0 < 1 / (8 * (t - τ)) := by positivity
    have hsymm_eq : (∫ y : EuclideanSpace ℝ (Fin n),
        (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ) =
        (1 / 2 : ℝ) * ∫ y : EuclideanSpace ℝ (Fin n),
          ((φ x t - φ y τ) + (φ x t - φ (2 • x - y) τ)) *
            fractionalHeatKernel n s x t y τ := by
      have hrefl : (∫ y : EuclideanSpace ℝ (Fin n),
          (φ x t - φ (2 • x - y) τ) * fractionalHeatKernel n s x t y τ) =
          ∫ y : EuclideanSpace ℝ (Fin n),
            (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ := by
        have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 • x - y)
            volume volume :=
          Measure.measurePreserving_sub_left volume (2 • x)
        rw [← hmp.integral_comp (measurableEmbedding_subLeft (2 • x))
          (fun z : EuclideanSpace ℝ (Fin n) ↦
            (φ x t - φ z τ) * fractionalHeatKernel n s x t z τ)]
        congr 1; ext y
        have h1 : 2 • x - (2 • x - y) = y := by module
        have h2 : ‖x - (2 • x - y)‖ = ‖x - y‖ := by
          have : x - (2 • x - y) = -(x - y) := by module
          rw [this, norm_neg]
        simp only [fractionalHeatKernel_def, h2]
      have hint_y : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ) := by
        have hgauss_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
            (2 * B₀ / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
              Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2)) := by
          refine Integrable.const_mul ?_ _
          have hrev : (fun y : EuclideanSpace ℝ (Fin n) ↦
              Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2)) =
              fun y : EuclideanSpace ℝ (Fin n) ↦
                Real.exp (-(1 / (4 * (t - τ))) * ‖y - x‖ ^ 2) := by
            ext y; rw [norm_sub_rev]
          rw [hrev]
          have hshift := (measurePreserving_sub_right volume x).integrable_comp_emb
            (Homeomorph.subRight x).measurableEmbedding
            (g := fun y : EuclideanSpace ℝ (Fin n) ↦
              Real.exp (-(1 / (4 * (t - τ))) * ‖y‖ ^ 2))
          have hpi := (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
            (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
            (g := fun y : EuclideanSpace ℝ (Fin n) ↦
              Real.exp (-(1 / (4 * (t - τ))) * ‖y‖ ^ 2))
          refine hshift.mpr (hpi.mp ?_)
          have hprod : ((fun y : EuclideanSpace ℝ (Fin n) ↦
              Real.exp (-(1 / (4 * (t - τ))) * ‖y‖ ^ 2)) ∘ WithLp.toLp 2) =
              fun z : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-(1 / (4 * (t - τ))) * (z i) ^ 2) := by
            ext z
            simp only [Function.comp_apply]
            rw [EuclideanSpace.norm_sq_eq]
            simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum]
          rw [hprod]
          exact Integrable.fintype_prod (fun (_ : Fin n) ↦ integrable_exp_neg_mul_sq ha4)
        refine hgauss_int.mono' ?_ ?_
        · have hφ_meas : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ φ y τ) :=
            hφ_diff.continuous.measurable.comp (measurable_id.prodMk measurable_const)
          exact ((measurable_const.sub hφ_meas).mul
            ((Real.measurable_exp.comp
              (((measurable_const.sub measurable_id).norm.pow_const 2).neg.div_const _)).div_const
              _)).aestronglyMeasurable
        · filter_upwards with y
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (fractionalHeatKernel_pos n s x y hτ.2)]
          have hnum : |φ x t - φ y τ| ≤ 2 * B₀ := by
            calc |φ x t - φ y τ| ≤ |Function.uncurry φ (x, t)| + |Function.uncurry φ (y, τ)| :=
                  abs_sub _ _
              _ ≤ B₀ + B₀ := add_le_add (hB₀ (x, t)) (hB₀ (y, τ))
              _ = 2 * B₀ := by ring
          simp only [fractionalHeatKernel_def]
          have hexp_eq : -‖x - y‖ ^ 2 / (4 * (t - τ)) = -(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2 := by
            ring
          rw [hexp_eq]
          calc |φ x t - φ y τ| * (Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) /
                  (t - τ) ^ ((n : ℝ) / 2 + 1 + s))
              ≤ (2 * B₀) * (Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) /
                  (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) :=
                mul_le_mul_of_nonneg_right hnum (div_nonneg (Real.exp_pos _).le
                  (Real.rpow_pos_of_pos hdt _).le)
            _ = (2 * B₀ / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
                  Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) := by ring
      have hint_ry : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          (φ x t - φ (2 • x - y) τ) * fractionalHeatKernel n s x t y τ) := by
        have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin n) ↦ 2 • x - y)
            volume volume :=
          Measure.measurePreserving_sub_left volume (2 • x)
        have hcomp : (fun y : EuclideanSpace ℝ (Fin n) ↦
            (φ x t - φ (2 • x - y) τ) * fractionalHeatKernel n s x t y τ) =
            (fun z ↦ (φ x t - φ z τ) * fractionalHeatKernel n s x t z τ) ∘
              (fun y ↦ 2 • x - y) := by
          ext y
          have h2 : ‖x - (2 • x - y)‖ = ‖x - y‖ := by
            have : x - (2 • x - y) = -(x - y) := by module
            rw [this, norm_neg]
          simp only [Function.comp_apply, fractionalHeatKernel_def, h2]
        rw [hcomp]
        exact (hmp.integrable_comp_emb (measurableEmbedding_subLeft (2 • x))).mpr hint_y
      have hadd_fn : (fun y : EuclideanSpace ℝ (Fin n) ↦
          ((φ x t - φ y τ) + (φ x t - φ (2 • x - y) τ)) *
            fractionalHeatKernel n s x t y τ) =
          (fun y ↦ (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ +
            (φ x t - φ (2 • x - y) τ) * fractionalHeatKernel n s x t y τ) := by
        ext y; ring
      rw [hadd_fn, integral_add hint_y hint_ry, hrefl]
      ring
    have h2diff : ∀ y : EuclideanSpace ℝ (Fin n),
        |(φ x t - φ y τ) + (φ x t - φ (2 • x - y) τ)| ≤
          2 * B₁ * (t - τ) + 2 * B₂ * ‖x - y‖ ^ 2 := by
      intro y
      have htime : |φ x t - φ x τ| ≤ B₁ * (t - τ) := by
        have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun p _ ↦ hφ_diff.differentiable (by decide) p) (fun p _ ↦ hB₁ p)
          convex_univ (Set.mem_univ (x, τ)) (Set.mem_univ (x, t))
        simp only [Function.uncurry_apply_pair, Real.norm_eq_abs] at hmvt
        have hnorm_pt : ‖(x, t) - (x, τ)‖ = t - τ := by
          simp [Prod.norm_def, Real.norm_eq_abs, hdt.le]
        rw [hnorm_pt] at hmvt
        exact hmvt
      have hspace : |2 * φ x τ - φ y τ - φ (2 • x - y) τ| ≤ 2 * B₂ * ‖x - y‖ ^ 2 := by
        set h := y - x
        set g : ℝ → ℝ := fun θ ↦ φ (x + θ • h) τ + φ (x - θ • h) τ
        have hg0 : g 0 = 2 * φ x τ := by simp [g]; ring
        have hg1 : g 1 = φ y τ + φ (2 • x - y) τ := by
          simp only [g, one_smul, h]
          have h1 : x + (y - x) = y := by abel
          have h2 : x - (y - x) = 2 • x - y := by module
          rw [h1, h2]
        have hg_diff : ContDiff ℝ 2 g := by
          have hp1 : ContDiff ℝ 2 (fun θ : ℝ ↦ (x + θ • h, τ)) :=
            (contDiff_const.add (contDiff_id.smul contDiff_const)).prodMk contDiff_const
          have hp2 : ContDiff ℝ 2 (fun θ : ℝ ↦ (x - θ • h, τ)) :=
            (contDiff_const.sub (contDiff_id.smul contDiff_const)).prodMk contDiff_const
          exact (hφ_diff.comp hp1).add (hφ_diff.comp hp2)
        have hg_deriv0 : deriv g 0 = 0 := by
          have hd1 : HasFDerivAt (fun θ : ℝ ↦ (x + θ • h, τ))
              ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) h).prod 0) 0 :=
            (((hasFDerivAt_id (0 : ℝ)).smul_const h).const_add x).prodMk (hasFDerivAt_const _ _)
          have hd2 : HasFDerivAt (fun θ : ℝ ↦ (x - θ • h, τ))
              ((-(ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) h)).prod 0) 0 :=
            (((hasFDerivAt_id (0 : ℝ)).smul_const h).const_sub x).prodMk (hasFDerivAt_const _ _)
          have hφ_p : HasFDerivAt (Function.uncurry φ)
              (fderiv ℝ (Function.uncurry φ) (x + (0 : ℝ) • h, τ)) (x + (0 : ℝ) • h, τ) :=
            (hφ_diff.differentiable (by decide) _).hasFDerivAt
          have hφ_m : HasFDerivAt (Function.uncurry φ)
              (fderiv ℝ (Function.uncurry φ) (x - (0 : ℝ) • h, τ)) (x - (0 : ℝ) • h, τ) :=
            (hφ_diff.differentiable (by decide) _).hasFDerivAt
          have hcomp1 := hφ_p.comp (0 : ℝ) hd1
          have hcomp2 := hφ_m.comp (0 : ℝ) hd2
          have hg_comp : g =
              (Function.uncurry φ ∘ fun v ↦ (x + v • h, τ)) +
              (Function.uncurry φ ∘ fun v ↦ (x - v • h, τ)) := rfl
          rw [hg_comp, (hcomp1.add hcomp2).hasDerivAt.deriv]
          simp only [add_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.id_apply, one_smul, zero_apply, add_zero, neg_apply,
            zero_smul, sub_zero]
          have hneg_pair : (-h, (0 : ℝ)) = -(h, (0 : ℝ)) := by simp
          rw [hneg_pair, map_neg, add_neg_cancel]
        have hdg_eq : deriv g = fun u : ℝ ↦
            fderiv ℝ (Function.uncurry φ) (x + u • h, τ) (h, 0) -
            fderiv ℝ (Function.uncurry φ) (x - u • h, τ) (h, 0) := by
          ext u
          have hd1 : HasFDerivAt (fun v : ℝ ↦ (x + v • h, τ))
              ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) h).prod 0) u :=
            (((hasFDerivAt_id u).smul_const h).const_add x).prodMk (hasFDerivAt_const _ _)
          have hd2 : HasFDerivAt (fun v : ℝ ↦ (x - v • h, τ))
              ((-(ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) h)).prod 0) u :=
            (((hasFDerivAt_id u).smul_const h).const_sub x).prodMk (hasFDerivAt_const _ _)
          have hc1 := (hφ_diff.differentiable (by decide) (x + u • h, τ)).hasFDerivAt.comp u hd1
          have hc2 := (hφ_diff.differentiable (by decide) (x - u • h, τ)).hasFDerivAt.comp u hd2
          have hg_comp : g =
              (Function.uncurry φ ∘ fun v ↦ (x + v • h, τ)) +
              (Function.uncurry φ ∘ fun v ↦ (x - v • h, τ)) := rfl
          rw [hg_comp, (hc1.add hc2).hasDerivAt.deriv]
          simp only [add_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.id_apply, one_smul, zero_apply, neg_apply,
            sub_eq_add_neg]
          have hneg_pair : (-h, (0 : ℝ)) = -(h, (0 : ℝ)) := by simp
          rw [hneg_pair, map_neg]
        have h2_diff : ∀ θ : ℝ,
            DifferentiableAt ℝ (fun v ↦ fderiv ℝ (Function.uncurry φ) (x + v • h, τ) (h, 0)) θ ∧
            DifferentiableAt ℝ (fun v ↦ fderiv ℝ (Function.uncurry φ) (x - v • h, τ) (h, 0)) θ ∧
            |deriv (deriv g) θ| ≤ 2 * B₂ * ‖h‖ ^ 2 := by
          intro θ
          have hd1' : HasFDerivAt (fun v : ℝ ↦ (x + v • h, τ))
              ((ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) h).prod 0) θ :=
            (((hasFDerivAt_id θ).smul_const h).const_add x).prodMk (hasFDerivAt_const _ _)
          have hd2' : HasFDerivAt (fun v : ℝ ↦ (x - v • h, τ))
              ((-(ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ) h)).prod 0) θ :=
            (((hasFDerivAt_id θ).smul_const h).const_sub x).prodMk (hasFDerivAt_const _ _)
          have h2_1 := (((hφ_diff.fderiv_right h12).differentiable one_ne_zero
            (x + θ • h, τ)).hasFDerivAt.comp θ hd1').clm_apply (hasFDerivAt_const (h, 0) θ)
          have h2_2 := (((hφ_diff.fderiv_right h12).differentiable one_ne_zero
            (x - θ • h, τ)).hasFDerivAt.comp θ hd2').clm_apply (hasFDerivAt_const (h, 0) θ)
          have h2_1_fn :
              (fun v : ℝ ↦ fderiv ℝ (Function.uncurry φ) (x + v • h, τ) (h, 0)) =
              (fun y : ℝ ↦ ((fderiv ℝ (Function.uncurry φ) ∘ fun v ↦ (x + v • h, τ)) y) (h, 0)) :=
            rfl
          have h2_2_fn :
              (fun v : ℝ ↦ fderiv ℝ (Function.uncurry φ) (x - v • h, τ) (h, 0)) =
              (fun y : ℝ ↦ ((fderiv ℝ (Function.uncurry φ) ∘ fun v ↦ (x - v • h, τ)) y) (h, 0)) :=
            rfl
          have h2_1_diff :
              DifferentiableAt ℝ (fun v ↦ fderiv ℝ (Function.uncurry φ) (x + v • h, τ) (h, 0)) θ :=
            h2_1_fn ▸ h2_1.differentiableAt
          have h2_2_diff :
              DifferentiableAt ℝ (fun v ↦ fderiv ℝ (Function.uncurry φ) (x - v • h, τ) (h, 0)) θ :=
            h2_2_fn ▸ h2_2.differentiableAt
          refine ⟨h2_1_diff, h2_2_diff, ?_⟩
          have h2_1_d :
              deriv (fun v ↦ fderiv ℝ (Function.uncurry φ) (x + v • h, τ) (h, 0)) θ =
              fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x + θ • h, τ) (h, 0) (h, 0) := by
            rw [h2_1_fn, h2_1.hasDerivAt.deriv]
            simp
          have h2_2_d :
              deriv (fun v ↦ fderiv ℝ (Function.uncurry φ) (x - v • h, τ) (h, 0)) θ =
              -fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x - θ • h, τ) (h, 0) (h, 0) := by
            rw [h2_2_fn, h2_2.hasDerivAt.deriv]
            simp only [add_apply, ContinuousLinearMap.comp_apply, Function.comp_apply,
              zero_apply, map_zero, zero_add, ContinuousLinearMap.flip_apply,
              ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply,
              ContinuousLinearMap.id_apply, one_smul, neg_apply]
            have hneg_pair : (-h, (0 : ℝ)) = -(h, (0 : ℝ)) := by simp
            rw [hneg_pair, map_neg, neg_apply]
          have hdg_sub : deriv g =
              (fun v ↦ fderiv ℝ (Function.uncurry φ) (x + v • h, τ) (h, 0)) -
              (fun v ↦ fderiv ℝ (Function.uncurry φ) (x - v • h, τ) (h, 0)) := hdg_eq
          rw [hdg_sub, deriv_sub h2_1_diff h2_2_diff,
            h2_1_d, h2_2_d, sub_neg_eq_add]
          have hn1 : ‖fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x + θ • h, τ) (h, 0) (h, 0)‖ ≤
              B₂ * ‖(h, (0 : ℝ))‖ * ‖(h, (0 : ℝ))‖ := by
            calc _ ≤ ‖fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x + θ • h, τ) (h, 0)‖ *
                    ‖(h, (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ (‖fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x + θ • h, τ)‖ * ‖(h, (0 : ℝ))‖) *
                    ‖(h, (0 : ℝ))‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ ≤ (B₂ * ‖(h, (0 : ℝ))‖) * ‖(h, (0 : ℝ))‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hB₂ _) (norm_nonneg _)) (norm_nonneg _)
          have hn2 : ‖fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x - θ • h, τ) (h, 0) (h, 0)‖ ≤
              B₂ * ‖(h, (0 : ℝ))‖ * ‖(h, (0 : ℝ))‖ := by
            calc _ ≤ ‖fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x - θ • h, τ) (h, 0)‖ *
                    ‖(h, (0 : ℝ))‖ := ContinuousLinearMap.le_opNorm _ _
              _ ≤ (‖fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x - θ • h, τ)‖ * ‖(h, (0 : ℝ))‖) *
                    ‖(h, (0 : ℝ))‖ :=
                  mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
              _ ≤ (B₂ * ‖(h, (0 : ℝ))‖) * ‖(h, (0 : ℝ))‖ :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right (hB₂ _) (norm_nonneg _)) (norm_nonneg _)
          have hnorm_pair : ‖(h, (0 : ℝ))‖ = ‖h‖ := by simp
          rw [hnorm_pair] at hn1 hn2
          calc |fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x + θ • h, τ) (h, 0) (h, 0) +
                  fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x - θ • h, τ) (h, 0) (h, 0)|
              ≤ |fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x + θ • h, τ) (h, 0) (h, 0)| +
                  |fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x - θ • h, τ) (h, 0) (h, 0)| :=
                abs_add_le _ _
            _ = ‖fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x + θ • h, τ) (h, 0) (h, 0)‖ +
                  ‖fderiv ℝ (fderiv ℝ (Function.uncurry φ)) (x - θ • h, τ) (h, 0) (h, 0)‖ := by
                rw [Real.norm_eq_abs, Real.norm_eq_abs]
            _ ≤ B₂ * ‖h‖ * ‖h‖ + B₂ * ‖h‖ * ‖h‖ := add_le_add hn1 hn2
            _ = 2 * B₂ * ‖h‖ ^ 2 := by ring
        have hmvt1 : ∀ θ ∈ Set.Icc (0 : ℝ) 1, |deriv g θ| ≤ (2 * B₂ * ‖h‖ ^ 2) * θ := by
          intro θ hθ
          have h1 := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv g)
            (fun u _ ↦ by
              rw [hdg_eq]
              exact (h2_diff u).1.sub (h2_diff u).2.1)
            (fun u _ ↦ (h2_diff u).2.2)
            (convex_Icc 0 θ) (Set.left_mem_Icc.mpr hθ.1) (Set.right_mem_Icc.mpr hθ.1)
          simp only [hg_deriv0, sub_zero, Real.norm_eq_abs, abs_of_nonneg hθ.1] at h1
          exact h1
        have hmvt0 := Convex.norm_image_sub_le_of_norm_deriv_le
          (fun u _ ↦ hg_diff.differentiable (by decide) u)
          (fun u hu ↦ le_trans (hmvt1 u hu)
            (mul_le_mul_of_nonneg_left hu.2 (by positivity)))
          (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
        simp only [hg0, hg1, Real.norm_eq_abs, sub_zero, abs_one, mul_one] at hmvt0
        rw [abs_sub_comm] at hmvt0
        have hnorm_h : ‖h‖ = ‖x - y‖ := norm_sub_rev y x
        rw [hnorm_h] at hmvt0
        rw [show 2 * φ x τ - φ y τ - φ (2 • x - y) τ =
          2 * φ x τ - (φ y τ + φ (2 • x - y) τ) by ring]
        exact hmvt0
      calc |(φ x t - φ y τ) + (φ x t - φ (2 • x - y) τ)|
          = |2 * (φ x t - φ x τ) + (2 * φ x τ - φ y τ - φ (2 • x - y) τ)| := by ring_nf
        _ ≤ |2 * (φ x t - φ x τ)| + |2 * φ x τ - φ y τ - φ (2 • x - y) τ| := abs_add_le _ _
        _ = 2 * |φ x t - φ x τ| + |2 * φ x τ - φ y τ - φ (2 • x - y) τ| := by
            rw [abs_mul, abs_of_pos two_pos]
        _ ≤ 2 * (B₁ * (t - τ)) + 2 * B₂ * ‖x - y‖ ^ 2 :=
            add_le_add (mul_le_mul_of_nonneg_left htime two_pos.le) hspace
        _ = 2 * B₁ * (t - τ) + 2 * B₂ * ‖x - y‖ ^ 2 := by ring
    have hexp_sq : ∀ y : EuclideanSpace ℝ (Fin n),
        ‖x - y‖ ^ 2 * Real.exp (-‖x - y‖ ^ 2 / (4 * (t - τ))) ≤
          8 * (t - τ) * Real.exp (-(1 / (8 * (t - τ))) * ‖x - y‖ ^ 2) := by
      intro y
      have h1_le : ‖x - y‖ ^ 2 / (8 * (t - τ)) ≤ Real.exp (‖x - y‖ ^ 2 / (8 * (t - τ))) :=
        le_trans (by linarith) (Real.add_one_le_exp _)
      have hprod_exp : Real.exp (‖x - y‖ ^ 2 / (8 * (t - τ))) *
          Real.exp (-‖x - y‖ ^ 2 / (4 * (t - τ))) =
          Real.exp (-(1 / (8 * (t - τ))) * ‖x - y‖ ^ 2) := by
        rw [← Real.exp_add]; congr 1; field_simp; ring
      have hmul := mul_le_mul_of_nonneg_right h1_le
        (Real.exp_pos (-‖x - y‖ ^ 2 / (4 * (t - τ)))).le
      rw [hprod_exp] at hmul
      calc ‖x - y‖ ^ 2 * Real.exp (-‖x - y‖ ^ 2 / (4 * (t - τ)))
          = (8 * (t - τ)) * ((‖x - y‖ ^ 2 / (8 * (t - τ))) *
              Real.exp (-‖x - y‖ ^ 2 / (4 * (t - τ)))) := by field_simp
        _ ≤ 8 * (t - τ) * Real.exp (-(1 / (8 * (t - τ))) * ‖x - y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
    have hgauss_int_fn : ∀ a > 0, Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-a * ‖x - y‖ ^ 2)) := by
      intro a ha
      have hrev : (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖x - y‖ ^ 2)) =
          fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖y - x‖ ^ 2) := by
        ext y; rw [norm_sub_rev]
      rw [hrev]
      have hshift := (measurePreserving_sub_right volume x).integrable_comp_emb
        (Homeomorph.subRight x).measurableEmbedding
        (g := fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖y‖ ^ 2))
      have hpi := (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
        (g := fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖y‖ ^ 2))
      refine hshift.mpr (hpi.mp ?_)
      have hprod : ((fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-a * ‖y‖ ^ 2)) ∘
          WithLp.toLp 2) =
          fun z : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-a * (z i) ^ 2) := by
        ext z; simp only [Function.comp_apply]; rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum]
      rw [hprod]
      exact Integrable.fintype_prod (fun (_ : Fin n) ↦ integrable_exp_neg_mul_sq ha)
    have hdom_y : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (2 * B₁ * (t - τ) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) +
        (16 * B₂ * (t - τ) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (8 * (t - τ))) * ‖x - y‖ ^ 2)) :=
      ((hgauss_int_fn _ ha4).const_mul _).add ((hgauss_int_fn _ ha8).const_mul _)
    rw [hsymm_eq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have habs_y : |∫ y : EuclideanSpace ℝ (Fin n),
        ((φ x t - φ y τ) + (φ x t - φ (2 • x - y) τ)) *
          fractionalHeatKernel n s x t y τ| ≤
        ∫ y : EuclideanSpace ℝ (Fin n),
          ((2 * B₁ * (t - τ) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
            Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) +
          (16 * B₂ * (t - τ) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
            Real.exp (-(1 / (8 * (t - τ))) * ‖x - y‖ ^ 2)) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hdom_y ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (fractionalHeatKernel_pos n s x y hτ.2)]
      simp only [fractionalHeatKernel_def]
      calc |(φ x t - φ y τ) + (φ x t - φ (2 • x - y) τ)| *
              (Real.exp (-‖x - y‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s))
          ≤ (2 * B₁ * (t - τ) + 2 * B₂ * ‖x - y‖ ^ 2) *
              (Real.exp (-‖x - y‖ ^ 2 / (4 * (t - τ))) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) :=
            mul_le_mul_of_nonneg_right (h2diff y) (div_nonneg (Real.exp_pos _).le
              (Real.rpow_pos_of_pos hdt _).le)
        _ = (2 * B₁ * (t - τ) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
              Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) +
            (2 * B₂ / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
              (‖x - y‖ ^ 2 * Real.exp (-‖x - y‖ ^ 2 / (4 * (t - τ)))) := by
            have hexp : -‖x - y‖ ^ 2 / (4 * (t - τ)) = -(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2 := by ring
            rw [hexp]; ring
        _ ≤ (2 * B₁ * (t - τ) / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
              Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) +
            (2 * B₂ / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
              (8 * (t - τ) * Real.exp (-(1 / (8 * (t - τ))) * ‖x - y‖ ^ 2)) := by
            have hstep := mul_le_mul_of_nonneg_left (hexp_sq y)
              (div_nonneg (mul_nonneg two_pos.le hB₂_nonneg)
                (Real.rpow_pos_of_pos hdt ((n : ℝ) / 2 + 1 + s)).le)
            linarith
        _ = _ := by ring
    rw [integral_add ((hgauss_int_fn _ ha4).const_mul _) ((hgauss_int_fn _ ha8).const_mul _),
      integral_const_mul, integral_const_mul,
      integral_gaussian_euclidean n ha4 x, integral_gaussian_euclidean n ha8 x] at habs_y
    have hpi4 : Real.pi / (1 / (4 * (t - τ))) = (4 * Real.pi) * (t - τ) := by field_simp
    have hpi8 : Real.pi / (1 / (8 * (t - τ))) = (8 * Real.pi) * (t - τ) := by field_simp
    rw [hpi4, hpi8, Real.mul_rpow (by positivity) hdt.le,
      Real.mul_rpow (by positivity) hdt.le] at habs_y
    have hpow : (t - τ) ^ ((n : ℝ) / 2 + 1 + s) =
        (t - τ) ^ ((n : ℝ) / 2) * (t - τ) * (t - τ) ^ s := by
      rw [Real.rpow_add hdt, Real.rpow_add hdt, Real.rpow_one]
    rw [hpow] at habs_y
    have hne1 : (t - τ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
    have hne2 : (t - τ) ≠ 0 := hdt.ne'
    have hne3 : (t - τ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
    rw [show (-s : ℝ) = -s from rfl, Real.rpow_neg hdt.le]
    calc (1 / 2 : ℝ) * |∫ y, ((φ x t - φ y τ) + (φ x t - φ (2 • x - y) τ)) *
            fractionalHeatKernel n s x t y τ|
        ≤ (1 / 2 : ℝ) *
            ((2 * B₁ * (t - τ) / ((t - τ) ^ ((n : ℝ) / 2) * (t - τ) * (t - τ) ^ s)) *
              ((4 * Real.pi) ^ ((n : ℝ) / 2) * (t - τ) ^ ((n : ℝ) / 2)) +
            (16 * B₂ * (t - τ) / ((t - τ) ^ ((n : ℝ) / 2) * (t - τ) * (t - τ) ^ s)) *
              ((8 * Real.pi) ^ ((n : ℝ) / 2) * (t - τ) ^ ((n : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left habs_y (by norm_num)
      _ = ((4 * Real.pi) ^ ((n : ℝ) / 2) * B₁ +
            8 * (8 * Real.pi) ^ ((n : ℝ) / 2) * B₂) * ((t - τ) ^ s)⁻¹ := by
          field_simp; ring
  have hspatial_far : ∀ τ ∈ Set.Iic (t - 1),
      |∫ y : EuclideanSpace ℝ (Fin n),
        (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ| ≤
      2 * (4 * Real.pi) ^ ((n : ℝ) / 2) * B₀ * (t - τ) ^ (-1 - s) := by
    intro τ hτ
    simp only [Set.mem_Iic] at hτ
    have hdt : 0 < t - τ := by linarith
    have ha4 : 0 < 1 / (4 * (t - τ)) := by positivity
    have hgauss_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
        (2 * B₀ / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
          Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2)) := by
      refine Integrable.const_mul ?_ _
      have hrev : (fun y : EuclideanSpace ℝ (Fin n) ↦
          Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2)) =
          fun y : EuclideanSpace ℝ (Fin n) ↦
            Real.exp (-(1 / (4 * (t - τ))) * ‖y - x‖ ^ 2) := by
        ext y; rw [norm_sub_rev]
      rw [hrev]
      have hshift := (measurePreserving_sub_right volume x).integrable_comp_emb
        (Homeomorph.subRight x).measurableEmbedding
        (g := fun y : EuclideanSpace ℝ (Fin n) ↦
          Real.exp (-(1 / (4 * (t - τ))) * ‖y‖ ^ 2))
      have hpi := (PiLp.volume_preserving_toLp (Fin n)).integrable_comp_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurableEmbedding
        (g := fun y : EuclideanSpace ℝ (Fin n) ↦
          Real.exp (-(1 / (4 * (t - τ))) * ‖y‖ ^ 2))
      refine hshift.mpr (hpi.mp ?_)
      have hprod : ((fun y : EuclideanSpace ℝ (Fin n) ↦
          Real.exp (-(1 / (4 * (t - τ))) * ‖y‖ ^ 2)) ∘ WithLp.toLp 2) =
          fun z : Fin n → ℝ ↦ ∏ i : Fin n, Real.exp (-(1 / (4 * (t - τ))) * (z i) ^ 2) := by
        ext z; simp only [Function.comp_apply]; rw [EuclideanSpace.norm_sq_eq]
        simp only [Real.norm_eq_abs, sq_abs, Finset.mul_sum, Real.exp_sum]
      rw [hprod]
      exact Integrable.fintype_prod (fun (_ : Fin n) ↦ integrable_exp_neg_mul_sq ha4)
    have habs_y : |∫ y : EuclideanSpace ℝ (Fin n),
        (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ| ≤
        ∫ y : EuclideanSpace ℝ (Fin n),
          (2 * B₀ / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
            Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le hgauss_int ?_
      filter_upwards with y
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_pos (fractionalHeatKernel_pos n s x y (sub_pos.mp hdt))]
      have hnum : |φ x t - φ y τ| ≤ 2 * B₀ := by
        calc |φ x t - φ y τ| ≤ |Function.uncurry φ (x, t)| + |Function.uncurry φ (y, τ)| :=
              abs_sub _ _
          _ ≤ B₀ + B₀ := add_le_add (hB₀ (x, t)) (hB₀ (y, τ))
          _ = 2 * B₀ := by ring
      simp only [fractionalHeatKernel_def]
      have hexp : -‖x - y‖ ^ 2 / (4 * (t - τ)) = -(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2 := by ring
      rw [hexp]
      calc |φ x t - φ y τ| * (Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) /
              (t - τ) ^ ((n : ℝ) / 2 + 1 + s))
          ≤ (2 * B₀) * (Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) /
              (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) :=
            mul_le_mul_of_nonneg_right hnum (div_nonneg (Real.exp_pos _).le
              (Real.rpow_pos_of_pos hdt _).le)
        _ = (2 * B₀ / (t - τ) ^ ((n : ℝ) / 2 + 1 + s)) *
              Real.exp (-(1 / (4 * (t - τ))) * ‖x - y‖ ^ 2) := by ring
    rw [integral_const_mul, integral_gaussian_euclidean n ha4 x] at habs_y
    have hpi4 : Real.pi / (1 / (4 * (t - τ))) = (4 * Real.pi) * (t - τ) := by field_simp
    rw [hpi4, Real.mul_rpow (by positivity) hdt.le] at habs_y
    have hpow : (t - τ) ^ ((n : ℝ) / 2 + 1 + s) =
        (t - τ) ^ ((n : ℝ) / 2) * (t - τ) ^ (1 + s) := by
      rw [show (n : ℝ) / 2 + 1 + s = (n : ℝ) / 2 + (1 + s) by ring, Real.rpow_add hdt]
    rw [hpow] at habs_y
    rw [show (-1 - s : ℝ) = -(1 + s) by ring, Real.rpow_neg hdt.le]
    have hne1 : (t - τ) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
    have hne2 : (t - τ) ^ (1 + s) ≠ 0 := (Real.rpow_pos_of_pos hdt _).ne'
    calc |∫ y, (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ|
        ≤ (2 * B₀ / ((t - τ) ^ ((n : ℝ) / 2) * (t - τ) ^ (1 + s))) *
            ((4 * Real.pi) ^ ((n : ℝ) / 2) * (t - τ) ^ ((n : ℝ) / 2)) := habs_y
      _ = 2 * (4 * Real.pi) ^ ((n : ℝ) / 2) * B₀ * ((t - τ) ^ (1 + s))⁻¹ := by
          field_simp
  have hmp_sub : MeasurePreserving (fun τ : ℝ ↦ t - τ) volume volume :=
    Measure.measurePreserving_sub_left volume t
  set K₁ : ℝ := (4 * Real.pi) ^ ((n : ℝ) / 2) * B₁ + 8 * (8 * Real.pi) ^ ((n : ℝ) / 2) * B₂
  set K₀ : ℝ := 2 * (4 * Real.pi) ^ ((n : ℝ) / 2) * B₀
  have hint_near : IntegrableOn (fun τ : ℝ ↦ K₁ * (t - τ) ^ (-s)) (Set.Ioo (t - 1) t) := by
    have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (t - 1) t := by
      ext τ; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    rw [← hpre]
    exact (hmp_sub.integrableOn_comp_preimage (measurableEmbedding_subLeft t)).mpr
      (((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr (by linarith)).const_mul K₁)
  have hint_far : IntegrableOn (fun τ : ℝ ↦ K₀ * (t - τ) ^ (-1 - s)) (Set.Iic (t - 1)) := by
    have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ici (1 : ℝ) = Set.Iic (t - 1) := by
      ext τ; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    rw [← hpre]
    exact (hmp_sub.integrableOn_comp_preimage (measurableEmbedding_subLeft t)).mpr
      (((integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one).congr_set_ae
        Ioi_ae_eq_Ici.symm).const_mul K₀)
  have hmeas_t : AEStronglyMeasurable
      (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ) volume := by
    refine StronglyMeasurable.aestronglyMeasurable
      (StronglyMeasurable.integral_prod_right'
        (f := fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
          (φ x t - φ p.2 p.1) * fractionalHeatKernel n s x t p.2 p.1) ?_)
    refine Measurable.stronglyMeasurable ?_
    have hφ_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ φ p.2 p.1) :=
      hφ_diff.continuous.measurable.comp (measurable_snd.prodMk measurable_fst)
    have hkern_meas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        fractionalHeatKernel n s x t p.2 p.1) := by
      simp only [fractionalHeatKernel_def]
      refine Measurable.div ?_ ?_
      · exact Real.measurable_exp.comp
          ((((measurable_const.sub measurable_snd).norm.pow_const 2).neg).div
            (measurable_const.mul (measurable_const.sub measurable_fst)))
      · exact (measurable_const.sub measurable_fst).pow_const _
    exact (measurable_const.sub hφ_meas).mul hkern_meas
  have hdom_near : IntegrableOn
      (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ) (Set.Ioo (t - 1) t) := by
    refine hint_near.mono' hmeas_t.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with τ hτ
    simpa [Real.norm_eq_abs] using hspatial_near τ hτ
  have hdom_far : IntegrableOn
      (fun τ : ℝ ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ) (Set.Iic (t - 1)) := by
    refine hint_far.mono' hmeas_t.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with τ hτ
    simpa [Real.norm_eq_abs] using hspatial_far τ hτ
  have hsplit : Set.Iio t = Set.Iic (t - 1) ∪ Set.Ioo (t - 1) t := by
    ext τ; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Iic, Set.mem_Ioo]
    constructor
    · intro h
      by_cases h1 : τ ≤ t - 1
      · exact Or.inl h1
      · exact Or.inr ⟨by linarith, h⟩
    · rintro (h | ⟨_, h⟩) <;> linarith
  have hdisj : Disjoint (Set.Iic (t - 1)) (Set.Ioo (t - 1) t) := by
    rw [Set.disjoint_left]; intro τ h1 h2
    simp only [Set.mem_Iic, Set.mem_Ioo] at h1 h2
    linarith
  have hval_near : (∫ τ in Set.Ioo (t - 1) t, K₁ * (t - τ) ^ (-s)) = K₁ / (1 - s) := by
    have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (t - 1) t := by
      ext τ; simp only [Set.mem_preimage, Set.mem_Ioo]
      constructor <;> intro h <;> constructor <;> linarith
    rw [← hpre, hmp_sub.setIntegral_preimage_emb (measurableEmbedding_subLeft t)
      (fun u : ℝ ↦ K₁ * u ^ (-s)) (Set.Ioo (0 : ℝ) 1),
      integral_const_mul, setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith))]
    simp only [zero_rpow (by linarith : (-s : ℝ) + 1 ≠ 0), one_rpow, sub_zero]
    rw [show (-s : ℝ) + 1 = 1 - s by ring]; ring
  have hval_far : (∫ τ in Set.Iic (t - 1), K₀ * (t - τ) ^ (-1 - s)) = K₀ / s := by
    have hpre : (fun τ : ℝ ↦ t - τ) ⁻¹' Set.Ici (1 : ℝ) = Set.Iic (t - 1) := by
      ext τ; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_Iic]
      constructor <;> intro h <;> linarith
    rw [← hpre, hmp_sub.setIntegral_preimage_emb (measurableEmbedding_subLeft t)
      (fun u : ℝ ↦ K₀ * u ^ (-1 - s)) (Set.Ici (1 : ℝ)),
      integral_const_mul, MeasureTheory.integral_Ici_eq_integral_Ioi,
      integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
    simp only [one_rpow, show (-1 - s : ℝ) + 1 = -s by ring]
    field_simp
  calc |∫ τ in Set.Iio t, ∫ y : EuclideanSpace ℝ (Fin n),
          (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ|
      ≤ ∫ τ in Set.Iio t, |∫ y : EuclideanSpace ℝ (Fin n),
          (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ| :=
        abs_integral_le_integral_abs
    _ = (∫ τ in Set.Iic (t - 1), |∫ y : EuclideanSpace ℝ (Fin n),
          (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ|) +
        (∫ τ in Set.Ioo (t - 1) t, |∫ y : EuclideanSpace ℝ (Fin n),
          (φ x t - φ y τ) * fractionalHeatKernel n s x t y τ|) := by
        rw [hsplit, setIntegral_union hdisj measurableSet_Ioo hdom_far.abs hdom_near.abs]
    _ ≤ (∫ τ in Set.Iic (t - 1), K₀ * (t - τ) ^ (-1 - s)) +
        (∫ τ in Set.Ioo (t - 1) t, K₁ * (t - τ) ^ (-s)) :=
        add_le_add
          (setIntegral_mono_on hdom_far.abs hint_far measurableSet_Iic hspatial_far)
          (setIntegral_mono_on hdom_near.abs hint_near measurableSet_Ioo hspatial_near)
    _ = K₀ / s + K₁ / (1 - s) := by rw [hval_far, hval_near]
    _ = (4 * Real.pi) ^ ((n : ℝ) / 2) * (B₁ / (1 - s) + 2 * B₀ / s) +
          8 * (8 * Real.pi) ^ ((n : ℝ) / 2) * B₂ / (1 - s) := by
        simp only [K₀, K₁]; ring

/-- **Lemma 2.2**: for any compactly supported smooth parabolic cutoff profile
$\phi : \mathbb{R}^n \times \mathbb{R} \to \mathbb{R}$, its parabolic rescaling
$\phi_r(x,t) = \phi((x - x^0)/r, (t - t_0)/r^2)$ ($r > 0$) satisfies
$|(\partial_t - \Delta)^s \phi_r(x,t)| \le C / r^{2s}$ uniformly on
$\mathbb{R}^n \times \mathbb{R}$. -/
theorem lemma_2_2_fractionalHeat_cutoff_bound {n : ℕ} {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hφ_diff : ContDiff ℝ 2 (Function.uncurry φ))
    (hφ_supp : HasCompactSupport (Function.uncurry φ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ r : ℝ), 0 < r →
      ∀ (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
        |fractionalHeatOp n s (fun y τ ↦ φ (r⁻¹ • (y - x₀)) ((τ - t₀) / r ^ 2)) x t| ≤
          C / r ^ (2 * s) := by
  obtain ⟨C, hC0, hC⟩ := abs_fractionalHeatOp_le_of_contDiff hs0 hs1 hφ_diff hφ_supp
  refine ⟨C, hC0, fun x₀ t₀ r hr x t ↦ ?_⟩
  rw [fractionalHeatOp_rescale hr, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _),
    show (-2 * s : ℝ) = -(2 * s) by ring, Real.rpow_neg hr.le, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (hC (r⁻¹ • (x - x₀)) ((t - t₀) / r ^ 2))
    (Real.rpow_nonneg hr.le _)

end Papers.arxiv_2306_11554
