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
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2307_01361.Merging

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Symmetric Quadruple Inequality in Inner Product Spaces

This module formalizes the symmetric quadruple inequality in real inner product spaces and the
log-cosh benchmark loss from Christof Schötz, *Quadruple Inequalities: Between Cauchy--Schwarz and
Triangle* (`arXiv:2307.01361`).

Given any real inner product space `V` and any transformation `τ` satisfying
`IsZeroConvexConcaveDeriv τ` ($\tau \in \mathcal{S}_0$), the alternating sum of transformed
side lengths of any four points `y, z, q, p : V` is bounded above by the sum of the transformed
diagonals:
$$\tau(d(y, q)) - \tau(d(y, p)) - \tau(d(z, q)) + \tau(d(z, p)) \le
  \tau(d(q, p)) + \tau(d(y, z)).$$
Following the Enflo-style geometric argument in the source appendix, we establish the quadratic
sum bound on four points, deduce the midpoint parallelogram inequality via the concavity of
$\tau_{\sqrt{}}(x) = \tau(\sqrt{x})$ and the six-point submajorization inequality, and extend from
parallelograms to arbitrary quadrilaterals by convex vector redistribution.

## Main declarations

* Quadratic sum, midpoint parallelogram, and vector redistribution bounds:
  `dist_sq_sub_dist_sq_sub_dist_sq_add_dist_sq_le_add_sq`,
  `IsZeroConvexConcaveDeriv.add_apply_norm_le_two_mul_half`,
  `IsZeroConvexConcaveDeriv.add_apply_norm_le_two_mul_half_smul`,
  `IsConvexConcaveDeriv.two_mul_apply_norm_div_two_le`,
  `IsConvexConcaveDeriv.two_mul_apply_norm_half_smul_le`.
* Symmetric inner-product quadruple inequality:
  `IsZeroConvexConcaveDeriv.norm_sub_quadruple_le_add`,
  `quadruple_le_add_of_innerProductSpace`.
* Log-cosh benchmark and Euclidean non-collinear witness:
  `isZeroSmoothConvexConcaveDeriv_log_cosh`,
  `exists_noncollinear_huberLoss_quadruple_pos_and_le`.

## Source correspondence

* `\label{thm:ipsymm}` (`intro.tex:109–119`, `proofsymm.tex:63–67`):
  `quadruple_le_add_of_innerProductSpace`,
  `IsZeroConvexConcaveDeriv.norm_sub_quadruple_le_add`.
* `\eqref{eq:proofsymm:symm2}` (`proofsymm.tex:6–12`):
  `dist_sq_sub_dist_sq_sub_dist_sq_add_dist_sq_le_add_sq`.
* Midpoint parallelogram and vector redistribution bounds (`proofsymm.tex:14–34`):
  `IsZeroConvexConcaveDeriv.add_apply_norm_le_two_mul_half`,
  `IsZeroConvexConcaveDeriv.add_apply_norm_le_two_mul_half_smul`,
  `IsConvexConcaveDeriv.two_mul_apply_norm_div_two_le`,
  `IsConvexConcaveDeriv.two_mul_apply_norm_half_smul_le`.
* Log-cosh benchmark (`intro.tex:239`):
  `isZeroSmoothConvexConcaveDeriv_log_cosh`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_01361

open Filter Set
open scoped Topology RealInnerProductSpace

/-- In any real inner product space, the alternating sum of squared distances among four points
satisfies $d(y, q)^2 - d(y, p)^2 - d(z, q)^2 + d(z, p)^2 \le d(q, p)^2 + d(y, z)^2$. -/
theorem dist_sq_sub_dist_sq_sub_dist_sq_add_dist_sq_le_add_sq {V : Type*}
    [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] (y z q p : V) :
    dist y q ^ 2 - dist y p ^ 2 - dist z q ^ 2 + dist z p ^ 2 ≤
      dist q p ^ 2 + dist y z ^ 2 := by
  simp only [dist_eq_norm]
  have hid : ‖y - q‖ ^ 2 - ‖y - p‖ ^ 2 - ‖z - q‖ ^ 2 + ‖z - p‖ ^ 2 =
      2 * ⟪y - z, p - q⟫ := by
    simp only [norm_sub_sq_real, inner_sub_left, inner_sub_right]
    ring
  have hcs : ⟪y - z, p - q⟫ ≤ ‖y - z‖ * ‖p - q‖ := real_inner_le_norm (y - z) (p - q)
  rw [hid, norm_sub_rev q p]
  nlinarith [sq_nonneg (‖p - q‖ - ‖y - z‖)]

private lemma norm_half_smul {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V] (w : V) :
    ‖(1 / 2 : ℝ) • w‖ = ‖w‖ / 2 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), one_div_mul_eq_div]

private lemma half_norm_sq_le_max_sq {V : Type*} [SeminormedAddCommGroup V] {w u v : V}
    (hw : ‖w‖ ≤ ‖u‖ + ‖v‖) :
    (‖w‖ / 2) ^ 2 ≤ max (‖u‖ ^ 2) (‖v‖ ^ 2) := by
  rcases le_total ‖u‖ ‖v‖ with huv | hvu
  · have hle : ‖w‖ / 2 ≤ ‖v‖ := by linarith
    exact (pow_le_pow_left₀ (div_nonneg (norm_nonneg w) zero_le_two) hle 2).trans
      (le_max_right (‖u‖ ^ 2) (‖v‖ ^ 2))
  · have hle : ‖w‖ / 2 ≤ ‖u‖ := by linarith
    exact (pow_le_pow_left₀ (div_nonneg (norm_nonneg w) zero_le_two) hle 2).trans
      (le_max_left (‖u‖ ^ 2) (‖v‖ ^ 2))

/-- Midpoint parallelogram inequality in a real inner product space: for $\tau \in \mathcal{S}_0$
and $u, v \in V$,
$\tau(\|u\|) + \tau(\|v\|) \le 2 \tau(\|u - v\| / 2) + 2 \tau(\|u + v\| / 2)$. -/
theorem IsZeroConvexConcaveDeriv.add_apply_norm_le_two_mul_half {V : Type*}
    [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) (u v : V) :
    τ ‖u‖ + τ ‖v‖ ≤ 2 * τ (‖u - v‖ / 2) + 2 * τ (‖u + v‖ / 2) := by
  have hf0 : 0 ≤ sqrtComp τ 0 := by rw [sqrtComp_zero, hτ.map_zero]
  have hmax : max (max ((‖u - v‖ / 2) ^ 2) ((‖u - v‖ / 2) ^ 2))
      (max ((‖u + v‖ / 2) ^ 2) ((‖u + v‖ / 2) ^ 2)) ≤ max (‖u‖ ^ 2) (‖v‖ ^ 2) := by
    rw [max_self, max_self]
    exact max_le (half_norm_sq_le_max_sq (norm_sub_le u v))
      (half_norm_sq_le_max_sq (norm_add_le u v))
  have hsum : ‖u‖ ^ 2 + ‖v‖ ^ 2 ≤
      (‖u - v‖ / 2) ^ 2 + (‖u - v‖ / 2) ^ 2 + (‖u + v‖ / 2) ^ 2 + (‖u + v‖ / 2) ^ 2 := by
    have hpar := parallelogram_law_with_norm ℝ u v
    linarith [show (‖u - v‖ / 2) ^ 2 + (‖u - v‖ / 2) ^ 2 +
        (‖u + v‖ / 2) ^ 2 + (‖u + v‖ / 2) ^ 2 - (‖u‖ ^ 2 + ‖v‖ ^ 2) =
      (‖u + v‖ * ‖u + v‖ + ‖u - v‖ * ‖u - v‖ - 2 * (‖u‖ * ‖u‖ + ‖v‖ * ‖v‖)) / 2 by ring]
  have h6 := add_apply_le_four_add_apply_of_concaveOn hf0 hτ.monotoneOn_sqrtComp
    hτ.concaveOn_sqrtComp (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _) (sq_nonneg _) hmax hsum
  rw [sqrtComp_sq_of_nonneg τ (norm_nonneg u), sqrtComp_sq_of_nonneg τ (norm_nonneg v),
    sqrtComp_sq_of_nonneg τ (div_nonneg (norm_nonneg (u - v)) zero_le_two),
    sqrtComp_sq_of_nonneg τ (div_nonneg (norm_nonneg (u + v)) zero_le_two)] at h6
  linarith

/-- Scalar-multiplied form of the midpoint parallelogram inequality in a real inner product space:
for $\tau \in \mathcal{S}_0$ and $u, v \in V$,
$\tau(\|u\|) + \tau(\|v\|) \le
  2 \tau(\|\frac{1}{2} (u - v)\|) + 2 \tau(\|\frac{1}{2} (u + v)\|)$. -/
theorem IsZeroConvexConcaveDeriv.add_apply_norm_le_two_mul_half_smul {V : Type*}
    [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) (u v : V) :
    τ ‖u‖ + τ ‖v‖ ≤
      2 * τ ‖(1 / 2 : ℝ) • (u - v)‖ + 2 * τ ‖(1 / 2 : ℝ) • (u + v)‖ := by
  rw [norm_half_smul, norm_half_smul]
  exact hτ.add_apply_norm_le_two_mul_half u v

/-- Vector redistribution bound in a seminormed group: for $\tau \in \mathcal{S}$ and $w, x \in V$,
$2 \tau(\|w\| / 2) \le \tau(\|x\|) + \tau(\|w - x\|)$. -/
theorem IsConvexConcaveDeriv.two_mul_apply_norm_div_two_le {V : Type*}
    [SeminormedAddCommGroup V] {τ : ℝ → ℝ} (hτ : IsConvexConcaveDeriv τ) (w x : V) :
    2 * τ (‖w‖ / 2) ≤ τ ‖x‖ + τ ‖w - x‖ := by
  have htri : ‖w‖ ≤ ‖x‖ + ‖w - x‖ := by
    simpa only [add_sub_cancel] using norm_add_le x (w - x)
  have hmono : τ (‖w‖ / 2) ≤ τ ((‖x‖ + ‖w - x‖) / 2) :=
    hτ.monotoneOn (div_nonneg (norm_nonneg w) zero_le_two)
      (div_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg (w - x))) zero_le_two)
      (by linarith)
  have hconv := hτ.convexOn.2 (norm_nonneg x) (norm_nonneg (w - x))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have hmid : 1 / 2 * ‖x‖ + 1 / 2 * ‖w - x‖ = (‖x‖ + ‖w - x‖) / 2 := by ring
  rw [hmid] at hconv
  linarith

/-- Scalar-multiplied vector redistribution bound in a real seminormed space: for
$\tau \in \mathcal{S}$ and $w, x \in V$,
$2 \tau(\|\frac{1}{2} w\|) \le \tau(\|x\|) + \tau(\|w - x\|)$. -/
theorem IsConvexConcaveDeriv.two_mul_apply_norm_half_smul_le {V : Type*}
    [SeminormedAddCommGroup V] [NormedSpace ℝ V] {τ : ℝ → ℝ}
    (hτ : IsConvexConcaveDeriv τ) (w x : V) :
    2 * τ ‖(1 / 2 : ℝ) • w‖ ≤ τ ‖x‖ + τ ‖w - x‖ := by
  rw [norm_half_smul]
  exact hτ.two_mul_apply_norm_div_two_le w x

/-- Symmetric quadruple inequality in norm-difference form on a real inner product space: for
$\tau \in \mathcal{S}_0$ and $y, z, q, p \in V$,
$\tau(\|y - q\|) - \tau(\|y - p\|) - \tau(\|z - q\|) + \tau(\|z - p\|) \le
  \tau(\|q - p\|) + \tau(\|y - z\|)$. -/
theorem IsZeroConvexConcaveDeriv.norm_sub_quadruple_le_add {V : Type*}
    [SeminormedAddCommGroup V] [InnerProductSpace ℝ V] {τ : ℝ → ℝ}
    (hτ : IsZeroConvexConcaveDeriv τ) (y z q p : V) :
    τ ‖y - q‖ - τ ‖y - p‖ - τ ‖z - q‖ + τ ‖z - p‖ ≤ τ ‖q - p‖ + τ ‖y - z‖ := by
  let u : V := q - y
  let v : V := z - p
  have hpar := hτ.add_apply_norm_le_two_mul_half u v
  have hr1 := hτ.isConvexConcaveDeriv.two_mul_apply_norm_div_two_le (u - v) (q - z)
  have hr2 := hτ.isConvexConcaveDeriv.two_mul_apply_norm_div_two_le (u + v) (q - p)
  have hu : ‖u‖ = ‖y - q‖ := norm_sub_rev q y
  have hqz : ‖q - z‖ = ‖z - q‖ := norm_sub_rev q z
  have huv1 : ‖u - v - (q - z)‖ = ‖y - p‖ := by
    have heq : u - v - (q - z) = p - y := by dsimp [u, v]; abel
    rw [heq, norm_sub_rev]
  have huv2 : ‖u + v - (q - p)‖ = ‖y - z‖ := by
    have heq : u + v - (q - p) = z - y := by dsimp [u, v]; abel
    rw [heq, norm_sub_rev]
  rw [hu] at hpar
  rw [hqz, huv1] at hr1
  rw [huv2] at hr2
  linarith

/-- The log-cosh loss $x \mapsto \log(\cosh(x))$ belongs to $\mathcal{S}_0^\infty$. -/
theorem isZeroSmoothConvexConcaveDeriv_log_cosh :
    IsZeroSmoothConvexConcaveDeriv ⊤ (fun x : ℝ ↦ Real.log (Real.cosh x)) := by
  let f : ℝ → ℝ := fun x ↦ Real.log (Real.cosh x)
  have hsmooth : ContDiff ℝ ⊤ f :=
    Real.contDiff_cosh.log fun x ↦ (Real.cosh_pos x).ne'
  have hhd1 : ∀ x : ℝ, HasDerivAt f (Real.sinh x / Real.cosh x) x :=
    fun x ↦ (Real.hasDerivAt_cosh x).log (Real.cosh_pos x).ne'
  have hderiv1 : deriv f = fun x : ℝ ↦ Real.sinh x / Real.cosh x :=
    funext fun x ↦ (hhd1 x).deriv
  have hhd2 : ∀ x : ℝ,
      HasDerivAt (fun z : ℝ ↦ Real.sinh z / Real.cosh z) (1 / Real.cosh x ^ 2) x := by
    intro x
    refine ((Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x)
      (Real.cosh_pos x).ne').congr_deriv ?_
    have hid := Real.cosh_sq_sub_sinh_sq x
    congr 1
    linarith [sq (Real.cosh x), sq (Real.sinh x)]
  have hdiff : Differentiable ℝ f := fun x ↦ (hhd1 x).differentiableAt
  have hmono : MonotoneOn f (Set.Ici 0) :=
    fun x (hx : 0 ≤ x) y (hy : 0 ≤ y) hxy ↦
      Real.log_le_log (Real.cosh_pos x) (Real.cosh_strictMonoOn.monotoneOn hx hy hxy)
  have hmono_d : Monotone (fun x : ℝ ↦ Real.sinh x / Real.cosh x) :=
    monotone_of_hasDerivAt_nonneg hhd2 fun x ↦ by positivity
  have hconv : ConvexOn ℝ (Set.Ici 0) f :=
    (Monotone.convexOn_univ_of_deriv hdiff (by rw [hderiv1]; exact hmono_d)).subset
      (subset_univ _) (convex_Ici 0)
  have hconc_d : ConcaveOn ℝ (Set.Ioi 0) (deriv f) := by
    rw [hderiv1]
    let g : ℝ → ℝ := fun x ↦ Real.sinh x / Real.cosh x
    have hg_diff : Differentiable ℝ g := fun x ↦ (hhd2 x).differentiableAt
    have hmono_neg_d : MonotoneOn (deriv (-g)) (interior (Set.Ioi 0)) := by
      rw [interior_Ioi]
      intro x (hx : 0 < x) y (hy : 0 < y) hxy
      rw [deriv.neg, deriv.neg, (hhd2 x).deriv, (hhd2 y).deriv]
      refine neg_le_neg (one_div_le_one_div_of_le (by positivity) ?_)
      exact pow_le_pow_left₀ (Real.cosh_pos x).le
        (Real.cosh_strictMonoOn.monotoneOn hx.le hy.le hxy) 2
    have hconv_neg : ConvexOn ℝ (Set.Ioi 0) (-g) :=
      hmono_neg_d.convexOn_of_deriv (convex_Ioi 0) hg_diff.neg.continuous.continuousOn
        hg_diff.neg.differentiableOn
    exact neg_convexOn_iff.mp hconv_neg
  rw [isZeroSmoothConvexConcaveDeriv_iff, isZeroConvexConcaveDeriv_iff, isConvexConcaveDeriv_iff]
  exact ⟨⟨⟨hmono, hconv, hdiff.differentiableOn, hconc_d⟩, by simp⟩,
    (hsmooth.of_le le_top).contDiffOn⟩

/-- Symmetric quadruple inequality in metric-distance form on a real inner product space: for
$\tau \in \mathcal{S}_0$ and $y, z, q, p \in V$,
$\tau(d(y, q)) - \tau(d(y, p)) - \tau(d(z, q)) + \tau(d(z, p)) \le
  \tau(d(q, p)) + \tau(d(y, z))$. -/
theorem quadruple_le_add_of_innerProductSpace {V : Type*} [SeminormedAddCommGroup V]
    [InnerProductSpace ℝ V] {τ : ℝ → ℝ} (hτ : IsZeroConvexConcaveDeriv τ)
    (y z q p : V) :
    τ (dist y q) - τ (dist y p) - τ (dist z q) + τ (dist z p) ≤
      τ (dist q p) + τ (dist y z) := by
  simp only [dist_eq_norm]
  exact hτ.norm_sub_quadruple_le_add y z q p

private lemma dist_fin2_eq (a₁ a₂ b₁ b₂ : ℝ) :
    dist (!₂[a₁, a₂] : EuclideanSpace ℝ (Fin 2)) !₂[b₁, b₂] =
      Real.sqrt ((a₁ - b₁) ^ 2 + (a₂ - b₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Concrete non-collinear configuration in the Euclidean plane $\mathbb{R}^2$ witnessing
`quadruple_le_add_of_innerProductSpace` for `huberLoss 1` with strictly positive
left-hand side and side lengths spanning both the quadratic and linear regimes of the Huber
loss. -/
theorem exists_noncollinear_huberLoss_quadruple_pos_and_le :
    ∃ y z q p : EuclideanSpace ℝ (Fin 2),
      ¬ Collinear ℝ ({y, z, q, p} : Set (EuclideanSpace ℝ (Fin 2))) ∧
      0 < huberLoss 1 (dist y q) - huberLoss 1 (dist y p) -
            huberLoss 1 (dist z q) + huberLoss 1 (dist z p) ∧
      huberLoss 1 (dist y q) - huberLoss 1 (dist y p) -
          huberLoss 1 (dist z q) + huberLoss 1 (dist z p) ≤
        huberLoss 1 (dist q p) + huberLoss 1 (dist y z) := by
  let y : EuclideanSpace ℝ (Fin 2) := !₂[0, 0]
  let z : EuclideanSpace ℝ (Fin 2) := !₂[6 / 5, 3 / 4]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[6 / 5, 0]
  let p : EuclideanSpace ℝ (Fin 2) := !₂[0, 1 / 4]
  refine ⟨y, z, q, p, ?_, ?_, ?_⟩
  · intro hcol
    rw [collinear_iff_of_mem (show y ∈ ({y, z, q, p} : Set (EuclideanSpace ℝ (Fin 2))) by simp)]
      at hcol
    obtain ⟨v, hv⟩ := hcol
    obtain ⟨r₁, hr₁⟩ := hv q (by simp)
    obtain ⟨r₂, hr₂⟩ := hv p (by simp)
    have hq0 : (6 / 5 : ℝ) = r₁ * v 0 := by
      simpa [y, q] using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) hr₁
    have hq1 : (0 : ℝ) = r₁ * v 1 := by
      simpa [y, q] using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hr₁
    have hp1 : (1 / 4 : ℝ) = r₂ * v 1 := by
      simpa [y, p] using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) hr₂
    have hr₁_ne : r₁ ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hq0; norm_num at hq0
    have hv1 : v 1 = 0 := (mul_eq_zero.mp hq1.symm).resolve_left hr₁_ne
    rw [hv1, mul_zero] at hp1
    norm_num at hp1
  · have hdyq : dist y q = 6 / 5 := by
      rw [dist_fin2_eq, show ((0 : ℝ) - 6 / 5) ^ 2 + (0 - 0) ^ 2 = (6 / 5) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hdyp : dist y p = 1 / 4 := by
      rw [dist_fin2_eq, show ((0 : ℝ) - 0) ^ 2 + (0 - 1 / 4) ^ 2 = (1 / 4) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hdzq : dist z q = 3 / 4 := by
      rw [dist_fin2_eq, show ((6 / 5 : ℝ) - 6 / 5) ^ 2 + (3 / 4 - 0) ^ 2 = (3 / 4) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have hdzp : dist z p = 13 / 10 := by
      rw [dist_fin2_eq,
        show ((6 / 5 : ℝ) - 0) ^ 2 + (3 / 4 - 1 / 4) ^ 2 = (13 / 10) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [hdyq, hdyp, hdzq, hdzp,
      huberLoss_of_gt (by norm_num : (1 : ℝ) < 6 / 5),
      huberLoss_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1),
      huberLoss_of_le (by norm_num : (3 / 4 : ℝ) ≤ 1),
      huberLoss_of_gt (by norm_num : (1 : ℝ) < 13 / 10)]
    norm_num
  · exact quadruple_le_add_of_innerProductSpace
      (isZeroSmoothConvexConcaveDeriv_huberLoss zero_lt_one).isZeroConvexConcaveDeriv
      y z q p

end Papers.arxiv_2307_01361
