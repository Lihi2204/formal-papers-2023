module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Celentano, Alba Lia Masiello,
   Gloria Paoli, "A remark on solutions to semilinear equations with Robin boundary conditions",
   arXiv:2304.00806, https://arxiv.org/abs/2304.00806. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.MovingPlanes.Reflection
public import Papers.arxiv_2304_00806.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Symmetry Breaking for Semilinear Robin Problems on Balls

This module formalizes Section 3 (`\label{main}`, Figure `\ref{fig}`, Corollary `\ref{cor1}`,
and Remark `\ref{rem1d}`) of Celentano, Masiello, and Paoli (`arXiv:2304.00806`), proving that
for `R > 0`, `β > 0`, and any nonzero offset `x₀ ∈ Metric.ball 0 R`, the explicit function
`counterexampleFn n R β x₀ x = (‖x - x₀‖² + R² - ‖x₀‖²)^(-β R)` is smooth and strictly positive,
solves the semilinear Robin problem `-Δ φ = f(φ)` in `Metric.ball 0 R` with
`∂φ/∂ν + β φ = 0` on `Metric.sphere 0 R` for the locally Lipschitz nonlinearity
`f := counterexampleRHS n R β x₀`, and fails to be radially symmetric around `0` whenever `n ≥ 2`.

We also establish the superharmonic regime (`Δ φ ≤ 0`, `0 ≤ f(φ)`) under the dimension-dependent
upper bounds on `β` for `n = 2` and `n ≥ 3`, construct an explicit superharmonic non-radial Robin
solution in every dimension `n ≥ 2`, and verify in dimension `n = 1` that `f ∘ φ₁D` changes sign
on `(-R, R)` so the nonnegativity hypothesis of the one-dimensional symmetry theorem cannot be
dropped.

## Main declarations

* `Papers.arxiv_2304_00806.counterexampleAlphaSq_pos`: positivity of `R² - ‖x₀‖²` for
  `x₀ ∈ Metric.ball 0 R`.
* `Papers.arxiv_2304_00806.counterexampleFn_pos`: global strict positivity of `counterexampleFn`.
* `Papers.arxiv_2304_00806.contDiff_counterexampleFn`: analytic regularity `ContDiff ℝ ⊤` of
  `counterexampleFn`.
* `Papers.arxiv_2304_00806.locallyLipschitz_counterexampleRHS` and
  `Papers.arxiv_2304_00806.isGNNNonlinearity_counterexampleRHS`: `C¹` / local Lipschitz
  regularity and Gidas–Ni–Nirenberg decomposition of `counterexampleRHS`.
* `Papers.arxiv_2304_00806.sphere_inner_sub_eq`: boundary law-of-cosines identity
  `2 ⟪x - x₀, x⟫_ℝ = ‖x - x₀‖² + R² - ‖x₀‖²` on `Metric.sphere 0 R`.
* `Papers.arxiv_2304_00806.counterexampleFn_robin_bc`,
  `Papers.arxiv_2304_00806.counterexampleFn_laplacian_pde`, and
  `Papers.arxiv_2304_00806.counterexampleFn_isSemilinearRobinBallSol`: Robin boundary condition
  and interior semilinear PDE `-Δ φ = f(φ)` for `counterexampleFn`.
* `Papers.arxiv_2304_00806.counterexampleFn_not_isRadialAround`: failure of radial symmetry
  around `0` on `Metric.ball 0 R` when `x₀ ≠ 0`.
* `Papers.arxiv_2304_00806.counterexample_symmetry_breaking` and
  `Papers.arxiv_2304_00806.exists_nonradial_robin_solution`: Theorem 3.1.
* `Papers.arxiv_2304_00806.superharmonic_robin_of_bounds` and
  `Papers.arxiv_2304_00806.superharmonic_robin_not_radial`: Corollary 3.2.
* `Papers.arxiv_2304_00806.one_dim_counterexample_sign_changing`: Remark 3.3.

## Source correspondence

* `main.tex`, Section 3:
  * Theorem 3.1 and Figure `\ref{fig}`: `sphere_inner_sub_eq`,
    `counterexampleFn_robin_bc`, `counterexampleFn_laplacian_pde`,
    `counterexampleFn_isSemilinearRobinBallSol`, `counterexampleFn_not_isRadialAround`,
    `counterexample_symmetry_breaking`, `exists_nonradial_robin_solution`.
  * Corollary 3.2: `superharmonic_robin_of_bounds`,
    `superharmonic_robin_not_radial`.
  * Remark 3.3: `one_dim_counterexample_sign_changing`.

## Formalization Notes

None in Section 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_00806

open Filter Gradient InnerProductSpace Laplacian Metric PaperLib Set TauCeti Topology
open scoped ContDiff

section BasicProperties

/-- For `x₀ ∈ Metric.ball 0 R`, the squared parameter `α² = R² - ‖x₀‖²` is strictly positive. -/
theorem counterexampleAlphaSq_pos {n : ℕ} {R : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ Metric.ball 0 R) :
    0 < counterexampleAlphaSq n R x₀ := by
  rw [counterexampleAlphaSq_def]
  rw [Metric.mem_ball, dist_zero_right] at hx₀
  have hnn : 0 ≤ ‖x₀‖ := norm_nonneg x₀
  nlinarith

/-- For `x₀ ∈ Metric.ball 0 R`, `counterexampleFn n R β x₀` is strictly positive everywhere on
`EuclideanSpace ℝ (Fin n)`. -/
theorem counterexampleFn_pos {n : ℕ} {R β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ Metric.ball 0 R) :
    ∀ x, 0 < counterexampleFn n R β x₀ x := by
  intro x
  rw [counterexampleFn_def]
  have hα : 0 < counterexampleAlphaSq n R x₀ := counterexampleAlphaSq_pos hx₀
  have hpos : 0 < ‖x - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀ := by positivity
  exact Real.rpow_pos_of_pos hpos _

/-- For `x₀ ∈ Metric.ball 0 R`, `counterexampleFn n R β x₀` is `ContDiff ℝ ⊤` on all of
`EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_counterexampleFn {n : ℕ} {R β : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ Metric.ball 0 R) :
    ContDiff ℝ ⊤ (counterexampleFn n R β x₀) := by
  have hα : 0 < counterexampleAlphaSq n R x₀ := counterexampleAlphaSq_pos hx₀
  have hq : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖x - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀) :=
    ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).add contDiff_const
  have hne : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖x - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀ ≠ 0 := fun x ↦ by positivity
  have hpow : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin n) ↦
      (‖x - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀) ^ (-(β * R))) :=
    hq.rpow_const_of_ne hne
  have heq : counterexampleFn n R β x₀ = fun x ↦
      (‖x - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀) ^ (-(β * R)) :=
    funext (counterexampleFn_def n R β x₀)
  rw [heq]
  exact hpow

private lemma contDiff_one_max_zero_rpow {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun t : ℝ ↦ (max t 0) ^ p) := by
  let g : ℝ → ℝ := fun t ↦ (max t 0) ^ p
  let g' : ℝ → ℝ := fun t ↦ if t ≤ 0 then 0 else p * t ^ (p - 1)
  have hp0 : p ≠ 0 := by linarith
  have hp1 : 0 ≤ p - 1 := by linarith
  have hg'_eq : g' = fun t ↦ p * (max t 0) ^ (p - 1) := by
    ext t
    by_cases ht : t ≤ 0
    · simp [g', ht, Real.zero_rpow (by linarith : p - 1 ≠ 0)]
    · simp [g', ht, max_eq_left (lt_of_not_ge ht).le]
  have hg_cont : Continuous g :=
    (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr (by linarith)
  have hg'_cont : Continuous g' := by
    rw [hg'_eq]
    exact continuous_const.mul
      ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hp1)
  have hderiv_ne : ∀ y : ℝ, y ≠ 0 → HasDerivAt g (g' y) y := by
    intro y hy
    rcases lt_or_gt_of_ne hy with hy_neg | hy_pos
    · have hev : g =ᶠ[𝓝 y] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hy_neg] with t ht
        simp [g, max_eq_right ht.le, Real.zero_rpow hp0]
      have h0 : HasDerivAt g 0 y := (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq hev
      simpa [g', hy_neg.le] using h0
    · have hev : g =ᶠ[𝓝 y] fun t : ℝ ↦ t ^ p := by
        filter_upwards [Ioi_mem_nhds hy_pos] with t ht
        simp [g, max_eq_left ht.le]
      have hd : HasDerivAt g (p * y ^ (p - 1)) y :=
        (Real.hasDerivAt_rpow_const (Or.inl hy_pos.ne')).congr_of_eventuallyEq hev
      simpa [g', not_le.mpr hy_pos] using hd
  have hderiv : ∀ t : ℝ, HasDerivAt g (g' t) t :=
    hasDerivAt_of_hasDerivAt_of_ne' hderiv_ne hg_cont.continuousAt hg'_cont.continuousAt
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hderiv t).differentiableAt, ?_⟩
  have hdeq : deriv g = g' := funext fun t ↦ (hderiv t).deriv
  rw [hdeq]
  exact hg'_cont

/-- For `R > 0` and `β > 0`, `counterexampleRHS n R β x₀` is `C¹` and therefore locally
Lipschitz on `ℝ`. -/
theorem locallyLipschitz_counterexampleRHS {n : ℕ} {R β : ℝ} (hR : 0 < R) (hβ : 0 < β)
    {x₀ : EuclideanSpace ℝ (Fin n)} :
    LocallyLipschitz (counterexampleRHS n R β x₀) := by
  have hp₁ : 1 < 1 + 1 / (β * R) := by
    have : 0 < 1 / (β * R) := by positivity
    linarith
  have hp₂ : 1 < 1 + 2 / (β * R) := by
    have : 0 < 2 / (β * R) := by positivity
    linarith
  have h1 : ContDiff ℝ 1 (fun t : ℝ ↦ (max t 0) ^ (1 + 1 / (β * R))) :=
    contDiff_one_max_zero_rpow hp₁
  have h2 : ContDiff ℝ 1 (fun t : ℝ ↦ (max t 0) ^ (1 + 2 / (β * R))) :=
    contDiff_one_max_zero_rpow hp₂
  have hc : ContDiff ℝ 1 (fun t : ℝ ↦
      (counterexampleC1 R β * counterexampleC2 n R β) * (max t 0) ^ (1 + 1 / (β * R)) +
        (counterexampleC1 R β * counterexampleC3 n R β x₀) * (max t 0) ^ (1 + 2 / (β * R))) :=
    (contDiff_const.mul h1).add (contDiff_const.mul h2)
  have heq : counterexampleRHS n R β x₀ = fun t : ℝ ↦
      (counterexampleC1 R β * counterexampleC2 n R β) * (max t 0) ^ (1 + 1 / (β * R)) +
        (counterexampleC1 R β * counterexampleC3 n R β x₀) * (max t 0) ^ (1 + 2 / (β * R)) := by
    ext t
    by_cases ht : t ≤ 0
    · rw [counterexampleRHS_of_nonpos ht, max_eq_right ht,
        Real.zero_rpow (by linarith : 1 + 1 / (β * R) ≠ 0),
        Real.zero_rpow (by linarith : 1 + 2 / (β * R) ≠ 0)]
      ring
    · have ht_pos : 0 < t := lt_of_not_ge ht
      rw [counterexampleRHS_of_pos ht_pos]
      simp only [max_eq_left ht_pos.le]
      rw [Real.rpow_add ht_pos, Real.rpow_add ht_pos, Real.rpow_one]
      ring
  rw [heq]
  exact hc.locallyLipschitz

/-- For `R > 0` and `β > 0`, `counterexampleRHS n R β x₀` satisfies the Gidas–Ni–Nirenberg
structural nonlinearity condition `IsGNNNonlinearity`. -/
theorem isGNNNonlinearity_counterexampleRHS {n : ℕ} {R β : ℝ} (hR : 0 < R) (hβ : 0 < β)
    {x₀ : EuclideanSpace ℝ (Fin n)} :
    IsGNNNonlinearity (counterexampleRHS n R β x₀) :=
  IsGNNNonlinearity.of_locallyLipschitz (locallyLipschitz_counterexampleRHS hR hβ)

end BasicProperties

section BoundaryAndPDE

/-- Geometric boundary identity on `Metric.sphere 0 R`: for any `x₀` and `x ∈ Metric.sphere 0 R`,
`2 ⟪x - x₀, x⟫_ℝ = ‖x - x₀‖² + α²`, where `α² = R² - ‖x₀‖²`. -/
theorem sphere_inner_sub_eq {n : ℕ} {R : ℝ} {x₀ x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.sphere 0 R) :
    2 * ⟪x - x₀, x⟫_ℝ = ‖x - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀ := by
  have hx_norm : ‖x‖ = R := mem_sphere_zero_iff_norm.mp hx
  rw [counterexampleAlphaSq_def, norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq,
    real_inner_comm x₀ x, hx_norm]
  ring

private lemma hasFDerivAt_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x x₀ : E) :
    HasFDerivAt (fun y : E ↦ ‖y - x₀‖ ^ 2) ((2 : ℝ) • innerSL ℝ (x - x₀)) x := by
  have h : HasFDerivAt (fun y : E ↦ ‖y - x₀‖ ^ 2)
      ((2 : ℕ) • (innerSL ℝ (x - x₀)).comp (ContinuousLinearMap.id ℝ E)) x :=
    ((hasFDerivAt_id x).sub_const x₀).norm_sq
  rw [ContinuousLinearMap.comp_id, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat] at h
  exact h

/-- For `n ≥ 1`, `R > 0`, and `x₀ ∈ Metric.ball 0 R`, `counterexampleFn n R β x₀` satisfies the
Robin boundary condition `∂φ/∂ν + β φ = 0` at every boundary point `x ∈ Metric.sphere 0 R`
with outward unit normal `ν(x) = R⁻¹ • x`. -/
theorem counterexampleFn_robin_bc {n : ℕ} (hn : 1 ≤ n) {R β : ℝ} (hR : 0 < R)
    {x₀ x : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Metric.ball 0 R)
    (hx : x ∈ Metric.sphere 0 R) :
    fderivWithin ℝ (counterexampleFn n R β x₀) (Metric.closedBall 0 R) x (R⁻¹ • x) +
      β * counterexampleFn n R β x₀ x = 0 := by
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    ‖y - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀
  have hα : 0 < counterexampleAlphaSq n R x₀ := counterexampleAlphaSq_pos hx₀
  have hq_pos : 0 < q x := by positivity
  have hq_fderiv : HasFDerivAt q ((2 : ℝ) • innerSL ℝ (x - x₀)) x :=
    (hasFDerivAt_norm_sub_sq x x₀).add_const (counterexampleAlphaSq n R x₀)
  have hφ_eq : counterexampleFn n R β x₀ = fun y ↦ q y ^ (-(β * R)) :=
    funext (counterexampleFn_def n R β x₀)
  have hφ_fderiv : HasFDerivAt (counterexampleFn n R β x₀)
      ((-(β * R) * q x ^ (-(β * R) - 1)) • ((2 : ℝ) • innerSL ℝ (x - x₀))) x := by
    rw [hφ_eq]
    exact hq_fderiv.rpow_const (Or.inl hq_pos.ne')
  have : NeZero n := ⟨by omega⟩
  have hU : UniqueDiffOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) :=
    uniqueDiffOn_convex (convex_closedBall 0 R)
      ⟨0, (interior_closedBall' (0 : EuclideanSpace ℝ (Fin n)) R).symm ▸
        Metric.mem_ball_self hR⟩
  have hfw : fderivWithin ℝ (counterexampleFn n R β x₀) (Metric.closedBall 0 R) x =
      (-(β * R) * q x ^ (-(β * R) - 1)) • ((2 : ℝ) • innerSL ℝ (x - x₀)) :=
    hφ_fderiv.hasFDerivWithinAt.fderivWithin (hU x (Metric.sphere_subset_closedBall hx))
  rw [hfw]
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply,
    real_inner_smul_right, smul_eq_mul]
  have hinner : 2 * (R⁻¹ * ⟪x - x₀, x⟫_ℝ) = R⁻¹ * q x := by
    calc
      2 * (R⁻¹ * ⟪x - x₀, x⟫_ℝ) = R⁻¹ * (2 * ⟪x - x₀, x⟫_ℝ) := by ring
      _ = R⁻¹ * q x := by rw [sphere_inner_sub_eq hx]
  have hpow : q x ^ (-(β * R) - 1) * q x = counterexampleFn n R β x₀ x := by
    rw [counterexampleFn_def, ← Real.rpow_add_one hq_pos.ne', sub_add_cancel]
  calc
    -(β * R) * q x ^ (-(β * R) - 1) * (2 * (R⁻¹ * ⟪x - x₀, x⟫_ℝ)) +
        β * counterexampleFn n R β x₀ x
      = -(β * (R * R⁻¹)) * (q x ^ (-(β * R) - 1) * q x) +
          β * counterexampleFn n R β x₀ x := by
        rw [hinner]
        ring
    _ = -β * counterexampleFn n R β x₀ x + β * counterexampleFn n R β x₀ x := by
        rw [mul_inv_cancel₀ hR.ne', mul_one, hpow]
    _ = 0 := by ring

private lemma counterexampleRHS_comp_fn {n : ℕ} {R β : ℝ} (hR : 0 < R) (hβ : 0 < β)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Metric.ball 0 R)
    (x : EuclideanSpace ℝ (Fin n)) :
    counterexampleRHS n R β x₀ (counterexampleFn n R β x₀ x) =
      2 * (β * R) * counterexampleFn n R β x₀ x *
        (‖x - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀) ^ (-2 : ℝ) *
        (counterexampleC2 n R β * (‖x - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀) +
          counterexampleC3 n R β x₀) := by
  let q : ℝ := ‖x - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀
  have hα : 0 < counterexampleAlphaSq n R x₀ := counterexampleAlphaSq_pos hx₀
  have hq_pos : 0 < q := by positivity
  have hφ_pos : 0 < counterexampleFn n R β x₀ x := counterexampleFn_pos hx₀ x
  have hβR_ne : β * R ≠ 0 := (mul_pos hβ hR).ne'
  have hp1 : (counterexampleFn n R β x₀ x) ^ (1 / (β * R)) = q ^ (-1 : ℝ) := by
    rw [counterexampleFn_def, ← Real.rpow_mul hq_pos.le]
    congr 1
    field_simp
  have hp2 : (counterexampleFn n R β x₀ x) ^ (2 / (β * R)) = q ^ (-2 : ℝ) := by
    rw [counterexampleFn_def, ← Real.rpow_mul hq_pos.le]
    congr 1
    field_simp
  have hq1 : q ^ (-1 : ℝ) = q * q ^ (-2 : ℝ) := by
    have hadd : (-1 : ℝ) = 1 + (-2 : ℝ) := by norm_num
    rw [hadd, Real.rpow_add hq_pos, Real.rpow_one]
  rw [counterexampleRHS_of_pos hφ_pos, counterexampleC1_def, hp1, hp2, hq1]
  ring

/-- For `R > 0`, `β > 0`, and `x₀ ∈ Metric.ball 0 R`, `counterexampleFn n R β x₀` satisfies the
semilinear PDE `-Δ φ = counterexampleRHS n R β x₀ ∘ φ` at every point
`x : EuclideanSpace ℝ (Fin n)`. -/
theorem counterexampleFn_laplacian_pde {n : ℕ} {R β : ℝ} (hR : 0 < R) (hβ : 0 < β)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Metric.ball 0 R) :
    ∀ x : EuclideanSpace ℝ (Fin n),
      -Δ (counterexampleFn n R β x₀) x =
        counterexampleRHS n R β x₀ (counterexampleFn n R β x₀ x) := by
  intro x
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    ‖y - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀
  let F : ℝ → ℝ := fun s ↦ s ^ (-(β * R))
  have hα : 0 < counterexampleAlphaSq n R x₀ := counterexampleAlphaSq_pos hx₀
  have hq_pos : 0 < q x := by positivity
  have hcomp : F ∘ q = counterexampleFn n R β x₀ := by
    ext y
    exact (counterexampleFn_def n R β x₀ y).symm
  have hF : ContDiffAt ℝ 2 F (q x) := Real.contDiffAt_rpow_const_of_ne hq_pos.ne'
  have hq₀_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hq : ContDiffAt ℝ 2 q x := (hq₀_cd.add contDiff_const).contDiffAt
  have hΔ := hF.laplacian_comp hq
  rw [hcomp] at hΔ
  have hdF : deriv F (q x) = -(β * R) * q x ^ (-(β * R) - 1) :=
    Real.deriv_rpow_const (q x) (-(β * R))
  have hdF' : deriv F = fun s : ℝ ↦ -(β * R) * s ^ (-(β * R) - 1) :=
    Real.deriv_rpow_const' (-(β * R))
  have hddF : deriv (deriv F) (q x) =
      (β * R) * (β * R + 1) * q x ^ (-(β * R) - 2) := by
    rw [hdF']
    have hdiff : DifferentiableAt ℝ (fun s : ℝ ↦ s ^ (-(β * R) - 1)) (q x) :=
      Real.differentiableAt_rpow_const_of_ne _ hq_pos.ne'
    rw [deriv_const_mul _ hdiff, Real.deriv_rpow_const]
    have hexp : -(β * R) - 1 - 1 = -(β * R) - 2 := by ring
    rw [hexp]
    ring
  have hq_fderiv : HasFDerivAt q ((2 : ℝ) • innerSL ℝ (x - x₀)) x :=
    (hasFDerivAt_norm_sub_sq x x₀).add_const (counterexampleAlphaSq n R x₀)
  have hdual : toDual ℝ (EuclideanSpace ℝ (Fin n)) ((2 : ℝ) • (x - x₀)) =
      (2 : ℝ) • innerSL ℝ (x - x₀) := by
    ext v
    simp [toDual_apply_apply]
  have hgrad : ∇ q x = (2 : ℝ) • (x - x₀) :=
    (hasGradientAt_iff_hasFDerivAt.mpr (by simpa [hdual] using hq_fderiv)).gradient
  have hgrad_sq : ‖∇ q x‖ ^ 2 = 4 * ‖x - x₀‖ ^ 2 := by
    rw [hgrad, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos]
    ring
  have hΔq : Δ q x = 2 * (n : ℝ) := by
    have hq_sum : q = (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2) +
        (fun _ ↦ counterexampleAlphaSq n R x₀) := rfl
    rw [hq_sum, hq₀_cd.contDiffAt.laplacian_add contDiffAt_const, laplacian_const, Pi.zero_apply,
      add_zero]
    have hshift : (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y - x₀‖ ^ 2) =
        fun y ↦ ‖y + (-x₀)‖ ^ 2 := by
      ext y
      rw [sub_eq_add_neg]
    rw [hshift, laplacian_comp_add_right (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ 2) (-x₀)]
    simp only [laplacian_norm_sq, finrank_euclideanSpace_fin]
  have hpow1 : q x ^ (-(β * R) - 1) = counterexampleFn n R β x₀ x * q x * q x ^ (-2 : ℝ) := by
    have h1 : -(β * R) - 1 = -(β * R) + (1 + (-2 : ℝ)) := by ring
    rw [h1, Real.rpow_add hq_pos, Real.rpow_add hq_pos, Real.rpow_one, counterexampleFn_def]
    ring
  have hpow2 : q x ^ (-(β * R) - 2) = counterexampleFn n R β x₀ x * q x ^ (-2 : ℝ) := by
    have h2 : -(β * R) - 2 = -(β * R) + (-2 : ℝ) := by ring
    rw [h2, Real.rpow_add hq_pos, counterexampleFn_def]
  rw [hΔ, hdF, hddF, hgrad_sq, hΔq, hpow1, hpow2, counterexampleRHS_comp_fn hR hβ hx₀ x,
    counterexampleC2_def, counterexampleC3_def]
  change -(β * R * (β * R + 1) * (counterexampleFn n R β x₀ x * q x ^ (-2 : ℝ)) *
      (4 * ‖x - x₀‖ ^ 2) +
    -(β * R) * (counterexampleFn n R β x₀ x * q x * q x ^ (-2 : ℝ)) * (2 * (n : ℝ))) =
    2 * (β * R) * counterexampleFn n R β x₀ x * q x ^ (-2 : ℝ) *
      ((-2 * (β * R + 1) + (n : ℝ)) * q x +
        2 * (β * R + 1) * counterexampleAlphaSq n R x₀)
  have hnorm_q : ‖x - x₀‖ ^ 2 = q x - counterexampleAlphaSq n R x₀ := by
    dsimp [q]
    ring
  rw [hnorm_q]
  ring

/-- For `n ≥ 1`, `R > 0`, `β > 0`, and `x₀ ∈ Metric.ball 0 R`, `counterexampleFn n R β x₀` is a
classical solution to the semilinear Robin problem on `Metric.ball 0 R` with nonlinearity
`counterexampleRHS n R β x₀`. -/
theorem counterexampleFn_isSemilinearRobinBallSol {n : ℕ} (hn : 1 ≤ n) {R β : ℝ}
    (hR : 0 < R) (hβ : 0 < β) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀ : x₀ ∈ Metric.ball 0 R) :
    IsSemilinearRobinBallSol n R β (counterexampleRHS n R β x₀)
      (counterexampleFn n R β x₀) := by
  rw [isSemilinearRobinBallSol_iff]
  refine ⟨?_, ?_, ?_⟩
  · exact ((contDiff_counterexampleFn hx₀).of_le le_top).contDiffOn
  · intro x _
    exact counterexampleFn_laplacian_pde hR hβ hx₀ x
  · intro x hx
    exact counterexampleFn_robin_bc hn hR hx₀ hx

private lemma counterexampleFn_neg_lt_self {n : ℕ} {R β : ℝ} (hR : 0 < R) (hβ : 0 < β)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Metric.ball 0 R) (hx₀_ne : x₀ ≠ 0) :
    counterexampleFn n R β x₀ (-x₀) < counterexampleFn n R β x₀ x₀ := by
  have hα : 0 < counterexampleAlphaSq n R x₀ := counterexampleAlphaSq_pos hx₀
  have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
  have hsub : -x₀ - x₀ = (-2 : ℝ) • x₀ := by
    rw [neg_smul, two_smul, sub_eq_add_neg, neg_add]
  have hnorm_sq : ‖-x₀ - x₀‖ ^ 2 = 4 * ‖x₀‖ ^ 2 := by
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos two_pos]
    ring
  have hlt_base : counterexampleAlphaSq n R x₀ <
      ‖-x₀ - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀ := by
    rw [hnorm_sq]
    nlinarith [sq_pos_of_pos hnorm_pos]
  rw [counterexampleFn_def, counterexampleFn_def, sub_self, norm_zero, zero_pow two_ne_zero,
    zero_add]
  exact Real.rpow_lt_rpow_of_neg hα hlt_base (by linarith [mul_pos hβ hR])

/-- For `R > 0`, `β > 0`, and any nonzero `x₀ ∈ Metric.ball 0 R`, `counterexampleFn n R β x₀` is
not radially symmetric around `0` on `Metric.ball 0 R`, witnessed by `-x₀` and `x₀`. -/
theorem counterexampleFn_not_isRadialAround {n : ℕ} {R β : ℝ} (hR : 0 < R) (hβ : 0 < β)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ Metric.ball 0 R) (hx₀_ne : x₀ ≠ 0) :
    ¬ MovingPlanes.IsRadialAround (0 : EuclideanSpace ℝ (Fin n)) (Metric.ball 0 R)
      (counterexampleFn n R β x₀) := by
  intro hrad
  rw [MovingPlanes.isRadialAround_iff] at hrad
  have hneg_mem : -x₀ ∈ Metric.ball 0 R := by
    simpa [Metric.mem_ball, dist_zero_right, norm_neg] using hx₀
  have hnorm : ‖-x₀ - 0‖ = ‖x₀ - 0‖ := by simp [norm_neg]
  have heq : counterexampleFn n R β x₀ (-x₀) = counterexampleFn n R β x₀ x₀ :=
    hrad hneg_mem hx₀ hnorm
  exact (counterexampleFn_neg_lt_self hR hβ hx₀ hx₀_ne).ne heq

end BoundaryAndPDE

section MainTheorems

/-- Symmetry-breaking counterexample on `Metric.ball 0 R` for `n ≥ 2`, `R > 0`, `β > 0`, and
nonzero `x₀ ∈ Metric.ball 0 R`: `counterexampleFn n R β x₀` is smooth, strictly positive on
`Metric.closedBall 0 R`, solves the semilinear Robin problem with the Gidas–Ni–Nirenberg
nonlinearity `counterexampleRHS n R β x₀`, and is not radially symmetric around `0`. -/
theorem counterexample_symmetry_breaking {n : ℕ} (hn : 2 ≤ n) {R β : ℝ}
    (hR : 0 < R) (hβ : 0 < β) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀_ball : x₀ ∈ Metric.ball 0 R) (hx₀_ne : x₀ ≠ 0) :
    ContDiff ℝ ⊤ (counterexampleFn n R β x₀) ∧
      (∀ x ∈ Metric.closedBall 0 R, 0 < counterexampleFn n R β x₀ x) ∧
      IsSemilinearRobinBallSol n R β (counterexampleRHS n R β x₀)
        (counterexampleFn n R β x₀) ∧
      IsGNNNonlinearity (counterexampleRHS n R β x₀) ∧
      ¬ MovingPlanes.IsRadialAround (0 : EuclideanSpace ℝ (Fin n)) (Metric.ball 0 R)
        (counterexampleFn n R β x₀) ∧
      counterexampleFn n R β x₀ (-x₀) ≠ counterexampleFn n R β x₀ x₀ := by
  refine ⟨contDiff_counterexampleFn hx₀_ball,
    fun x _ ↦ counterexampleFn_pos hx₀_ball x,
    counterexampleFn_isSemilinearRobinBallSol (by omega) hR hβ hx₀_ball,
    isGNNNonlinearity_counterexampleRHS hR hβ,
    counterexampleFn_not_isRadialAround hR hβ hx₀_ball hx₀_ne,
    (counterexampleFn_neg_lt_self hR hβ hx₀_ball hx₀_ne).ne⟩

/-- Existential symmetry-breaking statement on `Metric.ball 0 R` for `n ≥ 2`, `R > 0`, `β > 0`,
and nonzero `x₀ ∈ Metric.ball 0 R`: there exists a smooth positive non-radial solution `φ` to the
semilinear Robin problem with Gidas–Ni–Nirenberg nonlinearity `counterexampleRHS n R β x₀`. -/
theorem exists_nonradial_robin_solution {n : ℕ} (hn : 2 ≤ n) {R β : ℝ}
    (hR : 0 < R) (hβ : 0 < β) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀_ball : x₀ ∈ Metric.ball 0 R) (hx₀_ne : x₀ ≠ 0) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ⊤ φ ∧
        (∀ x ∈ Metric.closedBall 0 R, 0 < φ x) ∧
        IsSemilinearRobinBallSol n R β (counterexampleRHS n R β x₀) φ ∧
        IsGNNNonlinearity (counterexampleRHS n R β x₀) ∧
        ¬ MovingPlanes.IsRadialAround (0 : EuclideanSpace ℝ (Fin n)) (Metric.ball 0 R) φ := by
  obtain ⟨hc, hpos, hsol, hgnn, hnr, _⟩ :=
    counterexample_symmetry_breaking hn hR hβ hx₀_ball hx₀_ne
  exact ⟨counterexampleFn n R β x₀, hc, hpos, hsol, hgnn, hnr⟩

/-- Parametric superharmonic regime for `n ≥ 2`: if `β ≤ (R - ‖x₀‖) / (R * (R + ‖x₀‖))` when
`n = 2`, or `β ≤ (n - 2) / (2 * R)` when `n ≥ 3`, then `counterexampleFn n R β x₀` satisfies
`0 ≤ counterexampleRHS n R β x₀ (counterexampleFn n R β x₀ x)` and
`Δ (counterexampleFn n R β x₀) x ≤ 0` throughout `Metric.ball 0 R`, while remaining smooth,
positive, a Robin solution with a Gidas–Ni–Nirenberg nonlinearity, and non-radial around `0`. -/
theorem superharmonic_robin_of_bounds {n : ℕ} (hn : 2 ≤ n) {R β : ℝ}
    (hR : 0 < R) (hβ : 0 < β) {x₀ : EuclideanSpace ℝ (Fin n)}
    (hx₀_ball : x₀ ∈ Metric.ball 0 R) (hx₀_ne : x₀ ≠ 0)
    (hn2 : n = 2 → β ≤ (R - ‖x₀‖) / (R * (R + ‖x₀‖)))
    (hn3 : 3 ≤ n → β ≤ ((n : ℝ) - 2) / (2 * R)) :
    ContDiff ℝ ⊤ (counterexampleFn n R β x₀) ∧
      (∀ x ∈ Metric.closedBall 0 R, 0 < counterexampleFn n R β x₀ x) ∧
      (∀ x ∈ Metric.ball 0 R,
        0 ≤ counterexampleRHS n R β x₀ (counterexampleFn n R β x₀ x) ∧
          Δ (counterexampleFn n R β x₀) x ≤ 0) ∧
      IsSemilinearRobinBallSol n R β (counterexampleRHS n R β x₀)
        (counterexampleFn n R β x₀) ∧
      IsGNNNonlinearity (counterexampleRHS n R β x₀) ∧
      ¬ MovingPlanes.IsRadialAround (0 : EuclideanSpace ℝ (Fin n)) (Metric.ball 0 R)
        (counterexampleFn n R β x₀) := by
  obtain ⟨hc, hpos, hsol, hgnn, hnr, _⟩ :=
    counterexample_symmetry_breaking hn hR hβ hx₀_ball hx₀_ne
  refine ⟨hc, hpos, ?_, hsol, hgnn, hnr⟩
  intro x hx
  have hα : 0 < counterexampleAlphaSq n R x₀ := counterexampleAlphaSq_pos hx₀_ball
  have hq_pos : 0 < ‖x - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀ := by positivity
  have hφ_pos : 0 < counterexampleFn n R β x₀ x := counterexampleFn_pos hx₀_ball x
  have hpref_nonneg : 0 ≤ 2 * (β * R) * counterexampleFn n R β x₀ x *
      (‖x - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀) ^ (-2 : ℝ) := by
    have : 0 ≤ (‖x - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀) ^ (-2 : ℝ) :=
      Real.rpow_nonneg hq_pos.le _
    positivity
  have hlin_nonneg : 0 ≤ counterexampleC2 n R β *
      (‖x - x₀‖ ^ 2 + counterexampleAlphaSq n R x₀) + counterexampleC3 n R β x₀ := by
    rcases Nat.eq_or_lt_of_le hn with rfl | hn3_lt
    · have hbd : β ≤ (R - ‖x₀‖) / (R * (R + ‖x₀‖)) := hn2 rfl
      have hx_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hx
      have hdenom : 0 < R * (R + ‖x₀‖) := mul_pos hR (by linarith [norm_nonneg x₀])
      have hmul : β * (R * (R + ‖x₀‖)) ≤ R - ‖x₀‖ := (le_div_iff₀ hdenom).mp hbd
      have hsum_nonneg : 0 ≤ R + ‖x₀‖ := by linarith [norm_nonneg x₀]
      have hsq_bd : β * R * (R + ‖x₀‖) ^ 2 ≤ counterexampleAlphaSq 2 R x₀ := by
        rw [counterexampleAlphaSq_def]
        have h1 : β * R * (R + ‖x₀‖) ^ 2 = (β * (R * (R + ‖x₀‖))) * (R + ‖x₀‖) := by ring
        have h2 : (R - ‖x₀‖) * (R + ‖x₀‖) = R ^ 2 - ‖x₀‖ ^ 2 := by ring
        nlinarith [mul_le_mul_of_nonneg_right hmul hsum_nonneg]
      have htri : ‖x - x₀‖ ≤ R + ‖x₀‖ :=
        (norm_sub_le x x₀).trans (by linarith [hx_lt])
      have hnorm_sq_le : ‖x - x₀‖ ^ 2 ≤ (R + ‖x₀‖) ^ 2 := by
        nlinarith [norm_nonneg (x - x₀)]
      have hprod_le : β * R * ‖x - x₀‖ ^ 2 ≤ counterexampleAlphaSq 2 R x₀ :=
        (mul_le_mul_of_nonneg_left hnorm_sq_le (mul_pos hβ hR).le).trans hsq_bd
      rw [counterexampleC2_def, counterexampleC3_def]
      push_cast
      nlinarith
    · have hbd : β ≤ ((n : ℝ) - 2) / (2 * R) := hn3 (by omega)
      have hc2_nonneg : 0 ≤ counterexampleC2 n R β := by
        rw [counterexampleC2_def]
        have hmul : β * (2 * R) ≤ (n : ℝ) - 2 := (le_div_iff₀ (by positivity)).mp hbd
        linarith
      have hc3_nonneg : 0 ≤ counterexampleC3 n R β x₀ := by
        rw [counterexampleC3_def]
        have hbr : 0 ≤ β * R + 1 := by positivity
        positivity
      nlinarith
  have hf_nonneg : 0 ≤ counterexampleRHS n R β x₀ (counterexampleFn n R β x₀ x) := by
    rw [counterexampleRHS_comp_fn hR hβ hx₀_ball x]
    exact mul_nonneg hpref_nonneg hlin_nonneg
  have hpde := counterexampleFn_laplacian_pde hR hβ hx₀_ball x
  exact ⟨hf_nonneg, by linarith⟩

/-- In every dimension `n ≥ 2` and for every `R > 0`, there exist `β > 0`, a locally Lipschitz
nonlinearity `f` satisfying `IsGNNNonlinearity`, and a positive smooth superharmonic function
`φ` solving the semilinear Robin problem `-Δ φ = f(φ)` in `Metric.ball 0 R`,
`∂φ/∂ν + β φ = 0` on `Metric.sphere 0 R`, such that `φ` is not radially symmetric around `0`. -/
theorem superharmonic_robin_not_radial {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    ∃ (β : ℝ) (f : ℝ → ℝ) (φ : EuclideanSpace ℝ (Fin n) → ℝ),
      0 < β ∧
        (∀ x ∈ Metric.closedBall 0 R, 0 < φ x) ∧
        ContDiff ℝ ⊤ φ ∧
        (∀ x ∈ Metric.ball 0 R, Δ φ x ≤ 0) ∧
        IsSemilinearRobinBallSol n R β f φ ∧
        IsGNNNonlinearity f ∧
        ¬ MovingPlanes.IsRadialAround (0 : EuclideanSpace ℝ (Fin n)) (Metric.ball 0 R) φ := by
  let idx0 : Fin n := ⟨0, by omega⟩
  let x₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single idx0 (R / 2)
  let β : ℝ := 1 / (6 * R)
  have hβ : 0 < β := by positivity
  have hx₀_norm : ‖x₀‖ = R / 2 := by
    simp [x₀, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos hR]
  have hx₀_ball : x₀ ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right, hx₀_norm]
    linarith
  have hx₀_ne : x₀ ≠ 0 := by
    intro hzero
    have h0 : ‖x₀‖ = 0 := by simp [hzero]
    rw [hx₀_norm] at h0
    linarith
  have hn2 : n = 2 → β ≤ (R - ‖x₀‖) / (R * (R + ‖x₀‖)) := by
    intro _
    rw [hx₀_norm]
    have hrew : (R - R / 2) / (R * (R + R / 2)) = 1 / (3 * R) := by
      field_simp
      ring
    rw [hrew]
    dsimp [β]
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hn3 : 3 ≤ n → β ≤ ((n : ℝ) - 2) / (2 * R) := by
    intro hn3'
    have hn_real : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3'
    have h1 : 1 / (2 * R) ≤ ((n : ℝ) - 2) / (2 * R) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : β ≤ 1 / (2 * R) := by
      dsimp [β]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact h2.trans h1
  obtain ⟨hc, hpos, hsup, hsol, hgnn, hnr⟩ :=
    superharmonic_robin_of_bounds hn hR hβ hx₀_ball hx₀_ne hn2 hn3
  exact ⟨β, counterexampleRHS n R β x₀, counterexampleFn n R β x₀,
    hβ, hpos, hc, fun x hx ↦ (hsup x hx).2, hsol, hgnn, hnr⟩

private noncomputable def realSingleIsometry : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun t := EuclideanSpace.single 0 t
  invFun v := v 0
  left_inv t := by simp
  right_inv v := by ext i; fin_cases i; simp
  map_add' a b := by ext i; fin_cases i; simp
  map_smul' r a := by ext i; fin_cases i; simp
  norm_map' t := by simp [PiLp.norm_single]

private lemma one_dim_counterexample_interval_sol {R β a₀ : ℝ} (hR : 0 < R) (hβ : 0 < β)
    (hx₀ : EuclideanSpace.single (0 : Fin 1) a₀ ∈ Metric.ball 0 R) :
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 a₀
    let φ₁D : ℝ → ℝ := fun t ↦ counterexampleFn 1 R β x₀ (EuclideanSpace.single 0 t)
    let f : ℝ → ℝ := counterexampleRHS 1 R β x₀
    ContDiff ℝ ⊤ φ₁D ∧ IsSemilinearRobinIntervalSol R β f φ₁D := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 a₀
  let φ : EuclideanSpace ℝ (Fin 1) → ℝ := counterexampleFn 1 R β x₀
  let l := realSingleIsometry
  let φ₁D : ℝ → ℝ := fun t ↦ φ (l t)
  let f : ℝ → ℝ := counterexampleRHS 1 R β x₀
  have hφ_cd : ContDiff ℝ ⊤ φ := contDiff_counterexampleFn hx₀
  have hφ₁D_eq : φ₁D = φ ∘ l := rfl
  have hφ₁D_cd : ContDiff ℝ ⊤ φ₁D := hφ_cd.comp l.toContinuousLinearEquiv.contDiff
  have hφ_diff : ∀ y : EuclideanSpace ℝ (Fin 1), DifferentiableAt ℝ φ y := fun y ↦
    (hφ_cd.differentiable (by simp)) y
  have hφ₁D_deriv : ∀ t : ℝ, deriv φ₁D t = fderiv ℝ φ (l t) (l 1) := fun t ↦ by
    have hcomp : HasFDerivAt (φ ∘ l)
        ((fderiv ℝ φ (l t)).comp l.toContinuousLinearEquiv.toContinuousLinearMap) t :=
      (hφ_diff (l t)).hasFDerivAt.comp t
        l.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
    have hd : HasDerivAt φ₁D (fderiv ℝ φ (l t) (l 1)) t := by
      simpa [hφ₁D_eq] using hcomp.hasDerivAt
    exact hd.deriv
  have hU_Icc : UniqueDiffOn ℝ (Set.Icc (-R) R) := uniqueDiffOn_Icc (by linarith)
  have hU_ball : UniqueDiffOn ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) R) :=
    uniqueDiffOn_convex (convex_closedBall 0 R)
      ⟨0, (interior_closedBall' (0 : EuclideanSpace ℝ (Fin 1)) R).symm ▸
        Metric.mem_ball_self hR⟩
  have hint_sol : IsSemilinearRobinIntervalSol R β f φ₁D := by
    rw [isSemilinearRobinIntervalSol_iff]
    refine ⟨(hφ₁D_cd.of_le le_top).contDiffOn, ?_, ?_, ?_⟩
    · intro x _
      have hlap_eq : Δ φ₁D x = deriv (deriv φ₁D) x := by
        rw [laplacian_eq_iteratedDeriv_real φ₁D, show (2 : ℕ) = 1 + 1 from rfl,
          iteratedDeriv_succ, iteratedDeriv_one]
      have hlap_comp : Δ φ₁D x = Δ φ (l x) := by
        rw [hφ₁D_eq]
        exact congrFun (laplacian_comp_linearIsometryEquiv_right l φ) x
      rw [← hlap_eq, hlap_comp]
      exact counterexampleFn_laplacian_pde hR hβ hx₀ (l x)
    · have hdw : derivWithin φ₁D (Set.Icc (-R) R) R = deriv φ₁D R :=
        (hφ₁D_cd.differentiable (by simp) R).hasDerivAt.hasDerivWithinAt.derivWithin
          (hU_Icc R (right_mem_Icc.mpr (by linarith)))
      have hsph : l R ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) R := by
        rw [mem_sphere_zero_iff_norm, l.norm_map, Real.norm_eq_abs, abs_of_pos hR]
      have hfw : fderivWithin ℝ φ (Metric.closedBall 0 R) (l R) = fderiv ℝ φ (l R) :=
        (hφ_diff (l R)).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (hU_ball (l R) (Metric.sphere_subset_closedBall hsph))
      have hdir : R⁻¹ • l R = l 1 := by
        rw [← l.map_smul, smul_eq_mul, inv_mul_cancel₀ hR.ne']
      have hbc := counterexampleFn_robin_bc (β := β) le_rfl hR hx₀ hsph
      rw [hfw, hdir] at hbc
      rw [hdw, hφ₁D_deriv R]
      exact hbc
    · have hdw : derivWithin φ₁D (Set.Icc (-R) R) (-R) = deriv φ₁D (-R) :=
        (hφ₁D_cd.differentiable (by simp) (-R)).hasDerivAt.hasDerivWithinAt.derivWithin
          (hU_Icc (-R) (left_mem_Icc.mpr (by linarith)))
      have hsph : l (-R) ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) R := by
        rw [mem_sphere_zero_iff_norm, l.norm_map, Real.norm_eq_abs, abs_neg, abs_of_pos hR]
      have hfw : fderivWithin ℝ φ (Metric.closedBall 0 R) (l (-R)) = fderiv ℝ φ (l (-R)) :=
        (hφ_diff (l (-R))).hasFDerivAt.hasFDerivWithinAt.fderivWithin
          (hU_ball (l (-R)) (Metric.sphere_subset_closedBall hsph))
      have hdir : R⁻¹ • l (-R) = -(l 1) := by
        rw [← l.map_smul, smul_eq_mul, mul_neg, inv_mul_cancel₀ hR.ne', map_neg]
      have hbc := counterexampleFn_robin_bc (β := β) le_rfl hR hx₀ hsph
      rw [hfw, hdir, map_neg] at hbc
      rw [hdw, hφ₁D_deriv (-R)]
      exact hbc
  exact ⟨hφ₁D_cd, hint_sol⟩

private lemma one_dim_counterexample_sign_change {R β a₀ : ℝ} (hR : 0 < R) (hβ : 0 < β)
    (ha₀_ne : a₀ ≠ 0) (ha₀_lt : |a₀| < R)
    (hx₀ : EuclideanSpace.single (0 : Fin 1) a₀ ∈ Metric.ball 0 R) :
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 a₀
    let φ₁D : ℝ → ℝ := fun t ↦ counterexampleFn 1 R β x₀ (EuclideanSpace.single 0 t)
    let f : ℝ → ℝ := counterexampleRHS 1 R β x₀
    0 < f (φ₁D a₀) ∧
      (∃ x ∈ Set.Icc (-R) R, f (φ₁D x) < 0) ∧
      (∃ x ∈ Set.Ioo (-R) R, f (φ₁D x) < 0) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 a₀
  let φ₁D : ℝ → ℝ := fun t ↦ counterexampleFn 1 R β x₀ (EuclideanSpace.single 0 t)
  let f : ℝ → ℝ := counterexampleRHS 1 R β x₀
  let l := realSingleIsometry
  have hx₀_norm : ‖x₀‖ = |a₀| := by simp [x₀, PiLp.norm_single, Real.norm_eq_abs]
  have hφ₁D_pos : ∀ t : ℝ, 0 < φ₁D t := fun t ↦ counterexampleFn_pos hx₀ (l t)
  have hf_eval : ∀ t : ℝ,
      f (φ₁D t) = 2 * (β * R) * φ₁D t *
        ((t - a₀) ^ 2 + counterexampleAlphaSq 1 R x₀) ^ (-2 : ℝ) *
        (counterexampleAlphaSq 1 R x₀ - (2 * β * R + 1) * (t - a₀) ^ 2) := by
    intro t
    have hdist_sq : ‖EuclideanSpace.single 0 t - x₀‖ ^ 2 = (t - a₀) ^ 2 := by
      have hsub : EuclideanSpace.single 0 t - x₀ = l (t - a₀) := by
        change l t - l a₀ = l (t - a₀)
        exact (l.map_sub t a₀).symm
      rw [hsub, l.norm_map, Real.norm_eq_abs, sq_abs]
    have hrhs := counterexampleRHS_comp_fn hR hβ hx₀ (EuclideanSpace.single 0 t)
    rw [hdist_sq] at hrhs
    dsimp only [f, φ₁D]
    rw [hrhs, counterexampleC2_def, counterexampleC3_def]
    push_cast
    ring
  have hf_pos : 0 < f (φ₁D a₀) := by
    have hα : 0 < counterexampleAlphaSq 1 R x₀ := counterexampleAlphaSq_pos hx₀
    rw [hf_eval a₀, sub_self, zero_pow two_ne_zero, mul_zero, zero_add, sub_zero]
    have hpow : 0 < counterexampleAlphaSq 1 R x₀ ^ (-2 : ℝ) := Real.rpow_pos_of_pos hα _
    exact mul_pos (mul_pos (mul_pos (mul_pos two_pos (mul_pos hβ hR)) (hφ₁D_pos a₀)) hpow) hα
  let g : ℝ → ℝ := fun t ↦
    counterexampleAlphaSq 1 R x₀ - (2 * β * R + 1) * (t - a₀) ^ 2
  let tb : ℝ := if 0 < a₀ then -R else R
  have htb_sq : (tb - a₀) ^ 2 = (R + |a₀|) ^ 2 := by
    by_cases ha : 0 < a₀
    · simp only [tb, ha, ↓reduceIte, abs_of_pos ha]; ring
    · simp only [tb, ha, ↓reduceIte, abs_of_neg (lt_of_le_of_ne (not_lt.mp ha) ha₀_ne)]; ring
  have ha₀_pos : 0 < |a₀| := abs_pos.mpr ha₀_ne
  have h1 : 0 < (R + |a₀|) ^ 2 - counterexampleAlphaSq 1 R x₀ := by
    rw [counterexampleAlphaSq_def, hx₀_norm, sq_abs]
    have hrew : (R + |a₀|) ^ 2 - (R ^ 2 - a₀ ^ 2) = 2 * |a₀| * (R + |a₀|) := by
      rw [← sq_abs a₀]; ring
    rw [hrew]
    exact mul_pos (mul_pos two_pos ha₀_pos) (add_pos hR ha₀_pos)
  have h2 : 0 ≤ 2 * β * R * (R + |a₀|) ^ 2 := by positivity
  have htb_neg : g tb < 0 := by dsimp [g]; rw [htb_sq]; linarith
  have hg_cont : Continuous g :=
    continuous_const.sub (continuous_const.mul ((continuous_id.sub continuous_const).pow 2))
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp
    (hg_cont.continuousAt.preimage_mem_nhds ((isOpen_gt' (0 : ℝ)).mem_nhds htb_neg))
  let eps : ℝ := min R (δ / 2)
  have heps_pos : 0 < eps := lt_min hR (half_pos hδ_pos)
  have heps_lt_δ : eps < δ := (min_le_right R (δ / 2)).trans_lt (half_lt_self hδ_pos)
  have heps_le_R : eps ≤ R := min_le_left R (δ / 2)
  let x : ℝ := if 0 < a₀ then -R + eps else R - eps
  have hx_mem : x ∈ Set.Ioo (-R) R := by
    by_cases ha : 0 < a₀ <;> simp only [x, ha, ↓reduceIte] <;> exact ⟨by linarith, by linarith⟩
  have hx_dist : dist x tb < δ := by
    by_cases ha : 0 < a₀
    · simp only [x, tb, ha, ↓reduceIte, Real.dist_eq]
      have hdiff : -R + eps - -R = eps := by ring
      rw [hdiff, abs_of_pos heps_pos]; exact heps_lt_δ
    · simp only [x, tb, ha, ↓reduceIte, Real.dist_eq]
      have hdiff : R - eps - R = -eps := by ring
      rw [hdiff, abs_neg, abs_of_pos heps_pos]; exact heps_lt_δ
  have hxg_neg : g x < 0 := hδ_ball hx_dist
  have hα : 0 < counterexampleAlphaSq 1 R x₀ := counterexampleAlphaSq_pos hx₀
  have hq_pos : 0 < (x - a₀) ^ 2 + counterexampleAlphaSq 1 R x₀ := by positivity
  have hpref_pos : 0 < 2 * (β * R) * φ₁D x *
      ((x - a₀) ^ 2 + counterexampleAlphaSq 1 R x₀) ^ (-2 : ℝ) :=
    mul_pos (mul_pos (mul_pos two_pos (mul_pos hβ hR)) (hφ₁D_pos x))
      (Real.rpow_pos_of_pos hq_pos _)
  have hx_f_neg : f (φ₁D x) < 0 := by rw [hf_eval x]; exact mul_neg_of_pos_of_neg hpref_pos hxg_neg
  exact ⟨hf_pos, ⟨x, Set.Ioo_subset_Icc_self hx_mem, hx_f_neg⟩, ⟨x, hx_mem, hx_f_neg⟩⟩

/-- Sign-changing behavior of the one-dimensional counterexample nonlinearity: in dimension
`n = 1`, for every `R > 0`, `β > 0`, and `0 < |a₀| < R`, the restriction
`φ₁D t := counterexampleFn 1 R β (EuclideanSpace.single 0 a₀) (EuclideanSpace.single 0 t)` is
smooth and globally positive, solves both the one-dimensional interval Robin problem on
`Set.Icc (-R) R` and the one-dimensional ball Robin problem with locally Lipschitz nonlinearity
`f := counterexampleRHS 1 R β x₀`, and satisfies `0 < f (φ₁D a₀)` while attaining strictly
negative values of `f (φ₁D x)` on `Set.Ioo (-R) R` (and hence on `Set.Icc (-R) R`). -/
theorem one_dim_counterexample_sign_changing {R β a₀ : ℝ} (hR : 0 < R) (hβ : 0 < β)
    (ha₀_ne : a₀ ≠ 0) (ha₀_lt : |a₀| < R) :
    let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 a₀
    let φ₁D : ℝ → ℝ := fun t ↦ counterexampleFn 1 R β x₀ (EuclideanSpace.single 0 t)
    let f : ℝ → ℝ := counterexampleRHS 1 R β x₀
    ContDiff ℝ ⊤ φ₁D ∧
      (∀ t : ℝ, 0 < φ₁D t) ∧
      IsSemilinearRobinIntervalSol R β f φ₁D ∧
      IsSemilinearRobinBallSol 1 R β f (counterexampleFn 1 R β x₀) ∧
      LocallyLipschitz f ∧
      0 < f (φ₁D a₀) ∧
      (∃ x ∈ Set.Icc (-R) R, f (φ₁D x) < 0) ∧
      (∃ x ∈ Set.Ioo (-R) R, f (φ₁D x) < 0) := by
  let x₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 a₀
  have hx₀_ball : x₀ ∈ Metric.ball 0 R := by
    rw [Metric.mem_ball, dist_zero_right]
    simpa [x₀, PiLp.norm_single, Real.norm_eq_abs] using ha₀_lt
  obtain ⟨hφ₁D_cd, hint_sol⟩ := one_dim_counterexample_interval_sol hR hβ hx₀_ball
  obtain ⟨hf_pos, hf_neg_Icc, hf_neg_Ioo⟩ :=
    one_dim_counterexample_sign_change hR hβ ha₀_ne ha₀_lt hx₀_ball
  exact ⟨hφ₁D_cd, fun t ↦ counterexampleFn_pos hx₀_ball (EuclideanSpace.single 0 t), hint_sol,
    counterexampleFn_isSemilinearRobinBallSol le_rfl hR hβ hx₀_ball,
    locallyLipschitz_counterexampleRHS hR hβ, hf_pos, hf_neg_Icc, hf_neg_Ioo⟩

end MainTheorems

end Papers.arxiv_2304_00806

end

end
