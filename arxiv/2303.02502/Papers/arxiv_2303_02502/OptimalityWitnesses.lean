module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Félix del Teso, María Medina, Pablo Ochoa,
   "Higher-order asymptotic expansions and finite difference schemes for the fractional
   p-Laplacian", arXiv:2303.02502, https://arxiv.org/abs/2303.02502, DOI:
   https://doi.org/10.1007/s00208-023-02748-x. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_02502/README.md.
-/

public import PaperLib.Analysis.NonlinearPotentialPDE.PLaplacian.FractionalPointwise
public import Papers.arxiv_2303_02502.ScalarInequalities
-- Private: exterior ball integrability of radial powers is used only inside proofs below.
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# One-Dimensional Optimality Witnesses for Asymptotic `p`-Laplacian Expansions

Explicit one-dimensional truncation profiles on `ℝ` (`Module.finrank ℝ ℝ = 1`) demonstrating that
the convergence exponents in the local (`\mathcal{M}_{r,1}^p`, `\mathcal{M}_{r,2}^p`) and nonlocal
(`\mathcal{M}_r^{s,p}`) asymptotic mean-value expansions of the classical and fractional
`p`-Laplacians cannot be improved:

1. **Critical-point quadratic truncation (`optimalityProfileQuad`)**:
   `φ(x) = min(x^2, 1)` belongs to `L^∞(ℝ)` and `C_b^k(B_R(0))` for every `R ≤ 1`, satisfies
   `∇ φ(0) = 0` and `Δ_p φ(0) = 0` for `2 < p`, has a convergent principal-value integral defining
   `-(-\Delta)_p^s φ(0)` for `0 < s < 1` and `2 < p`, and exhibits exact non-vanishing leading
   errors of order `r^{p - 2}` (local sphere and ball) and `r^{p - 2 + p(1 - s)}` (fractional) for
   all `0 < r ≤ 1`.
2. **Non-critical exponential truncation (`optimalityProfileExp`)**:
   `φ(x) = min(e^x, 2)` belongs to `L^∞(ℝ)` and `C_b^k(B_R(0))` for every `R ≤ log 2`, satisfies
   `∇ φ(0) = 1 ≠ 0`, `0 < gradInfNorm (B_R(0)) φ` for `0 < R ≤ log 2`, and `Δ_p φ(0) = p - 1`,
   has a convergent principal-value integral defining `-(-\Delta)_p^s φ(0)` for `0 < s < 1` and
   `1 < p`, and exhibits non-vanishing quadratic leading errors `C r^2 + O(r^3)` (local sphere and
   ball) and `C r^{2 + p(1 - s)} + O(r^{3 + p(1 - s)})` (fractional) for all `1 < p` (hence in
   particular for `3 ≤ p` and `4 ≤ p`).

## Main declarations

* `optimalityProfileQuad`, `isBoundedContDiffOn_optimalityProfileQuad`,
  `gradient_optimalityProfileQuad_zero`,
  `classicalPLaplacian_optimalityProfileQuad_zero`.
* `optimalityConstQuadSphere`, `optimalityConstQuadBall`,
  `optimalityConstQuadFrac`,
  `tendsto_setIntegral_compl_ball_optimalityProfileQuad`,
  `abs_sub_asympExpPLapSphere_optimalityProfileQuad`,
  `abs_sub_asympExpPLapBall_optimalityProfileQuad`,
  `abs_sub_asympExpFracPLap_optimalityProfileQuad`.
* `optimalityProfileExp`, `isBoundedContDiffOn_optimalityProfileExp`,
  `gradient_optimalityProfileExp_zero`,
  `gradInfNorm_optimalityProfileExp_pos`,
  `classicalPLaplacian_optimalityProfileExp_zero`.
* `optimalityConstExpSphere`, `optimalityConstExpBall`,
  `optimalityConstExpFrac`,
  `tendsto_setIntegral_compl_ball_optimalityProfileExp`,
  `exists_abs_sub_asympExpPLapSphere_optimalityProfileExp`,
  `exists_abs_sub_asympExpPLapBall_optimalityProfileExp`,
  `exists_abs_sub_asympExpFracPLap_optimalityProfileExp`.

## Source correspondence

* `2023-03-04-OrdersMVP.tex` (`arXiv:2303.02502v1`):
  * `\label{rem:optim}`: optimality of local and fractional mean-value orders via
    `φ(x) = min(x^2, 1)` (`p > 2`) and `φ(x) = min(e^x, 2)` (`p ≥ 4`).
  * Remark following `\label{asympExp}` (lines 438–441) and `\label{thm:1Dresult}`: validity of
    the exponential optimality witness across `p ≥ 3` (and all `p > 1` in dimension `1`).

## Formalization notes

None.
-/

@[expose] public section

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set TauCeti.Probability Topology
open scoped Gradient RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2303_02502

open PDE TauCeti TauCeti.PDE

/-! ### Section 1: One-Dimensional Radial Integral and Operator Helpers -/

section Helpers1D

private lemma finrank_real_cast : (Module.finrank ℝ ℝ : ℝ) = 1 := by
  simp

private lemma toSphere_real_univ_real : (volume : Measure ℝ).toSphere.real Set.univ = 2 := by
  have h1 := volume_real_ball_eq_toSphere_mul_rpow (E := ℝ) (by simp) zero_lt_one
  rw [Real.volume_real_ball zero_le_one, finrank_real_cast] at h1
  simp only [Real.rpow_one, div_one, one_mul, mul_one] at h1
  exact h1.symm

private lemma integrableOn_ball_norm_rpow {β r : ℝ} (hr : 0 < r) (hβ : -1 < β) :
    IntegrableOn (fun y : ℝ ↦ ‖y‖ ^ β) (Metric.ball (0 : ℝ) r) volume := by
  have h := integrableOn_ball_radial_mul_unit (E := ℝ) (by simp)
    (G := fun _ : ℝ ↦ (1 : ℝ)) measurable_const (integrable_const 1) hr
    (by rwa [finrank_real_cast])
  simpa using h

private lemma integral_ball_norm_rpow {β r : ℝ} (hr : 0 < r) (hβ : -1 < β) :
    ∫ y in Metric.ball (0 : ℝ) r, ‖y‖ ^ β = 2 * r ^ (1 + β) / (1 + β) := by
  have h := integral_ball_radial_mul_unit (E := ℝ) (by simp)
    (G := fun _ : ℝ ↦ (1 : ℝ)) measurable_const (integrable_const 1) hr
    (by rwa [finrank_real_cast])
  rw [toSphere_real_univ_real, finrank_real_cast] at h
  simp only [one_mul, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
    smul_eq_mul, mul_one] at h
  rw [h]
  ring

private lemma symmSecondDiffPLap_eq_norm (p : ℝ) (φ : ℝ → ℝ) (x y : ℝ) :
    symmSecondDiffPLap p φ x y = symmSecondDiffPLap p φ x ‖y‖ := by
  rw [Real.norm_eq_abs]
  rcases abs_choice y with h | h <;> rw [h]
  exact (symmSecondDiffPLap_neg p φ x y).symm

private lemma integrableOn_compl_ball_of_bdd {s p r M : ℝ} (hs₀ : 0 < s) (hp : 1 < p)
    (hr : 0 < r) {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hbd : ∀ y : ℝ, |φ (0 + y) - φ 0| ≤ M) :
    IntegrableOn (fun y : ℝ ↦
      pLaplaceVec p (φ (0 + y) - φ 0) / ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + s * p))
      (Metric.ball (0 : ℝ) r)ᶜ volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hrpow : IntegrableOn (fun y : ℝ ↦ ‖y‖ ^ (-((Module.finrank ℝ ℝ : ℝ) + s * p)))
      (Metric.closedBall (0 : ℝ) (r / 2))ᶜ volume :=
    (TauCeti.integrableOn_norm_rpow_compl_closedBall_iff (E := ℝ) (mu := volume)
      (half_pos hr)).mpr (by rw [finrank_real_cast]; nlinarith)
  have hsub : (Metric.ball (0 : ℝ) r)ᶜ ⊆ (Metric.closedBall (0 : ℝ) (r / 2))ᶜ := fun y hy ↦ by
    simp only [mem_compl_iff, mem_ball, mem_closedBall, dist_zero_right, not_lt, not_le] at hy ⊢
    linarith
  have hmeas : Measurable fun y : ℝ ↦
      pLaplaceVec p (φ (0 + y) - φ 0) / ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + s * p) :=
    ((continuous_pLaplaceVec hp).comp
      ((hcont.comp (continuous_const.add continuous_id)).sub continuous_const)).measurable.div
      (measurable_norm.pow_const _)
  refine ((hrpow.mono_set hsub).const_mul (M ^ (p - 1))).mono'
    hmeas.aestronglyMeasurable.restrict (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_div, ← Real.norm_eq_abs (pLaplaceVec p _), norm_pLaplaceVec hp,
    Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), div_eq_mul_inv,
    ← Real.rpow_neg (norm_nonneg y)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) (hbd y) (sub_pos.mpr hp).le)
    (Real.rpow_nonneg (norm_nonneg y) _)

private lemma integrableOn_ball_pLaplaceVec_of_continuous {p : ℝ} (hp : 1 < p) (r : ℝ)
    {φ : ℝ → ℝ} (hcont : Continuous φ) :
    IntegrableOn (fun y : ℝ ↦ pLaplaceVec p (φ (0 + y) - φ 0)) (Metric.ball (0 : ℝ) r) volume := by
  have hc : Continuous fun y : ℝ ↦ pLaplaceVec p (φ (0 + y) - φ 0) :=
    (continuous_pLaplaceVec hp).comp
      ((hcont.comp (continuous_const.add continuous_id)).sub continuous_const)
  exact hc.continuousOn.integrableOn_Icc (a := -|r|) (b := |r|) |>.mono_set fun y hy ↦ by
    have hlt : |y| < |r| := (by simpa [mem_ball, dist_zero_right] using hy : |y| < r).trans_le
      (le_abs_self r)
    exact ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩

end Helpers1D

/-! ### Section 2: Critical-Point Quadratic Truncation Profile (`optimalityProfileQuad`) -/

section QuadraticProfile

/-- The one-dimensional quadratic truncation profile `φ(x) = min(x^2, 1)`, which has a degenerate
critical point at `0` (`∇ φ(0) = 0`) and realizes the optimal asymptotic expansion error rates for
`p > 2`. -/
def optimalityProfileQuad (x : ℝ) : ℝ :=
  min (x ^ 2) 1

/-- Definitional unfolding of `optimalityProfileQuad`. -/
theorem optimalityProfileQuad_def (x : ℝ) :
    optimalityProfileQuad x = min (x ^ 2) 1 := rfl

/-- On `|x| ≤ 1`, `optimalityProfileQuad x` agrees with `x ^ 2`. -/
@[simp, grind =]
theorem optimalityProfileQuad_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) :
    optimalityProfileQuad x = x ^ 2 :=
  min_eq_left (by nlinarith [abs_le.mp hx])

/-- On `1 ≤ |x|`, `optimalityProfileQuad x` is identically `1`. -/
@[simp, grind =]
theorem optimalityProfileQuad_of_one_le_abs {x : ℝ} (hx : 1 ≤ |x|) :
    optimalityProfileQuad x = 1 :=
  min_eq_right (by have := sq_le_sq.mpr (by simpa using hx : |1| ≤ |x|); linarith)

/-- Value of `optimalityProfileQuad` at `0`. -/
theorem optimalityProfileQuad_zero : optimalityProfileQuad 0 = 0 := by
  simp

/-- `optimalityProfileQuad` is an even function on `ℝ`. -/
@[simp, grind =]
theorem optimalityProfileQuad_neg (x : ℝ) :
    optimalityProfileQuad (-x) = optimalityProfileQuad x := by
  simp [optimalityProfileQuad_def]

private lemma continuous_optimalityProfileQuad : Continuous optimalityProfileQuad :=
  (continuous_id.pow 2).min continuous_const

/-- `optimalityProfileQuad` is globally nonnegative. -/
theorem optimalityProfileQuad_nonneg (x : ℝ) : 0 ≤ optimalityProfileQuad x :=
  le_min (sq_nonneg x) zero_le_one

/-- `optimalityProfileQuad` is globally bounded above by `1`. -/
theorem optimalityProfileQuad_le_one (x : ℝ) : optimalityProfileQuad x ≤ 1 :=
  min_le_right _ _

/-- `optimalityProfileQuad` is globally bounded in absolute value by `1` (`φ ∈ L^∞(ℝ)`). -/
theorem abs_optimalityProfileQuad_le_one (x : ℝ) : |optimalityProfileQuad x| ≤ 1 := by
  rw [abs_of_nonneg (optimalityProfileQuad_nonneg x)]
  exact optimalityProfileQuad_le_one x

/-- On any open ball `B_R(0)` with `R ≤ 1` (in particular `0 < R < 1`), `optimalityProfileQuad`
belongs to `C_b^k(B_R(0))` for every `k : ℕ` (in particular `k = 4`). -/
theorem isBoundedContDiffOn_optimalityProfileQuad (k : ℕ) {R : ℝ} (hR : R ≤ 1) :
    IsBoundedContDiffOn k (Metric.ball (0 : ℝ) R) optimalityProfileQuad := by
  refine (ContDiff.isBoundedContDiffOn_of_isBounded ((contDiff_id (n := k)).pow 2)
    Metric.isBounded_ball).congr_of_isOpen Metric.isOpen_ball fun x hx ↦ ?_
  have hx1 : |x| ≤ 1 := (by simpa [mem_ball, dist_zero_right] using hx : |x| < R).le.trans hR
  exact optimalityProfileQuad_of_abs_le_one hx1

private lemma optimalityProfileQuad_eventuallyEq_sq :
    optimalityProfileQuad =ᶠ[𝓝 (0 : ℝ)] fun x : ℝ ↦ x ^ 2 := by
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with x hx
  exact optimalityProfileQuad_of_abs_le_one
    (by simpa [mem_ball, dist_zero_right] using hx : |x| < 1).le

/-- The gradient of `optimalityProfileQuad` vanishes at the critical point `0`. -/
@[simp]
theorem gradient_optimalityProfileQuad_zero : ∇ optimalityProfileQuad 0 = 0 := by
  rw [gradient_eq_deriv', optimalityProfileQuad_eventuallyEq_sq.deriv_eq,
    (hasDerivAt_pow 2 (0 : ℝ)).deriv]
  simp

/-- For every `2 < p`, the classical `p`-Laplacian of `optimalityProfileQuad` vanishes at `0`. -/
theorem classicalPLaplacian_optimalityProfileQuad_zero {p : ℝ} (hp : 2 < p) :
    classicalPLaplacian p optimalityProfileQuad 0 = 0 := by
  rw [classicalPLaplacian_def, infinityLaplacian_def, gradient_optimalityProfileQuad_zero,
    norm_zero, Real.zero_rpow (sub_ne_zero.mpr hp.ne'), zero_mul, map_zero, inner_zero_left,
    mul_zero, add_zero]

/-- Leading spherical error constant `2` for `optimalityProfileQuad` at `0`. -/
def optimalityConstQuadSphere : ℝ := 2

/-- Unfolding lemma for `optimalityConstQuadSphere`. -/
theorem optimalityConstQuadSphere_def : optimalityConstQuadSphere = 2 := rfl

/-- `optimalityConstQuadSphere` is strictly positive. -/
theorem optimalityConstQuadSphere_pos : 0 < optimalityConstQuadSphere := by
  rw [optimalityConstQuadSphere_def]; norm_num

/-- `optimalityConstQuadSphere` is nonzero. -/
theorem optimalityConstQuadSphere_ne_zero : optimalityConstQuadSphere ≠ 0 :=
  optimalityConstQuadSphere_pos.ne'

/-- Leading ball-average error constant `2(p + 1) / (2p - 1)` for `optimalityProfileQuad` at `0`. -/
def optimalityConstQuadBall (p : ℝ) : ℝ := 2 * (p + 1) / (2 * p - 1)

/-- Unfolding lemma for `optimalityConstQuadBall`. -/
theorem optimalityConstQuadBall_def (p : ℝ) :
    optimalityConstQuadBall p = 2 * (p + 1) / (2 * p - 1) := rfl

/-- `optimalityConstQuadBall p` is strictly positive for `2 < p`. -/
theorem optimalityConstQuadBall_pos {p : ℝ} (hp : 2 < p) : 0 < optimalityConstQuadBall p :=
  by rw [optimalityConstQuadBall_def]; exact div_pos (by linarith) (by linarith)

/-- `optimalityConstQuadBall p` is nonzero for `2 < p`. -/
theorem optimalityConstQuadBall_ne_zero {p : ℝ} (hp : 2 < p) : optimalityConstQuadBall p ≠ 0 :=
  (optimalityConstQuadBall_pos hp).ne'

/-- Leading fractional error constant
`2(p - 2)(ps + 1) / (((p - 2) + p(1 - s)) · p(1 - s) · (2p - 1))` for `optimalityProfileQuad`. -/
def optimalityConstQuadFrac (s p : ℝ) : ℝ :=
  2 * (p - 2) * (p * s + 1) / (((p - 2) + p * (1 - s)) * (p * (1 - s)) * (2 * p - 1))

/-- Unfolding lemma for `optimalityConstQuadFrac`. -/
theorem optimalityConstQuadFrac_def (s p : ℝ) :
    optimalityConstQuadFrac s p =
      2 * (p - 2) * (p * s + 1) / (((p - 2) + p * (1 - s)) * (p * (1 - s)) * (2 * p - 1)) := rfl

/-- `optimalityConstQuadFrac s p` is strictly positive for `0 < s < 1` and `2 < p`. -/
theorem optimalityConstQuadFrac_pos {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) :
    0 < optimalityConstQuadFrac s p := by
  rw [optimalityConstQuadFrac_def]
  have hp0 : 0 < p := by linarith
  have hps : 0 < p * s := mul_pos hp0 hs₀
  have hp1s : 0 < p * (1 - s) := mul_pos hp0 (sub_pos.mpr hs₁)
  exact div_pos (mul_pos (by linarith) (by linarith))
    (mul_pos (mul_pos (by linarith) hp1s) (by linarith))

/-- `optimalityConstQuadFrac s p` is nonzero for `0 < s < 1` and `2 < p`. -/
theorem optimalityConstQuadFrac_ne_zero {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) :
    optimalityConstQuadFrac s p ≠ 0 := (optimalityConstQuadFrac_pos hs₀ hs₁ hp).ne'

private lemma pLaplaceVec_optimalityProfileQuad_of_norm_le_one {p y : ℝ} (hp : 2 < p)
    (hy : ‖y‖ ≤ 1) :
    pLaplaceVec p (optimalityProfileQuad (0 + y) - optimalityProfileQuad 0) =
      ‖y‖ ^ (2 * p - 2) := by
  have hy_abs : |y| ≤ 1 := by simpa using hy
  rw [zero_add, optimalityProfileQuad_zero, sub_zero, optimalityProfileQuad_of_abs_le_one hy_abs,
    pLaplaceVec_real_of_nonneg (one_lt_two.trans hp) (sq_nonneg y)]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [Real.zero_rpow (by linarith : p - 1 ≠ 0), Real.zero_rpow (by linarith : 2 * p - 2 ≠ 0)]
  · rw [← sq_abs y, ← Real.norm_eq_abs, ← Real.rpow_natCast ‖y‖ 2,
      ← Real.rpow_mul (norm_nonneg y)]
    congr 1; push_cast; ring

private lemma symmSecondDiffPLap_optimalityProfileQuad_of_norm_le_one {p y : ℝ} (hp : 2 < p)
    (hy : ‖y‖ ≤ 1) :
    symmSecondDiffPLap p optimalityProfileQuad 0 y = 2 * ‖y‖ ^ (p - 2) := by
  rcases eq_or_ne y 0 with rfl | hy0
  · simp [Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
  · have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have h1 := pLaplaceVec_optimalityProfileQuad_of_norm_le_one hp hy
    have h2 := pLaplaceVec_optimalityProfileQuad_of_norm_le_one hp (y := -y) (by simpa using hy)
    rw [symmSecondDiffPLap_def, show (0 : ℝ) - y = 0 + -y by ring, h1, h2, norm_neg]
    have hpow : ‖y‖ ^ (2 * p - 2) = ‖y‖ ^ (p - 2) * ‖y‖ ^ p := by
      rw [← Real.rpow_add hyn]; congr 1; ring
    rw [hpow]
    field_simp [(Real.rpow_pos_of_pos hyn p).ne']
    ring

private lemma integrableOn_ball_symm_optimalityProfileQuad {s p r : ℝ} (hs₁ : s < 1) (hp : 2 < p)
    (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    IntegrableOn (fun y : ℝ ↦ symmSecondDiffPLap p optimalityProfileQuad 0 y /
      ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) - (1 - s) * p)) (Metric.ball (0 : ℝ) r) volume := by
  set β : ℝ := (p - 2) + (1 - s) * p - 1
  have hβ : -1 < β := by
    have : 0 < (1 - s) * p := mul_pos (sub_pos.mpr hs₁) (by linarith)
    dsimp [β]; linarith
  refine ((integrableOn_ball_norm_rpow hr₀ hβ).const_mul 2).congr ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with y hyb hy0
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hy1 : ‖y‖ ≤ 1 := (by simpa [mem_ball, dist_zero_right] using hyb : ‖y‖ < r).le.trans hr₁
  rw [symmSecondDiffPLap_optimalityProfileQuad_of_norm_le_one hp hy1, finrank_real_cast,
    div_eq_mul_inv, ← Real.rpow_neg hyn.le, mul_assoc, ← Real.rpow_add hyn]
  congr 2; dsimp [β]; ring

/-- Existence of the principal-value limit defining
`negFracPLaplacianPV s p optimalityProfileQuad 0` for `0 < s < 1` and `2 < p`. -/
theorem tendsto_setIntegral_compl_ball_optimalityProfileQuad {s p : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hp : 2 < p) :
    Tendsto (fun ε : ℝ ↦ ∫ y in (Metric.ball (0 : ℝ) ε)ᶜ,
        pLaplaceVec p (optimalityProfileQuad (0 + y) - optimalityProfileQuad 0) /
          ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + s * p))
      (𝓝[>] 0) (𝓝 (negFracPLaplacianPV s p optimalityProfileQuad 0)) := by
  have hint_compl := integrableOn_compl_ball_of_bdd (M := 1) hs₀ (one_lt_two.trans hp) zero_lt_one
    continuous_optimalityProfileQuad fun y ↦ by
      simpa using abs_optimalityProfileQuad_le_one y
  have hint_symm := integrableOn_ball_symm_optimalityProfileQuad hs₁ hp zero_lt_one le_rfl
  have hint_J := integrableOn_ball_pLaplaceVec_of_continuous (one_lt_two.trans hp) 1
    continuous_optimalityProfileQuad
  rw [negFracPLaplacianPV_eq_half_symm_add_compl zero_lt_one 0 hint_compl hint_symm hint_J]
  exact tendsto_setIntegral_compl_ball_eq_half_symm_add zero_lt_one 0 hint_compl hint_symm hint_J

/-- Exact evaluation of `\mathcal{M}_{r,1}^p[\varphi](0)` for `optimalityProfileQuad` when `2 < p`
and `0 < r ≤ 1`. -/
theorem asympExpPLapSphere_optimalityProfileQuad_zero {p r : ℝ} (hp : 2 < p) (hr₀ : 0 < r)
    (hr₁ : r ≤ 1) :
    asympExpPLapSphere p optimalityProfileQuad r 0 =
      optimalityConstQuadSphere * r ^ (p - 2) := by
  have hr_norm : ‖r‖ ≤ 1 := by rwa [Real.norm_of_nonneg hr₀.le]
  have hpos_r := pLaplaceVec_optimalityProfileQuad_of_norm_le_one hp hr_norm
  have hneg_r := pLaplaceVec_optimalityProfileQuad_of_norm_le_one hp (y := -r)
    (by simpa using hr_norm)
  rw [asympExpPLapSphere_eq_real, show (0 : ℝ) - r = 0 + -r by ring, hpos_r, hneg_r, norm_neg,
    Real.norm_of_nonneg hr₀.le, optimalityConstQuadSphere_def]
  have hpow : r ^ (2 * p - 2) = r ^ (p - 2) * r ^ p := by
    rw [← Real.rpow_add hr₀]; congr 1; ring
  rw [hpow]
  field_simp [(Real.rpow_pos_of_pos hr₀ p).ne']
  ring

/-- Exact spherical expansion error `|Δ_p φ(0) - \mathcal{M}_{r,1}^p[φ](0)| = 2 r^{p - 2}` for
`optimalityProfileQuad` when `2 < p` and `0 < r ≤ 1`. -/
theorem abs_sub_asympExpPLapSphere_optimalityProfileQuad {p r : ℝ} (hp : 2 < p) (hr₀ : 0 < r)
    (hr₁ : r ≤ 1) :
    |classicalPLaplacian p optimalityProfileQuad 0 -
        asympExpPLapSphere p optimalityProfileQuad r 0| =
      optimalityConstQuadSphere * r ^ (p - 2) := by
  rw [classicalPLaplacian_optimalityProfileQuad_zero hp,
    asympExpPLapSphere_optimalityProfileQuad_zero hp hr₀ hr₁, zero_sub, abs_neg,
    abs_of_pos (mul_pos optimalityConstQuadSphere_pos (Real.rpow_pos_of_pos hr₀ _))]

/-- Exact evaluation of `\mathcal{M}_{r,2}^p[\varphi](0)` for `optimalityProfileQuad` when `2 < p`
and `0 < r ≤ 1`. -/
theorem asympExpPLapBall_optimalityProfileQuad_zero {p r : ℝ} (hp : 2 < p) (hr₀ : 0 < r)
    (hr₁ : r ≤ 1) :
    asympExpPLapBall p optimalityProfileQuad r 0 =
      optimalityConstQuadBall p * r ^ (p - 2) := by
  rw [asympExpPLapBall_def, kappaPLap_eq_two_of_finrank_eq_one (Module.finrank_self ℝ),
    finrank_real_cast, setAverage_eq, Real.volume_real_ball hr₀.le, smul_eq_mul]
  have heq : ∫ y in Metric.ball (0 : ℝ) r,
        pLaplaceVec p (optimalityProfileQuad (0 + y) - optimalityProfileQuad 0) =
      ∫ y in Metric.ball (0 : ℝ) r, ‖y‖ ^ (2 * p - 2) :=
    setIntegral_congr_fun isOpen_ball.measurableSet fun y hy ↦
      pLaplaceVec_optimalityProfileQuad_of_norm_le_one hp
        ((by simpa [mem_ball, dist_zero_right] using hy : ‖y‖ < r).le.trans hr₁)
  rw [heq, integral_ball_norm_rpow hr₀ (by linarith), show 1 + (2 * p - 2) = 2 * p - 1 by ring,
    optimalityConstQuadBall_def]
  have hpow : r ^ (2 * p - 1) = r * r ^ p * r ^ (p - 2) := by
    rw [mul_comm r (r ^ p), ← Real.rpow_add_one hr₀.ne' p, ← Real.rpow_add hr₀]
    congr 1; ring
  rw [hpow]
  field_simp [hr₀.ne', (Real.rpow_pos_of_pos hr₀ p).ne', (by linarith : 2 * p - 1 ≠ 0)]

/-- Exact ball-average expansion error
`|Δ_p φ(0) - \mathcal{M}_{r,2}^p[φ](0)| = C_{p,2} r^{p - 2}` for `optimalityProfileQuad` when
`2 < p` and `0 < r ≤ 1`. -/
theorem abs_sub_asympExpPLapBall_optimalityProfileQuad {p r : ℝ} (hp : 2 < p) (hr₀ : 0 < r)
    (hr₁ : r ≤ 1) :
    |classicalPLaplacian p optimalityProfileQuad 0 -
        asympExpPLapBall p optimalityProfileQuad r 0| =
      optimalityConstQuadBall p * r ^ (p - 2) := by
  rw [classicalPLaplacian_optimalityProfileQuad_zero hp,
    asympExpPLapBall_optimalityProfileQuad_zero hp hr₀ hr₁, zero_sub, abs_neg,
    abs_of_pos (mul_pos (optimalityConstQuadBall_pos hp) (Real.rpow_pos_of_pos hr₀ _))]

private lemma integral_ball_norm_rpow_mul_symm_quad {p r q : ℝ} (hp : 2 < p) (hr₀ : 0 < r)
    (hr₁ : r ≤ 1) (hq : -1 < q + p - 2) :
    ∫ y in Metric.ball (0 : ℝ) r, ‖y‖ ^ q * symmSecondDiffPLap p optimalityProfileQuad 0 y =
      2 * (2 * r ^ (q + p - 1) / (q + p - 1)) := by
  have hcongr : (fun y : ℝ ↦ ‖y‖ ^ q * symmSecondDiffPLap p optimalityProfileQuad 0 y) =ᵐ[
        volume.restrict (Metric.ball (0 : ℝ) r)]
      fun y : ℝ ↦ 2 * ‖y‖ ^ (q + p - 2) := by
    filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with y hyb hy0
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hy1 : ‖y‖ ≤ 1 := (by simpa [mem_ball, dist_zero_right] using hyb : ‖y‖ < r).le.trans hr₁
    rw [symmSecondDiffPLap_optimalityProfileQuad_of_norm_le_one hp hy1, mul_left_comm,
      ← Real.rpow_add hyn]
    congr 2; ring
  rw [integral_congr_ae hcongr, integral_const_mul, integral_ball_norm_rpow hr₀ hq,
    show 1 + (q + p - 2) = q + p - 1 by ring]

/-- Exact signed nonlocal expansion error for `optimalityProfileQuad` at `0` when `0 < s < 1`,
`2 < p`, and `0 < r ≤ 1`. -/
theorem negFracPLaplacianPV_sub_asympExpFracPLap_optimalityProfileQuad_zero {s p r : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 2 < p) (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    negFracPLaplacianPV s p optimalityProfileQuad 0 -
        asympExpFracPLap s p optimalityProfileQuad r 0 =
      -optimalityConstQuadFrac s p * r ^ (p - 2 + p * (1 - s)) := by
  have hint_compl := integrableOn_compl_ball_of_bdd (M := 1) hs₀ (one_lt_two.trans hp) hr₀
    continuous_optimalityProfileQuad fun y ↦ by simpa using abs_optimalityProfileQuad_le_one y
  have hint_symm := integrableOn_ball_symm_optimalityProfileQuad hs₁ hp hr₀ hr₁
  have hint_J := integrableOn_ball_pLaplaceVec_of_continuous (one_lt_two.trans hp) r
    continuous_optimalityProfileQuad
  rw [negFracPLaplacianPV_sub_asympExpFracPLap hr₀ 0 hint_compl hint_symm hint_J, finrank_real_cast]
  set A : ℝ := p - 2 + p * (1 - s)
  have hA_pos : 0 < A := by
    have : 0 < p * (1 - s) := mul_pos (by linarith) (sub_pos.mpr hs₁); dsimp [A]; linarith
  have hI1 : ∫ y in Metric.ball (0 : ℝ) r,
        symmSecondDiffPLap p optimalityProfileQuad 0 y / ‖y‖ ^ (1 - (1 - s) * p) =
      2 * (2 * r ^ A / A) := by
    have hae : (fun y : ℝ ↦ symmSecondDiffPLap p optimalityProfileQuad 0 y /
          ‖y‖ ^ (1 - (1 - s) * p)) =ᵐ[volume.restrict (Metric.ball (0 : ℝ) r)]
        fun y : ℝ ↦ ‖y‖ ^ (p * (1 - s) - 1) * symmSecondDiffPLap p optimalityProfileQuad 0 y := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))]
        with y _
      rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg y), mul_comm,
        show -(1 - (1 - s) * p) = p * (1 - s) - 1 by ring]
    rw [integral_congr_ae hae, integral_ball_norm_rpow_mul_symm_quad hp hr₀ hr₁
      (by dsimp [A] at hA_pos; linarith), show p * (1 - s) - 1 + p - 1 = A by dsimp [A]; ring]
  have hI2 := integral_ball_norm_rpow_mul_symm_quad (q := p) hp hr₀ hr₁ (by linarith)
  rw [show p + p - 1 = 2 * p - 1 by ring] at hI2
  have hrpow : r ^ (2 * p - 1) = r ^ (1 + s * p) * r ^ A := by
    rw [← Real.rpow_add hr₀]; congr 1; dsimp [A]; ring
  rw [hI1, hI2, hrpow, optimalityConstQuadFrac_def]
  have hrs : r ^ (1 + s * p) ≠ 0 := (Real.rpow_pos_of_pos hr₀ _).ne'
  change (1 / 2) * (2 * (2 * r ^ A / A)) -
      (p + 1) / (2 * p * (1 - s) * r ^ (1 + s * p)) *
        (2 * (2 * (r ^ (1 + s * p) * r ^ A) / (2 * p - 1))) =
    -(2 * (p - 2) * (p * s + 1) / (A * (p * (1 - s)) * (2 * p - 1))) * r ^ A
  field_simp [hA_pos.ne', (by linarith : p ≠ 0), (sub_pos.mpr hs₁).ne',
    (by linarith : 2 * p - 1 ≠ 0), hrs]
  ring

/-- Exact fractional expansion error
`|-(-\Delta)_p^s φ(0) - \mathcal{M}_r^{s,p}[φ](0)| = C_{s,p} r^{p - 2 + p(1 - s)}` for
`optimalityProfileQuad` when `0 < s < 1`, `2 < p`, and `0 < r ≤ 1`. -/
theorem abs_sub_asympExpFracPLap_optimalityProfileQuad {s p r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : 2 < p) (hr₀ : 0 < r) (hr₁ : r ≤ 1) :
    |negFracPLaplacianPV s p optimalityProfileQuad 0 -
        asympExpFracPLap s p optimalityProfileQuad r 0| =
      optimalityConstQuadFrac s p * r ^ (p - 2 + p * (1 - s)) := by
  rw [negFracPLaplacianPV_sub_asympExpFracPLap_optimalityProfileQuad_zero hs₀ hs₁ hp hr₀ hr₁,
    neg_mul, abs_neg,
    abs_of_pos (mul_pos (optimalityConstQuadFrac_pos hs₀ hs₁ hp) (Real.rpow_pos_of_pos hr₀ _))]

end QuadraticProfile

/-! ### Section 3: Non-Critical Exponential Truncation Profile (`optimalityProfileExp`) -/

section ExponentialProfile

/-- The one-dimensional exponential truncation profile `φ(x) = min(e^x, 2)`, which satisfies
`∇ φ(0) = 1 ≠ 0` and realizes the optimal quadratic asymptotic error rates `O(r^2)` (local) and
`O(r^{2 + p(1 - s)})` (fractional) for all `1 < p` (and in particular `3 ≤ p` and `4 ≤ p`). -/
def optimalityProfileExp (x : ℝ) : ℝ :=
  min (Real.exp x) 2

/-- Definitional unfolding of `optimalityProfileExp`. -/
theorem optimalityProfileExp_def (x : ℝ) :
    optimalityProfileExp x = min (Real.exp x) 2 := rfl

/-- For `x ≤ log 2`, `optimalityProfileExp x` agrees with `Real.exp x`. -/
@[simp, grind =]
theorem optimalityProfileExp_of_le_log_two {x : ℝ} (hx : x ≤ Real.log 2) :
    optimalityProfileExp x = Real.exp x :=
  min_eq_left ((Real.exp_le_exp.mpr hx).trans_eq (Real.exp_log two_pos))

/-- For `log 2 ≤ x`, `optimalityProfileExp x` is identically `2`. -/
@[simp, grind =]
theorem optimalityProfileExp_of_log_two_le {x : ℝ} (hx : Real.log 2 ≤ x) :
    optimalityProfileExp x = 2 :=
  min_eq_right ((Real.exp_log two_pos).symm.trans_le (Real.exp_le_exp.mpr hx))

/-- Value of `optimalityProfileExp` at `0`. -/
@[simp, grind =]
theorem optimalityProfileExp_zero : optimalityProfileExp 0 = 1 := by
  rw [optimalityProfileExp_def, Real.exp_zero, min_eq_left one_le_two]

private lemma continuous_optimalityProfileExp : Continuous optimalityProfileExp :=
  Real.continuous_exp.min continuous_const

/-- `optimalityProfileExp` is strictly positive everywhere on `ℝ`. -/
theorem optimalityProfileExp_pos (x : ℝ) : 0 < optimalityProfileExp x :=
  lt_min (Real.exp_pos x) two_pos

/-- `optimalityProfileExp` is globally bounded above by `2`. -/
theorem optimalityProfileExp_le_two (x : ℝ) : optimalityProfileExp x ≤ 2 :=
  min_le_right _ _

/-- `optimalityProfileExp` is globally bounded in absolute value by `2` (`φ ∈ L^∞(ℝ)`). -/
theorem abs_optimalityProfileExp_le_two (x : ℝ) : |optimalityProfileExp x| ≤ 2 := by
  rw [abs_of_pos (optimalityProfileExp_pos x)]
  exact optimalityProfileExp_le_two x

/-- On any open ball `B_R(0)` with `R ≤ log 2` (in particular `0 < R < log 2`),
`optimalityProfileExp` belongs to `C_b^k(B_R(0))` for every `k : ℕ` (in particular `k = 4`). -/
theorem isBoundedContDiffOn_optimalityProfileExp (k : ℕ) {R : ℝ} (hR : R ≤ Real.log 2) :
    IsBoundedContDiffOn k (Metric.ball (0 : ℝ) R) optimalityProfileExp := by
  refine (ContDiff.isBoundedContDiffOn_of_isBounded (Real.contDiff_exp (n := k))
    Metric.isBounded_ball).congr_of_isOpen Metric.isOpen_ball fun x hx ↦ ?_
  have hx_lt : |x| < R := by simpa [mem_ball, dist_zero_right] using hx
  exact optimalityProfileExp_of_le_log_two ((le_abs_self x).trans (hx_lt.le.trans hR))

private lemma optimalityProfileExp_eventuallyEq_exp {z : ℝ} (hz : z < Real.log 2) :
    optimalityProfileExp =ᶠ[𝓝 z] Real.exp := by
  filter_upwards [isOpen_Iio.mem_nhds hz] with x hx
  exact optimalityProfileExp_of_le_log_two (mem_Iio.mp hx).le

private lemma gradient_optimalityProfileExp_of_lt_log_two {z : ℝ} (hz : z < Real.log 2) :
    ∇ optimalityProfileExp z = Real.exp z := by
  rw [gradient_eq_deriv', (optimalityProfileExp_eventuallyEq_exp hz).deriv_eq, Real.deriv_exp]

/-- At `0`, the gradient of `optimalityProfileExp` equals `1`. -/
@[simp]
theorem gradient_optimalityProfileExp_zero : ∇ optimalityProfileExp 0 = 1 := by
  rw [gradient_optimalityProfileExp_of_lt_log_two (Real.log_pos one_lt_two), Real.exp_zero]

/-- At `0`, `optimalityProfileExp` is non-critical (`∇ φ(0) ≠ 0`). -/
theorem gradient_optimalityProfileExp_zero_ne_zero : ∇ optimalityProfileExp 0 ≠ 0 := by
  rw [gradient_optimalityProfileExp_zero]; exact one_ne_zero

/-- On any ball `B_R(0)` with `0 < R ≤ log 2` (in particular `0 < R < log 2`), the gradient
infimum norm `gradInfNorm (B_R(0)) optimalityProfileExp` is strictly positive. -/
theorem gradInfNorm_optimalityProfileExp_pos {R : ℝ} (hR₀ : 0 < R) (hR : R ≤ Real.log 2) :
    0 < gradInfNorm (Metric.ball (0 : ℝ) R) optimalityProfileExp := by
  refine (Real.exp_pos (-R)).trans_le (le_gradInfNorm (Metric.nonempty_ball.mpr hR₀) fun z hz ↦ ?_)
  have hz_abs : |z| < R := by simpa [mem_ball, dist_zero_right] using hz
  rw [gradient_optimalityProfileExp_of_lt_log_two ((le_abs_self z).trans_lt (hz_abs.trans_le hR)),
    Real.norm_of_nonneg (Real.exp_pos z).le]
  exact Real.exp_le_exp.mpr (by linarith [(abs_lt.mp hz_abs).1])

/-- At `0`, the classical `p`-Laplacian of `optimalityProfileExp` equals `p - 1`. -/
theorem classicalPLaplacian_optimalityProfileExp_zero (p : ℝ) :
    classicalPLaplacian p optimalityProfileExp 0 = p - 1 := by
  have hev := optimalityProfileExp_eventuallyEq_exp (Real.log_pos one_lt_two)
  have hΔ : Δ optimalityProfileExp 0 = 1 := by
    rw [(laplacian_congr_nhds hev).self_of_nhds, laplacian_eq_iteratedDeriv_real,
      iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp, Real.exp_zero]
  have hinf : infinityLaplacian optimalityProfileExp 0 = 1 := by
    rw [infinityLaplacian_def, gradient_optimalityProfileExp_zero,
      TauCeti.hessianOperator_congr_of_eventuallyEq hev, ← TauCeti.fderiv_gradient]
    have hgrad_exp : (∇ Real.exp : ℝ → ℝ) = Real.exp := by
      ext u; rw [gradient_eq_deriv', Real.deriv_exp]
    rw [hgrad_exp, (Real.hasDerivAt_exp 0).hasFDerivAt.fderiv, Real.exp_zero]
    simp
  rw [classicalPLaplacian_def, gradient_optimalityProfileExp_zero, norm_one, Real.one_rpow,
    Real.one_rpow, hΔ, hinf]
  ring

/-- Leading spherical error constant `p(p - 1)^2 / 24` for `optimalityProfileExp` at `0`. -/
def optimalityConstExpSphere (p : ℝ) : ℝ :=
  p * (p - 1) ^ 2 / 24

/-- Unfolding lemma for `optimalityConstExpSphere`. -/
theorem optimalityConstExpSphere_def (p : ℝ) :
    optimalityConstExpSphere p = p * (p - 1) ^ 2 / 24 := rfl

/-- `optimalityConstExpSphere p` is strictly positive for `1 < p`. -/
theorem optimalityConstExpSphere_pos {p : ℝ} (hp : 1 < p) : 0 < optimalityConstExpSphere p := by
  rw [optimalityConstExpSphere_def]
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  positivity

/-- `optimalityConstExpSphere p` is nonzero for `1 < p`. -/
theorem optimalityConstExpSphere_ne_zero {p : ℝ} (hp : 1 < p) :
    optimalityConstExpSphere p ≠ 0 :=
  (optimalityConstExpSphere_pos hp).ne'

/-- Leading ball-average error constant `p(p + 1)(p - 1)^2 / (24(p + 3))` for
`optimalityProfileExp` at `0`. -/
def optimalityConstExpBall (p : ℝ) : ℝ :=
  p * (p + 1) * (p - 1) ^ 2 / (24 * (p + 3))

/-- Unfolding lemma for `optimalityConstExpBall`. -/
theorem optimalityConstExpBall_def (p : ℝ) :
    optimalityConstExpBall p = p * (p + 1) * (p - 1) ^ 2 / (24 * (p + 3)) := rfl

/-- `optimalityConstExpBall p` is strictly positive for `1 < p`. -/
theorem optimalityConstExpBall_pos {p : ℝ} (hp : 1 < p) : 0 < optimalityConstExpBall p := by
  rw [optimalityConstExpBall_def]
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  positivity

/-- `optimalityConstExpBall p` is nonzero for `1 < p`. -/
theorem optimalityConstExpBall_ne_zero {p : ℝ} (hp : 1 < p) :
    optimalityConstExpBall p ≠ 0 :=
  (optimalityConstExpBall_pos hp).ne'

/-- Leading fractional error constant
`(ps + 1)(p - 1)^2 / (12(2 + p(1 - s))(1 - s)(p + 3))` for `optimalityProfileExp` at `0`. -/
def optimalityConstExpFrac (s p : ℝ) : ℝ :=
  (p * s + 1) * (p - 1) ^ 2 / (12 * (2 + p * (1 - s)) * (1 - s) * (p + 3))

/-- Unfolding lemma for `optimalityConstExpFrac`. -/
theorem optimalityConstExpFrac_def (s p : ℝ) :
    optimalityConstExpFrac s p =
      (p * s + 1) * (p - 1) ^ 2 / (12 * (2 + p * (1 - s)) * (1 - s) * (p + 3)) := rfl

/-- `optimalityConstExpFrac s p` is strictly positive for `0 < s < 1` and `1 < p`. -/
theorem optimalityConstExpFrac_pos {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 1 < p) :
    0 < optimalityConstExpFrac s p := by
  rw [optimalityConstExpFrac_def]
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hps : 0 < p * s := mul_pos hp0 hs₀
  positivity

/-- `optimalityConstExpFrac s p` is nonzero for `0 < s < 1` and `1 < p`. -/
theorem optimalityConstExpFrac_ne_zero {s p : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1) (hp : 1 < p) :
    optimalityConstExpFrac s p ≠ 0 :=
  (optimalityConstExpFrac_pos hs₀ hs₁ hp).ne'

private lemma log_two_lt_one : Real.log 2 < 1 := by
  have h2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    norm_num at this ⊢; exact this
  simpa using Real.log_lt_log two_pos h2

private lemma exp_slope_sub_cubic_le {t : ℝ} (ht0 : t ≠ 0) (ht1 : |t| ≤ 1) :
    |(Real.exp t - 1) / t - (1 + t / 2 + t ^ 2 / 6 + t ^ 3 / 24)| ≤ (1 / 100) * |t| ^ 4 := by
  have hb := Real.exp_bound ht1 (n := 5) (by omega)
  have hsum : ∑ m ∈ Finset.range 5, t ^ m / (m.factorial : ℝ) =
      1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    push_cast; ring
  have hfac : ((5 : ℕ).succ : ℝ) / ((5 : ℕ).factorial * (5 : ℕ)) = 1 / 100 := by
    norm_num [Nat.factorial]
  rw [hsum, hfac] at hb
  have hid : (Real.exp t - 1) / t - (1 + t / 2 + t ^ 2 / 6 + t ^ 3 / 24) =
      (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)) / t := by
    field_simp [ht0]; ring
  have ht_pos : 0 < |t| := abs_pos.mpr ht0
  rw [hid, abs_div]
  calc |Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)| / |t|
      ≤ (|t| ^ 5 * (1 / 100)) / |t| := div_le_div_of_nonneg_right hb ht_pos.le
    _ = (1 / 100) * |t| ^ 4 := by field_simp [ht_pos.ne']

private def expSlopeCubic (t : ℝ) : ℝ :=
  t / 2 + t ^ 2 / 6 + t ^ 3 / 24

private def expSlopeTaylorPoly (p t : ℝ) : ℝ :=
  1 + ((p - 1) / 2) * t + ((p - 1) * (3 * p - 2) / 24) * t ^ 2 + (p * (p - 1) ^ 2 / 48) * t ^ 3

private lemma abs_expSlopeCubic_le {t : ℝ} (ht_half : |t| ≤ 1 / 2) :
    |expSlopeCubic t| ≤ (3 / 4) * |t| := by
  have h1 := abs_add_le (t / 2 + t ^ 2 / 6) (t ^ 3 / 24)
  have h2 := abs_add_le (t / 2) (t ^ 2 / 6)
  have h3 : |t / 2| = |t| / 2 := by rw [abs_div]; norm_num
  have h4 : |t ^ 2 / 6| = |t| ^ 2 / 6 := by rw [abs_div, abs_pow]; norm_num
  have h5 : |t ^ 3 / 24| = |t| ^ 3 / 24 := by rw [abs_div, abs_pow]; norm_num
  have ht2 : |t| ^ 2 ≤ (1 / 2) * |t| := by
    simpa [sq] using mul_le_mul_of_nonneg_right ht_half (abs_nonneg t)
  have ht3 : |t| ^ 3 ≤ (1 / 4) * |t| := by
    calc |t| ^ 3 = |t| * |t| ^ 2 := by ring
      _ ≤ (1 / 2) * ((1 / 2) * |t|) := mul_le_mul ht_half ht2 (by positivity) (by norm_num)
      _ = (1 / 4) * |t| := by ring
  rw [expSlopeCubic]
  linarith [abs_nonneg t]

private lemma exp_slope_sub_one_bounds {t : ℝ} (ht0 : t ≠ 0) (ht_half : |t| ≤ 1 / 2) :
    |(Real.exp t - 1) / t - 1 - expSlopeCubic t| ≤ (1 / 100) * |t| ^ 4 ∧
      |(Real.exp t - 1) / t - 1| ≤ |t| := by
  have ht1 : |t| ≤ 1 := ht_half.trans (by norm_num)
  have huP : |(Real.exp t - 1) / t - 1 - expSlopeCubic t| ≤ (1 / 100) * |t| ^ 4 := by
    have heq : (Real.exp t - 1) / t - 1 - expSlopeCubic t =
        (Real.exp t - 1) / t - (1 + t / 2 + t ^ 2 / 6 + t ^ 3 / 24) := by
      rw [expSlopeCubic]; ring
    rw [heq]; exact exp_slope_sub_cubic_le ht0 ht1
  refine ⟨huP, ?_⟩
  have hP := abs_expSlopeCubic_le ht_half
  have ht3 : |t| ^ 3 ≤ 1 / 8 := by
    have h := pow_le_pow_left₀ (abs_nonneg t) ht_half 3; norm_num at h; exact h
  have ht4 : |t| ^ 4 ≤ (1 / 8) * |t| := by
    calc |t| ^ 4 = |t| ^ 3 * |t| := by ring
      _ ≤ (1 / 8) * |t| := mul_le_mul_of_nonneg_right ht3 (abs_nonneg t)
  have htri := abs_add_le (expSlopeCubic t) ((Real.exp t - 1) / t - 1 - expSlopeCubic t)
  rw [add_sub_cancel] at htri
  linarith [abs_nonneg t]

private lemma cubic_comp_diff_le {q₁ q₂ q₃ u P : ℝ} (hu1 : |u| ≤ 1) (hP1 : |P| ≤ 1) :
    |(1 + q₁ * u + q₂ * u ^ 2 + q₃ * u ^ 3) - (1 + q₁ * P + q₂ * P ^ 2 + q₃ * P ^ 3)| ≤
      (|q₁| + 2 * |q₂| + 3 * |q₃|) * |u - P| := by
  have hu2P2 : |u ^ 2 - P ^ 2| ≤ 2 * |u - P| := by
    rw [show u ^ 2 - P ^ 2 = (u - P) * (u + P) by ring, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right ((abs_add_le u P).trans (by linarith)) (abs_nonneg _)
  have hu3P3 : |u ^ 3 - P ^ 3| ≤ 3 * |u - P| := by
    rw [show u ^ 3 - P ^ 3 = (u - P) * (u ^ 2 + u * P + P ^ 2) by ring, abs_mul, mul_comm]
    have ha1 := abs_add_le (u ^ 2 + u * P) (P ^ 2)
    have ha2 := abs_add_le (u ^ 2) (u * P)
    have hb1 : |u ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg u) hu1
    have hb2 : |u * P| ≤ 1 := by
      rw [abs_mul]; simpa using mul_le_mul hu1 hP1 (abs_nonneg P) zero_le_one
    have hb3 : |P ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg P) hP1
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  rw [show (1 + q₁ * u + q₂ * u ^ 2 + q₃ * u ^ 3) - (1 + q₁ * P + q₂ * P ^ 2 + q₃ * P ^ 3) =
    q₁ * (u - P) + q₂ * (u ^ 2 - P ^ 2) + q₃ * (u ^ 3 - P ^ 3) by ring]
  calc |q₁ * (u - P) + q₂ * (u ^ 2 - P ^ 2) + q₃ * (u ^ 3 - P ^ 3)|
      ≤ |q₁| * |u - P| + |q₂| * |u ^ 2 - P ^ 2| + |q₃| * |u ^ 3 - P ^ 3| := by
        linarith [abs_add_le (q₁ * (u - P) + q₂ * (u ^ 2 - P ^ 2)) (q₃ * (u ^ 3 - P ^ 3)),
          abs_add_le (q₁ * (u - P)) (q₂ * (u ^ 2 - P ^ 2)), abs_mul q₁ (u - P),
          abs_mul q₂ (u ^ 2 - P ^ 2), abs_mul q₃ (u ^ 3 - P ^ 3)]
    _ ≤ |q₁| * |u - P| + |q₂| * (2 * |u - P|) + |q₃| * (3 * |u - P|) := by gcongr
    _ = (|q₁| + 2 * |q₂| + 3 * |q₃|) * |u - P| := by ring

private lemma poly_expSlopeCubic_sub_le (p : ℝ) {t : ℝ} (ht1 : |t| ≤ 1) :
    |(1 + (p - 1) * expSlopeCubic t + ((p - 1) * (p - 2) / 2) * expSlopeCubic t ^ 2 +
        ((p - 1) * (p - 2) * (p - 3) / 6) * expSlopeCubic t ^ 3) -
      expSlopeTaylorPoly p t| ≤
      (2 * |(p - 1) * (p - 2) / 2| + 4 * |(p - 1) * (p - 2) * (p - 3) / 6|) * |t| ^ 4 := by
  let S : ℝ := 1 / 6 + t / 24
  have hS1 : |S| ≤ 1 := (abs_add_le _ _).trans (by simp [abs_div]; linarith)
  have hS2 : |S| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg S) hS1
  have hS3 : |S| ^ 3 ≤ 1 := pow_le_one₀ (abs_nonneg S) hS1
  have ht2 : |t| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg t) ht1
  have hb1 : |1 / 24 + S ^ 2| ≤ 2 := by
    have ha := abs_add_le (1 / 24 : ℝ) (S ^ 2)
    rw [abs_pow, show |(1 / 24 : ℝ)| = 1 / 24 by norm_num] at ha; linarith
  have hb2 : |(3 / 4) * S + (3 / 2) * t * S ^ 2 + t ^ 2 * S ^ 3| ≤ 4 := by
    have ha1 := abs_add_le ((3 / 4) * S + (3 / 2) * t * S ^ 2) (t ^ 2 * S ^ 3)
    have ha2 := abs_add_le ((3 / 4) * S) ((3 / 2) * t * S ^ 2)
    have hc1 : |(3 / 4) * S| ≤ 3 / 4 := by
      rw [abs_mul, show |(3 / 4 : ℝ)| = 3 / 4 by norm_num]; linarith
    have hc2 : |(3 / 2) * t * S ^ 2| ≤ 3 / 2 := by
      rw [abs_mul, abs_mul, abs_pow, show |(3 / 2 : ℝ)| = 3 / 2 by norm_num]
      calc 3 / 2 * |t| * |S| ^ 2 ≤ 3 / 2 * 1 * 1 := by gcongr
        _ = 3 / 2 := by ring
    have hc3 : |t ^ 2 * S ^ 3| ≤ 1 := by
      rw [abs_mul, abs_pow, abs_pow]
      simpa using mul_le_mul ht2 hS3 (by positivity) zero_le_one
    linarith
  set q₂ : ℝ := (p - 1) * (p - 2) / 2
  set q₃ : ℝ := (p - 1) * (p - 2) * (p - 3) / 6
  have hpoly : (1 + (p - 1) * expSlopeCubic t + q₂ * expSlopeCubic t ^ 2 +
      q₃ * expSlopeCubic t ^ 3) - expSlopeTaylorPoly p t =
      q₂ * t ^ 4 * (1 / 24 + S ^ 2) +
        q₃ * t ^ 4 * ((3 / 4) * S + (3 / 2) * t * S ^ 2 + t ^ 2 * S ^ 3) := by
    dsimp [expSlopeCubic, expSlopeTaylorPoly, S, q₂, q₃]; ring
  rw [hpoly]
  calc |q₂ * t ^ 4 * (1 / 24 + S ^ 2) +
          q₃ * t ^ 4 * ((3 / 4) * S + (3 / 2) * t * S ^ 2 + t ^ 2 * S ^ 3)|
      ≤ |q₂ * t ^ 4 * (1 / 24 + S ^ 2)| +
          |q₃ * t ^ 4 * ((3 / 4) * S + (3 / 2) * t * S ^ 2 + t ^ 2 * S ^ 3)| := abs_add_le _ _
    _ = |q₂| * |t| ^ 4 * |1 / 24 + S ^ 2| +
          |q₃| * |t| ^ 4 * |(3 / 4) * S + (3 / 2) * t * S ^ 2 + t ^ 2 * S ^ 3| := by
        simp [abs_mul, abs_pow]
    _ ≤ |q₂| * |t| ^ 4 * 2 + |q₃| * |t| ^ 4 * 4 := by gcongr
    _ = (2 * |q₂| + 4 * |q₃|) * |t| ^ 4 := by ring

private lemma exists_exp_slope_rpow_thirdTaylor_le {p : ℝ} (hp : 1 < p) :
    ∃ K > 0, ∀ t : ℝ, t ≠ 0 → |t| ≤ 1 / 2 →
      |((Real.exp t - 1) / t) ^ (p - 1) - expSlopeTaylorPoly p t| ≤ K * |t| ^ 4 := by
  obtain ⟨C_cone, hC_pos, hcone⟩ := abs_pLaplaceVec_cone_thirdTaylor_le hp
  let q₁ : ℝ := p - 1; let q₂ : ℝ := (p - 1) * (p - 2) / 2
  let q₃ : ℝ := (p - 1) * (p - 2) * (p - 3) / 6
  let K : ℝ := C_cone + (|q₁| + 2 * |q₂| + 3 * |q₃|) / 100 + 2 * |q₂| + 4 * |q₃| + 1
  refine ⟨K, by positivity, fun t ht0 ht_half ↦ ?_⟩
  have ht1 : |t| ≤ 1 := ht_half.trans (by norm_num)
  obtain ⟨huP, hu_le_t⟩ := exp_slope_sub_one_bounds ht0 ht_half
  let u : ℝ := (Real.exp t - 1) / t - 1; let P : ℝ := expSlopeCubic t
  have hu_half : |u| ≤ |(1 : ℝ)| / 2 := by simpa [u] using hu_le_t.trans ht_half
  have h1u_pos : 0 < 1 + u := by linarith [(abs_le.mp (hu_le_t.trans ht_half)).1]
  have h1u_eq : 1 + u = (Real.exp t - 1) / t := by dsimp [u]; ring
  have hstep1 : |((Real.exp t - 1) / t) ^ (p - 1) - (1 + q₁ * u + q₂ * u ^ 2 + q₃ * u ^ 3)| ≤
      C_cone * |t| ^ 4 := by
    have hc := hcone 1 u one_ne_zero hu_half
    rw [h1u_eq, pLaplaceVec_real_of_nonneg hp (h1u_eq ▸ h1u_pos.le),
      pLaplaceVec_real_of_nonneg hp zero_le_one] at hc
    simp only [abs_one, Real.one_rpow, mul_one] at hc
    have heq_sub : ((Real.exp t - 1) / t) ^ (p - 1) - 1 - (p - 1) * u -
        (p - 1) * (p - 2) / 2 * u ^ 2 - (p - 1) * (p - 2) * (p - 3) / 6 * u ^ 3 =
        ((Real.exp t - 1) / t) ^ (p - 1) - (1 + q₁ * u + q₂ * u ^ 2 + q₃ * u ^ 3) := by
      dsimp [q₁, q₂, q₃]; ring
    rw [heq_sub] at hc
    exact hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg u) hu_le_t 4) hC_pos.le)
  have hP1 : |P| ≤ 1 :=
    ((abs_expSlopeCubic_le ht_half).trans (by linarith [abs_nonneg t] : (3 / 4) * |t| ≤ |t|)).trans
      ht1
  have hstep2 : |(1 + q₁ * u + q₂ * u ^ 2 + q₃ * u ^ 3) -
      (1 + q₁ * P + q₂ * P ^ 2 + q₃ * P ^ 3)| ≤
      ((|q₁| + 2 * |q₂| + 3 * |q₃|) / 100) * |t| ^ 4 :=
    (cubic_comp_diff_le (hu_le_t.trans ht1) hP1).trans <|
      (mul_le_mul_of_nonneg_left huP (by positivity)).trans_eq (by ring)
  have hstep3 := poly_expSlopeCubic_sub_le p ht1
  set X := ((Real.exp t - 1) / t) ^ (p - 1)
  set Y := 1 + q₁ * u + q₂ * u ^ 2 + q₃ * u ^ 3
  set Z := 1 + q₁ * P + q₂ * P ^ 2 + q₃ * P ^ 3
  set W := expSlopeTaylorPoly p t
  have htri : |X - W| ≤ |X - Y| + |Y - Z| + |Z - W| := by
    have h1 := abs_add_le ((X - Y) + (Y - Z)) (Z - W)
    have h2 := abs_add_le (X - Y) (Y - Z)
    rw [show (X - Y) + (Y - Z) + (Z - W) = X - W by ring] at h1; linarith
  have hK_le : C_cone + (|q₁| + 2 * |q₂| + 3 * |q₃|) / 100 + (2 * |q₂| + 4 * |q₃|) ≤ K := by
    dsimp [K]; linarith
  calc |X - W| ≤ (C_cone + (|q₁| + 2 * |q₂| + 3 * |q₃|) / 100 + (2 * |q₂| + 4 * |q₃|)) * |t| ^ 4 :=
        by linarith
    _ ≤ K * |t| ^ 4 := mul_le_mul_of_nonneg_right hK_le (by positivity)

private lemma symmSecondDiffPLap_optimalityProfileExp_eq {p ρ : ℝ} (hp : 1 < p) (hρ₀ : 0 < ρ)
    (hρ₁ : ρ ≤ Real.log 2) :
    symmSecondDiffPLap p optimalityProfileExp 0 ρ =
      (((Real.exp ρ - 1) / ρ) ^ (p - 1) - ((Real.exp (-ρ) - 1) / (-ρ)) ^ (p - 1)) / ρ := by
  have hpos_diff : 0 < Real.exp ρ - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hρ₀)
  have hneg_diff : 0 < 1 - Real.exp (-ρ) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hρ₀))
  have h1 : optimalityProfileExp (0 + ρ) - optimalityProfileExp 0 = Real.exp ρ - 1 := by
    rw [zero_add, optimalityProfileExp_of_le_log_two hρ₁, optimalityProfileExp_zero]
  have h2 : optimalityProfileExp (0 - ρ) - optimalityProfileExp 0 = -(1 - Real.exp (-ρ)) := by
    rw [zero_sub, optimalityProfileExp_of_le_log_two ((neg_nonpos.mpr hρ₀.le).trans
      (Real.log_pos one_lt_two).le), optimalityProfileExp_zero]; ring
  have hJ1 : pLaplaceVec p (Real.exp ρ - 1) =
      ρ ^ (p - 1) * ((Real.exp ρ - 1) / ρ) ^ (p - 1) := by
    rw [pLaplaceVec_real_of_nonneg hp hpos_diff.le,
      ← Real.mul_rpow hρ₀.le (div_nonneg hpos_diff.le hρ₀.le), mul_div_cancel₀ _ hρ₀.ne']
  have hJ2 : pLaplaceVec p (-(1 - Real.exp (-ρ))) =
      -(ρ ^ (p - 1) * ((Real.exp (-ρ) - 1) / (-ρ)) ^ (p - 1)) := by
    rw [pLaplaceVec_neg, pLaplaceVec_real_of_nonneg hp hneg_diff.le]
    have hslope : (Real.exp (-ρ) - 1) / (-ρ) = (1 - Real.exp (-ρ)) / ρ := by
      field_simp [hρ₀.ne']; ring
    rw [hslope, ← Real.mul_rpow hρ₀.le (div_nonneg hneg_diff.le hρ₀.le),
      mul_div_cancel₀ _ hρ₀.ne']
  have hrp : ρ ^ p = ρ ^ (p - 1) * ρ := by
    rw [← Real.rpow_add_one hρ₀.ne' (p - 1)]; congr 1; ring
  rw [symmSecondDiffPLap_def, h1, h2, hJ1, hJ2, Real.norm_of_nonneg hρ₀.le, hrp]
  field_simp [(Real.rpow_pos_of_pos hρ₀ (p - 1)).ne', hρ₀.ne']
  ring

private lemma exists_abs_symmSecondDiffPLap_optimalityProfileExp_le {p : ℝ} (hp : 1 < p) :
    ∃ M > 0, ∀ y : ℝ, y ≠ 0 → ‖y‖ ≤ Real.log 2 / 2 →
      |symmSecondDiffPLap p optimalityProfileExp 0 y -
          ((p - 1) + optimalityConstExpSphere p * ‖y‖ ^ 2)| ≤ M * ‖y‖ ^ 3 := by
  obtain ⟨K, hK_pos, hK⟩ := exists_exp_slope_rpow_thirdTaylor_le hp
  refine ⟨2 * K, by positivity, fun y hy0 hy_le ↦ ?_⟩
  set ρ : ℝ := ‖y‖
  have hρ_pos : 0 < ρ := norm_pos_iff.mpr hy0
  have hρ_log : ρ ≤ Real.log 2 := hy_le.trans (by linarith [Real.log_pos one_lt_two])
  have hρ_half : |ρ| ≤ 1 / 2 := by
    rw [abs_of_pos hρ_pos]; exact hy_le.trans (by linarith [log_two_lt_one])
  have hp_pos := hK ρ hρ_pos.ne' hρ_half
  have hp_neg := hK (-ρ) (neg_ne_zero.mpr hρ_pos.ne') (by simpa using hρ_half)
  rw [abs_of_pos hρ_pos] at hp_pos
  rw [abs_neg, abs_of_pos hρ_pos] at hp_neg
  rw [symmSecondDiffPLap_eq_norm p optimalityProfileExp 0 y,
    symmSecondDiffPLap_optimalityProfileExp_eq hp hρ_pos hρ_log]
  set E₁ := ((Real.exp ρ - 1) / ρ) ^ (p - 1) - expSlopeTaylorPoly p ρ
  set E₂ := ((Real.exp (-ρ) - 1) / (-ρ)) ^ (p - 1) - expSlopeTaylorPoly p (-ρ)
  have hid : (((Real.exp ρ - 1) / ρ) ^ (p - 1) - ((Real.exp (-ρ) - 1) / (-ρ)) ^ (p - 1)) / ρ -
      ((p - 1) + optimalityConstExpSphere p * ρ ^ 2) = (E₁ - E₂) / ρ := by
    rw [optimalityConstExpSphere_def]; dsimp [E₁, E₂, expSlopeTaylorPoly]
    field_simp [hρ_pos.ne']; ring
  rw [hid, abs_div, abs_of_pos hρ_pos]
  calc |E₁ - E₂| / ρ ≤ (|E₁| + |E₂|) / ρ :=
        div_le_div_of_nonneg_right (abs_sub E₁ E₂) hρ_pos.le
    _ ≤ (K * ρ ^ 4 + K * ρ ^ 4) / ρ :=
        div_le_div_of_nonneg_right (add_le_add hp_pos hp_neg) hρ_pos.le
    _ = 2 * K * ρ ^ 3 := by field_simp [hρ_pos.ne']; ring

private lemma measurable_symmSecondDiffPLap_optimalityProfileExp (p : ℝ) (hp : 1 < p) :
    Measurable fun y : ℝ ↦ symmSecondDiffPLap p optimalityProfileExp 0 y := by
  have hcont := continuous_optimalityProfileExp
  have hm1 : Measurable fun y : ℝ ↦
      pLaplaceVec p (optimalityProfileExp (0 + y) - optimalityProfileExp 0) :=
    ((continuous_pLaplaceVec hp).comp
      ((hcont.comp (continuous_const.add continuous_id)).sub continuous_const)).measurable
  have hm2 : Measurable fun y : ℝ ↦
      pLaplaceVec p (optimalityProfileExp (0 - y) - optimalityProfileExp 0) :=
    ((continuous_pLaplaceVec hp).comp
      ((hcont.comp (continuous_const.sub continuous_id)).sub continuous_const)).measurable
  have hfn : (fun y : ℝ ↦ symmSecondDiffPLap p optimalityProfileExp 0 y) =
      fun y : ℝ ↦ (pLaplaceVec p (optimalityProfileExp (0 + y) - optimalityProfileExp 0) +
        pLaplaceVec p (optimalityProfileExp (0 - y) - optimalityProfileExp 0)) / ‖y‖ ^ p :=
    funext fun y ↦ symmSecondDiffPLap_def p optimalityProfileExp 0 y
  rw [hfn]
  exact Measurable.div (Measurable.add hm1 hm2) (measurable_norm.pow_const p)

private lemma integrableOn_ball_symm_optimalityProfileExp {s p r : ℝ} (hs₁ : s < 1) (hp : 1 < p)
    (hr₀ : 0 < r) (hr₁ : r ≤ Real.log 2 / 2) :
    IntegrableOn (fun y : ℝ ↦ symmSecondDiffPLap p optimalityProfileExp 0 y /
      ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) - (1 - s) * p)) (Metric.ball (0 : ℝ) r) volume := by
  obtain ⟨M, _, hM⟩ := exists_abs_symmSecondDiffPLap_optimalityProfileExp_le hp
  set β : ℝ := (1 - s) * p - 1
  have hβ : -1 < β := by
    have : 0 < (1 - s) * p := mul_pos (sub_pos.mpr hs₁) (zero_lt_one.trans hp)
    dsimp [β]; linarith
  set B : ℝ := |p - 1| + optimalityConstExpSphere p + M
  have hmeas : Measurable fun y : ℝ ↦ symmSecondDiffPLap p optimalityProfileExp 0 y /
      ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) - (1 - s) * p) :=
    (measurable_symmSecondDiffPLap_optimalityProfileExp p hp).div (measurable_norm.pow_const _)
  refine ((integrableOn_ball_norm_rpow hr₀ hβ).const_mul B).mono'
    hmeas.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
    ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with y hyb hy0
  have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have hy_half : ‖y‖ ≤ Real.log 2 / 2 :=
    (by simpa [mem_ball, dist_zero_right] using hyb : ‖y‖ < r).le.trans hr₁
  have hy1 : ‖y‖ ≤ 1 := hy_half.trans (by linarith [log_two_lt_one])
  have hbd_symm : |symmSecondDiffPLap p optimalityProfileExp 0 y| ≤ B := by
    have hrem := hM y hy0 hy_half
    set L₀ := (p - 1) + optimalityConstExpSphere p * ‖y‖ ^ 2
    have htri : |symmSecondDiffPLap p optimalityProfileExp 0 y| ≤ |L₀| + M * ‖y‖ ^ 3 := by
      have ha := abs_add_le L₀ (symmSecondDiffPLap p optimalityProfileExp 0 y - L₀)
      rw [add_sub_cancel] at ha
      linarith
    have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith
    have hy3 : ‖y‖ ^ 3 ≤ 1 := by nlinarith
    have hcs := optimalityConstExpSphere_pos hp
    have hlead : |L₀| ≤ |p - 1| + optimalityConstExpSphere p :=
      (abs_add_le _ _).trans (by
        rw [abs_mul, abs_of_pos hcs, abs_pow, abs_norm]; nlinarith)
    dsimp [B]; nlinarith
  rw [finrank_real_cast, Real.norm_eq_abs, abs_div, abs_of_nonneg (Real.rpow_nonneg hyn.le _),
    div_eq_mul_inv, ← Real.rpow_neg hyn.le, show -(1 - (1 - s) * p) = β by dsimp [β]; ring]
  exact mul_le_mul_of_nonneg_right hbd_symm (Real.rpow_nonneg hyn.le _)

private lemma integrableOn_compl_ball_optimalityProfileExp {s p r : ℝ} (hs₀ : 0 < s)
    (hp : 1 < p) (hr₀ : 0 < r) :
    IntegrableOn (fun y : ℝ ↦
      pLaplaceVec p (optimalityProfileExp (0 + y) - optimalityProfileExp 0) /
        ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + s * p)) (Metric.ball (0 : ℝ) r)ᶜ volume :=
  integrableOn_compl_ball_of_bdd (M := 3) hs₀ hp hr₀ continuous_optimalityProfileExp fun y ↦ by
    rw [optimalityProfileExp_zero]
    have ha := abs_sub (optimalityProfileExp (0 + y)) (1 : ℝ)
    have hb := abs_optimalityProfileExp_le_two (0 + y)
    have hc : |(1 : ℝ)| = 1 := by norm_num
    linarith

/-- Existence of the principal-value limit defining
`negFracPLaplacianPV s p optimalityProfileExp 0` for `0 < s < 1` and `1 < p` (hence in particular
for `3 ≤ p` and `4 ≤ p`). -/
theorem tendsto_setIntegral_compl_ball_optimalityProfileExp {s p : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hp : 1 < p) :
    Tendsto (fun ε : ℝ ↦ ∫ y in (Metric.ball (0 : ℝ) ε)ᶜ,
        pLaplaceVec p (optimalityProfileExp (0 + y) - optimalityProfileExp 0) /
          ‖y‖ ^ ((Module.finrank ℝ ℝ : ℝ) + s * p))
      (𝓝[>] 0) (𝓝 (negFracPLaplacianPV s p optimalityProfileExp 0)) := by
  have hr₀ : 0 < Real.log 2 / 2 := half_pos (Real.log_pos one_lt_two)
  have hint_compl := integrableOn_compl_ball_optimalityProfileExp hs₀ hp hr₀
  have hint_symm := integrableOn_ball_symm_optimalityProfileExp hs₁ hp hr₀ le_rfl
  have hint_J := integrableOn_ball_pLaplaceVec_of_continuous hp (Real.log 2 / 2)
    continuous_optimalityProfileExp
  rw [negFracPLaplacianPV_eq_half_symm_add_compl hr₀ 0 hint_compl hint_symm hint_J]
  exact tendsto_setIntegral_compl_ball_eq_half_symm_add hr₀ 0 hint_compl hint_symm hint_J

/-- Asymptotic optimality of the spherical expansion `\mathcal{M}_{r,1}^p` on
`optimalityProfileExp` at `0` for `1 < p` (including `3 ≤ p` and `4 ≤ p`):
`|Δ_p φ(0) - \mathcal{M}_{r,1}^p[φ](0)| = C_p r^2 + O(r^3)` with `C_p > 0`. -/
theorem exists_abs_sub_asympExpPLapSphere_optimalityProfileExp {p : ℝ} (hp : 1 < p) :
    ∃ M > 0, ∀ r ∈ Set.Ioo (0 : ℝ) (Real.log 2 / 2),
      |(|classicalPLaplacian p optimalityProfileExp 0 -
          asympExpPLapSphere p optimalityProfileExp r 0| -
        optimalityConstExpSphere p * r ^ 2)| ≤ M * r ^ 3 := by
  obtain ⟨M, hM_pos, hM⟩ := exists_abs_symmSecondDiffPLap_optimalityProfileExp_le hp
  refine ⟨M, hM_pos, fun r hr ↦ ?_⟩
  have hr₀ : 0 < r := hr.1
  have hr_le : ‖r‖ ≤ Real.log 2 / 2 := by rw [Real.norm_of_nonneg hr₀.le]; exact hr.2.le
  have hsymm : asympExpPLapSphere p optimalityProfileExp r 0 =
      symmSecondDiffPLap p optimalityProfileExp 0 r := by
    rw [asympExpPLapSphere_eq_real, symmSecondDiffPLap_def, Real.norm_of_nonneg hr₀.le]
  rw [classicalPLaplacian_optimalityProfileExp_zero, hsymm]
  have hC_nonneg : 0 ≤ optimalityConstExpSphere p * r ^ 2 :=
    mul_nonneg (optimalityConstExpSphere_pos hp).le (sq_nonneg r)
  have hrev := abs_abs_sub_abs_le_abs_sub
    (p - 1 - symmSecondDiffPLap p optimalityProfileExp 0 r)
    (-(optimalityConstExpSphere p * r ^ 2))
  rw [abs_neg, abs_of_nonneg hC_nonneg] at hrev
  have hid : |(p - 1 - symmSecondDiffPLap p optimalityProfileExp 0 r) -
      -(optimalityConstExpSphere p * r ^ 2)| =
      |symmSecondDiffPLap p optimalityProfileExp 0 r -
        ((p - 1) + optimalityConstExpSphere p * ‖r‖ ^ 2)| := by
    rw [← abs_neg, Real.norm_of_nonneg hr₀.le]; congr 1; ring
  rw [hid] at hrev
  exact hrev.trans (by simpa [Real.norm_of_nonneg hr₀.le] using hM r hr₀.ne' hr_le)

private lemma integral_ball_norm_rpow_mul_symm_exp {p r q : ℝ} (hr₀ : 0 < r)
    (hr₁ : r ≤ Real.log 2 / 2) (hq : -1 < q)
    (hint : IntegrableOn (fun y : ℝ ↦ ‖y‖ ^ q * symmSecondDiffPLap p optimalityProfileExp 0 y)
      (Metric.ball (0 : ℝ) r) volume)
    {M : ℝ} (hM : ∀ y : ℝ, y ≠ 0 → ‖y‖ ≤ Real.log 2 / 2 →
      |symmSecondDiffPLap p optimalityProfileExp 0 y -
          ((p - 1) + optimalityConstExpSphere p * ‖y‖ ^ 2)| ≤ M * ‖y‖ ^ 3) :
    |(∫ y in Metric.ball (0 : ℝ) r, ‖y‖ ^ q * symmSecondDiffPLap p optimalityProfileExp 0 y) -
        ((p - 1) * (2 * r ^ (1 + q) / (1 + q)) +
          optimalityConstExpSphere p * (2 * r ^ (3 + q) / (3 + q)))| ≤
      M * (2 * r ^ (4 + q) / (4 + q)) := by
  let L : ℝ → ℝ := fun y ↦ (p - 1) * ‖y‖ ^ q + optimalityConstExpSphere p * ‖y‖ ^ (2 + q)
  have hint1 : IntegrableOn (fun y : ℝ ↦ (p - 1) * ‖y‖ ^ q) (Metric.ball (0 : ℝ) r) volume :=
    (integrableOn_ball_norm_rpow hr₀ hq).const_mul (p - 1)
  have hint2 : IntegrableOn (fun y : ℝ ↦ optimalityConstExpSphere p * ‖y‖ ^ (2 + q))
      (Metric.ball (0 : ℝ) r) volume :=
    (integrableOn_ball_norm_rpow hr₀ (by linarith)).const_mul _
  have hintL : IntegrableOn L (Metric.ball (0 : ℝ) r) volume := hint1.add hint2
  have hvalL : ∫ y in Metric.ball (0 : ℝ) r, L y =
      (p - 1) * (2 * r ^ (1 + q) / (1 + q)) +
        optimalityConstExpSphere p * (2 * r ^ (3 + q) / (3 + q)) := by
    rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
      integral_ball_norm_rpow hr₀ hq, integral_ball_norm_rpow hr₀ (by linarith),
      show 1 + (2 + q) = 3 + q by ring]
  rw [← hvalL, ← integral_sub hint hintL, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((integrableOn_ball_norm_rpow (β := 3 + q) hr₀
    (by linarith)).const_mul M) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem isOpen_ball.measurableSet,
      ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with y hyb hy0
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hy_le : ‖y‖ ≤ Real.log 2 / 2 :=
      (by simpa [mem_ball, dist_zero_right] using hyb : ‖y‖ < r).le.trans hr₁
    have hsplit : ‖y‖ ^ q * symmSecondDiffPLap p optimalityProfileExp 0 y - L y =
        ‖y‖ ^ q * (symmSecondDiffPLap p optimalityProfileExp 0 y -
          ((p - 1) + optimalityConstExpSphere p * ‖y‖ ^ 2)) := by
      dsimp only [L]
      have hpow2 : ‖y‖ ^ (2 + q) = ‖y‖ ^ q * ‖y‖ ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_add hyn]; congr 1; push_cast; ring
      rw [hpow2]; ring
    rw [hsplit, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hyn.le q)]
    calc ‖y‖ ^ q * |symmSecondDiffPLap p optimalityProfileExp 0 y -
            ((p - 1) + optimalityConstExpSphere p * ‖y‖ ^ 2)|
        ≤ ‖y‖ ^ q * (M * ‖y‖ ^ 3) :=
          mul_le_mul_of_nonneg_left (hM y hy0 hy_le) (Real.rpow_nonneg hyn.le q)
      _ = M * ‖y‖ ^ (3 + q) := by
          rw [mul_left_comm, ← Real.rpow_natCast ‖y‖ 3, ← Real.rpow_add hyn]
          congr 2; push_cast; ring
  · rw [integral_const_mul, integral_ball_norm_rpow hr₀ (by linarith),
      show 1 + (3 + q) = 4 + q by ring]

private lemma integrableOn_ball_rpow_p_mul_symm_exp {p : ℝ} (hp : 1 < p) (r : ℝ) :
    IntegrableOn (fun y : ℝ ↦ ‖y‖ ^ p * symmSecondDiffPLap p optimalityProfileExp 0 y)
      (Metric.ball (0 : ℝ) r) volume := by
  have hint_J := integrableOn_ball_pLaplaceVec_of_continuous hp r continuous_optimalityProfileExp
  have hint_neg : IntegrableOn
      (fun y : ℝ ↦ pLaplaceVec p (optimalityProfileExp (0 - y) - optimalityProfileExp 0))
      (Metric.ball (0 : ℝ) r) volume := by
    have hc : Continuous fun y : ℝ ↦
        pLaplaceVec p (optimalityProfileExp (0 - y) - optimalityProfileExp 0) :=
      (continuous_pLaplaceVec hp).comp
        ((continuous_optimalityProfileExp.comp
          (continuous_const.sub continuous_id)).sub continuous_const)
    exact hc.continuousOn.integrableOn_Icc (a := -|r|) (b := |r|) |>.mono_set fun y hy ↦ by
      have hlt : |y| < |r| := (by simpa [mem_ball, dist_zero_right] using hy : |y| < r).trans_le
        (le_abs_self r)
      exact ⟨(abs_lt.mp hlt).1.le, (abs_lt.mp hlt).2.le⟩
  refine (hint_J.add hint_neg).congr ?_
  filter_upwards [ae_restrict_of_ae
    (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with y hy0
  simp only [Pi.add_apply, symmSecondDiffPLap_def,
    mul_div_cancel₀ _ (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy0) p).ne']

/-- Asymptotic optimality of the ball-average expansion `\mathcal{M}_{r,2}^p` on
`optimalityProfileExp` at `0` for `1 < p` (including `3 ≤ p` and `4 ≤ p`):
`|Δ_p φ(0) - \mathcal{M}_{r,2}^p[φ](0)| = C_{p,2} r^2 + O(r^3)` with `C_{p,2} > 0`. -/
theorem exists_abs_sub_asympExpPLapBall_optimalityProfileExp {p : ℝ} (hp : 1 < p) :
    ∃ M > 0, ∀ r ∈ Set.Ioo (0 : ℝ) (Real.log 2 / 2),
      |(|classicalPLaplacian p optimalityProfileExp 0 -
          asympExpPLapBall p optimalityProfileExp r 0| -
        optimalityConstExpBall p * r ^ 2)| ≤ M * r ^ 3 := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_abs_symmSecondDiffPLap_optimalityProfileExp_le hp
  let M : ℝ := (p + 1) / (p + 4) * M₀
  have hp0 : 0 < p := zero_lt_one.trans hp
  refine ⟨M, by positivity, fun r hr ↦ ?_⟩
  have hr₀ : 0 < r := hr.1
  have hball_int := integral_ball_norm_rpow_mul_symm_exp hr₀ hr.2.le (by linarith : -1 < p)
    (integrableOn_ball_rpow_p_mul_symm_exp hp r) hM₀
  have hsymm := asympExpPLapBall_eq_half_symm (E := ℝ) (p := p) (φ := optimalityProfileExp)
    (r := r) 0 (integrableOn_ball_pLaplaceVec_of_continuous hp r continuous_optimalityProfileExp)
  rw [asympExpPLapConst_eq_one_of_finrank_eq_one (Module.finrank_self ℝ), finrank_real_cast,
    setAverage_eq, Real.volume_real_ball hr₀.le, smul_eq_mul] at hsymm
  set I := ∫ y in Metric.ball (0 : ℝ) r, ‖y‖ ^ p * symmSecondDiffPLap p optimalityProfileExp 0 y
  set L := (p - 1) * (2 * r ^ (1 + p) / (1 + p)) +
    optimalityConstExpSphere p * (2 * r ^ (3 + p) / (3 + p))
  have hrp1 : r ^ (1 + p) = r * r ^ p := by rw [Real.rpow_add hr₀, Real.rpow_one]
  have hrp3 : r ^ (3 + p) = r ^ (1 + p) * r ^ 2 := by
    rw [← Real.rpow_natCast r 2, ← Real.rpow_add hr₀]; congr 1; push_cast; ring
  have hrp4 : r ^ (4 + p) = r ^ (1 + p) * r ^ 3 := by
    rw [← Real.rpow_natCast r 3, ← Real.rpow_add hr₀]; congr 1; push_cast; ring
  have hrem_eq : (p - 1 - asympExpPLapBall p optimalityProfileExp r 0) -
      -(optimalityConstExpBall p * r ^ 2) = -((p + 1) / (2 * r ^ (1 + p))) * (I - L) := by
    rw [hsymm]; dsimp [L]; rw [hrp3, hrp1, optimalityConstExpBall_def, optimalityConstExpSphere_def]
    field_simp [hr₀.ne', (Real.rpow_pos_of_pos hr₀ p).ne', (by linarith : 1 + p ≠ 0),
      (by linarith : 3 + p ≠ 0), (by linarith : p + 3 ≠ 0)]; ring
  rw [classicalPLaplacian_optimalityProfileExp_zero]
  have hrev := abs_abs_sub_abs_le_abs_sub (p - 1 - asympExpPLapBall p optimalityProfileExp r 0)
    (-(optimalityConstExpBall p * r ^ 2))
  rw [abs_neg, abs_of_nonneg (mul_nonneg (optimalityConstExpBall_pos hp).le (sq_nonneg r)),
    hrem_eq, neg_mul, abs_neg, abs_mul,
    abs_of_pos (div_pos (by linarith) (mul_pos two_pos (Real.rpow_pos_of_pos hr₀ (1 + p))))]
    at hrev
  refine hrev.trans ((mul_le_mul_of_nonneg_left hball_int (by positivity)).trans_eq ?_)
  dsimp [M]; rw [hrp4]
  field_simp [(Real.rpow_pos_of_pos hr₀ (1 + p)).ne', (by linarith : 4 + p ≠ 0),
    (by linarith : p + 4 ≠ 0)]; ring

private lemma frac_exp_linear_comb_bound {s p r M₀ I₁ I₂ : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp : 1 < p) (hr₀ : 0 < r)
    (hb1 : |I₁ - ((p - 1) * (2 * r ^ (p * (1 - s)) / (p * (1 - s))) +
        optimalityConstExpSphere p * (2 * r ^ (2 + p * (1 - s)) / (2 + p * (1 - s))))| ≤
      M₀ * (2 * r ^ (3 + p * (1 - s)) / (3 + p * (1 - s))))
    (hb2 : |I₂ - ((p - 1) * (2 * r ^ (1 + p) / (1 + p)) +
        optimalityConstExpSphere p * (2 * r ^ (3 + p) / (3 + p)))| ≤
      M₀ * (2 * r ^ (4 + p) / (4 + p))) :
    |(|(1 / 2) * I₁ - (p + 1) / (2 * p * (1 - s) * r ^ (1 + s * p)) * I₂| -
      optimalityConstExpFrac s p * r ^ (2 + p * (1 - s)))| ≤
      (M₀ / (3 + p * (1 - s)) + M₀ * (p + 1) / (p * (1 - s) * (p + 4))) *
        r ^ (3 + p * (1 - s)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp; have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hp1s : 0 < p * (1 - s) := mul_pos hp0 h1s
  have hr_sp_ne : r ^ (1 + s * p) ≠ 0 := (Real.rpow_pos_of_pos hr₀ _).ne'
  set L₁ := (p - 1) * (2 * r ^ (p * (1 - s)) / (p * (1 - s))) +
    optimalityConstExpSphere p * (2 * r ^ (2 + p * (1 - s)) / (2 + p * (1 - s)))
  set L₂ := (p - 1) * (2 * r ^ (1 + p) / (1 + p)) +
    optimalityConstExpSphere p * (2 * r ^ (3 + p) / (3 + p))
  have hr1p : r ^ (1 + p) = r ^ (1 + s * p) * r ^ (p * (1 - s)) := by
    rw [← Real.rpow_add hr₀]; congr 1; ring
  have hr3p : r ^ (3 + p) = r ^ (1 + s * p) * r ^ (2 + p * (1 - s)) := by
    rw [← Real.rpow_add hr₀]; congr 1; ring
  have hr4p : r ^ (4 + p) = r ^ (1 + s * p) * r ^ (3 + p * (1 - s)) := by
    rw [← Real.rpow_add hr₀]; congr 1; ring
  have hlead : (1 / 2) * L₁ - (p + 1) / (2 * p * (1 - s) * r ^ (1 + s * p)) * L₂ =
      -(optimalityConstExpFrac s p * r ^ (2 + p * (1 - s))) := by
    dsimp [L₁, L₂]; rw [hr1p, hr3p, optimalityConstExpSphere_def, optimalityConstExpFrac_def]
    field_simp [hp0.ne', h1s.ne', hr_sp_ne, (by linarith : 1 + p ≠ 0),
      (by linarith : 3 + p ≠ 0), (by linarith : p + 3 ≠ 0), (by linarith : 2 + p * (1 - s) ≠ 0)]
    ring
  have hrev := abs_abs_sub_abs_le_abs_sub
    ((1 / 2) * I₁ - (p + 1) / (2 * p * (1 - s) * r ^ (1 + s * p)) * I₂)
    (-(optimalityConstExpFrac s p * r ^ (2 + p * (1 - s))))
  rw [abs_neg, abs_of_nonneg (mul_nonneg (optimalityConstExpFrac_pos hs₀ hs₁ hp).le
    (Real.rpow_nonneg hr₀.le _)), show ((1 / 2) * I₁ -
      (p + 1) / (2 * p * (1 - s) * r ^ (1 + s * p)) * I₂) -
      -(optimalityConstExpFrac s p * r ^ (2 + p * (1 - s))) =
      (1 / 2) * (I₁ - L₁) - ((p + 1) / (2 * p * (1 - s) * r ^ (1 + s * p))) * (I₂ - L₂) by
        linarith [hlead]] at hrev
  refine hrev.trans ?_
  calc |(1 / 2) * (I₁ - L₁) - ((p + 1) / (2 * p * (1 - s) * r ^ (1 + s * p))) * (I₂ - L₂)|
      ≤ (1 / 2) * |I₁ - L₁| +
          ((p + 1) / (2 * p * (1 - s) * r ^ (1 + s * p))) * |I₂ - L₂| := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
          abs_of_pos (div_pos (by linarith)
            (mul_pos (mul_pos (mul_pos two_pos hp0) h1s) (Real.rpow_pos_of_pos hr₀ _)))]
    _ ≤ (1 / 2) * (M₀ * (2 * r ^ (3 + p * (1 - s)) / (3 + p * (1 - s)))) +
          ((p + 1) / (2 * p * (1 - s) * r ^ (1 + s * p))) *
            (M₀ * (2 * r ^ (4 + p) / (4 + p))) := by gcongr
    _ = (M₀ / (3 + p * (1 - s)) + M₀ * (p + 1) / (p * (1 - s) * (p + 4))) *
          r ^ (3 + p * (1 - s)) := by
        rw [hr4p]
        field_simp [hp0.ne', h1s.ne', hr_sp_ne, (by linarith : 3 + p * (1 - s) ≠ 0),
          (by linarith : 4 + p ≠ 0), (by linarith : p + 4 ≠ 0)]; ring

/-- Asymptotic optimality of the fractional expansion `\mathcal{M}_r^{s,p}` on
`optimalityProfileExp` at `0` for `0 < s < 1` and `1 < p` (including `3 ≤ p` and `4 ≤ p`):
`|-(-\Delta)_p^s φ(0) - \mathcal{M}_r^{s,p}[φ](0)| = C_{s,p} r^{2 + p(1 - s)} +
O(r^{3 + p(1 - s)})` with `C_{s,p} > 0`. -/
theorem exists_abs_sub_asympExpFracPLap_optimalityProfileExp {s p : ℝ} (hs₀ : 0 < s)
    (hs₁ : s < 1) (hp : 1 < p) :
    ∃ M > 0, ∀ r ∈ Set.Ioo (0 : ℝ) (Real.log 2 / 2),
      |(|negFracPLaplacianPV s p optimalityProfileExp 0 -
          asympExpFracPLap s p optimalityProfileExp r 0| -
        optimalityConstExpFrac s p * r ^ (2 + p * (1 - s)))| ≤
        M * r ^ (3 + p * (1 - s)) := by
  obtain ⟨M₀, hM₀_pos, hM₀⟩ := exists_abs_symmSecondDiffPLap_optimalityProfileExp_le hp
  have hp0 : 0 < p := zero_lt_one.trans hp
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hp1s : 0 < p * (1 - s) := mul_pos hp0 h1s
  refine ⟨M₀ / (3 + p * (1 - s)) + M₀ * (p + 1) / (p * (1 - s) * (p + 4)),
    by positivity, fun r hr ↦ ?_⟩
  have hr₀ : 0 < r := hr.1
  have hint_compl := integrableOn_compl_ball_optimalityProfileExp hs₀ hp hr₀
  have hint_symm := integrableOn_ball_symm_optimalityProfileExp hs₁ hp hr₀ hr.2.le
  have hint_J := integrableOn_ball_pLaplaceVec_of_continuous hp r continuous_optimalityProfileExp
  rw [negFracPLaplacianPV_sub_asympExpFracPLap hr₀ 0 hint_compl hint_symm hint_J,
    finrank_real_cast]
  set q₁ : ℝ := p * (1 - s) - 1
  have hcongr1 : (fun y : ℝ ↦ symmSecondDiffPLap p optimalityProfileExp 0 y /
        ‖y‖ ^ (1 - (1 - s) * p)) =ᵐ[volume.restrict (Metric.ball (0 : ℝ) r)]
      fun y : ℝ ↦ ‖y‖ ^ q₁ * symmSecondDiffPLap p optimalityProfileExp 0 y := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ)))] with y _
    rw [div_eq_mul_inv, ← Real.rpow_neg (norm_nonneg y), mul_comm,
      show -(1 - (1 - s) * p) = q₁ by dsimp [q₁]; ring]
  have hint_q1 : IntegrableOn
      (fun y : ℝ ↦ ‖y‖ ^ q₁ * symmSecondDiffPLap p optimalityProfileExp 0 y)
      (Metric.ball (0 : ℝ) r) volume :=
    (by simpa [finrank_real_cast] using hint_symm : IntegrableOn _ _ _).congr hcongr1
  rw [integral_congr_ae hcongr1]
  have hb1 := integral_ball_norm_rpow_mul_symm_exp hr₀ hr.2.le (by dsimp [q₁]; linarith)
    hint_q1 hM₀
  simp only [show 1 + q₁ = p * (1 - s) by dsimp [q₁]; ring,
    show 3 + q₁ = 2 + p * (1 - s) by dsimp [q₁]; ring,
    show 4 + q₁ = 3 + p * (1 - s) by dsimp [q₁]; ring] at hb1
  have hb2 := integral_ball_norm_rpow_mul_symm_exp hr₀ hr.2.le (by linarith : -1 < p)
    (integrableOn_ball_rpow_p_mul_symm_exp hp r) hM₀
  exact frac_exp_linear_comb_bound hs₀ hs₁ hp hr₀ hb1 hb2

end ExponentialProfile

end Papers.arxiv_2303_02502

end
