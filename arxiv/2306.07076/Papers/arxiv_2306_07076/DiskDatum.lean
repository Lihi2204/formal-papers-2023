module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Maheux, "Upper bounds for the
   blow-up time of the 2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis",
   arXiv:2306.07076, https://arxiv.org/abs/2306.07076, DOI:
   https://doi.org/10.1016/j.jmaa.2025.129487. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07076.BetaVariance

import PaperLib.Analysis.PDE.HeatKernel.PlanarDisk
import PaperLib.Analysis.PDE.HeatKernel.PlanarLaplace
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Disk Initial Datum, Auxiliary Function, and Exact Critical Time

Formalizes the disk initial datum $n_0 = \sigma \mathbf{1}_{B(z_0, R)}$, its $L^p$ norms,
barycenter, and second variance, the auxiliary map $f(\lambda) = (1 - e^{-\lambda}) / \lambda$
and its inverse $f^{-1}$, and Proposition 4.1 (1) (`ball` (1), `\eqref{tcbound1}`–
`\eqref{tcbound3}`) in Section 4.2 of Patrick Maheux, *"Upper bounds for the blow-up time of the
2-d parabolic-elliptic Patlak-Keller-Segel model of chemotaxis"* (`arXiv:2306.07076`,
`main.tex`).

## Main declarations

* `Papers.arxiv_2306_07076.pksDiskInitial`,
  `Papers.arxiv_2306_07076.integrable_pksDiskInitial`,
  `Papers.arxiv_2306_07076.integral_pksDiskInitial`,
  `Papers.arxiv_2306_07076.isRadiallyNonincreasingAt_pksDiskInitial`,
  `Papers.arxiv_2306_07076.eLpNorm_pksDiskInitial_eq`,
  `Papers.arxiv_2306_07076.eLpNormEssSup_pksDiskInitial_eq`,
  `Papers.arxiv_2306_07076.pksVirialBarycenter_eq_of_isRadiallySymmetricAt`,
  `Papers.arxiv_2306_07076.pksVirialBarycenter_pksDiskInitial`,
  `Papers.arxiv_2306_07076.pksBetaVariance_two_pksDiskInitial`:
  disk datum, planar ball measure, $L^p$/$L^\infty$ norms, barycenter, and $2$-variance.
* `Papers.arxiv_2306_07076.pksDiskAuxFun`,
  `Papers.arxiv_2306_07076.strictAntiOn_pksDiskAuxFun`,
  `Papers.arxiv_2306_07076.continuousOn_pksDiskAuxFun`,
  `Papers.arxiv_2306_07076.pksDiskAuxInv`,
  `Papers.arxiv_2306_07076.pksDiskAuxInv_two_thirds_bounds`,
  `Papers.arxiv_2306_07076.tendsto_pksDiskAuxInv_div_two_mul_one_sub`:
  auxiliary function $f(\lambda) = (1 - e^{-\lambda}) / \lambda$, inverse $f^{-1}$, rational
  bracket $0.874 < f^{-1}(2/3) < 0.875$, and $v \to 1^-$ asymptotic.
* `Papers.arxiv_2306_07076.pksHeatWeight_pksDiskInitial_center`,
  `Papers.arxiv_2306_07076.pksCriticalTime_pksDiskInitial_eq`,
  `Papers.arxiv_2306_07076.maximalExistenceTime_le_pksDiskInitial`,
  `Papers.arxiv_2306_07076.pksCriticalTime_pksDiskInitial_ge_two_thirds`,
  `Papers.arxiv_2306_07076.tendsto_pksCriticalTime_pksDiskInitial_atTop`,
  `Papers.arxiv_2306_07076.tendsto_pksCriticalTime_pksDiskInitial_dirac`:
  exact disk critical time, blow-up bound, universal lower bound, large-density limit, and Dirac
  concentration limit.

## Source correspondence

* `main.tex` (`arXiv:2306.07076`):
  * Section 4.2 (`lines 3218–3378`, `3417–3422`, `ball` (1), `\eqref{tcbound1}`–
    `\eqref{tcbound3}`): disk datum, auxiliary map $f$ and $f^{-1}$, exact critical time
    `pksCriticalTime_pksDiskInitial_eq`, and limits.
  * Precision note on `line 3245` / `\eqref{tcbound2}`: $1 / (4 f^{-1}(2/3)) \approx 0.28597 <
    0.286$, so `0.286 * R ^ 2` in `\eqref{tcbound2}` and `\eqref{tcbound3}` is a three-decimal
    rounding approximation (`\sim`) rather than a valid strict lower bound;
    `pksCriticalTime_pksDiskInitial_ge_two_thirds` proves the exact lower bound
    $R^2 / (4 f^{-1}(2/3))$ and `(2 / 7 : ℝ) * R ^ 2 < R ^ 2 / (4 * pksDiskAuxInv (2 / 3))` via
    the proven bracket `0.874 < pksDiskAuxInv (2 / 3) < 0.875` (`lines 3248, 3376`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07076

open Filter MeasureTheory Module Real Set Topology TauCeti PatlakKellerSegel
open scoped ENNReal NNReal

/-! ### 1. Disk Initial Datum, Norms, Barycenter, and Second Variance -/

section DiskInitial

/-- Disk initial datum $n_0(x) := \sigma \mathbf{1}_{B(z_0, R)}(x)$ on $\mathbb{R}^2$. -/
def pksDiskInitial (σ R : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (Metric.ball z₀ R).indicator (fun _ ↦ σ) x

theorem pksDiskInitial_def (σ R : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    pksDiskInitial σ R z₀ x = (Metric.ball z₀ R).indicator (fun _ ↦ σ) x := by rfl

theorem pksDiskInitial_eq_ite (σ R : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2))
    [Decidable (x ∈ Metric.ball z₀ R)] :
    pksDiskInitial σ R z₀ x = if x ∈ Metric.ball z₀ R then σ else 0 := by
  rw [pksDiskInitial_def]
  exact Set.indicator_apply _ _ _

@[simp, grind =]
theorem pksDiskInitial_of_mem {σ R : ℝ} {z₀ x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.ball z₀ R) : pksDiskInitial σ R z₀ x = σ := by
  rw [pksDiskInitial_def]
  exact Set.indicator_of_mem hx _

@[simp, grind =]
theorem pksDiskInitial_of_notMem {σ R : ℝ} {z₀ x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∉ Metric.ball z₀ R) : pksDiskInitial σ R z₀ x = 0 := by
  rw [pksDiskInitial_def]
  exact Set.indicator_of_notMem hx _

@[simp, grind =]
theorem pksDiskInitial_translate (σ R : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    pksDiskInitial σ R z₀ (x + z₀) = pksDiskInitial σ R 0 x := by
  classical
  rw [pksDiskInitial_eq_ite, pksDiskInitial_eq_ite]
  simp [Metric.mem_ball, dist_eq_norm]

theorem pksDiskInitial_eq_indicator (σ R : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksDiskInitial σ R z₀ = (Metric.ball z₀ R).indicator (fun _ ↦ σ) := by rfl

theorem pksDiskInitial_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (R : ℝ) (z₀ x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ pksDiskInitial σ R z₀ x := by
  by_cases hx : x ∈ Metric.ball z₀ R <;> simp [hx, hσ]

theorem pksDiskInitial_ae_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (R : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ᵐ[volume] pksDiskInitial σ R z₀ :=
  ae_of_all _ (pksDiskInitial_nonneg hσ R z₀)

/-- `pksDiskInitial σ R z₀` belongs to `L^p(ℝ²)` for every `p : ℝ≥0∞`. -/
theorem memLp_pksDiskInitial (σ R : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) (p : ℝ≥0∞) :
    MemLp (pksDiskInitial σ R z₀) p volume := by
  rw [pksDiskInitial_eq_indicator]
  exact memLp_indicator_const p measurableSet_ball.nullMeasurableSet σ
    (Or.inr measure_ball_lt_top.ne)

/-- Integrability of `pksDiskInitial σ R z₀` on `ℝ²`. -/
theorem integrable_pksDiskInitial (σ R : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (pksDiskInitial σ R z₀) :=
  memLp_one_iff_integrable.mp (memLp_pksDiskInitial σ R z₀ 1)

/-- Exact planar Lebesgue measure of an open disk `Metric.ball z₀ R` for `0 ≤ R`. -/
theorem volume_ball_two_eq {z₀ : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 ≤ R) :
    volume (Metric.ball z₀ R) = ENNReal.ofReal (π * R ^ 2) := by
  have h := InnerProductSpace.volume_ball_of_dim_even (E := EuclideanSpace ℝ (Fin 2)) (k := 1)
    (by simp) z₀ R
  rw [show finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 by simp] at h
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one] at h
  rw [h, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (pow_nonneg hR 2), mul_comm]

/-- Total mass of a disk initial datum: `∫ x, pksDiskInitial σ R z₀ x = π * σ * R ^ 2`. -/
theorem integral_pksDiskInitial (σ : ℝ) {R : ℝ} (hR : 0 ≤ R) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    ∫ x : EuclideanSpace ℝ (Fin 2), pksDiskInitial σ R z₀ x = π * σ * R ^ 2 := by
  rw [pksDiskInitial_eq_indicator, integral_indicator measurableSet_ball, setIntegral_const,
    smul_eq_mul, measureReal_def, volume_ball_two_eq hR, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Supercritical setup bundle for `pksDiskInitial σ R z₀` when `0 < σ`, `0 < R`, and
`8 < σ * R ^ 2`. -/
theorem disk_supercritical_setup {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R) (hM : 8 < σ * R ^ 2)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Integrable (pksDiskInitial σ R z₀) ∧ 0 ≤ᵐ[volume] pksDiskInitial σ R z₀ ∧
      ∫ x : EuclideanSpace ℝ (Fin 2), pksDiskInitial σ R z₀ x = π * σ * R ^ 2 ∧
      8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), pksDiskInitial σ R z₀ x ∧
      8 * π < π * σ * R ^ 2 := by
  have hmass := integral_pksDiskInitial σ hR.le z₀
  exact ⟨integrable_pksDiskInitial σ R z₀, pksDiskInitial_ae_nonneg hσ.le R z₀, hmass,
    by rw [hmass]; nlinarith [pi_pos], by nlinarith [pi_pos]⟩

theorem isRadiallySymmetricAt_pksDiskInitial (σ R : ℝ) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    IsRadiallySymmetricAt (pksDiskInitial σ R z₀) z₀ := by
  rw [isRadiallySymmetricAt_iff]
  intro x y hxy
  classical
  rw [pksDiskInitial_translate, pksDiskInitial_translate, pksDiskInitial_eq_ite,
    pksDiskInitial_eq_ite, Metric.mem_ball, Metric.mem_ball, dist_zero_right, dist_zero_right,
    hxy]

/-- Centered radial non-increasing monotonicity of `pksDiskInitial σ R z₀` when `0 ≤ σ`. -/
theorem isRadiallyNonincreasingAt_pksDiskInitial {σ : ℝ} (hσ : 0 ≤ σ) (R : ℝ)
    (z₀ : EuclideanSpace ℝ (Fin 2)) : IsRadiallyNonincreasingAt (pksDiskInitial σ R z₀) z₀ := by
  rw [isRadiallyNonincreasingAt_iff]
  intro x y hxy
  simp only [pksDiskInitial_translate]
  by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
  · have hx : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
      rw [Metric.mem_ball, dist_zero_right] at hy ⊢
      exact hxy.trans_lt hy
    simp [hx, hy]
  · simp [hy, pksDiskInitial_nonneg hσ R 0 x]

/-- Exact finite-exponent $L^p$ norm of `pksDiskInitial σ R z₀`. -/
theorem eLpNorm_pksDiskInitial_eq {σ R : ℝ} (hσ : 0 ≤ σ) (hR : 0 ≤ R)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) :
    eLpNorm (pksDiskInitial σ R z₀) p volume =
      ENNReal.ofReal (σ * (π * R ^ 2) ^ (1 / p.toReal)) := by
  rw [pksDiskInitial_eq_indicator,
    eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet hp0 hptop,
    Real.eNorm_eq_ofReal hσ, volume_ball_two_eq hR, ENNReal.ofReal_rpow_of_nonneg (by positivity)
      (one_div_nonneg.mpr (ENNReal.toReal_pos hp0 hptop).le), ← ENNReal.ofReal_mul hσ]

/-- Exact $L^\infty$ norm of `pksDiskInitial σ R z₀` for `0 ≤ σ` and `0 < R`. -/
theorem eLpNormEssSup_pksDiskInitial_eq {σ R : ℝ} (hσ : 0 ≤ σ) (hR : 0 < R)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    eLpNormEssSup (pksDiskInitial σ R z₀) volume = ENNReal.ofReal σ := by
  rw [pksDiskInitial_eq_indicator, eLpNormEssSup_indicator_const_eq (Metric.ball z₀ R) σ
    (Metric.measure_ball_pos volume z₀ hR).ne', Real.eNorm_eq_ofReal hσ]

private lemma integral_comp_sq_norm_two_eq (F : ℝ → ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 2), F (‖x‖ ^ 2) = π * ∫ ρ in Set.Ioi (0 : ℝ), F ρ := by
  have hdim : finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [show (fun x : EuclideanSpace ℝ (Fin 2) ↦ F (‖x‖ ^ 2)) = fun x ↦ (fun r ↦ F (r ^ 2)) ‖x‖
    from rfl, integral_radial_two_eq hdim (fun r ↦ F (r ^ 2)), ← integral_mul_comp_sq_Ioi F]
  ring

/-- Centered second-moment integrability for `pksDiskInitial σ R z₀`. -/
theorem integrable_norm_sub_sq_mul_pksDiskInitial (σ R : ℝ) (z₀ w : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x - w‖ ^ 2 * pksDiskInitial σ R z₀ x) := by
  refine ((integrable_pksDiskInitial σ R z₀).norm.const_mul ((max R 0 + ‖z₀ - w‖) ^ 2)).mono'
    (((continuous_norm.comp
        (continuous_id.sub continuous_const)).pow 2).aestronglyMeasurable.mul
      (integrable_pksDiskInitial σ R z₀).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hx : x ∈ Metric.ball z₀ R
  · rw [Metric.mem_ball, dist_eq_norm] at hx
    exact mul_le_mul_of_nonneg_right (sq_le_sq'
      (by linarith [norm_nonneg (x - w), le_max_right R 0, norm_nonneg (z₀ - w)])
      (by linarith [norm_sub_le_norm_sub_add_norm_sub x z₀ w, le_max_left R 0])) (norm_nonneg _)
  · simp [hx]

/-- Any `z₀`-radially symmetric integrable initial datum with finite first moment and nonzero
mass has normalized barycenter `pksVirialBarycenter n₀ = z₀`. -/
theorem pksVirialBarycenter_eq_of_isRadiallySymmetricAt {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn₀_int : Integrable n₀) (hM : ∫ x, n₀ x ≠ 0)
    (hsmul_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ n₀ x • x))
    {z₀ : EuclideanSpace ℝ (Fin 2)} (hsym : IsRadiallySymmetricAt n₀ z₀) :
    pksVirialBarycenter n₀ = z₀ := by
  let m₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ n₀ (y + z₀)
  have hm₀_odd : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ m₀ y • y) := by
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ m₀ y • y) =
      fun y ↦ n₀ (y + z₀) • (y + z₀) - n₀ (y + z₀) • z₀ from
        funext fun y ↦ by dsimp only [m₀]; rw [smul_add, add_sub_cancel_right]]
    exact (hsmul_int.comp_add_right z₀).sub ((hn₀_int.comp_add_right z₀).smul_const z₀)
  have hodd_zero : ∫ y : EuclideanSpace ℝ (Fin 2), m₀ y • y = 0 := by
    have hneg := integral_neg_eq_self (fun y : EuclideanSpace ℝ (Fin 2) ↦ m₀ y • y) volume
    rw [show (fun y : EuclideanSpace ℝ (Fin 2) ↦ m₀ (-y) • (-y)) = fun y ↦ -(m₀ y • y) from
      funext fun y ↦ by
        dsimp only [m₀]
        rw [(isRadiallySymmetricAt_iff n₀ z₀).mp hsym (norm_neg y), smul_neg],
      integral_neg] at hneg
    have htwo : (2 : ℝ) • ∫ y : EuclideanSpace ℝ (Fin 2), m₀ y • y = 0 := by
      rw [two_smul]
      exact eq_neg_iff_add_eq_zero.mp hneg.symm
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  have hshift : ∫ x : EuclideanSpace ℝ (Fin 2), n₀ x • x = (∫ x, n₀ x) • z₀ := by
    rw [← integral_add_right_eq_self (fun x ↦ n₀ x • x) z₀,
      show (fun y : EuclideanSpace ℝ (Fin 2) ↦ n₀ (y + z₀) • (y + z₀)) =
        fun y ↦ m₀ y • y + m₀ y • z₀ from funext fun y ↦ by dsimp only [m₀]; rw [smul_add],
      integral_add hm₀_odd ((hn₀_int.comp_add_right z₀).smul_const z₀), hodd_zero, zero_add,
      integral_smul_const]
    simp only [integral_add_right_eq_self]
  rw [pksVirialBarycenter_def, hshift, smul_smul, inv_mul_cancel₀ hM, one_smul]

/-- Normalized barycenter of `pksDiskInitial σ R z₀` equals `z₀` when `σ ≠ 0` and `0 < R`. -/
theorem pksVirialBarycenter_pksDiskInitial {σ R : ℝ} (hσ : σ ≠ 0) (hR : 0 < R)
    (z₀ : EuclideanSpace ℝ (Fin 2)) : pksVirialBarycenter (pksDiskInitial σ R z₀) = z₀ :=
  pksVirialBarycenter_eq_of_isRadiallySymmetricAt (integrable_pksDiskInitial σ R z₀)
    (by rw [integral_pksDiskInitial σ hR.le z₀]
        exact mul_ne_zero (mul_ne_zero pi_ne_zero hσ) (pow_ne_zero 2 hR.ne'))
    (integrable_smul_of_rpow (integrable_pksDiskInitial σ R z₀) (by norm_num : (1 : ℝ) ≤ 2)
      (by simpa only [sub_zero, Real.rpow_two] using
        integrable_norm_sub_sq_mul_pksDiskInitial σ R z₀ 0))
    (isRadiallySymmetricAt_pksDiskInitial σ R z₀)

/-- Exact $2$-variance of a disk initial datum: `V_2(pksDiskInitial σ R z₀) = R ^ 2 / 2`. -/
theorem pksBetaVariance_two_pksDiskInitial {σ R : ℝ} (hσ : σ ≠ 0) (hR : 0 < R)
    (z₀ : EuclideanSpace ℝ (Fin 2)) : pksBetaVariance (pksDiskInitial σ R z₀) 2 = R ^ 2 / 2 := by
  rw [pksBetaVariance_two, pksVirialBarycenter_pksDiskInitial hσ hR z₀,
    integral_pksDiskInitial σ hR.le z₀]
  have hshift : ∫ x : EuclideanSpace ℝ (Fin 2), ‖x - z₀‖ ^ 2 * pksDiskInitial σ R z₀ x =
      ∫ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ^ 2 * pksDiskInitial σ R 0 y := by
    rw [← integral_add_right_eq_self (fun x ↦ ‖x - z₀‖ ^ 2 * pksDiskInitial σ R z₀ x) z₀]
    congr 1; ext y; rw [add_sub_cancel_right, pksDiskInitial_translate]
  let F : ℝ → ℝ := (Set.Iio (R ^ 2)).indicator fun ρ ↦ σ * ρ
  have hF_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 * pksDiskInitial σ R 0 y) =
      fun y ↦ F (‖y‖ ^ 2) := by
    ext y
    have hy_iff : ‖y‖ < R ↔ ‖y‖ ^ 2 < R ^ 2 := ⟨fun h ↦ sq_lt_sq' (by linarith [norm_nonneg y]) h,
      fun h ↦ by by_contra hle; push Not at hle; linarith [sq_le_sq' (by linarith) hle]⟩
    dsimp only [F]
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
    · rw [pksDiskInitial_of_mem hy, Set.indicator_of_mem (hy_iff.mp (by simpa using hy)),
        mul_comm]
    · rw [pksDiskInitial_of_notMem hy, mul_zero, Set.indicator_of_notMem
        fun h ↦ hy (by simpa [Metric.mem_ball] using hy_iff.mpr h)]
  have hIoi : ∫ ρ in Set.Ioi (0 : ℝ), F ρ = σ * R ^ 4 / 2 := by
    rw [show ∫ ρ in Set.Ioi (0 : ℝ), F ρ =
        ∫ ρ in Set.Ioi (0 : ℝ), (Set.Ioo 0 (R ^ 2)).indicator (fun ρ ↦ σ * ρ) ρ from
      setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ by
        dsimp only [F]
        by_cases hmem : ρ < R ^ 2
        · simp [Set.mem_Iio.mpr hmem, Set.mem_Ioo.mpr ⟨hρ, hmem⟩]
        · simp [show ρ ∉ Set.Iio (R ^ 2) from hmem,
            show ρ ∉ Set.Ioo (0 : ℝ) (R ^ 2) from fun h ↦ hmem h.2],
      setIntegral_indicator measurableSet_Ioo, Set.Ioi_inter_Ioo, max_self,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (sq_nonneg R),
      intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hshift, hF_eq, integral_comp_sq_norm_two_eq F, hIoi]
  have hpi : π ≠ 0 := pi_ne_zero
  have hRne : R ≠ 0 := hR.ne'
  field_simp

end DiskInitial

/-! ### 2. Disk Auxiliary Function $f(\lambda) = (1 - e^{-\lambda}) / \lambda$ and $f^{-1}$ -/

section DiskAuxFun

/-- Auxiliary function $f(\lambda) := (1 - e^{-\lambda}) / \lambda$ for $\lambda > 0$. -/
def pksDiskAuxFun (lam : ℝ) : ℝ := (1 - Real.exp (-lam)) / lam

theorem pksDiskAuxFun_def (lam : ℝ) : pksDiskAuxFun lam = (1 - Real.exp (-lam)) / lam := by rfl

theorem pksDiskAuxFun_pos {lam : ℝ} (hlam : 0 < lam) : 0 < pksDiskAuxFun lam := by
  rw [pksDiskAuxFun_def]
  exact div_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))) hlam

theorem pksDiskAuxFun_lt_one {lam : ℝ} (hlam : 0 < lam) : pksDiskAuxFun lam < 1 := by
  rw [pksDiskAuxFun_def, div_lt_one hlam]
  linarith [Real.add_one_lt_exp (neg_ne_zero.mpr hlam.ne')]

/-- Continuity of `pksDiskAuxFun` on `(0, ∞)`. -/
theorem continuousOn_pksDiskAuxFun : ContinuousOn pksDiskAuxFun (Set.Ioi 0) := by
  rw [show pksDiskAuxFun = fun lam : ℝ ↦ (1 - Real.exp (-lam)) / lam from
    funext pksDiskAuxFun_def]
  exact ContinuousOn.div
    (continuousOn_const.sub (Real.continuous_exp.comp continuous_neg).continuousOn)
    continuousOn_id fun _ hlam ↦ (Set.mem_Ioi.mp hlam).ne'

/-- Strict antitonicity of `pksDiskAuxFun` on `(0, ∞)` (`f'(λ) < 0` from `e^λ > 1 + λ`). -/
theorem strictAntiOn_pksDiskAuxFun : StrictAntiOn pksDiskAuxFun (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) continuousOn_pksDiskAuxFun fun lam hlam ↦ ?_
  rw [interior_Ioi, Set.mem_Ioi] at hlam
  have hnum : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) (Real.exp (-lam)) lam :=
    (((hasDerivAt_id lam).neg.exp).const_sub 1).congr_deriv (by simp)
  have hd : HasDerivAt pksDiskAuxFun
      (Real.exp (-lam) * (1 + lam - Real.exp lam) / lam ^ 2) lam := by
    rw [show pksDiskAuxFun = fun x : ℝ ↦ (1 - Real.exp (-x)) / x from
      funext pksDiskAuxFun_def]
    refine (hnum.div (hasDerivAt_id lam) hlam.ne').congr_deriv ?_
    have hexp_eq : Real.exp (-lam) * Real.exp lam = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hlam_ne : lam ≠ 0 := hlam.ne'
    dsimp only [id_eq]
    field_simp
    linarith [hexp_eq]
  rw [hd.deriv]
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos _)
    (sub_neg.mpr (by linarith [Real.add_one_lt_exp hlam.ne']))) (sq_pos_of_pos hlam)

/-- Right limit `pksDiskAuxFun lam → 1` as `lam → 0⁺`. -/
theorem tendsto_pksDiskAuxFun_zero_right : Tendsto pksDiskAuxFun (𝓝[>] 0) (𝓝 1) :=
  ((((hasDerivAt_id (0 : ℝ)).neg.exp).const_sub 1).congr_deriv
    (by simp) : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0).tendsto_slope_zero_right.congr
      fun _ ↦ by simp [smul_eq_mul, inv_mul_eq_div, pksDiskAuxFun_def]

/-- Limit `pksDiskAuxFun lam → 0` as `lam → +∞`. -/
theorem tendsto_pksDiskAuxFun_atTop : Tendsto pksDiskAuxFun atTop (𝓝 0) := by
  have hnum : Tendsto (fun lam : ℝ ↦ 1 - Real.exp (-lam)) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub Real.tendsto_exp_neg_atTop_nhds_zero
  have hmul : Tendsto (fun lam : ℝ ↦ (1 - Real.exp (-lam)) * lam⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hnum.mul tendsto_inv_atTop_zero
  exact hmul.congr fun lam ↦ by rw [← div_eq_mul_inv, pksDiskAuxFun_def]

/-- Generalized inverse $f^{-1} : (0, 1) \to (0, \infty)$ of `pksDiskAuxFun`. -/
def pksDiskAuxInv (a : ℝ) : ℝ := strictAntiInvIoi pksDiskAuxFun a

theorem pksDiskAuxInv_def (a : ℝ) : pksDiskAuxInv a = strictAntiInvIoi pksDiskAuxFun a := by rfl

/-- Surjectivity of `pksDiskAuxFun` onto `(0, 1)`. -/
theorem exists_pksDiskAuxFun_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ lam > 0, pksDiskAuxFun lam = a := by
  obtain ⟨r, hr, hr_lt⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp
    (tendsto_pksDiskAuxFun_zero_right.eventually (Ioi_mem_nhds ha1)))
  have hlam₁ : a < pksDiskAuxFun (r / 2) := hr_lt (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hr)]; exact half_lt_self hr) (half_pos hr)
  obtain ⟨R, hR⟩ :=
    eventually_atTop.mp (tendsto_pksDiskAuxFun_atTop.eventually (Iio_mem_nhds ha0))
  obtain ⟨lam₀, hmem, heq⟩ := intermediate_value_Icc'
    (by linarith [le_max_left (r / 2 + 1) R] : r / 2 ≤ max (r / 2 + 1) R)
    (continuousOn_pksDiskAuxFun.mono fun _ hx ↦ Set.mem_Ioi.mpr ((half_pos hr).trans_le hx.1))
    ⟨(hR _ (le_max_right _ _)).le, hlam₁.le⟩
  exact ⟨lam₀, (half_pos hr).trans_le hmem.1, heq⟩

theorem pksDiskAuxFun_pksDiskAuxInv {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    pksDiskAuxFun (pksDiskAuxInv a) = a := by
  obtain ⟨lam, hlam, heq⟩ := exists_pksDiskAuxFun_eq ha0 ha1
  rw [pksDiskAuxInv_def, strictAntiInvIoi_eq_of_eq strictAntiOn_pksDiskAuxFun hlam heq, heq]

theorem pksDiskAuxInv_pksDiskAuxFun {lam : ℝ} (hlam : 0 < lam) :
    pksDiskAuxInv (pksDiskAuxFun lam) = lam := by
  rw [pksDiskAuxInv_def, strictAntiInvIoi_eq_of_eq strictAntiOn_pksDiskAuxFun hlam rfl]

theorem pksDiskAuxInv_pos {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) : 0 < pksDiskAuxInv a := by
  obtain ⟨lam, hlam, heq⟩ := exists_pksDiskAuxFun_eq ha0 ha1
  rwa [pksDiskAuxInv_def, strictAntiInvIoi_eq_of_eq strictAntiOn_pksDiskAuxFun hlam heq]

theorem strictAntiOn_pksDiskAuxInv : StrictAntiOn pksDiskAuxInv (Set.Ioo 0 1) := by
  intro a ha b hb _
  have ha_pos := pksDiskAuxInv_pos ha.1 ha.2
  have hb_pos := pksDiskAuxInv_pos hb.1 hb.2
  by_contra hle
  push Not at hle
  have hanti := strictAntiOn_pksDiskAuxFun.antitoneOn ha_pos hb_pos hle
  rw [pksDiskAuxFun_pksDiskAuxInv ha.1 ha.2, pksDiskAuxFun_pksDiskAuxInv hb.1 hb.2] at hanti
  linarith

/-- Continuity of `pksDiskAuxInv` on `(0, 1)`. -/
theorem continuousOn_pksDiskAuxInv : ContinuousOn pksDiskAuxInv (Set.Ioo 0 1) := by
  intro a₀ ha₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set lam₀ := pksDiskAuxInv a₀
  have hlam₀ := pksDiskAuxInv_pos ha₀.1 ha₀.2
  set lam₁ := max (lam₀ / 2) (lam₀ - ε / 2)
  set lam₂ := lam₀ + ε / 2
  have hlam₁_pos : 0 < lam₁ := lt_of_lt_of_le (half_pos hlam₀) (le_max_left _ _)
  have hlam₁_lt : lam₁ < lam₀ := max_lt (half_lt_self hlam₀) (by linarith)
  have hlam₀_lt : lam₀ < lam₂ := by dsimp only [lam₂]; linarith
  have hfa₀ : pksDiskAuxFun lam₀ = a₀ := pksDiskAuxFun_pksDiskAuxInv ha₀.1 ha₀.2
  refine ⟨min (a₀ - pksDiskAuxFun lam₂) (pksDiskAuxFun lam₁ - a₀),
    lt_min (sub_pos.mpr (hfa₀ ▸ strictAntiOn_pksDiskAuxFun hlam₀ (hlam₀.trans hlam₀_lt) hlam₀_lt))
      (sub_pos.mpr (hfa₀ ▸ strictAntiOn_pksDiskAuxFun hlam₁_pos hlam₀ hlam₁_lt)),
    fun a ha hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have habs := abs_lt.mp hdist
  have hlt1 : lam₁ < pksDiskAuxInv a := (pksDiskAuxInv_pksDiskAuxFun hlam₁_pos) ▸
    strictAntiOn_pksDiskAuxInv ha ⟨pksDiskAuxFun_pos hlam₁_pos, pksDiskAuxFun_lt_one hlam₁_pos⟩
      (by linarith [habs.2, min_le_right (a₀ - pksDiskAuxFun lam₂) (pksDiskAuxFun lam₁ - a₀)])
  have hlt2 : pksDiskAuxInv a < lam₂ := (pksDiskAuxInv_pksDiskAuxFun (hlam₀.trans hlam₀_lt)) ▸
    strictAntiOn_pksDiskAuxInv ⟨pksDiskAuxFun_pos (hlam₀.trans hlam₀_lt),
      pksDiskAuxFun_lt_one (hlam₀.trans hlam₀_lt)⟩ ha
      (by linarith [habs.1, min_le_left (a₀ - pksDiskAuxFun lam₂) (pksDiskAuxFun lam₁ - a₀)])
  rw [abs_lt]
  refine ⟨by linarith [le_max_right (lam₀ / 2) (lam₀ - ε / 2)], ?_⟩
  dsimp only [lam₂] at hlt2
  linarith

/-- Key inequality `Real.log (a⁻¹) ≤ pksDiskAuxInv a` for `a ∈ (0, 1)`. -/
theorem log_inv_le_pksDiskAuxInv {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    Real.log (a⁻¹) ≤ pksDiskAuxInv a := by
  set lam := pksDiskAuxInv a
  have hlam := pksDiskAuxInv_pos ha0 ha1
  have hexp_eq : (1 - Real.exp (-lam)) * Real.exp lam = Real.exp lam - 1 := by
    rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hle : a⁻¹ ≤ Real.exp lam := by
    rw [← pksDiskAuxFun_pksDiskAuxInv ha0 ha1, pksDiskAuxFun_def, inv_div,
      div_le_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hlam))),
      mul_comm, hexp_eq]
    linarith [Real.add_one_le_exp lam]
  exact (Real.log_le_log (inv_pos.mpr ha0) hle).trans_eq (Real.log_exp lam)

/-- Proven rational bracket `0.874 < f⁻¹(2 / 3) < 0.875`. -/
theorem pksDiskAuxInv_two_thirds_bounds :
    (0.874 : ℝ) < pksDiskAuxInv (2 / 3) ∧ pksDiskAuxInv (2 / 3) < (0.875 : ℝ) := by
  have hf_low : (2 / 3 : ℝ) < pksDiskAuxFun 0.874 := by
    have h1 : (750 : ℝ) / 313 < Real.exp (0.874 : ℝ) := lt_of_lt_of_le
      (by norm_num [Finset.sum_range_succ, Nat.factorial])
      (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.874) 8)
    have hneg : Real.exp (-(0.874 : ℝ)) < 313 / 750 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by positivity)]
      linarith
    rw [pksDiskAuxFun_def, lt_div_iff₀ (by norm_num)]
    linarith
  have hf_high : pksDiskAuxFun 0.875 < (2 / 3 : ℝ) := by
    have h1 : Real.exp (0.875 : ℝ) < (12 / 5 : ℝ) :=
      (Real.exp_bound' (x := (0.875 : ℝ)) (by norm_num) (by norm_num) (n := 8)
        (by norm_num)).trans_lt (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have hneg : (5 / 12 : ℝ) < Real.exp (-(0.875 : ℝ)) := by
      rw [Real.exp_neg, lt_inv_comm₀ (by positivity) (Real.exp_pos _)]
      linarith
    rw [pksDiskAuxFun_def, div_lt_iff₀ (by norm_num)]
    linarith
  exact ⟨(pksDiskAuxInv_pksDiskAuxFun (by norm_num : (0 : ℝ) < 0.874)) ▸
    strictAntiOn_pksDiskAuxInv ⟨by norm_num, by norm_num⟩
      ⟨pksDiskAuxFun_pos (by norm_num), pksDiskAuxFun_lt_one (by norm_num)⟩ hf_low,
    (pksDiskAuxInv_pksDiskAuxFun (by norm_num : (0 : ℝ) < 0.875)) ▸ strictAntiOn_pksDiskAuxInv
      ⟨pksDiskAuxFun_pos (by norm_num), pksDiskAuxFun_lt_one (by norm_num)⟩
      ⟨by norm_num, by norm_num⟩ hf_high⟩

/-- Limit `pksDiskAuxInv v → 0⁺` as `v → 1⁻`. -/
theorem tendsto_pksDiskAuxInv_nhdsLT_one : Tendsto pksDiskAuxInv (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr fun ε hε ↦ ?_,
    by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
       exact pksDiskAuxInv_pos hv.1 hv.2⟩
  filter_upwards [Ioo_mem_nhdsLT (max_lt zero_lt_one (pksDiskAuxFun_lt_one hε))] with v hv
  have hv0 : 0 < v := (le_max_left 0 (pksDiskAuxFun ε)).trans_lt hv.1
  have hfv : pksDiskAuxFun ε < pksDiskAuxFun (pksDiskAuxInv v) :=
    (pksDiskAuxFun_pksDiskAuxInv hv0 hv.2).symm ▸ (le_max_right 0 (pksDiskAuxFun ε)).trans_lt hv.1
  have hlt : pksDiskAuxInv v < ε := by
    by_contra hle
    push Not at hle
    linarith [strictAntiOn_pksDiskAuxFun.antitoneOn hε (pksDiskAuxInv_pos hv0 hv.2) hle]
  rwa [Real.dist_eq, sub_zero, abs_of_pos (pksDiskAuxInv_pos hv0 hv.2)]

/-- Asymptotic behavior `f⁻¹(v) / (2 * (1 - v)) → 1` as `v → 1⁻`. -/
theorem tendsto_pksDiskAuxInv_div_two_mul_one_sub :
    Tendsto (fun v : ℝ ↦ pksDiskAuxInv v / (2 * (1 - v))) (𝓝[<] 1) (𝓝 1) := by
  have hfun_lim : Tendsto (fun lam : ℝ ↦ (1 - pksDiskAuxFun lam) / lam) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hbound : ∀ᶠ lam in 𝓝[>] (0 : ℝ),
        ‖(1 - pksDiskAuxFun lam) / lam - 1 / 2‖ ≤ (2 / 9 : ℝ) * lam := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with lam hlam
      have hbd := Real.exp_bound (x := -lam) (by rw [abs_neg, abs_of_pos hlam.1]; exact hlam.2.le)
        (n := 3) (by norm_num)
      rw [show ∑ m ∈ Finset.range 3, (-lam) ^ m / m.factorial = 1 - lam + lam ^ 2 / 2 by
          norm_num [Finset.sum_range_succ, Nat.factorial]; ring,
        show |-lam| ^ 3 * ((Nat.succ 3 : ℝ) / (Nat.factorial 3 * (3 : ℕ) : ℝ)) =
            (2 / 9 : ℝ) * lam ^ 3 by
          rw [abs_neg, abs_of_pos hlam.1]
          norm_num [Nat.factorial]
          ring]
        at hbd
      have hlam_ne : lam ≠ 0 := hlam.1.ne'
      rw [show (1 - pksDiskAuxFun lam) / lam - 1 / 2 =
        (Real.exp (-lam) - (1 - lam + lam ^ 2 / 2)) / lam ^ 2 by
          rw [pksDiskAuxFun_def]; field_simp; ring,
        Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos hlam.1)]
      exact (div_le_div_of_nonneg_right hbd (sq_pos_of_pos hlam.1).le).trans_eq (by field_simp)
    have hid : Tendsto (fun lam : ℝ ↦ lam) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hbound
      (by simpa only [mul_zero] using (tendsto_const_nhds (x := (2 / 9 : ℝ))).mul hid))
  have hinv :
      Tendsto (fun v : ℝ ↦ ((1 - pksDiskAuxFun (pksDiskAuxInv v)) / pksDiskAuxInv v)⁻¹ / 2)
        (𝓝[<] 1) (𝓝 ((1 / 2 : ℝ)⁻¹ / 2)) :=
    ((hfun_lim.comp tendsto_pksDiskAuxInv_nhdsLT_one).inv₀ (by norm_num)).div_const 2
  norm_num at hinv
  refine hinv.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with v hv
  rw [pksDiskAuxFun_pksDiskAuxInv hv.1 hv.2]
  have h1 : (1 - v) ≠ 0 := sub_ne_zero.mpr hv.2.ne'
  field_simp

end DiskAuxFun

/-! ### 3. Exact Critical Time, Numerical Lower Bound, and Limits -/

section PropositionBallOne

/-- Exact center heat weight of a disk initial datum. -/
theorem pksHeatWeight_pksDiskInitial_center (σ : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    pksHeatWeight (pksDiskInitial σ R z₀) z₀ s =
      4 * π * σ * s * (1 - Real.exp (-R ^ 2 / (4 * s))) := by
  rw [pksHeatWeight_def, ← integral_add_right_eq_self
    (fun x : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-‖x - z₀‖ ^ 2 / (4 * s)) *
      pksDiskInitial σ R z₀ x) z₀]
  have heq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-‖y + z₀ - z₀‖ ^ 2 / (4 * s)) * pksDiskInitial σ R z₀ (y + z₀)) =
      (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        (fun y ↦ (4 * π * σ * s) * heatKernel s y) := by
    ext y
    rw [add_sub_cancel_right, pksDiskInitial_translate]
    by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R
    · have h4πs : (4 * π * s) ^ (-(finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) / 2) =
          (4 * π * s)⁻¹ := by simp [rpow_neg_one]
      simp only [hy, pksDiskInitial_of_mem, Set.indicator_of_mem, heatKernel_apply, h4πs]
      have hpi := pi_ne_zero
      have hsne := hs.ne'
      field_simp
    · simp [hy]
  rw [heq, integral_indicator measurableSet_ball, integral_const_mul,
    integral_heatKernel_ball_two (by simp) hs hR]

/-- Auxiliary-function form of the disk center heat weight. -/
theorem pksHeatWeight_pksDiskInitial_center_eq_aux (σ : ℝ) {R : ℝ} (hR : 0 < R)
    (z₀ : EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 < s) :
    pksHeatWeight (pksDiskInitial σ R z₀) z₀ s =
      π * σ * R ^ 2 * pksDiskAuxFun (R ^ 2 / (4 * s)) := by
  rw [pksHeatWeight_pksDiskInitial_center σ hR.le z₀ hs, pksDiskAuxFun_def,
    show -(R ^ 2 / (4 * s)) = -R ^ 2 / (4 * s) by ring]
  have hRne := hR.ne'
  have hsne := hs.ne'
  field_simp

/-- **Exact critical time for a disk initial datum**. -/
theorem pksCriticalTime_pksDiskInitial_eq {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (hM : 8 < σ * R ^ 2) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTime (pksDiskInitial σ R z₀) =
      R ^ 2 / (4 * pksDiskAuxInv (pksThresholdRatio (π * σ * R ^ 2))) := by
  obtain ⟨hn₀_int, hn₀_nn, hmass, hM_gt, hM_pi⟩ := disk_supercritical_setup hσ hR hM z₀
  set a := pksThresholdRatio (π * σ * R ^ 2)
  have ha0 := pksThresholdRatio_pos hM_pi
  have ha1 := pksThresholdRatio_lt_one hM_pi
  set s₀ : ℝ := R ^ 2 / (4 * pksDiskAuxInv a)
  have hs₀ : 0 < s₀ :=
    div_pos (sq_pos_of_pos hR) (mul_pos (by norm_num) (pksDiskAuxInv_pos ha0 ha1))
  have hhw : pksHeatWeight (pksDiskInitial σ R z₀) z₀ s₀ =
      pksThresholdMass (∫ x : EuclideanSpace ℝ (Fin 2), pksDiskInitial σ R z₀ x) := by
    have hne : pksDiskAuxInv a ≠ 0 := (pksDiskAuxInv_pos ha0 ha1).ne'
    have hRne : R ≠ 0 := hR.ne'
    rw [pksHeatWeight_pksDiskInitial_center_eq_aux σ hR z₀ hs₀,
      show R ^ 2 / (4 * s₀) = pksDiskAuxInv a by dsimp only [s₀]; field_simp,
      pksDiskAuxFun_pksDiskAuxInv ha0 ha1, hmass, pksThresholdRatio_eq_div (by positivity),
      mul_div_cancel₀ _ (by positivity)]
  rw [pksCriticalTime_eq_center_of_radiallyNonincreasingAt hn₀_int hn₀_nn hM_gt
    (isRadiallyNonincreasingAt_pksDiskInitial hσ.le R z₀)]
  exact pksCriticalTimeAt_eq_of_heatWeight_eq hn₀_int hn₀_nn hM_gt hs₀ hhw

/-- Mass-normalized form of `pksCriticalTime_pksDiskInitial_eq`. -/
theorem pksCriticalTime_pksDiskInitial_eq_mass {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (hM : 8 < σ * R ^ 2) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    pksCriticalTime (pksDiskInitial σ R z₀) =
      (π * σ * R ^ 2) / (4 * π * σ * pksDiskAuxInv (pksThresholdRatio (π * σ * R ^ 2))) := by
  rw [pksCriticalTime_pksDiskInitial_eq hσ hR hM z₀]
  have hpi : π ≠ 0 := pi_ne_zero
  have hσne : σ ≠ 0 := hσ.ne'
  field_simp

/-- **Blow-up time upper bound for disk initial data** via the inverse disk auxiliary
function. -/
theorem maximalExistenceTime_le_pksDiskInitial {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (hM : 8 < σ * R ^ 2) {z₀ : EuclideanSpace ℝ (Fin 2)} {T_star : ℝ≥0∞}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hn : IsNonnegTwoDPKSMildSolutionUpTo (pksDiskInitial σ R z₀) T_star n) :
    T_star.toReal ≤ R ^ 2 / (4 * pksDiskAuxInv (pksThresholdRatio (π * σ * R ^ 2))) ∧
      T_star ≤ ENNReal.ofReal
        (R ^ 2 / (4 * pksDiskAuxInv (pksThresholdRatio (π * σ * R ^ 2)))) := by
  have hM_gt : 8 * π < ∫ x : EuclideanSpace ℝ (Fin 2), pksDiskInitial σ R z₀ x := by
    rw [integral_pksDiskInitial σ hR.le z₀]
    nlinarith [pi_pos]
  simpa only [pksCriticalTime_pksDiskInitial_eq hσ hR hM z₀] using
    maximalExistenceTime_le_pksCriticalTime hn hM_gt

/-- **Universal lower bound on the disk critical time** in terms of `f⁻¹(2 / 3)` and `(2/7) R²`. -/
theorem pksCriticalTime_pksDiskInitial_ge_two_thirds {σ R : ℝ} (hσ : 0 < σ) (hR : 0 < R)
    (hM : 8 < σ * R ^ 2) (z₀ : EuclideanSpace ℝ (Fin 2)) :
    R ^ 2 / (4 * pksDiskAuxInv (2 / 3)) < pksCriticalTime (pksDiskInitial σ R z₀) ∧
      (2 / 7 : ℝ) * R ^ 2 < R ^ 2 / (4 * pksDiskAuxInv (2 / 3)) := by
  have hM_pi : 8 * π < π * σ * R ^ 2 := by nlinarith [pi_pos]
  have ha0 := pksThresholdRatio_pos hM_pi
  have ha_lt := pksThresholdRatio_lt_one hM_pi
  have hinv_lt := strictAntiOn_pksDiskAuxInv ⟨by norm_num, by norm_num⟩ ⟨ha0, ha_lt⟩
    (two_thirds_lt_pksThresholdRatio hM_pi)
  have hpos_a := pksDiskAuxInv_pos ha0 ha_lt
  have hpos_23 : 0 < pksDiskAuxInv (2 / 3) := pksDiskAuxInv_pos (by norm_num) (by norm_num)
  rw [pksCriticalTime_pksDiskInitial_eq hσ hR hM z₀]
  refine ⟨div_lt_div_of_pos_left (sq_pos_of_pos hR) (by positivity) (by linarith), ?_⟩
  calc (2 / 7 : ℝ) * R ^ 2 = R ^ 2 / (4 * 0.875) := by ring
    _ < R ^ 2 / (4 * pksDiskAuxInv (2 / 3)) := div_lt_div_of_pos_left (sq_pos_of_pos hR)
        (by positivity) (by linarith [pksDiskAuxInv_two_thirds_bounds.2])

/-- **Large-density asymptotic limit** for the disk critical time as `σ → ∞`. -/
theorem tendsto_pksCriticalTime_pksDiskInitial_atTop {R : ℝ} (hR : 0 < R)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    Tendsto (fun σ : ℝ ↦ pksCriticalTime (pksDiskInitial σ R z₀))
      atTop (𝓝 (R ^ 2 / (4 * pksDiskAuxInv (2 / 3)))) := by
  have hid_top : Tendsto (fun σ : ℝ ↦ σ) atTop atTop := tendsto_id
  have hM_tend : Tendsto (fun σ : ℝ ↦ π * σ * R ^ 2) atTop atTop :=
    (Tendsto.const_mul_atTop (by positivity : 0 < π * R ^ 2) hid_top).congr fun _ ↦ by ring
  have ha_tend : Tendsto pksThresholdRatio atTop (𝓝 (2 / 3)) := by
    have hlim : Tendsto (fun M : ℝ ↦ 2 / (3 - 8 * π / M)) atTop (𝓝 (2 / (3 - 0))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id))
        (by norm_num)
    rw [sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with M (hM : 0 < M)
    rw [pksThresholdRatio_def]
    have hMne := hM.ne'
    field_simp
  have hcont_inv := (continuousOn_pksDiskAuxInv (2 / 3) ⟨by norm_num, by norm_num⟩).continuousAt
    (Ioo_mem_nhds (by norm_num) (by norm_num))
  have hpos_23 := pksDiskAuxInv_pos (by norm_num : (0 : ℝ) < 2 / 3) (by norm_num)
  refine ((tendsto_const_nhds (x := R ^ 2)).div ((tendsto_const_nhds (x := (4 : ℝ))).mul
    (hcont_inv.tendsto.comp (ha_tend.comp hM_tend))) (by positivity)).congr' ?_
  filter_upwards [Ioi_mem_atTop (8 / R ^ 2)] with σ (hσ : 8 / R ^ 2 < σ)
  exact (pksCriticalTime_pksDiskInitial_eq (lt_trans (by positivity) hσ) hR
    ((div_lt_iff₀ (sq_pos_of_pos hR)).mp hσ) z₀).symm

/-- **Dirac concentration limit** for disk initial data of fixed supercritical mass `M > 8π`. -/
theorem tendsto_pksCriticalTime_pksDiskInitial_dirac {M : ℝ} (hM : 8 * π < M)
    (z₀ : EuclideanSpace ℝ (Fin 2)) :
    (∀ R > 0, ∫ x : EuclideanSpace ℝ (Fin 2), pksDiskInitial (M / (π * R ^ 2)) R z₀ x = M) ∧
      Tendsto (fun R : ℝ ↦ pksCriticalTime (pksDiskInitial (M / (π * R ^ 2)) R z₀))
        (𝓝[>] 0) (𝓝 0) := by
  have hM_pos : 0 < M := by linarith [pi_pos]
  refine ⟨fun R hR ↦ ?_, ?_⟩
  · rw [integral_pksDiskInitial _ hR.le z₀]
    have hpi := pi_ne_zero
    have hRne := hR.ne'
    field_simp
  · set c : ℝ := 4 * pksDiskAuxInv (pksThresholdRatio M)
    have hid : Tendsto (fun R : ℝ ↦ R) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    have hlim : Tendsto (fun R : ℝ ↦ R ^ 2 / c) (𝓝[>] 0) (𝓝 0) := by
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] using
        (hid.pow 2).div_const c
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with R (hR : 0 < R)
    have hpi := pi_ne_zero
    have hRne := hR.ne'
    have hσR : 8 < (M / (π * R ^ 2)) * R ^ 2 := by
      rw [show (M / (π * R ^ 2)) * R ^ 2 = M / π by field_simp, lt_div_iff₀ pi_pos]
      linarith
    rw [pksCriticalTime_pksDiskInitial_eq (div_pos hM_pos (by positivity)) hR hσR z₀,
      show π * (M / (π * R ^ 2)) * R ^ 2 = M by field_simp]

end PropositionBallOne

end Papers.arxiv_2306_07076

end
