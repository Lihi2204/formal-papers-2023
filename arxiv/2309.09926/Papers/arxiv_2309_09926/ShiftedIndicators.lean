module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavanya V Salian, Samala Rathan,
   "Exponential approximation space reconstruction WENO scheme for dispersive PDEs",
   arXiv:2309.09926, https://arxiv.org/abs/2309.09926, DOI: https://doi.org/10.1002/mma.9720.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Weno
public import Mathlib.Algebra.Polynomial.Derivative
public import Papers.arxiv_2309_09926.DispersivePDEs
public import Papers.arxiv_2309_09926.MeshAndSpaces
public import Papers.arxiv_2309_09926.SmoothnessWeights

import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Shifted-Interface Smoothness Indicators, Dispersion Flux Splitting, and WENO-Z Weights

Formalization of shifted-interface undivided difference Taylor asymptotics and WENO-E nonlinear
weight convergence around moving cell interfaces $x_0 + c\,\Delta x$, monotone–antitone dispersion
flux splitting (instantiated with `NumericalAnalysis.lfFluxPos` and `NumericalAnalysis.lfFluxNeg`),
the univariate Jiang–Shu polynomial smoothness indicator $\beta_m^Z$ and generalized WENO-Z
weights, and uniform mesh discretization and final-time step clamping from Algorithm 1
(`arXiv:2309.09926`).

## Main declarations

* Shifted-interface indicators & WENO-E weight convergence:
  `Papers.arxiv_2309_09926.divDiff3_shift_taylor_isBigO`,
  `Papers.arxiv_2309_09926.divDiff4_shift_taylor_isBigO`,
  `Papers.arxiv_2309_09926.betaIndicator_shift_sub_leading_isBigO`,
  `Papers.arxiv_2309_09926.zetaIndicator_shift_isBigO_pow_five`,
  `Papers.arxiv_2309_09926.wenoEWeight_shift_sub_linear_isBigO`,
  `Papers.arxiv_2309_09926.wenoEWeight_shift_sub_constLinear_isBigO`,
  `Papers.arxiv_2309_09926.wenoEWeight_shift_ideal_sub_linear_isBigO`,
  `Papers.arxiv_2309_09926.wenoEWeight_gridInterface_sub_linear_isBigO`.
* Dispersion flux splitting: `Papers.arxiv_2309_09926.IsDispersionFluxSplitting`,
  `Papers.arxiv_2309_09926.isDispersionFluxSplitting_iff_deriv`,
  `Papers.arxiv_2309_09926.contDiff_lfFluxPos`,
  `Papers.arxiv_2309_09926.contDiff_lfFluxNeg`,
  `Papers.arxiv_2309_09926.isDispersionFluxSplitting_laxFriedrichs`,
  `Papers.arxiv_2309_09926.isDispersionFluxSplitting_id_zero`.
* Univariate Jiang–Shu indicator & WENO-Z weights:
  `Papers.arxiv_2309_09926.jiangShuPolyIndicator`,
  `Papers.arxiv_2309_09926.jiangShuPolyIndicator_nonneg`,
  `Papers.arxiv_2309_09926.jiangShuPolyIndicator_C`,
  `Papers.arxiv_2309_09926.jiangShuPolyIndicator_add_C`,
  `Papers.arxiv_2309_09926.jiangShuPolyIndicator_smul`,
  `Papers.arxiv_2309_09926.jiangShuPolyIndicator_affine`,
  `Papers.arxiv_2309_09926.wenoZTau5`, `Papers.arxiv_2309_09926.wenoZSchemeWeight`,
  `Papers.arxiv_2309_09926.wenoZSchemeWeight_nonneg`,
  `Papers.arxiv_2309_09926.wenoZSchemeWeight_pos`,
  `Papers.arxiv_2309_09926.wenoZSchemeWeight_le_one`,
  `Papers.arxiv_2309_09926.sum_wenoZSchemeWeight_eq_one`,
  `Papers.arxiv_2309_09926.abs_wenoZSchemeWeight_sub_ideal_le`.
* Mesh step & final-time clamping: `Papers.arxiv_2309_09926.uniformMeshStep`,
  `Papers.arxiv_2309_09926.uniformMeshStep_pos`, `Papers.arxiv_2309_09926.gridNode_N_eq_xr`,
  `Papers.arxiv_2309_09926.gridNode_mem_Icc_of_le`, `Papers.arxiv_2309_09926.clampedTimeStep`,
  `Papers.arxiv_2309_09926.clampedTimeStep_pos`,
  `Papers.arxiv_2309_09926.add_clampedTimeStep_le`,
  `Papers.arxiv_2309_09926.add_clampedTimeStep_eq_of_gt`,
  `Papers.arxiv_2309_09926.clampedTimeStep_cflTimeStepBound_pos`,
  `Papers.arxiv_2309_09926.mul_le_of_clampedTimeStep_cflTimeStepBound`.

## Source correspondence

`Dispersive_LR.tex`: dispersion flux splitting `\label{eqn:(8)}`
(Section 2, lines 205–210), shifted-interface undivided differences and WENO-E weights (Section 3,
lines 519–601; Algorithm 1 Steps 4–5, lines 624–630), Algorithm 1 uniform mesh and final-time
clamping (`\label{alg:Alg_WenoE}`, lines 605–610 and 634), and Remark 4.1 univariate Jiang–Shu
indicator and WENO-Z weights (`\label{eqn:WENOZ}`, lines 655–665).

## Formalization Notes

None (see `SmoothnessWeights.lean` for Errata 4 and 5).
-/

public section

namespace Papers.arxiv_2309_09926

open Filter Set
open scoped Asymptotics Topology

/-! ### 1. Shifted-Interface Smoothness Indicators and WENO-E Weight Convergence -/

section ShiftedIndicators

private theorem dmCoeffs3_shift_moment (m : Fin 3) (c : ℝ) {k : ℕ} (hk : k < 5) :
    (k.factorial : ℝ)⁻¹ * ∑ j : Fin 5, dmCoeffs3 m j * (c + subStencilShift m j) ^ k =
      if k = 3 then 1 else if k = 4 then c else 0 := by
  rw [Fin.sum_univ_five]; simp only [subStencilShift_apply]
  fin_cases m <;> interval_cases k <;>
    simp [dmCoeffs3_zero, dmCoeffs3_one, dmCoeffs3_two, Nat.factorial] <;> ring

private theorem dmCoeffs4_shift_moment (m : Fin 3) (c : ℝ) {k : ℕ} (hk : k < 5) :
    (k.factorial : ℝ)⁻¹ * ∑ j : Fin 5, dmCoeffs4 m j * (c + subStencilShift m j) ^ k =
      if k = 4 then 1 else 0 := by
  rw [Fin.sum_univ_five]; simp only [subStencilShift_apply, dmCoeffs4_eq]
  fin_cases m <;> interval_cases k <;> simp [Nat.factorial] <;> ring

private theorem abs_sum_abs_sub_le_shift (a b c d : ℝ) :
    abs (|a| + |b| - (|c| + |d|)) ≤ |a - c| + |b - d| := by
  have hadd := abs_add_le (|a| - |c|) (|b| - |d|)
  rw [show (|a| - |c|) + (|b| - |d|) = (|a| + |b|) - (|c| + |d|) by ring] at hadd
  exact hadd.trans (add_le_add (abs_abs_sub_abs_le a c) (abs_abs_sub_abs_le b d))

/-- Fifth-order Taylor expansion of the third undivided difference `divDiff3 m F` evaluated at a
moving interface `x₀ + c * Δx` around `x₀ ∈ Set.Ioo α β` for `F ∈ C^5(α, β)`. -/
theorem divDiff3_shift_taylor_isBigO (m : Fin 3) {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β)) (c : ℝ) :
    (fun Δx : ℝ ↦ divDiff3 m F (x₀ + c * Δx) Δx -
      (Δx ^ 3 * iteratedDeriv 3 F x₀ + c * Δx ^ 4 * iteratedDeriv 4 F x₀)) =O[𝓝 0]
      fun Δx ↦ Δx ^ 5 := by
  have hbase := linearComb_taylor_coeffs_isBigO (N := 5)
    (fun j : Fin 5 ↦ c + subStencilShift m j) (dmCoeffs3 m) hx₀ hF
    (fun k ↦ if k = 3 then 1 else if k = 4 then c else 0) (fun _ hk ↦ dmCoeffs3_shift_moment m c hk)
  refine hbase.congr_left fun Δx ↦ ?_
  have hsum : divDiff3 m F (x₀ + c * Δx) Δx =
      ∑ j : Fin 5, dmCoeffs3 m j * F (x₀ + (c + subStencilShift m j) * Δx) := by
    rw [divDiff3_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2; ring
  rw [hsum]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring

/-- Fifth-order Taylor expansion of the fourth undivided difference `divDiff4 m F` evaluated at a
moving interface `x₀ + c * Δx` around `x₀ ∈ Set.Ioo α β` for `F ∈ C^5(α, β)`. -/
theorem divDiff4_shift_taylor_isBigO (m : Fin 3) {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β)) (c : ℝ) :
    (fun Δx : ℝ ↦ divDiff4 m F (x₀ + c * Δx) Δx - Δx ^ 4 * iteratedDeriv 4 F x₀) =O[𝓝 0]
      fun Δx ↦ Δx ^ 5 := by
  have hbase := linearComb_taylor_coeffs_isBigO (N := 5)
    (fun j : Fin 5 ↦ c + subStencilShift m j) (dmCoeffs4 m) hx₀ hF
    (fun k ↦ if k = 4 then 1 else 0) (fun _ hk ↦ dmCoeffs4_shift_moment m c hk)
  refine hbase.congr_left fun Δx ↦ ?_
  have hsum : divDiff4 m F (x₀ + c * Δx) Δx =
      ∑ j : Fin 5, dmCoeffs4 m j * F (x₀ + (c + subStencilShift m j) * Δx) := by
    rw [divDiff4_def]; refine Finset.sum_congr rfl fun j _ ↦ ?_; congr 2; ring
  rw [hsum]; simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring

/-- Stencil-independent leading asymptotic part of `betaIndicator m F (x₀ + c * Δx) Δx` up to
`O(Δx^5)` for `F ∈ C^5(α, β)`. -/
theorem betaIndicator_shift_sub_leading_isBigO (m : Fin 3) {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β)) (c : ℝ) :
    (fun Δx : ℝ ↦ betaIndicator m F (x₀ + c * Δx) Δx -
      (|Δx ^ 3 * iteratedDeriv 3 F x₀ + c * Δx ^ 4 * iteratedDeriv 4 F x₀| +
        |Δx ^ 4 * iteratedDeriv 4 F x₀|)) =O[𝓝 0] fun Δx ↦ Δx ^ 5 := by
  obtain ⟨C3, hC3⟩ := (divDiff3_shift_taylor_isBigO m hx₀ hF c).bound
  obtain ⟨C4, hC4⟩ := (divDiff4_shift_taylor_isBigO m hx₀ hF c).bound
  refine Asymptotics.IsBigO.of_bound (C3 + C4) ?_
  filter_upwards [hC3, hC4] with Δx h3 h4
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h3 h4 ⊢; rw [betaIndicator_def]
  linarith [abs_sum_abs_sub_le_shift (divDiff3 m F (x₀ + c * Δx) Δx)
    (divDiff4 m F (x₀ + c * Δx) Δx)
    (Δx ^ 3 * iteratedDeriv 3 F x₀ + c * Δx ^ 4 * iteratedDeriv 4 F x₀)
    (Δx ^ 4 * iteratedDeriv 4 F x₀), h3, h4]

/-- Unconditional fifth-order bound `zetaIndicator F (x₀ + c * Δx) Δx = O(Δx^5)` at any shifted
interface `x₀ + c * Δx` for `F ∈ C^5(α, β)` and `x₀ ∈ (α, β)` (including critical points). -/
theorem zetaIndicator_shift_isBigO_pow_five {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β)) (c : ℝ) :
    (fun Δx : ℝ ↦ zetaIndicator F (x₀ + c * Δx) Δx) =O[𝓝 0] fun Δx ↦ Δx ^ 5 := by
  obtain ⟨C, hC⟩ := ((betaIndicator_shift_sub_leading_isBigO 0 hx₀ hF c).sub
    (betaIndicator_shift_sub_leading_isBigO 2 hx₀ hF c)).bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC] with Δx hΔx
  rw [zetaIndicator_def, Real.norm_eq_abs, abs_abs]; simpa [Real.norm_eq_abs] using hΔx

/-- Unconditional `O(Δx^3)` convergence of the WENO-E nonlinear weights `wenoEWeight` at any
moving interface `x₀ + c * Δx` for `F ∈ C^5(α, β)` and simplex weights `d(Δx)`. -/
theorem wenoEWeight_shift_sub_linear_isBigO {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β))
    {d : ℝ → Fin 3 → ℝ}
    (hd : ∀ᶠ Δx in 𝓝[≠] 0, (∀ m, 0 ≤ d Δx m) ∧ ∑ m : Fin 3, d Δx m = 1)
    (c : ℝ) (m : Fin 3) :
    (fun Δx : ℝ ↦ wenoEWeight (d Δx) F (x₀ + c * Δx) Δx m - d Δx m) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 3 := by
  have hzeta : (fun Δx : ℝ ↦ zetaIndicator F (x₀ + c * Δx) Δx / Δx ^ 2) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 3 := by
    obtain ⟨C, hC⟩ :=
      ((zetaIndicator_shift_isBigO_pow_five hx₀ hF c).mono (nhdsWithin_le_nhds (s := {0}ᶜ))).bound
    refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
    filter_upwards [hC, self_mem_nhdsWithin] with Δx hΔx hne
    have hsq : 0 < Δx ^ 2 := sq_pos_of_ne_zero hne
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hΔx ⊢
    rw [abs_div, abs_of_pos hsq, div_le_iff₀ hsq, mul_assoc]
    simpa only [show |Δx ^ 3| * Δx ^ 2 = |Δx ^ 5| by
      rw [← abs_of_pos hsq, ← abs_mul, ← pow_add]] using hΔx
  obtain ⟨C, hC⟩ := hzeta.bound
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [hC, hd, self_mem_nhdsWithin] with Δx hΔx ⟨hd0, hdsum⟩ hne
  have hdm_le : d Δx m ≤ 1 :=
    (Finset.single_le_sum (fun k _ ↦ hd0 k) (Finset.mem_univ m)).trans_eq hdsum
  have hq : 0 ≤ zetaIndicator F (x₀ + c * Δx) Δx / Δx ^ 2 :=
    div_nonneg (zetaIndicator_nonneg F (x₀ + c * Δx) Δx) (sq_nonneg Δx)
  have h1 : |wenoEWeight (d Δx) F (x₀ + c * Δx) Δx m - d Δx m| ≤
      |zetaIndicator F (x₀ + c * Δx) Δx / Δx ^ 2| := by
    rw [abs_of_nonneg hq]
    exact (abs_wenoEWeight_sub_linear_le hd0 hdsum F (x₀ + c * Δx) hne m).trans
      ((mul_le_mul_of_nonneg_right hdm_le hq).trans_eq (one_mul _))
  simpa only [Real.norm_eq_abs] using h1.trans (by simpa only [Real.norm_eq_abs] using hΔx)

/-- Specialization of `wenoEWeight_shift_sub_linear_isBigO` to constant simplex weights `d`. -/
theorem wenoEWeight_shift_sub_constLinear_isBigO {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β))
    {d : Fin 3 → ℝ} (hd0 : ∀ m, 0 ≤ d m) (hdsum : ∑ m : Fin 3, d m = 1)
    (c : ℝ) (m : Fin 3) :
    (fun Δx : ℝ ↦ wenoEWeight d F (x₀ + c * Δx) Δx m - d m) =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 3 :=
  wenoEWeight_shift_sub_linear_isBigO hx₀ hF (Eventually.of_forall fun _ ↦ ⟨hd0, hdsum⟩) c m

/-- Specialization of `wenoEWeight_shift_sub_linear_isBigO` to `wenoZIdealWeights`. -/
theorem wenoEWeight_shift_ideal_sub_linear_isBigO {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β)) (c : ℝ) (m : Fin 3) :
    (fun Δx : ℝ ↦ wenoEWeight wenoZIdealWeights F (x₀ + c * Δx) Δx m - wenoZIdealWeights m)
      =O[𝓝[≠] 0] fun Δx ↦ Δx ^ 3 :=
  wenoEWeight_shift_sub_constLinear_isBigO hx₀ hF wenoZIdealWeights_nonneg
    sum_wenoZIdealWeights_eq_one c m

/-- Unconditional `O(Δx^3)` convergence of `wenoEWeight` at any indexed cell interface
`gridInterface x₀ Δx i = x₀ + (i + 1/2) * Δx` around `x₀ ∈ (α, β)` (covering `i = 0` for
`x_{0+1/2}` and `i = -1` for `x_{0-1/2}`). -/
theorem wenoEWeight_gridInterface_sub_linear_isBigO {α β x₀ : ℝ} {F : ℝ → ℝ}
    (hx₀ : x₀ ∈ Set.Ioo α β) (hF : ContDiffOn ℝ 5 F (Set.Ioo α β))
    {d : ℝ → Fin 3 → ℝ}
    (hd : ∀ᶠ Δx in 𝓝[≠] 0, (∀ m, 0 ≤ d Δx m) ∧ ∑ m : Fin 3, d Δx m = 1)
    (i : ℤ) (m : Fin 3) :
    (fun Δx : ℝ ↦ wenoEWeight (d Δx) F (gridInterface x₀ Δx i) Δx m - d Δx m) =O[𝓝[≠] 0]
      fun Δx ↦ Δx ^ 3 := by
  simpa only [gridInterface_def] using
    wenoEWeight_shift_sub_linear_isBigO hx₀ hF hd ((i : ℝ) + 1 / 2) m

end ShiftedIndicators

/-! ### 2. Dispersion Flux Splitting -/

section DispersionFluxSplitting

/-- Monotone–antitone dispersion flux splitting $g(u) = g^+(u) + g^-(u)$ with $g^+$ nondecreasing
and $g^-$ nonincreasing. -/
def IsDispersionFluxSplitting (g gPlus gMinus : ℝ → ℝ) : Prop :=
  (∀ u, g u = gPlus u + gMinus u) ∧ Monotone gPlus ∧ Antitone gMinus

theorem isDispersionFluxSplitting_def (g gPlus gMinus : ℝ → ℝ) :
    IsDispersionFluxSplitting g gPlus gMinus =
      ((∀ u, g u = gPlus u + gMinus u) ∧ Monotone gPlus ∧ Antitone gMinus) := by rfl

@[simp, grind =] theorem isDispersionFluxSplitting_iff {g gPlus gMinus : ℝ → ℝ} :
    IsDispersionFluxSplitting g gPlus gMinus ↔
      (∀ u, g u = gPlus u + gMinus u) ∧ Monotone gPlus ∧ Antitone gMinus := by
  rw [isDispersionFluxSplitting_def]

/-- Derivative characterization of `IsDispersionFluxSplitting` for differentiable flux parts:
$g(u) = g^+(u) + g^-(u)$ with $(g^+)'(u) \ge 0$ and $(g^-)'(u) \le 0$ for all $u \in \mathbb{R}$. -/
theorem isDispersionFluxSplitting_iff_deriv {g gPlus gMinus : ℝ → ℝ}
    (hPlus : Differentiable ℝ gPlus) (hMinus : Differentiable ℝ gMinus) :
    IsDispersionFluxSplitting g gPlus gMinus ↔
      (∀ u, g u = gPlus u + gMinus u) ∧ (∀ u, 0 ≤ deriv gPlus u) ∧ (∀ u, deriv gMinus u ≤ 0) := by
  rw [isDispersionFluxSplitting_iff]
  exact and_congr_right' (and_congr
    ⟨fun h u ↦ h.deriv_nonneg, monotone_of_deriv_nonneg hPlus⟩
    ⟨fun h u ↦ h.deriv_nonpos, antitone_of_deriv_nonpos hMinus⟩)

/-- Smoothness preservation of the positive Lax–Friedrichs flux splitting `lfFluxPos`. -/
theorem contDiff_lfFluxPos {n : WithTop ℕ∞} (α : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun u ↦ NumericalAnalysis.lfFluxPos α (g u) u) := by
  simp_rw [NumericalAnalysis.lfFluxPos_def]
  exact contDiff_const.mul (hg.add (contDiff_const.mul contDiff_id))

/-- Smoothness preservation of the negative Lax–Friedrichs flux splitting `lfFluxNeg`. -/
theorem contDiff_lfFluxNeg {n : WithTop ℕ∞} (α : ℝ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ n g) :
    ContDiff ℝ n (fun u ↦ NumericalAnalysis.lfFluxNeg α (g u) u) := by
  simp_rw [NumericalAnalysis.lfFluxNeg_def]
  exact contDiff_const.mul (hg.sub (contDiff_const.mul contDiff_id))

/-- Global Lax–Friedrichs dispersion flux splitting: whenever `g` is differentiable on `ℝ` with
`|g'(u)| ≤ α` for all `u`, `(lfFluxPos α (g u) u, lfFluxNeg α (g u) u)` forms a valid
`IsDispersionFluxSplitting` of `g`. -/
theorem isDispersionFluxSplitting_laxFriedrichs {α : ℝ} {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hbound : ∀ u, |deriv g u| ≤ α) :
    IsDispersionFluxSplitting g
      (fun u ↦ NumericalAnalysis.lfFluxPos α (g u) u)
      (fun u ↦ NumericalAnalysis.lfFluxNeg α (g u) u) := by
  have hdPlus : ∀ u, HasDerivAt (fun x ↦ NumericalAnalysis.lfFluxPos α (g x) x)
      ((1 / 2 : ℝ) * (deriv g u + α)) u := fun u ↦ by
    simp_rw [NumericalAnalysis.lfFluxPos_def]
    simpa only [mul_one, id_eq] using
      (((hg u).hasDerivAt.fun_add ((hasDerivAt_id u).const_mul α)).const_mul (1 / 2 : ℝ))
  have hdMinus : ∀ u, HasDerivAt (fun x ↦ NumericalAnalysis.lfFluxNeg α (g x) x)
      ((1 / 2 : ℝ) * (deriv g u - α)) u := fun u ↦ by
    simp_rw [NumericalAnalysis.lfFluxNeg_def]
    simpa only [mul_one, id_eq] using
      (((hg u).hasDerivAt.fun_sub ((hasDerivAt_id u).const_mul α)).const_mul (1 / 2 : ℝ))
  rw [isDispersionFluxSplitting_iff_deriv (fun u ↦ (hdPlus u).differentiableAt)
    (fun u ↦ (hdMinus u).differentiableAt)]
  refine ⟨fun u ↦ (NumericalAnalysis.lfFluxPos_add_lfFluxNeg α (g u) u).symm,
    fun u ↦ ?_, fun u ↦ ?_⟩
  · rw [(hdPlus u).deriv]; linarith [(abs_le.mp (hbound u)).1]
  · rw [(hdMinus u).deriv]; linarith [(abs_le.mp (hbound u)).2]

/-- Canonical dispersion flux splitting `(id, 0)` for linear third-order dispersion $g(u) = u$. -/
theorem isDispersionFluxSplitting_id_zero : IsDispersionFluxSplitting id id (fun _ ↦ 0) := by
  rw [isDispersionFluxSplitting_iff]; exact ⟨fun u ↦ (add_zero u).symm, monotone_id, antitone_const⟩

end DispersionFluxSplitting

/-! ### 3. Univariate Jiang–Shu Smoothness Indicator and WENO-Z Weights -/

section JiangShuAndWenoZ

/-- Univariate Jiang–Shu polynomial smoothness indicator
$$\beta_m^Z = \sum_{\kappa = 1}^r \Delta x^{2\kappa - 1}
  \int_{x_{i - 1/2}}^{x_{i + 1/2}} \left(\frac{d^\kappa p}{dx^\kappa}(x)\right)^2 dx$$
over the cell $I_i = [x_{i - 1/2}, x_{i + 1/2}]$. -/
noncomputable def jiangShuPolyIndicator (r : ℕ) (x₀ Δx : ℝ) (i : ℤ) (p : Polynomial ℝ) : ℝ :=
  ∑ κ ∈ Finset.Icc 1 r, Δx ^ (2 * κ - 1) *
    ∫ x in gridInterface x₀ Δx (i - 1)..gridInterface x₀ Δx i,
      ((Polynomial.derivative^[κ] p).eval x) ^ 2

theorem jiangShuPolyIndicator_def (r : ℕ) (x₀ Δx : ℝ) (i : ℤ) (p : Polynomial ℝ) :
    jiangShuPolyIndicator r x₀ Δx i p =
      ∑ κ ∈ Finset.Icc 1 r, Δx ^ (2 * κ - 1) *
        ∫ x in gridInterface x₀ Δx (i - 1)..gridInterface x₀ Δx i,
          ((Polynomial.derivative^[κ] p).eval x) ^ 2 := by rfl

private theorem iterate_derivative_zero (κ : ℕ) :
    Polynomial.derivative^[κ] (0 : Polynomial ℝ) = 0 := by
  induction κ with
  | zero => rfl
  | succ κ ih => rw [Function.iterate_succ_apply', ih, map_zero]

private theorem iterate_derivative_C {κ : ℕ} (hκ : 1 ≤ κ) (c : ℝ) :
    Polynomial.derivative^[κ] (Polynomial.C c) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hκ
  rw [add_comm, Function.iterate_succ_apply, Polynomial.derivative_C, iterate_derivative_zero]

private theorem iterate_derivative_add (κ : ℕ) (p q : Polynomial ℝ) :
    Polynomial.derivative^[κ] (p + q) =
      Polynomial.derivative^[κ] p + Polynomial.derivative^[κ] q := by
  induction κ with
  | zero => rfl
  | succ κ ih => simp only [Function.iterate_succ_apply', ih, map_add]

private theorem iterate_derivative_smul (κ : ℕ) (a : ℝ) (p : Polynomial ℝ) :
    Polynomial.derivative^[κ] (a • p) = a • Polynomial.derivative^[κ] p := by
  induction κ with
  | zero => rfl
  | succ κ ih => simp only [Function.iterate_succ_apply', ih, Polynomial.derivative_smul]

@[simp, grind =] theorem jiangShuPolyIndicator_zero_order (x₀ Δx : ℝ) (i : ℤ) (p : Polynomial ℝ) :
    jiangShuPolyIndicator 0 x₀ Δx i p = 0 := by simp [jiangShuPolyIndicator_def]

@[simp, grind =] theorem jiangShuPolyIndicator_zero_step (r : ℕ) (x₀ : ℝ) (i : ℤ)
    (p : Polynomial ℝ) : jiangShuPolyIndicator r x₀ 0 i p = 0 := by
  rw [jiangShuPolyIndicator_def]; refine Finset.sum_eq_zero fun κ hκ ↦ ?_
  rw [Finset.mem_Icc] at hκ; rw [zero_pow (by omega), zero_mul]

/-- Nonnegativity of `jiangShuPolyIndicator` for nonnegative mesh step `0 ≤ Δx`. -/
theorem jiangShuPolyIndicator_nonneg (r : ℕ) (x₀ : ℝ) {Δx : ℝ} (hΔx : 0 ≤ Δx) (i : ℤ)
    (p : Polynomial ℝ) : 0 ≤ jiangShuPolyIndicator r x₀ Δx i p := by
  rw [jiangShuPolyIndicator_def]
  have hab : gridInterface x₀ Δx (i - 1) ≤ gridInterface x₀ Δx i := by
    linarith [gridInterface_sub_pred x₀ Δx i]
  refine Finset.sum_nonneg fun κ _ ↦ mul_nonneg (pow_nonneg hΔx _) ?_
  exact intervalIntegral.integral_nonneg hab fun x _ ↦ sq_nonneg _

/-- Every constant polynomial `Polynomial.C c` has zero `jiangShuPolyIndicator`. -/
@[simp] theorem jiangShuPolyIndicator_C (r : ℕ) (x₀ Δx : ℝ) (i : ℤ) (c : ℝ) :
    jiangShuPolyIndicator r x₀ Δx i (Polynomial.C c) = 0 := by
  rw [jiangShuPolyIndicator_def]; refine Finset.sum_eq_zero fun κ hκ ↦ ?_
  rw [Finset.mem_Icc] at hκ; simp [iterate_derivative_C hκ.1]

/-- Invariance of `jiangShuPolyIndicator` under adding a constant polynomial `Polynomial.C c`. -/
theorem jiangShuPolyIndicator_add_C (r : ℕ) (x₀ Δx : ℝ) (i : ℤ) (p : Polynomial ℝ) (c : ℝ) :
    jiangShuPolyIndicator r x₀ Δx i (p + Polynomial.C c) = jiangShuPolyIndicator r x₀ Δx i p := by
  rw [jiangShuPolyIndicator_def, jiangShuPolyIndicator_def]
  refine Finset.sum_congr rfl fun κ hκ ↦ ?_
  rw [Finset.mem_Icc] at hκ; rw [iterate_derivative_add, iterate_derivative_C hκ.1, add_zero]

/-- Quadratic homogeneity of `jiangShuPolyIndicator` under scalar multiplication. -/
theorem jiangShuPolyIndicator_smul (r : ℕ) (x₀ Δx : ℝ) (i : ℤ) (a : ℝ) (p : Polynomial ℝ) :
    jiangShuPolyIndicator r x₀ Δx i (a • p) = a ^ 2 * jiangShuPolyIndicator r x₀ Δx i p := by
  rw [jiangShuPolyIndicator_def, jiangShuPolyIndicator_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  have hint : (fun x : ℝ ↦ ((Polynomial.derivative^[κ] (a • p)).eval x) ^ 2) =
      fun x : ℝ ↦ a ^ 2 * ((Polynomial.derivative^[κ] p).eval x) ^ 2 := by
    ext x; rw [iterate_derivative_smul, Polynomial.eval_smul, smul_eq_mul, mul_pow]
  rw [hint, intervalIntegral.integral_const_mul]; ring

/-- Closed-form evaluation of `jiangShuPolyIndicator` on any affine polynomial `c₀ + c₁ X` for
order `1 ≤ r`: `jiangShuPolyIndicator r x₀ Δx i (C c₀ + C c₁ * X) = c₁ ^ 2 * Δx ^ 2`. -/
theorem jiangShuPolyIndicator_affine {r : ℕ} (hr : 1 ≤ r) (x₀ Δx : ℝ) (i : ℤ) (c₀ c₁ : ℝ) :
    jiangShuPolyIndicator r x₀ Δx i (Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X) =
      c₁ ^ 2 * Δx ^ 2 := by
  have hshift : Polynomial.C c₀ + Polynomial.C c₁ * Polynomial.X =
      c₁ • Polynomial.X + Polynomial.C c₀ := by rw [Polynomial.smul_eq_C_mul, add_comm]
  rw [hshift, jiangShuPolyIndicator_add_C, jiangShuPolyIndicator_smul]
  suffices hX : jiangShuPolyIndicator r x₀ Δx i Polynomial.X = Δx ^ 2 by rw [hX]
  rw [jiangShuPolyIndicator_def, Finset.sum_eq_single 1]
  · simp only [Function.iterate_one, Polynomial.derivative_X, Polynomial.eval_one, one_pow,
      intervalIntegral.integral_const, gridInterface_sub_pred, smul_eq_mul]; ring
  · intro κ hκ hne
    rw [Finset.mem_Icc] at hκ
    obtain ⟨m, rfl⟩ : ∃ m, κ = m + 2 := ⟨κ - 2, by omega⟩
    have hd : Polynomial.derivative^[m + 2] (Polynomial.X : Polynomial ℝ) = 0 := by
      rw [show m + 2 = (m + 1) + 1 by omega, Function.iterate_succ_apply, Polynomial.derivative_X,
        show (1 : Polynomial ℝ) = Polynomial.C 1 from Polynomial.C_1.symm,
        iterate_derivative_C (by omega)]
    simp [hd]
  · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hr⟩) h1

/-- Fifth-order WENO-Z global oscillation indicator $\tau_5 = |\beta_0^Z - \beta_2^Z|$. -/
noncomputable def wenoZTau5 (betaZ : Fin 3 → ℝ) : ℝ := |betaZ 0 - betaZ 2|

/-- Fifth-order WENO-Z nonlinear weight $\omega_m^Z$ with linear weights `d : Fin 3 → ℝ` and
oscillation indicator `wenoZTau5 betaZ`. -/
noncomputable def wenoZSchemeWeight (d : Fin 3 → ℝ) (ε : ℝ) (betaZ : Fin 3 → ℝ) (m : Fin 3) : ℝ :=
  NumericalAnalysis.FiniteVolume.wenoZWeight ε (wenoZTau5 betaZ) d betaZ m

theorem wenoZTau5_def : wenoZTau5 = fun betaZ ↦ |betaZ 0 - betaZ 2| := by rfl

theorem wenoZSchemeWeight_def (d : Fin 3 → ℝ) (ε : ℝ) (betaZ : Fin 3 → ℝ) :
    wenoZSchemeWeight d ε betaZ = fun m ↦
      NumericalAnalysis.FiniteVolume.wenoZWeight ε (wenoZTau5 betaZ) d betaZ m := by
  rfl

@[simp, grind =] theorem wenoZTau5_apply (betaZ : Fin 3 → ℝ) :
    wenoZTau5 betaZ = |betaZ 0 - betaZ 2| := by rfl

@[simp, grind =] theorem wenoZSchemeWeight_apply (d : Fin 3 → ℝ) (ε : ℝ) (betaZ : Fin 3 → ℝ)
    (m : Fin 3) :
    wenoZSchemeWeight d ε betaZ m =
      NumericalAnalysis.FiniteVolume.wenoZWeight ε (wenoZTau5 betaZ) d betaZ m := by
  rfl

/-- Nonnegativity of `wenoZTau5`. -/
theorem wenoZTau5_nonneg (betaZ : Fin 3 → ℝ) : 0 ≤ wenoZTau5 betaZ := by
  rw [wenoZTau5_apply]; positivity

/-- Structural identity expressing `zetaIndicator` as `wenoZTau5` applied to `betaIndicator`. -/
theorem zetaIndicator_eq_wenoZTau5 (F : ℝ → ℝ) (x₀ Δx : ℝ) :
    zetaIndicator F x₀ Δx = wenoZTau5 (fun m ↦ betaIndicator m F x₀ Δx) := by
  rw [zetaIndicator_def, wenoZTau5_apply]

/-- Nonnegativity of `wenoZSchemeWeight` for `0 < ε`, nonnegative `d` with positive sum, and
nonnegative smoothness indicators. -/
theorem wenoZSchemeWeight_nonneg {d : Fin 3 → ℝ} (hd0 : ∀ l, 0 ≤ d l)
    (hdsum : 0 < ∑ l : Fin 3, d l) {ε : ℝ} (hε : 0 < ε) {betaZ : Fin 3 → ℝ}
    (hbeta : ∀ k, 0 ≤ betaZ k) (m : Fin 3) : 0 ≤ wenoZSchemeWeight d ε betaZ m := by
  rw [wenoZSchemeWeight_apply]
  exact NumericalAnalysis.FiniteVolume.wenoZWeight_nonneg hd0 hdsum (wenoZTau5_nonneg betaZ)
    hε hbeta m

/-- Strict positivity of `wenoZSchemeWeight` for `0 < ε`, nonnegative `d` with `0 < d m`, and
nonnegative smoothness indicators. -/
theorem wenoZSchemeWeight_pos {d : Fin 3 → ℝ} (hd0 : ∀ l, 0 ≤ d l) {m : Fin 3}
    (hdm : 0 < d m) {ε : ℝ} (hε : 0 < ε) {betaZ : Fin 3 → ℝ}
    (hbeta : ∀ k, 0 ≤ betaZ k) : 0 < wenoZSchemeWeight d ε betaZ m := by
  rw [wenoZSchemeWeight_apply]
  exact NumericalAnalysis.FiniteVolume.wenoZWeight_pos hd0 hdm (wenoZTau5_nonneg betaZ) hε hbeta

/-- Upper bound `wenoZSchemeWeight ≤ 1` for `0 < ε`, nonnegative `d` with positive sum, and
nonnegative smoothness indicators. -/
theorem wenoZSchemeWeight_le_one {d : Fin 3 → ℝ} (hd0 : ∀ l, 0 ≤ d l)
    (hdsum : 0 < ∑ l : Fin 3, d l) {ε : ℝ} (hε : 0 < ε) {betaZ : Fin 3 → ℝ}
    (hbeta : ∀ k, 0 ≤ betaZ k) (m : Fin 3) : wenoZSchemeWeight d ε betaZ m ≤ 1 := by
  rw [wenoZSchemeWeight_apply]
  exact NumericalAnalysis.FiniteVolume.wenoZWeight_le_one hd0 hdsum (wenoZTau5_nonneg betaZ)
    hε hbeta m

/-- Partition of unity `∑ m, wenoZSchemeWeight d ε betaZ m = 1` for `0 < ε`, nonnegative `d`
with positive sum, and nonnegative smoothness indicators. -/
theorem sum_wenoZSchemeWeight_eq_one {d : Fin 3 → ℝ} (hd0 : ∀ l, 0 ≤ d l)
    (hdsum : 0 < ∑ l : Fin 3, d l) {ε : ℝ} (hε : 0 < ε) {betaZ : Fin 3 → ℝ}
    (hbeta : ∀ k, 0 ≤ betaZ k) : ∑ m : Fin 3, wenoZSchemeWeight d ε betaZ m = 1 := by
  simp_rw [wenoZSchemeWeight_apply]
  exact NumericalAnalysis.FiniteVolume.sum_wenoZWeight_eq_one hd0 hdsum (wenoZTau5_nonneg betaZ)
    hε hbeta

/-- Sharp perturbation bound `|wenoZSchemeWeight d ε betaZ m - d m| ≤ d m * (τ_5 / ε)` for any
simplex weights `d`. -/
theorem abs_wenoZSchemeWeight_sub_ideal_le {d : Fin 3 → ℝ} (hd0 : ∀ l, 0 ≤ d l)
    (hdsum : ∑ l : Fin 3, d l = 1) {ε : ℝ} (hε : 0 < ε) {betaZ : Fin 3 → ℝ}
    (hbeta : ∀ k, 0 ≤ betaZ k) (m : Fin 3) :
    |wenoZSchemeWeight d ε betaZ m - d m| ≤ d m * (wenoZTau5 betaZ / ε) := by
  rw [wenoZSchemeWeight_apply]
  exact NumericalAnalysis.FiniteVolume.abs_wenoZWeight_sub_linear_le hd0 hdsum
    (wenoZTau5_nonneg betaZ) hε hbeta m

end JiangShuAndWenoZ

/-! ### 4. Uniform Mesh Step and Final-Time Clamping -/

section MeshStepAndTimeClamping

/-- Uniform spatial step size $\Delta x = (x_r - x_l) / N$ partitioning $[x_l, x_r]$ into $N$
uniform subintervals. -/
noncomputable def uniformMeshStep (xl xr : ℝ) (N : ℕ) : ℝ := (xr - xl) / (N : ℝ)

theorem uniformMeshStep_def (xl xr : ℝ) :
    uniformMeshStep xl xr = fun N : ℕ ↦ (xr - xl) / (N : ℝ) := by rfl

@[simp, grind =] theorem uniformMeshStep_apply (xl xr : ℝ) (N : ℕ) :
    uniformMeshStep xl xr N = (xr - xl) / (N : ℝ) := by rfl

/-- Strict positivity of `uniformMeshStep xl xr N` when `xl < xr` and `0 < N`. -/
theorem uniformMeshStep_pos {xl xr : ℝ} (h : xl < xr) {N : ℕ} (hN : 0 < N) :
    0 < uniformMeshStep xl xr N := by
  rw [uniformMeshStep_apply]; exact div_pos (sub_pos.mpr h) (Nat.cast_pos.mpr hN)

/-- Nonnegativity of `uniformMeshStep xl xr N` when `xl ≤ xr`. -/
theorem uniformMeshStep_nonneg {xl xr : ℝ} (h : xl ≤ xr) (N : ℕ) :
    0 ≤ uniformMeshStep xl xr N := by
  rw [uniformMeshStep_apply]; exact div_nonneg (sub_nonneg.mpr h) (Nat.cast_nonneg N)

/-- Right-endpoint identity `gridNode xl (uniformMeshStep xl xr N) N = xr` for `N ≠ 0`. -/
theorem gridNode_N_eq_xr {xl xr : ℝ} {N : ℕ} (hN : N ≠ 0) :
    gridNode xl (uniformMeshStep xl xr N) N = xr := by
  rw [gridNode_def, uniformMeshStep_apply, Int.cast_natCast]
  field_simp [Nat.cast_ne_zero.mpr hN]; ring

/-- Every discrete mesh node `j : Fin (N + 1)` lies in `[xl, xr]` when `xl ≤ xr` and `N ≠ 0`. -/
theorem gridNode_mem_Icc_of_le {xl xr : ℝ} (h : xl ≤ xr) {N : ℕ} (hN : N ≠ 0) (j : Fin (N + 1)) :
    gridNode xl (uniformMeshStep xl xr N) j ∈ Set.Icc xl xr := by
  have hstep : 0 ≤ uniformMeshStep xl xr N := uniformMeshStep_nonneg h N
  have hj_le : ((j : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.isLt)
  constructor
  · rw [gridNode_def, Int.cast_natCast]
    linarith [mul_nonneg (Nat.cast_nonneg (j : ℕ)) hstep]
  · calc gridNode xl (uniformMeshStep xl xr N) j
        = xl + ((j : ℕ) : ℝ) * uniformMeshStep xl xr N := by rw [gridNode_def, Int.cast_natCast]
      _ ≤ xl + (N : ℝ) * uniformMeshStep xl xr N := by
          linarith [mul_le_mul_of_nonneg_right hj_le hstep]
      _ = gridNode xl (uniformMeshStep xl xr N) N := by rw [gridNode_def, Int.cast_natCast]
      _ = xr := gridNode_N_eq_xr hN

/-- Clamped time step $\Delta t = T - t$ if $t + \Delta t_{\mathrm{raw}} > T$, and
$\Delta t_{\mathrm{raw}}$ otherwise, ensuring exact landing at the final time $T$. -/
noncomputable def clampedTimeStep (t T dtRaw : ℝ) : ℝ :=
  if T < t + dtRaw then T - t else dtRaw

theorem clampedTimeStep_def (t T dtRaw : ℝ) :
    clampedTimeStep t T dtRaw = if T < t + dtRaw then T - t else dtRaw := by rfl

/-- Identification `clampedTimeStep t T dtRaw = min (T - t) dtRaw`. -/
theorem clampedTimeStep_eq_min (t T dtRaw : ℝ) :
    clampedTimeStep t T dtRaw = min (T - t) dtRaw := by
  rw [clampedTimeStep_def]; split_ifs with h
  · exact (min_eq_left (by linarith)).symm
  · exact (min_eq_right (by linarith)).symm

/-- `clampedTimeStep` never exceeds the unclamped step `dtRaw`. -/
theorem clampedTimeStep_le_raw (t T dtRaw : ℝ) : clampedTimeStep t T dtRaw ≤ dtRaw := by
  rw [clampedTimeStep_eq_min]; exact min_le_right _ _

/-- Strict positivity of `clampedTimeStep t T dtRaw` whenever `t < T` and `0 < dtRaw`. -/
theorem clampedTimeStep_pos {t T dtRaw : ℝ} (ht : t < T) (hdt : 0 < dtRaw) :
    0 < clampedTimeStep t T dtRaw := by
  rw [clampedTimeStep_def]; split_ifs <;> linarith

/-- Nonnegativity of `clampedTimeStep t T dtRaw` whenever `t ≤ T` and `0 ≤ dtRaw`. -/
theorem clampedTimeStep_nonneg {t T dtRaw : ℝ} (ht : t ≤ T) (hdt : 0 ≤ dtRaw) :
    0 ≤ clampedTimeStep t T dtRaw := by
  rw [clampedTimeStep_def]; split_ifs <;> linarith

/-- Advancing from `t` by `clampedTimeStep t T dtRaw` never overshoots the final time `T`. -/
theorem add_clampedTimeStep_le (t T dtRaw : ℝ) : t + clampedTimeStep t T dtRaw ≤ T := by
  rw [clampedTimeStep_def]; split_ifs <;> linarith

/-- Advancing from `t ≤ T` by `clampedTimeStep t T dtRaw` with `0 ≤ dtRaw` stays in `[t, T]`. -/
theorem add_clampedTimeStep_mem_Icc {t T dtRaw : ℝ} (ht : t ≤ T) (hdt : 0 ≤ dtRaw) :
    t + clampedTimeStep t T dtRaw ∈ Set.Icc t T :=
  ⟨by linarith [clampedTimeStep_nonneg ht hdt], add_clampedTimeStep_le t T dtRaw⟩

/-- Exact landing at final time `T` whenever `T < t + dtRaw`. -/
theorem add_clampedTimeStep_eq_of_gt {t T dtRaw : ℝ} (h : T < t + dtRaw) :
    t + clampedTimeStep t T dtRaw = T := by
  rw [clampedTimeStep_def]; split_ifs; ring

/-- Positivity of the CFL-clamped time step when `t < T` and all CFL inputs are positive. -/
theorem clampedTimeStep_cflTimeStepBound_pos {t T cfl Δx maxF' maxG' : ℝ}
    (ht : t < T) (hcfl : 0 < cfl) (hΔx : 0 < Δx) (hF : 0 < maxF') (hG : 0 < maxG') :
    0 < clampedTimeStep t T (cflTimeStepBound cfl Δx maxF' maxG') :=
  clampedTimeStep_pos ht (cflTimeStepBound_pos hcfl hΔx hF hG)

/-- Clamping `cflTimeStepBound` to final time `T` preserves both convective and dispersive CFL
wave-speed bounds. -/
theorem mul_le_of_clampedTimeStep_cflTimeStepBound (t T cfl Δx : ℝ) {maxF' maxG' : ℝ}
    (hF : 0 < maxF') (hG : 0 < maxG') :
    clampedTimeStep t T (cflTimeStepBound cfl Δx maxF' maxG') * maxF' ≤
        cfl * Δx ^ ((5 : ℝ) / 3) ∧
      clampedTimeStep t T (cflTimeStepBound cfl Δx maxF' maxG') * maxG' ≤
        cfl * Δx ^ 3 :=
  mul_le_of_le_cflTimeStepBound hF hG (clampedTimeStep_le_raw t T _)

end MeshStepAndTimeClamping

end Papers.arxiv_2309_09926
