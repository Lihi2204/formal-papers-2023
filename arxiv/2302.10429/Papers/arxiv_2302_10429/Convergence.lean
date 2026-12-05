module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Sun, Li Shen, Tiansheng Huang, Liang
   Ding, Dacheng Tao, "FedSpeed: Larger Local Interval, Less Communication Round, and Higher
   Generalization Accuracy", arXiv:2302.10429 (v1), https://arxiv.org/abs/2302.10429v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10429.DriftContraction

import PaperLib.Optimization.SecondOrder.SecondOrderStationarity

/-!
# FedSpeed Lyapunov Descent, Repaired Theorem 4.4, and Corollary 4.5

Quadratic Lyapunov potential `fedSpeedLyapunov`, one-round Lyapunov descent
`fedSpeedLyapunov_succ_le`, repaired Theorem 4.4 in both full-trajectory
(`Finset.range T`) and round-`1` (`Finset.Ico 1 T`) forms, and `O(1 / T)` Corollary 4.5 fast
convergence rates for `arXiv:2302.10429v1`
(`text/convergence_analysis.tex:29-44`, `text/appendix.tex:625-661`).

## Main declarations

* `fedSpeedLyapunov`, `fedSpeedLyapunov_def`, `fedSpeedLyapunov_apply`: quadratic tracking-drift
  Lyapunov potential `V_t = E[F(z^t)] + (5 λ^3 L^2 / γ) H_t + 128 λ^3 L^2 D_t`.
* `fedSpeedFastConstant`, `fedSpeedFastConstant_def`, `fedSpeedFastConstant_apply`: closed-form
  `O(1 / T)` convergence numerator `C_fast` independent of `T` and `K`.
* `fedSpeedLyapunov_succ_le`: one-round Lyapunov descent under `0 < η_l ≤ lam`, `lam / η_l ≤ K`,
  `lam * L ≤ 1 / 64`, `0 ≤ α ≤ 1`, and `α^2 L^2 ρ^2 ≤ 1 / 12`.
* `fedSpeed_stationarity_rate_range`, `fedSpeed_stationarity_rate`: repaired non-convex
  stationarity rate bounds over `Finset.range T` and `Finset.Ico 1 T`.
* `fedSpeed_fast_rate_inv_T`, `fedSpeed_fast_rate_inv_T_Ico`: explicit `C_fast / T` convergence
  rates for `K = T`, `η_l = lam / T`, and `ρ = ρ0 / √T`.
* `fedSpeed_fast_rate_of_interval`, `fedSpeed_fast_rate_of_interval_Ico`: general-interval
  `C_fast / T` convergence rates for arbitrary positive `K : ℕ` and `η_l : ℝ` with
  `lam / K ≤ η_l` and `η_l ≤ lam / T`.

## Source correspondence

* `text/convergence_analysis.tex:29-40`, `text/appendix.tex:625-661`:
  `fedSpeedLyapunov`, `fedSpeedLyapunov_succ_le`, `fedSpeed_stationarity_rate_range`,
  `fedSpeed_stationarity_rate`.
* `text/convergence_analysis.tex:42-44`: `fedSpeedFastConstant`, `fedSpeed_fast_rate_inv_T`,
  `fedSpeed_fast_rate_inv_T_Ico`, `fedSpeed_fast_rate_of_interval`,
  `fedSpeed_fast_rate_of_interval_Ico`.

## Formalization notes

* `\label{convergence1}` (`text/convergence_analysis.tex:30-38`, `text/appendix.tex:587-661`,
  `arXiv:2302.10429v1`): under `0 < η_l ≤ λ`, `λ / η_l ≤ K`, `λ L ≤ 1 / 64`, `0 ≤ α ≤ 1`, and
  `α^2 L^2 ρ^2 ≤ 1 / 12`, replacing the false `a = 1` local-drift contraction with direct
  stepwise local-offset bounding plus `13 / 40` controller-drift contraction yields
  `fedSpeedLyapunov` (with `128 λ^3 L^2` scaling on `controllerDriftSq`), giving
  `repairedKappa α ρ L ≥ 1 / 6` and `O(1 / T)` convergence in `fedSpeed_fast_rate_inv_T` and
  `fedSpeed_fast_rate_of_interval`.
-/

public section

namespace Papers.arxiv_2302_10429

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-! ### Elementary Hilbert-space and Bochner-integral helpers -/

section Helpers

private lemma norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  nlinarith [norm_add_le u v, norm_nonneg (u + v), sq_nonneg (‖u‖ - ‖v‖)]

private lemma finAvg_le_finAvg {m : ℕ} {f g : Fin m → ℝ} (h : ∀ i, f i ≤ g i) :
    (m : ℝ)⁻¹ * ∑ i : Fin m, f i ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, g i :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ h i) (inv_nonneg.2 (Nat.cast_nonneg m))

private lemma finAvg_const {m : ℕ} (hm : 0 < m) (c : ℝ) : (m : ℝ)⁻¹ * ∑ _i : Fin m, c = c := by
  simp [inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hm.ne' : (m : ℝ) ≠ 0)]

private lemma memLp_norm_sq {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {μ : Measure Ω} {f : Ω → E} (hf : MemLp f 2 μ) : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ :=
  hf.integrable_norm_pow (by norm_num)

private lemma integrable_sub_norm_sq {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E]
    {μ : Measure Ω} {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω ↦ ‖f ω - g ω‖ ^ 2) μ := (hf.sub hg).integrable_norm_pow (by norm_num)

private lemma integral_le_lin2 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {h f g : Ω → ℝ} {a b : ℝ} (hh : Integrable h μ) (hf : Integrable f μ) (hg : Integrable g μ)
    (hpt : ∀ ω, h ω ≤ a * f ω + b * g ω) : ∫ ω, h ω ∂μ ≤ a * ∫ ω, f ω ∂μ + b * ∫ ω, g ω ∂μ :=
  (integral_mono hh ((hf.const_mul a).add (hg.const_mul b)) hpt).trans_eq (by
    rw [integral_add' (hf.const_mul a) (hg.const_mul b), integral_const_mul, integral_const_mul])

private lemma integral_le_lin3 {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {h f1 f2 f3 : Ω → ℝ} {a1 a2 a3 : ℝ} (hh : Integrable h μ) (h1 : Integrable f1 μ)
    (h2 : Integrable f2 μ) (h3 : Integrable f3 μ)
    (hpt : ∀ ω, h ω ≤ a1 * f1 ω + a2 * f2 ω + a3 * f3 ω) :
    ∫ ω, h ω ∂μ ≤ a1 * ∫ ω, f1 ω ∂μ + a2 * ∫ ω, f2 ω ∂μ + a3 * ∫ ω, f3 ω ∂μ :=
  (integral_le_lin2 hh ((h1.const_mul a1).add (h2.const_mul a2)) h3 (a := 1) (b := a3)
    fun ω ↦ by simpa only [one_mul, Pi.add_apply] using hpt ω).trans_eq (by rw [one_mul,
      integral_add' (h1.const_mul a1) (h2.const_mul a2), integral_const_mul, integral_const_mul])

private lemma avg_het_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d m : ℕ} {L σ_g : ℝ}
    {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ} (hsmooth : IsSmoothClientFamily L F_loc)
    (hhetero : HasBoundedHeterogeneity σ_g F_loc) {Z : Ω → EuclideanSpace ℝ (Fin d)}
    (hZ : MemLp Z 2 μ) : (m : ℝ)⁻¹ * ∑ i : Fin m,
      ∫ ω, ‖gradient (F_loc i) (Z ω) - gradient (TauCeti.finiteSumObj F_loc) (Z ω)‖ ^ 2 ∂μ ≤
      σ_g ^ 2 := by
  have hi : ∀ i, Integrable (fun ω ↦ ‖gradient (F_loc i) (Z ω) -
      gradient (TauCeti.finiteSumObj F_loc) (Z ω)‖ ^ 2) μ := fun i ↦ integrable_sub_norm_sq
    (hsmooth.memLp_gradient_comp i hZ) (hsmooth.memLp_gradient_finiteSumObj_comp hZ)
  rw [← integral_finsetSum Finset.univ fun i _ ↦ hi i, ← integral_const_mul]
  exact (integral_mono ((integrable_finsetSum Finset.univ fun i _ ↦ hi i).const_mul _)
    (integrable_const _) fun ω ↦ hhetero.bound (Z ω)).trans_eq (by simp)

end Helpers

/-! ### Lyapunov potential, one-step descent, and convergence rates -/

section LyapunovAndRates

section LyapunovDefs
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {d m : ℕ} (μ : Measure Ω)
  (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ) (η_l lam α : ℝ) (K : ℕ)
  (x0 : EuclideanSpace ℝ (Fin d)) (L : ℝ)
  (g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d))

/-- Quadratic Lyapunov potential `V_t = E[F(z^t)] + (5 λ^3 L^2 / γ) H_t + 128 λ^3 L^2 D_t`. -/
@[expose] noncomputable def fedSpeedLyapunov (t : ℕ) : ℝ :=
  ∫ ω, TauCeti.finiteSumObj F_loc (stochZSeq η_l lam α K x0 g1 g2 t ω) ∂μ +
    (5 * lam ^ 3 * L ^ 2 / proxWeightSum η_l lam K) *
      avgProxControlNormSq μ η_l lam α K x0 g1 g2 t +
    (128 * lam ^ 3 * L ^ 2) * controllerDriftSq μ η_l lam α K x0 g1 g2 F_loc t

/-- Defining formula for `fedSpeedLyapunov`. -/
theorem fedSpeedLyapunov_def (t : ℕ) : fedSpeedLyapunov μ F_loc η_l lam α K x0 L g1 g2 t =
    ∫ ω, TauCeti.finiteSumObj F_loc (stochZSeq η_l lam α K x0 g1 g2 t ω) ∂μ +
      (5 * lam ^ 3 * L ^ 2 / proxWeightSum η_l lam K) *
        avgProxControlNormSq μ η_l lam α K x0 g1 g2 t +
      (128 * lam ^ 3 * L ^ 2) * controllerDriftSq μ η_l lam α K x0 g1 g2 F_loc t := rfl

@[simp, grind =] theorem fedSpeedLyapunov_apply (t : ℕ) :
    fedSpeedLyapunov μ F_loc η_l lam α K x0 L g1 g2 t =
      ∫ ω, TauCeti.finiteSumObj F_loc (stochZSeq η_l lam α K x0 g1 g2 t ω) ∂μ +
        (5 * lam ^ 3 * L ^ 2 / proxWeightSum η_l lam K) *
          avgProxControlNormSq μ η_l lam α K x0 g1 g2 t +
        (128 * lam ^ 3 * L ^ 2) * controllerDriftSq μ η_l lam α K x0 g1 g2 F_loc t := rfl

end LyapunovDefs

section FastConstDefs
variable {d m : ℕ} (F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Closed-form fast-rate numerator `C_fast` independent of horizon `T` and local interval `K`. -/
@[expose] noncomputable def fedSpeedFastConstant (x0 : EuclideanSpace ℝ (Fin d))
    (F_star L α ρ0 σ_g σ_l : ℝ) : ℝ :=
  384 * max L 1 * (TauCeti.finiteSumObj F_loc x0 - F_star) +
    (3 / 16 : ℝ) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (F_loc i) x0‖ ^ 2) +
    (255 / 8 : ℝ) * σ_l ^ 2 + 6 * α ^ 2 * L ^ 2 * ρ0 ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2)

/-- Defining formula for `fedSpeedFastConstant`. -/
theorem fedSpeedFastConstant_def (x0 : EuclideanSpace ℝ (Fin d)) (F_star L α ρ0 σ_g σ_l : ℝ) :
    fedSpeedFastConstant F_loc x0 F_star L α ρ0 σ_g σ_l =
      384 * max L 1 * (TauCeti.finiteSumObj F_loc x0 - F_star) +
        (3 / 16 : ℝ) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (F_loc i) x0‖ ^ 2) +
        (255 / 8 : ℝ) * σ_l ^ 2 +
        6 * α ^ 2 * L ^ 2 * ρ0 ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2) := rfl

@[simp, grind =] theorem fedSpeedFastConstant_apply (x0 : EuclideanSpace ℝ (Fin d))
    (F_star L α ρ0 σ_g σ_l : ℝ) :
    fedSpeedFastConstant F_loc x0 F_star L α ρ0 σ_g σ_l =
      384 * max L 1 * (TauCeti.finiteSumObj F_loc x0 - F_star) +
        (3 / 16 : ℝ) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (F_loc i) x0‖ ^ 2) +
        (255 / 8 : ℝ) * σ_l ^ 2 +
        6 * α ^ 2 * L ^ 2 * ρ0 ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2) := rfl

end FastConstDefs

section LyapunovProps
variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {d m : ℕ}
  {ℱ : Filtration ℕ mΩ} {F_loc : Fin m → EuclideanSpace ℝ (Fin d) → ℝ}
  {η_l lam α ρ L σ_g σ_l F_star : ℝ} {K : ℕ} {x0 : EuclideanSpace ℝ (Fin d)}
  {g1 g2 : ℕ → Fin m → ℕ → Ω → EuclideanSpace ℝ (Fin d)}
local notation "HB" => HasBoundedStochasticGrad ℱ μ F_loc η_l lam α ρ K x0 σ_l g1 g2
local notation "FObj" => TauCeti.finiteSumObj F_loc
local notation "qMean" => stochQuasiGradMean ℱ μ α K g1 g2
local notation "gHat" => stochProxControl η_l lam α K x0 g1 g2
local notation "zIt" => stochZSeq η_l lam α K x0 g1 g2
local notation "qMeanAvg" => stochRoundQuasiMean ℱ μ η_l lam α K g1 g2
local notation "γWt" => proxWeight η_l lam K
local notation "γSum" => proxWeightSum η_l lam K
local notation "H_sq" => avgProxControlNormSq μ η_l lam α K x0 g1 g2
local notation "D_sq" => controllerDriftSq μ η_l lam α K x0 g1 g2 F_loc

private lemma lyapunov_pure_algebra_step {lam L η_l α ρ σ_g σ_l γ G_t M2_t H_t H_1 D_t D_1
    R1a_t F_t F_1 : ℝ} (hL : 0 ≤ L) (hlam : 0 < lam) (hstep : lam * L ≤ 1 / 64)
    (hG_nn : 0 ≤ G_t) (hH_nn : 0 ≤ H_t) (hD_nn : 0 ≤ D_t) (hM2_nn : 0 ≤ M2_t)
    (hR1a_nn : 0 ≤ R1a_t) (hηlam_nn : 0 ≤ L * η_l * lam * σ_l ^ 2)
    (h_desc : F_1 - F_t ≤ -(lam / 2) * G_t + (lam / 2) * R1a_t +
      (L * lam ^ 2 - lam / 2) * M2_t + 12 * L * η_l * lam * σ_l ^ 2)
    (h_glob : (5 * lam ^ 3 * L ^ 2 / γ) * (H_1 - H_t) ≤ -(5 * lam ^ 3 * L ^ 2) * H_t +
      10 * lam ^ 3 * L ^ 2 * M2_t + 120 * lam ^ 2 * L ^ 2 * η_l * σ_l ^ 2)
    (h_ctrl : (128 * lam ^ 3 * L ^ 2) * (D_1 - D_t) ≤ -(208 / 5 : ℝ) * lam ^ 3 * L ^ 2 * D_t +
      216 * lam ^ 3 * L ^ 2 * R1a_t + 768 * lam ^ 5 * L ^ 4 * M2_t +
      (20736 + 9216 * L ^ 2 * lam ^ 2) * lam ^ 2 * L ^ 2 * η_l * σ_l ^ 2)
    (h_r1a : R1a_t ≤ (8 + 1 / 8 : ℝ) * lam ^ 2 * L ^ 2 * H_t + 64 * lam ^ 2 * L ^ 2 * D_t +
      (6 + 3 / 32 : ℝ) * α ^ 2 * L ^ 2 * ρ ^ 2 * (G_t + σ_g ^ 2) +
      (2 + 1 / 32 : ℝ) * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2 + 96 * L ^ 2 * η_l * lam * σ_l ^ 2) :
    (F_1 - F_t) + (5 * lam ^ 3 * L ^ 2 / γ) * (H_1 - H_t) + (128 * lam ^ 3 * L ^ 2) * (D_1 - D_t)
      ≤ -lam * (1 / 2 - 4 * α ^ 2 * L ^ 2 * ρ ^ 2) * G_t + 340 * L * η_l * lam * σ_l ^ 2 +
        lam * α ^ 2 * L ^ 2 * ρ ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2) := by
  have hpow : ∀ n : ℕ, lam ^ n * L ^ n ≤ (1 / 64) ^ n := fun n ↦
    mul_pow lam L n ▸ pow_le_pow_left₀ (mul_nonneg hlam.le hL) hstep n
  have h2 := hpow 2; have h3 := hpow 3; have h4 := hpow 4; norm_num at h2 h3 h4
  have hR1a : (lam / 2 + 216 * lam ^ 3 * L ^ 2) * R1a_t ≤ (9 / 16 : ℝ) * lam * R1a_t :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith :
      1 / 2 + 216 * (lam ^ 2 * L ^ 2) ≤ (9 / 16 : ℝ)) hlam.le) hR1a_nn).trans_eq
      (by ring)).trans_eq' (by ring)
  have hM2 : (L * lam ^ 2 - lam / 2 + 10 * lam ^ 3 * L ^ 2 + 768 * lam ^ 5 * L ^ 4) * M2_t ≤
      0 :=
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hlam.le (by linarith :
      lam * L - 1 / 2 + 10 * (lam ^ 2 * L ^ 2) + 768 * (lam ^ 4 * L ^ 4) ≤ 0))
      hM2_nn).trans_eq' (by ring)
  have hr0 := (mul_le_mul_of_nonneg_left h_r1a (by positivity : 0 ≤ (9 / 16 : ℝ) * lam)).trans_eq
    (by ring : (9 / 16 : ℝ) * lam * _ = 585 / 128 * (lam ^ 3 * L ^ 2 * H_t) +
      36 * (lam ^ 3 * L ^ 2 * D_t) + 1755 / 512 * (lam * α ^ 2 * L ^ 2 * ρ ^ 2 * (G_t + σ_g ^ 2))
      + 585 / 512 * (lam * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2) +
      54 * L ^ 2 * η_l * lam ^ 2 * σ_l ^ 2)
  have hGS : 0 ≤ lam * α ^ 2 * L ^ 2 * ρ ^ 2 * (G_t + σ_g ^ 2) :=
    mul_nonneg (by positivity) (add_nonneg hG_nn (sq_nonneg σ_g))
  have hnoise := mul_le_mul_of_nonneg_right
    (by linarith : 20910 * (lam * L) + 9216 * (lam ^ 3 * L ^ 3) ≤ 328) hηlam_nn
  linarith only [h_desc, h_glob, h_ctrl, hR1a, hr0, hM2, hnoise, hGS,
    show 0 ≤ lam ^ 3 * L ^ 2 * H_t by positivity, show 0 ≤ lam ^ 3 * L ^ 2 * D_t by positivity,
    show 0 ≤ lam * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2 by positivity,
    show (20910 * (lam * L) + 9216 * (lam ^ 3 * L ^ 3)) * (L * η_l * lam * σ_l ^ 2) =
      120 * lam ^ 2 * L ^ 2 * η_l * σ_l ^ 2 + (20736 + 9216 * L ^ 2 * lam ^ 2) *
      lam ^ 2 * L ^ 2 * η_l * σ_l ^ 2 + 54 * L ^ 2 * η_l * lam ^ 2 * σ_l ^ 2 by ring,
    show -(lam / 2) * G_t + 4 * (lam * α ^ 2 * L ^ 2 * ρ ^ 2 * (G_t + σ_g ^ 2)) +
      2 * (lam * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2) = -lam * (1 / 2 - 4 * α ^ 2 * L ^ 2 * ρ ^ 2) *
      G_t + lam * α ^ 2 * L ^ 2 * ρ ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2) by ring]

/-- One-step Lyapunov descent: under `0 < η_l ≤ lam`, `lam / η_l ≤ K`, `lam * L ≤ 1 / 64`,
`0 ≤ α ≤ 1`, and `α^2 L^2 ρ^2 ≤ 1 / 12`, all auxiliary drift and quasi-gradient norm terms cancel
against `fedSpeedLyapunov`. -/
theorem fedSpeedLyapunov_succ_le [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hhetero : HasBoundedHeterogeneity σ_g F_loc)
    (hbdd : HB) (hm : 0 < m) (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam)
    (hK : lam / η_l ≤ (K : ℝ)) (hstep : lam * L ≤ 1 / 64)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 12) (t : ℕ) :
    fedSpeedLyapunov μ F_loc η_l lam α K x0 L g1 g2 (t + 1) ≤
      fedSpeedLyapunov μ F_loc η_l lam α K x0 L g1 g2 t -
        lam * repairedKappa α ρ L * ∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ +
        340 * L * η_l * lam * σ_l ^ 2 +
        lam * α ^ 2 * L ^ 2 * ρ ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2) := by
  have hK_pos : 0 < K := Nat.cast_pos.1 (lt_of_lt_of_le (div_pos hlam hη) hK)
  have hγ_pos := proxWeightSum_pos hη hlam hle hK_pos; have hL := hsmooth.nonneg
  have hlamL_sq : lam ^ 2 * L ^ 2 ≤ 1 / 4096 :=
    (mul_pow lam L 2 ▸ pow_le_pow_left₀ (mul_nonneg hlam.le hL) hstep 2).trans_eq (by norm_num)
  let M2_t := ∫ ω, ‖qMeanAvg t ω‖ ^ 2 ∂μ
  have hH_nn := avgProxControlNormSq_nonneg μ η_l lam α K x0 g1 g2 t
  suffices halg : (∫ ω, FObj (zIt (t + 1) ω) ∂μ - ∫ ω, FObj (zIt t ω) ∂μ) +
      (5 * lam ^ 3 * L ^ 2 / γSum) * (H_sq (t + 1) - H_sq t) +
      (128 * lam ^ 3 * L ^ 2) * (D_sq (t + 1) - D_sq t) ≤
      -lam * (1 / 2 - 4 * α ^ 2 * L ^ 2 * ρ ^ 2) * ∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ +
      340 * L * η_l * lam * σ_l ^ 2 +
      lam * α ^ 2 * L ^ 2 * ρ ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2) by
    simp only [fedSpeedLyapunov_apply, repairedKappa_def] at halg ⊢; linarith
  refine lyapunov_pure_algebra_step hL hlam hstep (integral_nonneg fun _ ↦ sq_nonneg _) hH_nn
    (controllerDriftSq_nonneg μ η_l lam α K x0 g1 g2 F_loc t) (integral_nonneg fun _ ↦ sq_nonneg _)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun k _ ↦
      mul_nonneg (div_nonneg (proxWeight_nonneg hη.le hlam hle K k) hγ_pos.le)
        (integral_nonneg fun _ ↦ sq_nonneg _))) (by positivity) (fedSpeed_smooth_descent_integral
    hsmooth hbdd hm hη hlam hle hK hα0 hα1 (hρ.trans (by norm_num)) t) ?_ ?_ ?_
  · have h_raw := true_global_update_integral hbdd hη hlam hle hK_pos t
    have h_qavg := integral_norm_stochRoundQuasiAvg_sq_le hsmooth hbdd hm hη hlam hle hK hα0 hα1
      (hρ.trans (by norm_num)) t
    simp_rw [← avgProxControlNormSq_def] at h_raw
    change _ ≤ 2 * M2_t + 24 * (η_l / lam) * σ_l ^ 2 at h_qavg
    linarith [mul_le_mul_of_nonneg_left (by linarith : H_sq t ≤ γSum⁻¹ * (H_sq t - H_sq (t + 1)) +
      (2 * M2_t + 24 * (η_l / lam) * σ_l ^ 2)) (by positivity : 0 ≤ 5 * lam ^ 3 * L ^ 2),
      (by field_simp [hlam.ne', hγ_pos.ne']; ring : 5 * lam ^ 3 * L ^ 2 * (γSum⁻¹ *
        (H_sq t - H_sq (t + 1)) + (2 * M2_t + 24 * (η_l / lam) * σ_l ^ 2)) =
        (5 * lam ^ 3 * L ^ 2 / γSum) * (H_sq t - H_sq (t + 1)) + 10 * lam ^ 3 * L ^ 2 * M2_t +
        120 * lam ^ 2 * L ^ 2 * η_l * σ_l ^ 2)]
  · have h1 := mul_le_mul_of_nonneg_left (controllerDriftSq_succ_le hsmooth hbdd hm hη hlam hle hK
      hα0 hα1 (hρ.trans (by norm_num)) t) (by positivity : 0 ≤ 128 * lam ^ 3 * L ^ 2)
    nlinarith [show 128 * lam ^ 3 * L ^ 2 * ((162 + 72 * L ^ 2 * lam ^ 2) * (η_l / lam) * σ_l ^ 2)
      = (20736 + 9216 * L ^ 2 * lam ^ 2) * lam ^ 2 * L ^ 2 * η_l * σ_l ^ 2 by
      field_simp [hlam.ne']; ring]
  · have h_raw := step_drift_mean_integral_le hsmooth hhetero hbdd hm hη hlam hle hK_pos
      (hρ.trans (by norm_num)) t
    rw [← localOffsetRoundMeanSq_def, ← avgProxControlNormSq_def] at h_raw
    have h1 := mul_le_mul_of_nonneg_right (one_sub_two_mul_proxWeightSum_div_sq_le_one hη hlam hle
      hK) (mul_nonneg (by positivity : 0 ≤ 8 * lam ^ 2 * L ^ 2) hH_nn)
    have h2 := mul_le_mul_of_nonneg_left (localOffsetRoundMeanSq_le hsmooth hhetero hbdd hm hη
      hlam hle hK hstep hα0 hα1 hρ t) (by positivity : 0 ≤ 8 * L ^ 2)
    have hG0 : 0 ≤ ∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hS := mul_le_mul_of_nonneg_right hlamL_sq (by positivity : 0 ≤ 512 * lam ^ 2 * L ^ 2 *
      H_sq t + 384 * α ^ 2 * L ^ 2 * ρ ^ 2 * (∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ + σ_g ^ 2) +
      128 * α ^ 2 * L ^ 2 * ρ ^ 2 * σ_l ^ 2)
    linarith [h_raw, h1, h2, hS, show 8 * lam ^ 2 * L ^ 2 * (1 - 2 * γSum) ^ 2 / γSum ^ 2 *
      H_sq t = ((1 - 2 * γSum) / γSum) ^ 2 * (8 * lam ^ 2 * L ^ 2 * H_sq t) by ring]

private lemma fedSpeedLyapunov_ge_lower [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hbdd : HB) (hlow : ∀ x, F_star ≤ FObj x)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK_pos : 0 < K) (t : ℕ) :
    F_star ≤ fedSpeedLyapunov μ F_loc η_l lam α K x0 L g1 g2 t := by
  rw [fedSpeedLyapunov_def]; have hγ_pos := proxWeightSum_pos hη hlam hle hK_pos
  have hF : F_star ≤ ∫ ω, FObj (zIt t ω) ∂μ := by
    simpa using integral_mono (integrable_const F_star)
      (hsmooth.integrable_finiteSumObj_comp (memLp_stochZSeq hbdd t)) fun ω ↦ hlow (zIt t ω)
  linarith [mul_nonneg (div_nonneg (by positivity : 0 ≤ 5 * lam ^ 3 * L ^ 2) hγ_pos.le)
    (avgProxControlNormSq_nonneg μ η_l lam α K x0 g1 g2 t), mul_nonneg (by positivity :
    0 ≤ 128 * lam ^ 3 * L ^ 2) (controllerDriftSq_nonneg μ η_l lam α K x0 g1 g2 F_loc t)]

private lemma sum_Ico_sub {a b : ℕ} (hab : a ≤ b) (V : ℕ → ℝ) :
    ∑ t ∈ Finset.Ico a b, (V t - V (t + 1)) = V a - V b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b h' ih => rw [Finset.sum_Ico_succ_top h', ih]; ring

private lemma lyapunov_Ico_sum_le [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hhetero : HasBoundedHeterogeneity σ_g F_loc)
    (hbdd : HB) (hlow : ∀ x, F_star ≤ FObj x) (hm : 0 < m) (hη : 0 < η_l) (hlam : 0 < lam)
    (hle : η_l ≤ lam) (hK : lam / η_l ≤ (K : ℝ)) (hstep : lam * L ≤ 1 / 64)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 12) {a b : ℕ} (hab : a ≤ b) :
    lam * repairedKappa α ρ L * ∑ t ∈ Finset.Ico a b, ∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ ≤
      fedSpeedLyapunov μ F_loc η_l lam α K x0 L g1 g2 a - F_star + ((b : ℝ) - a) *
        (340 * L * η_l * lam * σ_l ^ 2 +
          lam * α ^ 2 * L ^ 2 * ρ ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2)) := by
  let V := fedSpeedLyapunov μ F_loc η_l lam α K x0 L g1 g2
  have hs := Finset.sum_le_sum fun t (_ : t ∈ Finset.Ico a b) ↦ (by
    linarith [fedSpeedLyapunov_succ_le hsmooth hhetero hbdd hm hη hlam hle hK hstep hα0 hα1 hρ t] :
    lam * repairedKappa α ρ L * ∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ ≤ (V t - V (t + 1)) +
      (340 * L * η_l * lam * σ_l ^ 2 + lam * α ^ 2 * L ^ 2 * ρ ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2)))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
    Nat.cast_sub hab, sum_Ico_sub hab V] at hs
  linarith [fedSpeedLyapunov_ge_lower hsmooth hbdd hlow hη hlam hle
    (Nat.cast_pos.1 (lt_of_lt_of_le (div_pos hlam hη) hK)) b]

/-- Full-trajectory expected gradient stationarity bound over rounds `t ∈ Finset.range T`
starting directly from initialization `x0`. -/
theorem fedSpeed_stationarity_rate_range [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hhetero : HasBoundedHeterogeneity σ_g F_loc)
    (hbdd : HB) (hlow : ∀ x, F_star ≤ FObj x) (hm : 0 < m)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : lam / η_l ≤ (K : ℝ))
    (hstep : lam * L ≤ 1 / 64) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 12) {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ ≤
      (FObj x0 - F_star) / (lam * repairedKappa α ρ L * (T : ℝ)) +
      128 * lam ^ 2 * L ^ 2 / (repairedKappa α ρ L * (T : ℝ)) *
        ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (F_loc i) x0‖ ^ 2) +
      (340 * L * η_l * σ_l ^ 2 + α ^ 2 * L ^ 2 * ρ ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2)) /
        repairedKappa α ρ L := by
  have hκ_pos : 0 < repairedKappa α ρ L := by linarith [one_sixth_le_repairedKappa hρ]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hsum := lyapunov_Ico_sum_le hsmooth hhetero hbdd hlow hm hη hlam hle hK hstep hα0 hα1 hρ
    (Nat.zero_le T)
  rw [Nat.Ico_zero_eq_range, Nat.cast_zero, sub_zero, fedSpeedLyapunov_def, stochZSeq_zero,
    integral_const, probReal_univ, one_smul, avgProxControlNormSq_zero,
    controllerDriftSq_zero] at hsum
  exact ((div_le_div_of_nonneg_right hsum
    (by positivity : 0 ≤ lam * repairedKappa α ρ L * (T : ℝ))).trans_eq
    (by field_simp [hlam.ne', hκ_pos.ne', hT_pos.ne']; ring)).trans_eq'
    (by field_simp [hlam.ne', hκ_pos.ne', hT_pos.ne'])

/-- Expected gradient stationarity bound over rounds `t ∈ Finset.Ico 1 T` expressed in terms of the
round-`1` objective value `F(z^1)` and initial prox-correction variables `ĝ_i^0`. -/
theorem fedSpeed_stationarity_rate [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hhetero : HasBoundedHeterogeneity σ_g F_loc)
    (hbdd : HB) (hlow : ∀ x, F_star ≤ FObj x) (hm : 0 < m)
    (hη : 0 < η_l) (hlam : 0 < lam) (hle : η_l ≤ lam) (hK : lam / η_l ≤ (K : ℝ))
    (hstep : lam * L ≤ 1 / 64) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hρ : α ^ 2 * L ^ 2 * ρ ^ 2 ≤ 1 / 12) {T : ℕ} (hT : 1 ≤ T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico 1 T, ∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ ≤
      2 * (∫ ω, FObj (zIt 1 ω) ∂μ - F_star) / (lam * repairedKappa α ρ L * (T : ℝ)) +
      256 * lam ^ 2 * L ^ 2 / (repairedKappa α ρ L * (T : ℝ)) *
        ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gHat 1 i ω‖ ^ 2 ∂μ) +
      10 * lam ^ 2 * L ^ 2 / (repairedKappa α ρ L * (T : ℝ)) * H_sq 1 +
      512 * lam ^ 2 * L ^ 2 * σ_g ^ 2 / (repairedKappa α ρ L * (T : ℝ)) +
      (340 * L * η_l * σ_l ^ 2 + α ^ 2 * L ^ 2 * ρ ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2)) /
        repairedKappa α ρ L := by
  have hκ_pos : 0 < repairedKappa α ρ L := by linarith [one_sixth_le_repairedKappa hρ]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT; have hL := hsmooth.nonneg
  have hZ1 := memLp_stochZSeq hbdd 1; have hF1 := hsmooth.integrable_finiteSumObj_comp hZ1
  have hsum := lyapunov_Ico_sum_le hsmooth hhetero hbdd hlow hm hη hlam hle hK hstep hα0 hα1 hρ hT
  rw [Nat.cast_one, fedSpeedLyapunov_def] at hsum
  have havg := finAvg_le_finAvg fun i : Fin m ↦ integral_le_lin3 (a1 := 2) (a2 := 4) (a3 := 4)
    (integrable_sub_norm_sq (memLp_stochProxControl hbdd 1 i) (hsmooth.memLp_gradient_comp i hZ1))
    (memLp_norm_sq (memLp_stochProxControl hbdd 1 i)) (integrable_sub_norm_sq
      (hsmooth.memLp_gradient_comp i hZ1) (hsmooth.memLp_gradient_finiteSumObj_comp hZ1))
    (memLp_norm_sq (hsmooth.memLp_gradient_finiteSumObj_comp hZ1)) fun ω ↦ by
      have h1 := norm_add_sq_le_two_mul (gHat 1 i ω) (-gradient (F_loc i) (zIt 1 ω))
      have h2 := norm_add_sq_le_two_mul
        (gradient (F_loc i) (zIt 1 ω) - gradient FObj (zIt 1 ω)) (gradient FObj (zIt 1 ω))
      rw [← sub_eq_add_neg, norm_neg] at h1; rw [sub_add_cancel] at h2; linarith
  simp only [Finset.sum_add_distrib, mul_add, finAvg_const hm] at havg
  simp only [← Finset.mul_sum, mul_left_comm (m : ℝ)⁻¹, ← controllerDriftSq_def] at havg
  have hself := (integral_mono (memLp_norm_sq (hsmooth.memLp_gradient_finiteSumObj_comp hZ1))
    ((hF1.sub (integrable_const F_star)).const_mul (2 * L)) fun ω ↦
      PaperLib.Optimization.HasLipschitzGrad.norm_grad_sq_le_two_mul_sub
        hsmooth.hasLipschitzGrad_finiteSumObj hlow (zIt 1 ω)).trans_eq
    (by rw [integral_const_mul, integral_sub' hF1 (integrable_const F_star), integral_const,
      probReal_univ, one_smul])
  have hD1_le : D_sq 1 ≤ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m, ∫ ω, ‖gHat 1 i ω‖ ^ 2 ∂μ) +
      4 * σ_g ^ 2 + 8 * L * (∫ ω, FObj (zIt 1 ω) ∂μ - F_star) := by
    linarith [avg_het_integral_le hsmooth hhetero hZ1]
  have hF1_gap : 0 ≤ ∫ ω, FObj (zIt 1 ω) ∂μ - F_star := sub_nonneg.2 (by
    simpa using integral_mono (integrable_const F_star) hF1 fun ω ↦ hlow (zIt 1 ω))
  have h1024 : 128 * lam ^ 3 * L ^ 2 * (8 * L) ≤ 1 := by
    have h0 := pow_le_pow_left₀ (mul_nonneg hlam.le hL) hstep 3; rw [mul_pow] at h0; linarith
  have hH1 : (5 * lam ^ 3 * L ^ 2 / γSum) * H_sq 1 ≤ 10 * lam ^ 3 * L ^ 2 * H_sq 1 := by
    have hH1_nn := avgProxControlNormSq_nonneg μ η_l lam α K x0 g1 g2 1
    rw [div_eq_mul_inv, mul_right_comm]
    nlinarith [mul_le_mul_of_nonneg_left (inv_proxWeightSum_lt_two hη hlam hle hK).le
      (by positivity : 0 ≤ 5 * lam ^ 3 * L ^ 2 * H_sq 1)]
  have hD_sc := mul_le_mul_of_nonneg_left hD1_le (by positivity : 0 ≤ 128 * lam ^ 3 * L ^ 2)
  have hF_sc := mul_le_mul_of_nonneg_right h1024 hF1_gap
  have h_sub := mul_le_mul_of_nonneg_right (by linarith : ((T : ℝ) - 1) ≤ (T : ℝ))
    (by positivity : 0 ≤ 340 * L * η_l * lam * σ_l ^ 2 +
      lam * α ^ 2 * L ^ 2 * ρ ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2))
  exact ((div_le_div_of_nonneg_right (by linarith : lam * repairedKappa α ρ L *
      ∑ t ∈ Finset.Ico 1 T, ∫ ω, ‖gradient FObj (zIt t ω)‖ ^ 2 ∂μ ≤
      2 * (∫ ω, FObj (zIt 1 ω) ∂μ - F_star) + 256 * lam ^ 3 * L ^ 2 * ((m : ℝ)⁻¹ *
        ∑ i : Fin m, ∫ ω, ‖gHat 1 i ω‖ ^ 2 ∂μ) + 10 * lam ^ 3 * L ^ 2 * H_sq 1 +
      512 * lam ^ 3 * L ^ 2 * σ_g ^ 2 + (T : ℝ) * (340 * L * η_l * lam * σ_l ^ 2 +
        lam * α ^ 2 * L ^ 2 * ρ ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2)))
    (by positivity : 0 ≤ lam * repairedKappa α ρ L * (T : ℝ))).trans_eq'
    (by field_simp [hlam.ne', hκ_pos.ne', hT_pos.ne'])).trans_eq
    (by field_simp [hlam.ne', hκ_pos.ne', hT_pos.ne'])

/-- Asymptotic `O(1 / T)` convergence rate over `Finset.range T`: choosing `lam = (64 * max L 1)⁻¹`,
`K = T`, `η_l = lam / T`, and `ρ = ρ0 / √T` yields an explicit `fedSpeedFastConstant / T` bound
with numerator completely independent of `T` and `K`. -/
theorem fedSpeed_fast_rate_inv_T [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hhetero : HasBoundedHeterogeneity σ_g F_loc)
    (hlow : ∀ x, F_star ≤ FObj x) (hm : 0 < m) {T : ℕ} (hT : 0 < T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {ρ0 : ℝ} (hT_rho : 12 * α ^ 2 * L ^ 2 * ρ0 ^ 2 ≤ (T : ℝ))
    (hbdd : HasBoundedStochasticGrad ℱ μ F_loc ((64 * max L 1)⁻¹ / (T : ℝ))
      (64 * max L 1)⁻¹ α (ρ0 / Real.sqrt (T : ℝ)) T x0 σ_l g1 g2) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient FObj
      (stochZSeq ((64 * max L 1)⁻¹ / (T : ℝ)) (64 * max L 1)⁻¹ α T x0 g1 g2 t ω)‖ ^ 2 ∂μ ≤
      fedSpeedFastConstant F_loc x0 F_star L α ρ0 σ_g σ_l / (T : ℝ) := by
  let lam0 : ℝ := (64 * max L 1)⁻¹; let η0 : ℝ := lam0 / (T : ℝ); let ρT : ℝ := ρ0 / Real.sqrt T
  have hL := hsmooth.nonneg; have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hmax_pos : 0 < max L 1 := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hlam_pos : 0 < lam0 := inv_pos.2 (mul_pos (by norm_num) hmax_pos)
  have hK : lam0 / η0 ≤ (T : ℝ) := by
    dsimp only [η0]; rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ hlam_pos.ne']
  have hstep : lam0 * L ≤ 1 / 64 := (mul_le_mul_of_nonneg_left (le_max_left L 1)
    hlam_pos.le).trans_eq (by dsimp only [lam0]; field_simp [hmax_pos.ne'])
  have hρ_sq : ρT ^ 2 = ρ0 ^ 2 / (T : ℝ) := by dsimp only [ρT]; rw [div_pow, Real.sq_sqrt hT_pos.le]
  have hρ : α ^ 2 * L ^ 2 * ρT ^ 2 ≤ 1 / 12 := by
    rw [hρ_sq, mul_div_assoc', div_le_iff₀ hT_pos]; linarith
  have hrate := fedSpeed_stationarity_rate_range hsmooth hhetero hbdd hlow hm
    (div_pos hlam_pos hT_pos) hlam_pos (div_le_self hlam_pos.le (Nat.one_le_cast.2 hT)) hK hstep
    hα0 hα1 hρ hT
  have hκ_inv : (repairedKappa α ρT L)⁻¹ ≤ 6 :=
    (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 6) (one_sixth_le_repairedKappa hρ)).trans_eq
      (by norm_num)
  have hκ_div : ∀ a : ℝ, 0 ≤ a → a / repairedKappa α ρT L ≤ 6 * a := fun a ha ↦
    (div_eq_mul_inv a _).symm ▸ (mul_le_mul_of_nonneg_left hκ_inv ha).trans_eq (mul_comm _ 6)
  have ht1 : (FObj x0 - F_star) / (lam0 * repairedKappa α ρT L * (T : ℝ)) ≤
      384 * max L 1 * (FObj x0 - F_star) / (T : ℝ) :=
    ((hκ_div ((FObj x0 - F_star) / (lam0 * T)) (div_nonneg (sub_nonneg.2 (hlow x0))
      (by positivity))).trans_eq
      (by dsimp only [lam0]; field_simp [hmax_pos.ne', hT_pos.ne']; ring)).trans_eq' (by ring)
  have hg0 : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (F_loc i) x0‖ ^ 2 :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq : 128 * lam0 ^ 2 * L ^ 2 ≤ 1 / 32 := by nlinarith [mul_nonneg hlam_pos.le hL]
  have ht2 : 128 * lam0 ^ 2 * L ^ 2 / (repairedKappa α ρT L * (T : ℝ)) *
      ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (F_loc i) x0‖ ^ 2) ≤
      (3 / 16 : ℝ) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (F_loc i) x0‖ ^ 2) / (T : ℝ) :=
    (((hκ_div (128 * lam0 ^ 2 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
      ‖gradient (F_loc i) x0‖ ^ 2) / T) (by positivity)).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hg0) hT_pos.le)
      (by norm_num))).trans_eq (by ring)).trans_eq' (by ring)
  have ht3 : 340 * L * η0 * σ_l ^ 2 / repairedKappa α ρT L ≤ (255 / 8 : ℝ) * σ_l ^ 2 / T :=
    ((hκ_div (340 * L * η0 * σ_l ^ 2) (by dsimp only [η0]; positivity)).trans
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (by linarith : 340 * (lam0 * L) ≤
        85 / 16) (div_nonneg (sq_nonneg σ_l) hT_pos.le)).trans_eq' (by dsimp only [η0]; ring))
      (by norm_num))).trans_eq (by ring)
  have ht4 : α ^ 2 * L ^ 2 * ρT ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2) / repairedKappa α ρT L ≤
      6 * α ^ 2 * L ^ 2 * ρ0 ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2) / T :=
    (hκ_div (α ^ 2 * L ^ 2 * ρT ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2))
      (by positivity)).trans_eq (by rw [hρ_sq]; ring)
  rw [fedSpeedFastConstant_def]; simp only [add_div] at hrate ⊢; linarith

/-- Asymptotic `O(1 / T)` convergence rate over `Finset.Ico 1 T` matching the round-`1` to
round-`(T - 1)` summation range under the same hyperparameter scaling. -/
theorem fedSpeed_fast_rate_inv_T_Ico [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hhetero : HasBoundedHeterogeneity σ_g F_loc)
    (hlow : ∀ x, F_star ≤ FObj x) (hm : 0 < m) {T : ℕ} (hT : 0 < T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {ρ0 : ℝ} (hT_rho : 12 * α ^ 2 * L ^ 2 * ρ0 ^ 2 ≤ (T : ℝ))
    (hbdd : HasBoundedStochasticGrad ℱ μ F_loc ((64 * max L 1)⁻¹ / (T : ℝ))
      (64 * max L 1)⁻¹ α (ρ0 / Real.sqrt (T : ℝ)) T x0 σ_l g1 g2) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico 1 T, ∫ ω, ‖gradient FObj
      (stochZSeq ((64 * max L 1)⁻¹ / (T : ℝ)) (64 * max L 1)⁻¹ α T x0 g1 g2 t ω)‖ ^ 2 ∂μ ≤
      fedSpeedFastConstant F_loc x0 F_star L α ρ0 σ_g σ_l / (T : ℝ) :=
  (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ ht ↦ Finset.mem_range.2 (Finset.mem_Ico.1 ht).2)
    (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
    (inv_nonneg.2 (Nat.cast_nonneg T))).trans
    (fedSpeed_fast_rate_inv_T hsmooth hhetero hlow hm hT hα0 hα1 hT_rho hbdd)

/-- General-interval `O(1 / T)` convergence rate over `Finset.range T` for arbitrary positive
local interval `K : ℕ` and local step size `η_l : ℝ` satisfying `lam0 / K ≤ η_l` and
`η_l ≤ lam0 / T` with `lam0 = (64 * max L 1)⁻¹` and `ρ = ρ0 / √T`. -/
theorem fedSpeed_fast_rate_of_interval [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hhetero : HasBoundedHeterogeneity σ_g F_loc)
    (hlow : ∀ x, F_star ≤ FObj x) (hm : 0 < m) {T : ℕ} (hT : 0 < T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {ρ0 : ℝ} (hT_rho : 12 * α ^ 2 * L ^ 2 * ρ0 ^ 2 ≤ (T : ℝ))
    {K : ℕ} (hK : 0 < K) {η_l : ℝ} (hη_low : (64 * max L 1)⁻¹ / (K : ℝ) ≤ η_l)
    (hη_high : η_l ≤ (64 * max L 1)⁻¹ / (T : ℝ))
    (hbdd : HasBoundedStochasticGrad ℱ μ F_loc η_l (64 * max L 1)⁻¹ α (ρ0 / Real.sqrt (T : ℝ)) K x0
      σ_l g1 g2) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖gradient FObj
      (stochZSeq η_l (64 * max L 1)⁻¹ α K x0 g1 g2 t ω)‖ ^ 2 ∂μ ≤
      fedSpeedFastConstant F_loc x0 F_star L α ρ0 σ_g σ_l / (T : ℝ) := by
  let lam0 : ℝ := (64 * max L 1)⁻¹; let ρT : ℝ := ρ0 / Real.sqrt T
  have hL := hsmooth.nonneg; have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 hT
  have hK_Rpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hmax_pos : 0 < max L 1 := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
  have hlam_pos : 0 < lam0 := inv_pos.2 (mul_pos (by norm_num) hmax_pos)
  have hη_pos : 0 < η_l := lt_of_lt_of_le (div_pos hlam_pos hK_Rpos) hη_low
  have hη_le_lam : η_l ≤ lam0 := hη_high.trans (div_le_self hlam_pos.le (Nat.one_le_cast.2 hT))
  have hK_le : lam0 / η_l ≤ (K : ℝ) := (div_le_iff₀ hη_pos).2
    (((div_le_iff₀ hK_Rpos).1 hη_low).trans (mul_comm _ _).le)
  have hstep : lam0 * L ≤ 1 / 64 := (mul_le_mul_of_nonneg_left (le_max_left L 1)
    hlam_pos.le).trans_eq (by dsimp only [lam0]; field_simp [hmax_pos.ne'])
  have hρ_sq : ρT ^ 2 = ρ0 ^ 2 / (T : ℝ) := by dsimp only [ρT]; rw [div_pow, Real.sq_sqrt hT_pos.le]
  have hρ : α ^ 2 * L ^ 2 * ρT ^ 2 ≤ 1 / 12 := by
    rw [hρ_sq, mul_div_assoc', div_le_iff₀ hT_pos]; linarith
  have hrate := fedSpeed_stationarity_rate_range hsmooth hhetero hbdd hlow hm
    hη_pos hlam_pos hη_le_lam hK_le hstep hα0 hα1 hρ hT
  have hκ_inv : (repairedKappa α ρT L)⁻¹ ≤ 6 :=
    (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 6) (one_sixth_le_repairedKappa hρ)).trans_eq
      (by norm_num)
  have hκ_div : ∀ a : ℝ, 0 ≤ a → a / repairedKappa α ρT L ≤ 6 * a := fun a ha ↦
    (div_eq_mul_inv a _).symm ▸ (mul_le_mul_of_nonneg_left hκ_inv ha).trans_eq (mul_comm _ 6)
  have ht1 : (FObj x0 - F_star) / (lam0 * repairedKappa α ρT L * (T : ℝ)) ≤
      384 * max L 1 * (FObj x0 - F_star) / (T : ℝ) :=
    ((hκ_div ((FObj x0 - F_star) / (lam0 * T)) (div_nonneg (sub_nonneg.2 (hlow x0))
      (by positivity))).trans_eq
      (by dsimp only [lam0]; field_simp [hmax_pos.ne', hT_pos.ne']; ring)).trans_eq' (by ring)
  have hg0 : 0 ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (F_loc i) x0‖ ^ 2 :=
    mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq : 128 * lam0 ^ 2 * L ^ 2 ≤ 1 / 32 := by nlinarith [mul_nonneg hlam_pos.le hL]
  have ht2 : 128 * lam0 ^ 2 * L ^ 2 / (repairedKappa α ρT L * (T : ℝ)) *
      ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (F_loc i) x0‖ ^ 2) ≤
      (3 / 16 : ℝ) * ((m : ℝ)⁻¹ * ∑ i : Fin m, ‖gradient (F_loc i) x0‖ ^ 2) / (T : ℝ) :=
    (((hκ_div (128 * lam0 ^ 2 * L ^ 2 * ((m : ℝ)⁻¹ * ∑ i : Fin m,
      ‖gradient (F_loc i) x0‖ ^ 2) / T) (by positivity)).trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hg0) hT_pos.le)
      (by norm_num))).trans_eq (by ring)).trans_eq' (by ring)
  have ht3 : 340 * L * η_l * σ_l ^ 2 / repairedKappa α ρT L ≤ (255 / 8 : ℝ) * σ_l ^ 2 / T := by
    have hη_mul : 340 * L * η_l * σ_l ^ 2 ≤ 340 * L * (lam0 / (T : ℝ)) * σ_l ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_high (by positivity))
        (sq_nonneg σ_l)
    exact ((hκ_div (340 * L * η_l * σ_l ^ 2) (by positivity)).trans
      ((mul_le_mul_of_nonneg_left hη_mul (by norm_num)).trans
      (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right (by linarith : 340 * (lam0 * L) ≤
        85 / 16) (div_nonneg (sq_nonneg σ_l) hT_pos.le)).trans_eq' (by ring))
      (by norm_num)))).trans_eq (by ring)
  have ht4 : α ^ 2 * L ^ 2 * ρT ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2) / repairedKappa α ρT L ≤
      6 * α ^ 2 * L ^ 2 * ρ0 ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2) / T :=
    (hκ_div (α ^ 2 * L ^ 2 * ρT ^ 2 * (4 * σ_g ^ 2 + 2 * σ_l ^ 2))
      (by positivity)).trans_eq (by rw [hρ_sq]; ring)
  rw [fedSpeedFastConstant_def]; simp only [add_div] at hrate ⊢; linarith

/-- General-interval `O(1 / T)` convergence rate over `Finset.Ico 1 T` for arbitrary positive
local interval `K : ℕ` and local step size `η_l : ℝ` satisfying `lam0 / K ≤ η_l` and
`η_l ≤ lam0 / T`. -/
theorem fedSpeed_fast_rate_of_interval_Ico [IsProbabilityMeasure μ]
    (hsmooth : IsSmoothClientFamily L F_loc) (hhetero : HasBoundedHeterogeneity σ_g F_loc)
    (hlow : ∀ x, F_star ≤ FObj x) (hm : 0 < m) {T : ℕ} (hT : 0 < T) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {ρ0 : ℝ} (hT_rho : 12 * α ^ 2 * L ^ 2 * ρ0 ^ 2 ≤ (T : ℝ))
    {K : ℕ} (hK : 0 < K) {η_l : ℝ} (hη_low : (64 * max L 1)⁻¹ / (K : ℝ) ≤ η_l)
    (hη_high : η_l ≤ (64 * max L 1)⁻¹ / (T : ℝ))
    (hbdd : HasBoundedStochasticGrad ℱ μ F_loc η_l (64 * max L 1)⁻¹ α (ρ0 / Real.sqrt (T : ℝ)) K x0
      σ_l g1 g2) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.Ico 1 T, ∫ ω, ‖gradient FObj
      (stochZSeq η_l (64 * max L 1)⁻¹ α K x0 g1 g2 t ω)‖ ^ 2 ∂μ ≤
      fedSpeedFastConstant F_loc x0 F_star L α ρ0 σ_g σ_l / (T : ℝ) :=
  (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ ht ↦ Finset.mem_range.2 (Finset.mem_Ico.1 ht).2)
    (fun _ _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))
    (inv_nonneg.2 (Nat.cast_nonneg T))).trans
    (fedSpeed_fast_rate_of_interval hsmooth hhetero hlow hm hT hα0 hα1 hT_rho hK hη_low
      hη_high hbdd)

end LyapunovProps

end LyapunovAndRates

end Papers.arxiv_2302_10429
