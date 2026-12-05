module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Remond-Tiedrez, Leslie M. Smith,
   Samuel N. Stechmann, "A nonlinear elliptic PDE from atmospheric science: well-posedness and
   regularity at cloud edge", arXiv:2301.07611v2, https://arxiv.org/abs/2301.07611, DOI:
   https://doi.org/10.1007/s00021-024-00865-4. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07611.Defs
public import Papers.arxiv_2301_07611.Energy
public import Papers.arxiv_2301_07611.FiniteDiff
public import Papers.arxiv_2301_07611.SmoothingEnergy
public import Papers.arxiv_2301_07611.SmoothingMollifier
public import Papers.arxiv_2301_07611.WellPosedness

import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.Analysis.Fourier.Torus.Decay

/-!
# Formalization Note #4 Counterexamples and Convergence of Regularized Minimizers

Formalizes the remainder of Section 6 (`sec:smoothing`, lines 1526–1614) of
`JMFM_resubmission.tex` (`arXiv:2301.07611v2`) under standard Lean
axioms, building on `SmoothingMollifier` and `SmoothingEnergy`:

 * 1. **Formalization Note #4 counterexamples**:
 *    `errata_regEnergy_gateaux_sign_counterexample` (`JMFM_resubmission.tex:1451–1455` sign error
 *    on $\frac{1}{2}\min_\varepsilon$) and `errata_regHeavisides_counterexample`
 *    (`JMFM_resubmission.tex:1462–1467` cutoff $M - \partial_3 p \le \varepsilon$ vs
 *    $-\varepsilon$, both pointwise and in the $\mathbb{T}^3$ weak form).
 * 2. **Full reversibility equivalence (`thm:reversibility`, `JMFM_resubmission.tex:1526–1541`)**:
 *    `thm_reversibility` connecting `IsAdmissibleSmoothMin F` via $\varphi := -F''$ and
 *    $F_\varepsilon(x) = \varepsilon F(x / \varepsilon)$ directly to `regEnergy`,
 *    `HasDerivAt`/`regEnergyDeriv = 0`, and the regularized Heaviside weak equation.
 * 3. **Convergence of derivatives and minimizers**:
 *    `lemma_grad_reg_epsilon_close_true_grad` (`lemma:grad_reg_epsilon_close_true_grad`) and
 *    `thm_min_of_reg_en_conv_to_true_min` (`thm:min_of_reg_en_conv_to_true_min`).
 -/

public section
noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2301_07611

/-! ### 1. Formalization Note #4 Counterexamples -/

private lemma exists_zeroMeanH1Dot_partialDeriv_two_ne_zero :
    ∃ ψ : ZeroMeanH1Dot, PeriodicSobolev.toL2 (partialDeriv 2 ψ.toH1) ≠ 0 := by
  let e3 : Fin 3 → ℤ := fun i ↦ if i = 2 then 1 else 0
  have he3_ne0 : e3 ≠ 0 := fun h ↦ by have := congrFun h 2; simp [e3] at this
  let c : (Fin 3 → ℤ) → ℝ := fun k ↦ if k = e3 ∨ k = -e3 then 1 else 0
  have hc_even : ∀ k, c (-k) = c k := fun k ↦ by
    by_cases h1 : k = e3 <;> by_cases h2 : k = -e3 <;> simp [c, h1, h2, neg_eq_iff_eq_neg]
  have hs_odd : ∀ k : Fin 3 → ℤ, (0 : ℝ) = -(0 : ℝ) := fun _ ↦ by simp
  have hsum_p : Summable fun k : Fin 3 → ℤ ↦
      (1 + periodicFreqSq (2 * Real.pi) k) ^ 1 * (c k ^ 2 + (0 : ℝ) ^ 2) :=
    summable_of_ne_finset_zero (s := {e3, -e3}) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [c, hk.1, hk.2]
  let ψH1 : H1Torus := PeriodicSobolev.ofRealFourierCoeffs c (fun _ ↦ 0) hc_even hs_odd hsum_p
  have hcoeff (k) := PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs (d := 3) (L := 2 * Real.pi)
    (m := 1) c (fun _ ↦ 0) hc_even hs_odd hsum_p k
  let ψ : ZeroMeanH1Dot := ⟨ψH1, by
    rw [PeriodicSobolev.toL2_apply, isPeriodicZeroMean_iff, hcoeff 0]
    simp [c, he3_ne0.symm, (neg_ne_zero.2 he3_ne0).symm]⟩
  refine ⟨ψ, fun h0 ↦ ?_⟩
  have hs := congrArg (fun w : L2Torus ↦ torusSinCoeff w e3) h0
  rw [torusSinCoeff_zero_periodic Real.two_pi_pos] at hs
  have hsin : torusSinCoeff (PeriodicSobolev.toL2 (partialDeriv 2 ψ.toH1)) e3 = 1 := by
    rw [PeriodicSobolev.toL2_apply, torusSinCoeff_partialDeriv, hcoeff e3]; simp [c, e3]
  linarith

private lemma aesm_clamp_mul (g : L2Torus) (c : ℝ) :
    AEStronglyMeasurable (fun x : T3 ↦ c * min 1 (max 0 (g x)) * g x) torusMeasure :=
  (by fun_prop : Continuous fun t : ℝ ↦ c * min 1 (max 0 t) * t).comp_aestronglyMeasurable
    (Lp.memLp g).aestronglyMeasurable

private lemma integral_clamp_mul_pos {g : L2Torus} (hg_ne : g ≠ 0)
    (hg_mean : ∫ x : T3, g x ∂torusMeasure = 0) {c : ℝ} (hc : 0 < c) :
    0 < ∫ x : T3, c * min 1 (max 0 (g x)) * g x ∂torusMeasure := by
  let f : T3 → ℝ := fun x ↦ c * min 1 (max 0 (g x)) * g x
  have hf_meas : AEStronglyMeasurable f torusMeasure := aesm_clamp_mul g c
  have hf_bd : ∀ᵐ x ∂torusMeasure, ‖f x‖ ≤ c * |g x| := Eventually.of_forall fun x ↦ by
    have h0 : 0 ≤ min 1 (max 0 (g x)) := le_min zero_le_one (le_max_left _ _)
    have h1 : min 1 (max 0 (g x)) ≤ 1 := min_le_left _ _
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg h0]
    calc c * min 1 (max 0 (g x)) * |g x| ≤ c * 1 * |g x| := by gcongr
      _ = c * |g x| := by ring
  have hf_int : Integrable f torusMeasure :=
    ((((Lp.memLp g).integrable one_le_two).norm).const_mul c).mono' hf_meas hf_bd
  have hf_nn : ∀ x : T3, 0 ≤ f x := fun x ↦ by
    dsimp only [f]
    by_cases hpos : 0 < g x
    · have h0 : 0 ≤ min 1 (max 0 (g x)) := le_min zero_le_one (le_max_left _ _)
      exact mul_nonneg (mul_nonneg hc.le h0) hpos.le
    · rw [max_eq_left (not_lt.1 hpos), min_eq_right zero_le_one, mul_zero, zero_mul]
  refine lt_of_le_of_ne (integral_nonneg hf_nn) fun h0 ↦ hg_ne ?_
  have hf_ae0 : ∀ᵐ x ∂torusMeasure, f x = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf_nn) hf_int).1 h0.symm
  have hg_le0 : ∀ᵐ x ∂torusMeasure, g x ≤ 0 := hf_ae0.mono fun x hx ↦ by
    by_contra hgt; have hgx : 0 < g x := lt_of_not_ge hgt
    have hmin : 0 < min 1 (max 0 (g x)) := lt_min zero_lt_one (lt_max_of_lt_right hgx)
    have hpos : 0 < f x := mul_pos (mul_pos hc hmin) hgx
    linarith
  have hg_ae0 : ∀ᵐ x ∂torusMeasure, g x = 0 :=
    ((integral_eq_zero_iff_of_nonneg_ae (hg_le0.mono fun _ h ↦ neg_nonneg.2 h)
      ((Lp.memLp g).integrable one_le_two).neg).1
      (by rw [integral_neg, hg_mean, neg_zero])).mono fun _ h ↦ neg_eq_zero.1 h
  exact Lp.ext <| by
    filter_upwards [hg_ae0, Lp.coeFn_zero ℝ 2 torusMeasure] with x hx hz
    rw [hx, hz, Pi.zero_apply]

/-- **Formalization Note #4a counterexample**: the sign before $\frac{1}{2}\min_\varepsilon$ in
\eqref{eq:reg_Gateaux_deriv} (`JMFM_resubmission.tex:1451–1455`) must be `+`, not `-`. -/
theorem errata_regEnergy_gateaux_sign_counterexample :
    ∃ (φ : ℝ → ℝ) (_hφ : IsCenteredMollifier φ) (M : L2Torus) (PV_e : HMinus1)
      (p ψ : ZeroMeanH1Dot) (L_true L_paper : ℝ),
      HasDerivAt (fun t : ℝ ↦ regEnergy φ 1 M PV_e (p + t • ψ)) L_true 0 ∧
      L_paper =
        (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 ψ.toH1 x⟫_ℝ ∂torusMeasure) -
          (1 / 2 : ℝ) * ∫ x : T3, minEps φ 1 (M x - (partialDeriv 2 p.toH1).val x) *
            (partialDeriv 2 ψ.toH1).val x ∂torusMeasure + PV_e ψ ∧
      L_true < 0 ∧ 0 < L_paper := by
  obtain ⟨φ, hφ⟩ := exists_centeredMollifier
  have hstd := ((isCenteredMollifier_iff φ).1 hφ).1
  obtain ⟨ψ, hψ_ne⟩ := exists_zeroMeanH1Dot_partialDeriv_two_ne_zero
  let gLp : L2Torus := PeriodicSobolev.toL2 (partialDeriv 2 ψ.toH1)
  have hM_mem : MemLp (fun x : T3 ↦ -1 - min 1 (max 0 (gLp x))) 2 torusMeasure := by
    refine MemLp.of_le_mul (c := 1) (memLp_const (2 : ℝ)) ?_ (Eventually.of_forall fun x ↦ ?_)
    · exact (by fun_prop : Continuous fun t : ℝ ↦ -1 - min 1 (max 0 t)).comp_aestronglyMeasurable
        (Lp.memLp gLp).aestronglyMeasurable
    · have h0 : 0 ≤ min 1 (max 0 (gLp x)) := le_min zero_le_one (le_max_left _ _)
      have h1 : min 1 (max 0 (gLp x)) ≤ 1 := min_le_left _ _
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_le]
      constructor <;> linarith
  let M : L2Torus := hM_mem.toLp _
  have hM_ae : ∀ᵐ x ∂torusMeasure, M x = -1 - min 1 (max 0 (gLp x)) := hM_mem.coeFn_toLp
  have hg_mean : ∫ x : T3, gLp x ∂torusMeasure = 0 := by
    have hzm := isPeriodicZeroMean_partialDeriv 2 ψ.toH1
    rw [isPeriodicZeroMean_def, periodicMean_eq_inv_mul_integral Real.two_pi_pos] at hzm
    exact (mul_eq_zero.mp hzm).resolve_left (inv_ne_zero (pow_ne_zero 3 Real.two_pi_pos.ne'))
  have hclamp_pos : 0 < ∫ x : T3, 1 * min 1 (max 0 (gLp x)) * gLp x ∂torusMeasure :=
    integral_clamp_mul_pos hψ_ne hg_mean zero_lt_one
  have hM_int_neg : ∫ x : T3, minEps φ 1 (M x - (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x) *
      (partialDeriv 2 ψ.toH1).val x ∂torusMeasure < 0 := by
    have hp0 : ∀ᵐ x ∂torusMeasure, (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x = 0 := by
      rw [ZeroMeanH1Dot.toH1_zero, map_zero, PeriodicSobolev.val_zero]
      exact Lp.coeFn_zero ℝ 2 torusMeasure
    have heq : ∫ x : T3, minEps φ 1 (M x - (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x) *
          (partialDeriv 2 ψ.toH1).val x ∂torusMeasure =
        ∫ x : T3, (-1 - min 1 (max 0 (gLp x))) * gLp x ∂torusMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hM_ae, hp0] with x hxM hxp
      have hMx_le : M x ≤ -1 := by
        rw [hxM]; linarith [le_min zero_le_one (le_max_left (0 : ℝ) (gLp x))]
      rw [hxp, sub_zero, minEps_eq_self_of_le_neg hφ zero_lt_one hMx_le, hxM]
      dsimp only [gLp]; rw [PeriodicSobolev.toL2_apply]
    have hi1 : Integrable (fun x : T3 ↦ -gLp x) torusMeasure :=
      ((Lp.memLp gLp).integrable one_le_two).neg
    have hi2 : Integrable (fun x : T3 ↦ 1 * min 1 (max 0 (gLp x)) * gLp x) torusMeasure := by
      refine (((Lp.memLp gLp).integrable one_le_two).norm).mono' (aesm_clamp_mul gLp 1)
        (Eventually.of_forall fun x ↦ ?_)
      have h0 : 0 ≤ min 1 (max 0 (gLp x)) := le_min zero_le_one (le_max_left _ _)
      have h1 : min 1 (max 0 (gLp x)) ≤ 1 := min_le_left _ _
      rw [Real.norm_eq_abs, one_mul, abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (abs_nonneg _) h1
    have hsplit : ∫ x : T3, (-1 - min 1 (max 0 (gLp x))) * gLp x ∂torusMeasure =
        -∫ x : T3, gLp x ∂torusMeasure -
          ∫ x : T3, 1 * min 1 (max 0 (gLp x)) * gLp x ∂torusMeasure := by
      rw [← integral_neg, ← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring)
    rw [heq, hsplit, hg_mean]; linarith
  have hgrad0 : ∫ x : T3, ⟪gradH1 (0 : ZeroMeanH1Dot).toH1 x, gradH1 ψ.toH1 x⟫_ℝ
      ∂torusMeasure = 0 := by
    rw [← ZeroMeanH1Dot.inner_eq_integral, inner_zero_left]
  let L_true := regEnergyDeriv hstd zero_lt_one M 0 0 ψ
  let L_paper := (∫ x : T3, ⟪gradH1 (0 : ZeroMeanH1Dot).toH1 x, gradH1 ψ.toH1 x⟫_ℝ ∂torusMeasure) -
    (1 / 2 : ℝ) * ∫ x : T3, minEps φ 1 (M x - (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x) *
      (partialDeriv 2 ψ.toH1).val x ∂torusMeasure + (0 : HMinus1) ψ
  refine ⟨φ, hφ, M, 0, 0, ψ, L_true, L_paper,
    hasDerivAt_regEnergy hstd zero_lt_one M 0 0 ψ, rfl, ?_, ?_⟩
  · dsimp only [L_true]; rw [regEnergyDeriv_apply, hgrad0]; simp only [zero_apply]; linarith
  · dsimp only [L_paper]; rw [hgrad0]; simp only [zero_apply]; linarith

/-- **Formalization Note #4b counterexample**: the regularized Heaviside cutoff
\eqref{eq:reg_Heavisides} (`JMFM_resubmission.tex:1462–1467`) must be
$M - \partial_3 p \le -\varepsilon$, not $\le \varepsilon$ (both pointwise and in the weak
integral over $\mathbb{T}^3$). -/
theorem errata_regHeavisides_counterexample :
    (∀ (φ : ℝ → ℝ) (_hφ : IsCenteredMollifier φ) {ε : ℝ} (_hε : 0 < ε),
      ∃ s : ℝ, minEps φ ε s ≠ s * (if s ≤ ε then 1 else 0) + FEps φ ε s * regHeavisideInt ε s) ∧
    (∀ (φ : ℝ → ℝ) (_hφ : IsCenteredMollifier φ) {ε : ℝ} (_hε : 0 < ε),
      ∃ (M : L2Torus) (p ψ : ZeroMeanH1Dot),
        ∫ x : T3, minEps φ ε (M x - (partialDeriv 2 p.toH1).val x) *
            (partialDeriv 2 ψ.toH1).val x ∂torusMeasure ≠
          ∫ x : T3,
            ((M x - (partialDeriv 2 p.toH1).val x) *
                (if M x - (partialDeriv 2 p.toH1).val x ≤ ε then 1 else 0) +
              FEps φ ε (M x - (partialDeriv 2 p.toH1).val x) *
                regHeavisideInt ε (M x - (partialDeriv 2 p.toH1).val x)) *
            (partialDeriv 2 ψ.toH1).val x ∂torusMeasure) := by
  refine ⟨fun φ hφ {ε} hε ↦ ⟨ε / 2, ?_⟩, fun φ hφ {ε} hε ↦ ?_⟩
  · have hlt : -ε < ε / 2 ∧ ε / 2 < ε := ⟨by linarith, by linarith⟩
    have hle : ε / 2 ≤ ε := by linarith
    rw [minEps_eq_FEps_of_centered hφ hε (ε / 2), regHeavisideInt_apply]
    simp only [hle, hlt.1, hlt.2, and_self, ↓reduceIte]
    intro h; linarith
  · obtain ⟨ψ, hψ_ne⟩ := exists_zeroMeanH1Dot_partialDeriv_two_ne_zero
    let gLp : L2Torus := PeriodicSobolev.toL2 (partialDeriv 2 ψ.toH1)
    have hg_mean : ∫ x : T3, gLp x ∂torusMeasure = 0 := by
      have hzm := isPeriodicZeroMean_partialDeriv 2 ψ.toH1
      rw [isPeriodicZeroMean_def, periodicMean_eq_inv_mul_integral Real.two_pi_pos] at hzm
      exact (mul_eq_zero.mp hzm).resolve_left (inv_ne_zero (pow_ne_zero 3 Real.two_pi_pos.ne'))
    have hM_mem : MemLp (fun x : T3 ↦ (ε / 2) * min 1 (max 0 (gLp x))) 2 torusMeasure := by
      refine MemLp.of_le_mul (c := 1) (memLp_const (ε / 2)) ?_ (Eventually.of_forall fun x ↦ ?_)
      · exact (by fun_prop :
          Continuous fun t : ℝ ↦ (ε / 2) * min 1 (max 0 t)).comp_aestronglyMeasurable
          (Lp.memLp gLp).aestronglyMeasurable
      · have h0 : 0 ≤ min 1 (max 0 (gLp x)) := le_min zero_le_one (le_max_left _ _)
        have h1 : min 1 (max 0 (gLp x)) ≤ 1 := min_le_left _ _
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
          abs_of_nonneg (mul_nonneg (by positivity) h0), abs_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) h1
    let M : L2Torus := hM_mem.toLp _
    have hM_ae : ∀ᵐ x ∂torusMeasure, M x = (ε / 2) * min 1 (max 0 (gLp x)) := hM_mem.coeFn_toLp
    have hp0 : ∀ᵐ x ∂torusMeasure, (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x = 0 := by
      rw [ZeroMeanH1Dot.toH1_zero, map_zero, PeriodicSobolev.val_zero]
      exact Lp.coeFn_zero ℝ 2 torusMeasure
    refine ⟨M, 0, ψ, ?_⟩
    have heq_rhs :
        (fun x : T3 ↦
          ((M x - (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x) *
              (if M x - (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x ≤ ε then 1 else 0) +
            FEps φ ε (M x - (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x) *
              regHeavisideInt ε (M x - (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x)) *
          (partialDeriv 2 ψ.toH1).val x) =ᵐ[torusMeasure]
        fun x : T3 ↦ minEps φ ε (M x - (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x) *
            (partialDeriv 2 ψ.toH1).val x +
          (ε / 2) * min 1 (max 0 (gLp x)) * gLp x := by
      filter_upwards [hM_ae, hp0] with x hxM hxp
      have h0 : 0 ≤ min 1 (max 0 (gLp x)) := le_min zero_le_one (le_max_left _ _)
      have h1 : min 1 (max 0 (gLp x)) ≤ 1 := min_le_left _ _
      have hMx_bd : -ε < M x ∧ M x < ε := by rw [hxM]; constructor <;> nlinarith
      have hMx_le : M x ≤ ε := by linarith [hMx_bd.2]
      rw [hxp, sub_zero, regHeavisideInt_apply, minEps_eq_FEps_of_centered hφ hε (M x)]
      simp only [hMx_le, hMx_bd.1, hMx_bd.2, and_self, ↓reduceIte]
      rw [hxM]
      dsimp only [gLp]; rw [PeriodicSobolev.toL2_apply]; ring
    have hstd := ((isCenteredMollifier_iff φ).1 hφ).1
    have hint_lhs : Integrable (fun x : T3 ↦
        minEps φ ε (M x - (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x) *
          (partialDeriv 2 ψ.toH1).val x) torusMeasure :=
      (memLp_minEps_sub_partialDeriv hstd hε M 0).integrable_mul
        (Lp.memLp (partialDeriv 2 ψ.toH1).val)
    have hint_clamp : Integrable (fun x : T3 ↦
        (ε / 2) * min 1 (max 0 (gLp x)) * gLp x) torusMeasure := by
      refine ((((Lp.memLp gLp).integrable one_le_two).norm).const_mul (ε / 2)).mono'
        (aesm_clamp_mul gLp (ε / 2)) (Eventually.of_forall fun x ↦ ?_)
      have h0 : 0 ≤ min 1 (max 0 (gLp x)) := le_min zero_le_one (le_max_left _ _)
      have h1 : min 1 (max 0 (gLp x)) ≤ 1 := min_le_left _ _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < ε / 2),
        abs_of_nonneg h0]
      calc (ε / 2) * min 1 (max 0 (gLp x)) * |gLp x| ≤ (ε / 2) * 1 * |gLp x| := by gcongr
        _ = (ε / 2) * |gLp x| := by ring
    have hdiff_int : ∫ x : T3,
          ((M x - (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x) *
              (if M x - (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x ≤ ε then 1 else 0) +
            FEps φ ε (M x - (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x) *
              regHeavisideInt ε (M x - (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x)) *
          (partialDeriv 2 ψ.toH1).val x ∂torusMeasure =
        (∫ x : T3, minEps φ ε (M x - (partialDeriv 2 (0 : ZeroMeanH1Dot).toH1).val x) *
            (partialDeriv 2 ψ.toH1).val x ∂torusMeasure) +
          ∫ x : T3, (ε / 2) * min 1 (max 0 (gLp x)) * gLp x ∂torusMeasure :=
      (integral_congr_ae heq_rhs).trans (integral_add hint_lhs hint_clamp)
    have hpos := integral_clamp_mul_pos hψ_ne hg_mean (by positivity : 0 < ε / 2)
    linarith

/-! ### 2. Full Reversibility Equivalence (`thm:reversibility`) -/

/-- **Full reversibility theorem** (`thm:reversibility`, `JMFM_resubmission.tex:1526–1541`):
given any smooth
admissible minimum `F` (`IsAdmissibleSmoothMin F`), `φ := -F''` is a standard centered mollifier
such that, defining `E_ε` (`regEnergy φ ε`), `H_u^ε` (`regHeavisideUnsat`),
`H_{int}^ε` (`regHeavisideInt`), and `F_ε(s) := ε * F(s / ε)`, for every `p ∈ mathring{H}¹`
the Gâteaux derivative `DE_ε(p)` vanishes (equivalently `p` minimizes `regEnergy φ ε M PV_e`)
if and only if `p` solves the regularized Heaviside weak equation
\eqref{eq:regularised_PV_and_M_inv_with_Heavisides} with `F_ε(s) = ε * F(s / ε)`. -/
theorem thm_reversibility {F : ℝ → ℝ} (hF : IsAdmissibleSmoothMin F) :
    let φ : ℝ → ℝ := fun x ↦ -deriv (deriv F) x
    IsCenteredMollifier φ ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ x : ℝ, FEps φ ε x = ε * F (x / ε)) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot),
      (∀ ψ : ZeroMeanH1Dot,
        HasDerivAt (fun t : ℝ ↦ regEnergy φ ε M PV_e (p + t • ψ)) 0 0) ↔
      ∀ ψ : ZeroMeanH1Dot,
        (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 ψ.toH1 x⟫_ℝ ∂torusMeasure) +
          (1 / 2 : ℝ) * ∫ x : T3,
            ((M x - (partialDeriv 2 p.toH1).val x) *
                regHeavisideUnsat ε (M x - (partialDeriv 2 p.toH1).val x) +
              (ε * F ((M x - (partialDeriv 2 p.toH1).val x) / ε)) *
                regHeavisideInt ε (M x - (partialDeriv 2 p.toH1).val x)) *
            (partialDeriv 2 ψ.toH1).val x ∂torusMeasure = -PV_e ψ) ∧
    (∀ {ε : ℝ}, 0 < ε → ∀ (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot),
      (∀ q : ZeroMeanH1Dot, regEnergy φ ε M PV_e p ≤ regEnergy φ ε M PV_e q) ↔
      ∀ ψ : ZeroMeanH1Dot,
        (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 ψ.toH1 x⟫_ℝ ∂torusMeasure) +
          (1 / 2 : ℝ) * ∫ x : T3,
            ((M x - (partialDeriv 2 p.toH1).val x) *
                regHeavisideUnsat ε (M x - (partialDeriv 2 p.toH1).val x) +
              (ε * F ((M x - (partialDeriv 2 p.toH1).val x) / ε)) *
                regHeavisideInt ε (M x - (partialDeriv 2 p.toH1).val x)) *
            (partialDeriv 2 ψ.toH1).val x ∂torusMeasure = -PV_e ψ) := by
  intro φ
  obtain ⟨hφ, hFEps, -, -⟩ := reversibility hF
  have hstd := ((isCenteredMollifier_iff φ).1 hφ).1
  have hiff {ε : ℝ} (hε : 0 < ε) (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
      regWeakSolution φ ε M PV_e p ↔
        ∀ ψ : ZeroMeanH1Dot,
          (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 ψ.toH1 x⟫_ℝ ∂torusMeasure) +
            (1 / 2 : ℝ) * ∫ x : T3,
              ((M x - (partialDeriv 2 p.toH1).val x) *
                  regHeavisideUnsat ε (M x - (partialDeriv 2 p.toH1).val x) +
                (ε * F ((M x - (partialDeriv 2 p.toH1).val x) / ε)) *
                  regHeavisideInt ε (M x - (partialDeriv 2 p.toH1).val x)) *
              (partialDeriv 2 ψ.toH1).val x ∂torusMeasure = -PV_e ψ := by
    rw [regWeakSolution_heaviside_iff hφ hε M PV_e p]
    simp_rw [hFEps hε]
  refine ⟨hφ, hFEps, fun {ε} hε M PV_e p ↦ ?_, fun {ε} hε M PV_e p ↦ ?_⟩
  · rw [← hiff hε M PV_e p, ← regEnergyDeriv_eq_zero_iff_regWeakSolution hstd hε M PV_e p,
      ContinuousLinearMap.ext_iff]
    constructor
    · intro h ψ
      have hd := hasDerivAt_regEnergy hstd hε M PV_e p ψ
      simp only [(h ψ).unique hd, zero_apply]
    · intro h ψ
      have hd := hasDerivAt_regEnergy hstd hε M PV_e p ψ
      simpa only [h ψ, zero_apply] using hd
  · exact (isGlobalMin_regEnergy_iff_regWeakSolution hstd hε M PV_e p).trans (hiff hε M PV_e p)

/-! ### 3. Convergence of Derivatives and Minimizers -/

private lemma abs_min0_sub_le_sm (s : ℝ) : |min0 s| ≤ |s| := by
  rw [min0_apply]; rcases le_total s 0 with hs | hs
  · rw [min_eq_left hs]
  · rw [min_eq_right hs, abs_zero]; exact abs_nonneg s

private lemma integral_sq_L2_conv (f : L2Torus) :
    ∫ x : T3, (f x) ^ 2 ∂torusMeasure = ‖f‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
    dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])

/-- **Derivative proximity** (`lemma:grad_reg_epsilon_close_true_grad`,
`JMFM_resubmission.tex:1546–1570`):
`‖DE(p) - DE_ε(p)‖_{H⁻¹} ≤ C_φ |𝕋³|^{1/2} ε / 2` for every standard mollifier $\varphi$,
$\varepsilon > 0$, $M \in L^2$, $PV_e \in H^{-1}$, and $p \in \mathring{H}^1$. -/
theorem lemma_grad_reg_epsilon_close_true_grad {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    ‖energyDeriv M PV_e p - regEnergyDeriv hφ hε M PV_e p‖ ≤
      (∫ y : ℝ, |y| * φ y) * Real.sqrt (torusMeasure.real Set.univ) * ε / 2 := by
  let Cφ : ℝ := ∫ y : ℝ, |y| * φ y
  have hCφ : 0 ≤ Cφ := integral_abs_mul_mollifier_nonneg hφ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ψ ↦ ?_
  rw [sub_apply, energyDeriv_apply, regEnergyDeriv_apply hφ hε]
  have hmin0 : MemLp (fun x : T3 ↦ min0 (M x - (partialDeriv 2 p.toH1).val x)) 2 torusMeasure :=
    MemLp.of_le_mul (c := 1) ((Lp.memLp M).sub (Lp.memLp (partialDeriv 2 p.toH1).val))
      (lipschitzWith_min0.continuous.comp_aestronglyMeasurable
        ((Lp.memLp M).sub (Lp.memLp (partialDeriv 2 p.toH1).val)).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]; exact abs_min0_sub_le_sm _)
  have hi0 : Integrable (fun x : T3 ↦ min0 (M x - (partialDeriv 2 p.toH1).val x) *
      (partialDeriv 2 ψ.toH1).val x) torusMeasure :=
    hmin0.integrable_mul (Lp.memLp (partialDeriv 2 ψ.toH1).val)
  have hie : Integrable (fun x : T3 ↦ minEps φ ε (M x - (partialDeriv 2 p.toH1).val x) *
      (partialDeriv 2 ψ.toH1).val x) torusMeasure :=
    (memLp_minEps_sub_partialDeriv hφ hε M p).integrable_mul
      (Lp.memLp (partialDeriv 2 ψ.toH1).val)
  have hdiff_int : (∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 ψ.toH1 x⟫_ℝ ∂torusMeasure) +
        (1 / 2 : ℝ) * ∫ x : T3, min0 (M x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 ψ.toH1).val x ∂torusMeasure + PV_e ψ -
        ((∫ x : T3, ⟪gradH1 p.toH1 x, gradH1 ψ.toH1 x⟫_ℝ ∂torusMeasure) +
          (1 / 2 : ℝ) * ∫ x : T3, minEps φ ε (M x - (partialDeriv 2 p.toH1).val x) *
            (partialDeriv 2 ψ.toH1).val x ∂torusMeasure + PV_e ψ) =
      (1 / 2 : ℝ) * ∫ x : T3,
        (min0 (M x - (partialDeriv 2 p.toH1).val x) -
          minEps φ ε (M x - (partialDeriv 2 p.toH1).val x)) *
          (partialDeriv 2 ψ.toH1).val x ∂torusMeasure := by
    have hcongr : ∫ x : T3, (min0 (M x - (partialDeriv 2 p.toH1).val x) -
          minEps φ ε (M x - (partialDeriv 2 p.toH1).val x)) *
          (partialDeriv 2 ψ.toH1).val x ∂torusMeasure =
        (∫ x : T3, min0 (M x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 ψ.toH1).val x ∂torusMeasure) -
        (∫ x : T3, minEps φ ε (M x - (partialDeriv 2 p.toH1).val x) *
          (partialDeriv 2 ψ.toH1).val x ∂torusMeasure) := by
      rw [← integral_sub hi0 hie]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
    rw [hcongr]; ring
  rw [hdiff_int, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  let dψ := PeriodicSobolev.toL2 (partialDeriv 2 ψ.toH1)
  have hdψ_norm : ‖dψ‖ ≤ ‖ψ‖ := norm_partialDeriv_toL2_le_zeroMean 2 ψ
  let c₀ : L2Torus := (memLp_const (Cφ * ε)).toLp (fun _ : T3 ↦ Cφ * ε)
  let adψ : L2Torus := (Lp.memLp dψ).norm.toLp (fun x : T3 ↦ ‖dψ x‖)
  have hc₀_norm : ‖c₀‖ = Cφ * ε * Real.sqrt (torusMeasure.real Set.univ) := by
    rw [← Real.sqrt_sq (norm_nonneg c₀), ← integral_sq_L2_conv c₀]
    refine (congrArg Real.sqrt ?_).trans
      (Real.sqrt_sq (by positivity : 0 ≤ Cφ * ε * Real.sqrt (torusMeasure.real Set.univ)))
    have heq : ∫ x : T3, (c₀ x) ^ 2 ∂torusMeasure =
        ∫ _x : T3, (Cφ * ε) ^ 2 ∂torusMeasure :=
      integral_congr_ae ((memLp_const (Cφ * ε)).coeFn_toLp.mono fun x hx ↦ by
        dsimp only [c₀] at hx ⊢; rw [hx])
    rw [heq, integral_const, smul_eq_mul, mul_pow, mul_pow,
      Real.sq_sqrt (measureReal_nonneg)]; ring
  have hadψ_norm : ‖adψ‖ = ‖dψ‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.memLp dψ).aestronglyMeasurable, ← Lp.norm_def dψ]
  have hint_prod : Integrable (fun x : T3 ↦
      (min0 (M x - (partialDeriv 2 p.toH1).val x) -
        minEps φ ε (M x - (partialDeriv 2 p.toH1).val x)) *
        (partialDeriv 2 ψ.toH1).val x) torusMeasure :=
    (hmin0.sub (memLp_minEps_sub_partialDeriv hφ hε M p)).integrable_mul
      (Lp.memLp (partialDeriv 2 ψ.toH1).val)
  have hdom_int : Integrable (fun x : T3 ↦ c₀ x * adψ x) torusMeasure :=
    (Lp.memLp c₀).integrable_mul (Lp.memLp adψ)
  have hpt : ∀ᵐ x ∂torusMeasure,
      ‖(min0 (M x - (partialDeriv 2 p.toH1).val x) -
        minEps φ ε (M x - (partialDeriv 2 p.toH1).val x)) *
        (partialDeriv 2 ψ.toH1).val x‖ ≤ c₀ x * adψ x := by
    filter_upwards [(memLp_const (Cφ * ε)).coeFn_toLp,
      (Lp.memLp dψ).norm.coeFn_toLp] with x hc hx
    have hdiff := abs_min0_sub_minEps_le hφ hε (M x - (partialDeriv 2 p.toH1).val x)
    have hcx : c₀ x = Cφ * ε := hc
    have hdx : adψ x = |(partialDeriv 2 ψ.toH1).val x| := by
      simpa only [adψ, Real.norm_eq_abs, dψ, PeriodicSobolev.toL2_apply] using hx
    rw [Real.norm_eq_abs, abs_mul, hcx, hdx]
    exact mul_le_mul_of_nonneg_right hdiff (abs_nonneg _)
  have hint_le : |∫ x : T3, (min0 (M x - (partialDeriv 2 p.toH1).val x) -
        minEps φ ε (M x - (partialDeriv 2 p.toH1).val x)) *
        (partialDeriv 2 ψ.toH1).val x ∂torusMeasure| ≤
      ‖c₀‖ * ‖adψ‖ := by
    have hnorm := norm_integral_le_integral_norm (μ := torusMeasure) (fun x : T3 ↦
      (min0 (M x - (partialDeriv 2 p.toH1).val x) -
        minEps φ ε (M x - (partialDeriv 2 p.toH1).val x)) *
        (partialDeriv 2 ψ.toH1).val x)
    have h1 : ∫ x : T3, ‖(min0 (M x - (partialDeriv 2 p.toH1).val x) -
          minEps φ ε (M x - (partialDeriv 2 p.toH1).val x)) *
          (partialDeriv 2 ψ.toH1).val x‖ ∂torusMeasure ≤
        ∫ x : T3, c₀ x * adψ x ∂torusMeasure :=
      integral_mono_ae hint_prod.norm hdom_int hpt
    have h2 : ∫ x : T3, c₀ x * adψ x ∂torusMeasure = ⟪c₀, adψ⟫_ℝ := by
      rw [L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial, mul_comm])
    rw [← Real.norm_eq_abs]
    exact hnorm.trans (h1.trans (h2.symm ▸ (le_abs_self _).trans (abs_real_inner_le_norm c₀ adψ)))
  calc (1 / 2 : ℝ) * |∫ x : T3, (min0 (M x - (partialDeriv 2 p.toH1).val x) -
        minEps φ ε (M x - (partialDeriv 2 p.toH1).val x)) *
        (partialDeriv 2 ψ.toH1).val x ∂torusMeasure|
      ≤ (1 / 2 : ℝ) * (‖c₀‖ * ‖adψ‖) := by gcongr
    _ ≤ (1 / 2 : ℝ) * ((Cφ * ε * Real.sqrt (torusMeasure.real Set.univ)) * ‖ψ‖) := by
        rw [hc₀_norm, hadψ_norm]; gcongr
    _ = Cφ * Real.sqrt (torusMeasure.real Set.univ) * ε / 2 * ‖ψ‖ := by ring

/-- Concrete $(2\pi)^{3/2}$ volume form of `lemma_grad_reg_epsilon_close_true_grad`. -/
theorem lemma_grad_reg_epsilon_close_true_grad_two_pi {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) (M : L2Torus) (PV_e : HMinus1) (p : ZeroMeanH1Dot) :
    ‖energyDeriv M PV_e p - regEnergyDeriv hφ hε M PV_e p‖ ≤
      (∫ y : ℝ, |y| * φ y) * Real.sqrt ((2 * Real.pi) ^ 3) * ε / 2 := by
  simpa only [torusMeasure_real_univ] using
    lemma_grad_reg_epsilon_close_true_grad hφ hε M PV_e p

/-- **Convergence of minimizers** (`thm:min_of_reg_en_conv_to_true_min`,
`JMFM_resubmission.tex:1574–1614`):
$\|p^* - p_\varepsilon^*\|_{\mathring{H}^1} \le
\sqrt{2} C_\varphi |\mathbb{T}^3|^{1/2} \varepsilon$. -/
theorem thm_min_of_reg_en_conv_to_true_min {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ) {ε : ℝ}
    (hε : 0 < ε) (M : L2Torus) (PV_e : HMinus1) :
    let pStar := uniqueWeakSolution M PV_e
    let pStarEps := uniqueRegWeakSolution hφ hε M PV_e
    ‖pStar - pStarEps‖ ≤
      Real.sqrt 2 * (∫ y : ℝ, |y| * φ y) * Real.sqrt (torusMeasure.real Set.univ) * ε := by
  intro pStar pStarEps
  let Cφ : ℝ := ∫ y : ℝ, |y| * φ y
  let V : ℝ := torusMeasure.real Set.univ
  have hCφ : 0 ≤ Cφ := integral_abs_mul_mollifier_nonneg hφ
  have hV : 0 ≤ V := measureReal_nonneg
  have hnear1 : ‖pStar - pStarEps‖ ^ 2 ≤ 4 * (energy M PV_e pStarEps - energy M PV_e pStar) := by
    rw [norm_sub_rev]
    exact norm_sub_sq_le_four_mul_energy_sub M PV_e (isGlobalMin_uniqueWeakSolution M PV_e) pStarEps
  have hnear2 : energy M PV_e pStarEps - energy M PV_e pStar ≤
      ‖fderiv ℝ (energy M PV_e) pStarEps‖ ^ 2 := by
    have hsc := strong_convex_is_norm_near_minimizer (differentiable_energy M PV_e)
      (by norm_num : (0 : ℝ) < 1 / 2) (strongConvexOn_energy M PV_e) pStarEps pStar
    norm_num at hsc; linarith [hsc]
  have hzero_eps : regEnergyDeriv hφ hε M PV_e pStarEps = 0 :=
    (regEnergyDeriv_eq_zero_iff_regWeakSolution hφ hε M PV_e pStarEps).2
      (regWeakSolution_uniqueRegWeakSolution hφ hε M PV_e)
  have hnorm_de : ‖fderiv ℝ (energy M PV_e) pStarEps‖ ≤ Cφ * Real.sqrt V * ε / 2 := by
    rw [fderiv_energy, ← sub_zero (energyDeriv M PV_e pStarEps), ← hzero_eps]
    exact lemma_grad_reg_epsilon_close_true_grad hφ hε M PV_e pStarEps
  have hsq : ‖pStar - pStarEps‖ ^ 2 ≤
      (Real.sqrt 2 * Cφ * Real.sqrt V * ε) ^ 2 := by
    have h1 : ‖pStar - pStarEps‖ ^ 2 ≤ 4 * (Cφ * Real.sqrt V * ε / 2) ^ 2 :=
      hnear1.trans ((mul_le_mul_of_nonneg_left hnear2 (by norm_num)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm_de 2) (by norm_num)))
    have h2 : 4 * (Cφ * Real.sqrt V * ε / 2) ^ 2 ≤
        (Real.sqrt 2 * Cφ * Real.sqrt V * ε) ^ 2 := by
      have hid : (Real.sqrt 2 * Cφ * Real.sqrt V * ε) ^ 2 =
          2 * Cφ ^ 2 * Real.sqrt V ^ 2 * ε ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
      have hid4 : 4 * (Cφ * Real.sqrt V * ε / 2) ^ 2 = Cφ ^ 2 * Real.sqrt V ^ 2 * ε ^ 2 := by
        ring
      rw [hid, hid4]
      have hnn : 0 ≤ Cφ ^ 2 * Real.sqrt V ^ 2 * ε ^ 2 := by positivity
      linarith
    exact h1.trans h2
  exact le_of_sq_le_sq hsq (by positivity)

/-- Concrete $(2\pi)^{3/2}$ volume form of `thm_min_of_reg_en_conv_to_true_min`. -/
theorem thm_min_of_reg_en_conv_to_true_min_two_pi {φ : ℝ → ℝ} (hφ : IsStandardMollifier φ)
    {ε : ℝ} (hε : 0 < ε) (M : L2Torus) (PV_e : HMinus1) :
    let pStar := uniqueWeakSolution M PV_e
    let pStarEps := uniqueRegWeakSolution hφ hε M PV_e
    ‖pStar - pStarEps‖ ≤
      Real.sqrt 2 * (∫ y : ℝ, |y| * φ y) * Real.sqrt ((2 * Real.pi) ^ 3) * ε := by
  simpa only [torusMeasure_real_univ] using
    thm_min_of_reg_en_conv_to_true_min hφ hε M PV_e

end Papers.arxiv_2301_07611
