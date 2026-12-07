module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Kosovalic, Brian Pigott, "Hopf-Like
   Bifurcation in a Wave Equation at a Removable Singularity", arXiv:2302.12092,
   https://arxiv.org/abs/2302.12092v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12092.RangeEquation

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Lyapunov--Schmidt Bifurcation Equations and Branch Solutions

Continuous kernel projections, exact Lyapunov--Schmidt bifurcation reduction
(`\eqref{bifeqLHS}`--`\eqref{be2}`), binomial remainder bounds, damping
contraction `α(ω, ρ)`, frequency fixed point `ω(ρ)` via the intermediate value
theorem, and asymptotic limits `α(ρ) → 0` and `ω(ρ) → √(1 + m)` as `ρ → 0⁺`
for Kosovali\'c--Pigott, *Hopf-like bifurcation in a wave equation at a removable singularity*
(`revision_2023.tex`).

## Main declarations

* **Kernel projection CLMs & bifurcation remainder**: `Papers.arxiv_2302_12092.cosSinCoeffCLM`,
  `Papers.arxiv_2302_12092.sinSinCoeffCLM`, `Papers.arxiv_2302_12092.bifF`,
  `Papers.arxiv_2302_12092.bifF_zero`,
  `Papers.arxiv_2302_12092.waveOddPow_rangeInput_eq`,
  `Papers.arxiv_2302_12092.linWaveOp_decomp_iff`,
  `Papers.arxiv_2302_12092.bifEq_iff_integral`.
* **Estimates on `F`**: `Papers.arxiv_2302_12092.bifFConst`,
  `Papers.arxiv_2302_12092.norm_bifF_div_rho_le_of_mem`,
  `Papers.arxiv_2302_12092.abs_evalReal_bifF_div_rho_le_of_mem`,
  `Papers.arxiv_2302_12092.Fest`.
* **Damping fixed point `α(ω, ρ)`**: `Papers.arxiv_2302_12092.bifBCoeffConst`,
  `Papers.arxiv_2302_12092.bifMapB`, `Papers.arxiv_2302_12092.bifInterval`,
  `Papers.arxiv_2302_12092.bifMapB_contraction`, `Papers.arxiv_2302_12092.bifAlpha`,
  `Papers.arxiv_2302_12092.bifAlpha_spec_of_contraction`,
  `Papers.arxiv_2302_12092.continuousOn_bifAlpha`.
* **Frequency map & bifurcation branch**: `Papers.arxiv_2302_12092.bifMapG`,
  `Papers.arxiv_2302_12092.continuousOn_bifMapG`,
  `Papers.arxiv_2302_12092.bes_sol_on_interval`,
  `Papers.arxiv_2302_12092.bes_sol`.
* **Witnesses**: `Papers.arxiv_2302_12092.bifF_sinSinMode_two_one_ne_zero`.

## Source correspondence

* Section 4.2 (`\eqref{bifeqLHS}`--`\eqref{be2}`, , `\eqref{rho_cond2}`,
  , `\eqref{rho_cond3}`): `Papers.arxiv_2302_12092.linWaveOp_decomp_iff`,
  `Papers.arxiv_2302_12092.bifEq_iff_integral`, `Papers.arxiv_2302_12092.bifF`,
  `Papers.arxiv_2302_12092.Fest`, `Papers.arxiv_2302_12092.bifMapB`,
  `Papers.arxiv_2302_12092.bifAlpha`, `Papers.arxiv_2302_12092.continuousOn_bifAlpha`,
  `Papers.arxiv_2302_12092.bifMapG`, `Papers.arxiv_2302_12092.bes_sol`.

## Formalization notes

* `\eqref{bifeqRHS}`--`\eqref{be2}` omit the `π^{-2}` normalization factor on `(0, 2π)^2`;
  `bifEq_iff_integral` establishes the exact equivalence with normalized integrals
  `(π ^ 2)⁻¹ * ∫ z in twoPiBox, ...` and normalized `thetaNorm p`.

Note: `Fest`, `bifMapB_contraction`, and `bes_sol` carry the standing hypothesis `1 ≤ p` from
`\eqref{dnlw}` (line 105), which is a standing assumption of the paper.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped Real

namespace Papers.arxiv_2302_12092

/-! ### 1. Kernel Projection CLMs, Remainder `F`, and Bifurcation Reduction -/

section BifurcationReduction

/-- Continuous `ℝ`-linear functional extracting the normalized `cos(t) sin(x)` Fourier projection
`cosSinCoeff u` on `WaveX s` for `0 ≤ s`. -/
def cosSinCoeffCLM {s : ℝ} (hs : 0 ≤ s) : WaveX s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := cosSinCoeff
      map_add' := cosSinCoeff_add
      map_smul' := fun c u ↦ cosSinCoeff_real_smul c u }
    (2 / Real.pi)
    fun u ↦ abs_cosSinCoeff_le hs u

@[simp] theorem cosSinCoeffCLM_apply {s : ℝ} (hs : 0 ≤ s) (u : WaveX s) :
    cosSinCoeffCLM hs u = cosSinCoeff u := rfl

/-- Continuous `ℝ`-linear functional extracting the normalized `sin(t) sin(x)` Fourier projection
`sinSinCoeff u` on `WaveX s` for `0 ≤ s`. -/
def sinSinCoeffCLM {s : ℝ} (hs : 0 ≤ s) : WaveX s →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := sinSinCoeff
      map_add' := sinSinCoeff_add
      map_smul' := fun c u ↦ sinSinCoeff_real_smul c u }
    (2 / Real.pi)
    fun u ↦ abs_sinSinCoeff_le hs u

@[simp] theorem sinSinCoeffCLM_apply {s : ℝ} (hs : 0 ≤ s) (u : WaveX s) :
    sinSinCoeffCLM hs u = sinSinCoeff u := rfl

/-- Perturbation remainder `F(ρ, t, x) = (∂_t [ρ cos(t) sin(x) + v])^{2p+1} -
(-ρ sin(t) sin(x))^{2p+1}` in `WaveX (s - 1)` for `2 < s`. -/
def bifF {s : ℝ} (hs : 2 < s) (p : ℕ) (ρ : ℝ) (v : WaveV s) : WaveX (s - 1) :=
  waveBinomialRest (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
    ((-ρ) • sinSinMode (s - 1) 1 1) (waveVToX (s - 1) (waveDtV s v))

theorem bifF_def {s : ℝ} (hs : 2 < s) (p : ℕ) (ρ : ℝ) (v : WaveV s) :
    bifF hs p ρ v = waveBinomialRest (by linarith : 1 < s - 1) (2 * p + 1)
      (odd_two_mul_add_one p) ((-ρ) • sinSinMode (s - 1) 1 1)
      (waveVToX (s - 1) (waveDtV s v)) := rfl

@[simp] theorem bifF_zero {s : ℝ} (hs : 2 < s) (p : ℕ) (ρ : ℝ) : bifF hs p ρ 0 = 0 := by
  simp [bifF_def]

/-- Exact binomial split `(rangeInput s ρ v)^{2p+1} = (-ρ sin(t) sin(x))^{2p+1} + F(ρ, v)`
in `WaveX (s - 1)`. -/
theorem waveOddPow_rangeInput_eq {s : ℝ} (hs : 2 < s) (p : ℕ) (ρ : ℝ) (v : WaveV s) :
    waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
        (rangeInput s ρ v) =
      waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
        ((-ρ) • sinSinMode (s - 1) 1 1) + bifF hs p ρ v := by
  rw [rangeInput_eq, waveOddPow_add, bifF_def]

/-- Continuity of `v ↦ bifF hs p ρ v` on `WaveV s`. -/
theorem continuous_bifF {s : ℝ} (hs : 2 < s) (p : ℕ) (ρ : ℝ) : Continuous (bifF hs p ρ) := by
  rw [Metric.continuous_iff]
  intro v ε hε
  let a : WaveX (s - 1) := (-ρ) • sinSinMode (s - 1) 1 1
  let C : ℝ := (2 * p + 1 : ℝ) * PeriodicBox.algConst box2PiLen (s - 1) ^ (2 * p) *
    (‖a‖ + (‖v‖ + 1)) ^ (2 * p)
  have halg_nn := PeriodicBox.algConst_nonneg box2PiLen (s - 1)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨min 1 (ε / (C + 1)), by positivity, fun w hvw ↦ ?_⟩
  rw [dist_eq_norm] at hvw ⊢
  have h1 : ‖w - v‖ < 1 := hvw.trans_le (min_le_left _ _)
  have hw_le : ‖w‖ ≤ ‖v‖ + 1 := by
    calc ‖w‖ = ‖(w - v) + v‖ := by congr 1; abel
      _ ≤ ‖w - v‖ + ‖v‖ := norm_add_le _ _
      _ ≤ ‖v‖ + 1 := by linarith
  have hbd := norm_waveBinomialRest_sub_le (by linarith : 1 < s - 1) (2 * p + 1)
    (odd_two_mul_add_one p) a (waveVToX (s - 1) (waveDtV s w)) (waveVToX (s - 1) (waveDtV s v))
  rw [Nat.add_sub_cancel] at hbd
  have hbw : ‖waveVToX (s - 1) (waveDtV s w)‖ ≤ ‖w‖ := by
    rw [norm_waveVToX]; exact norm_waveDtV_le s w
  have hbv : ‖waveVToX (s - 1) (waveDtV s v)‖ ≤ ‖v‖ := by
    rw [norm_waveVToX]; exact norm_waveDtV_le s v
  have hmax : max ‖waveVToX (s - 1) (waveDtV s w)‖ ‖waveVToX (s - 1) (waveDtV s v)‖ ≤ ‖v‖ + 1 :=
    max_le (hbw.trans hw_le) (hbv.trans (by linarith))
  have hdif : ‖waveVToX (s - 1) (waveDtV s w) - waveVToX (s - 1) (waveDtV s v)‖ ≤ ‖w - v‖ := by
    rw [← map_sub, ← map_sub, norm_waveVToX]; exact norm_waveDtV_le s (w - v)
  have hle : ‖bifF hs p ρ w - bifF hs p ρ v‖ ≤ C * ‖w - v‖ := by
    have hsum : ‖a‖ + max ‖waveVToX (s - 1) (waveDtV s w)‖ ‖waveVToX (s - 1) (waveDtV s v)‖ ≤
        ‖a‖ + (‖v‖ + 1) := by linarith
    dsimp [bifF, C]
    refine hbd.trans ?_
    push_cast
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum (2 * p))
      (mul_nonneg (by positivity) (pow_nonneg halg_nn _)))
      hdif (norm_nonneg _) (by positivity)
  have hlt : C * ‖w - v‖ < ε := by
    have h2 : ‖w - v‖ < ε / (C + 1) := hvw.trans_le (min_le_right _ _)
    calc C * ‖w - v‖ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left h2.le hC_nn
      _ < (C + 1) * (ε / (C + 1)) :=
          mul_lt_mul_of_pos_right (by linarith) (div_pos hε (by positivity))
      _ = ε := mul_div_cancel₀ _ (by positivity)
  exact hle.trans_lt hlt

/-- Chain rule for `α ↦ bifF hs p ρ (v α)`. -/
theorem hasDerivAt_bifF {s : ℝ} (hs : 2 < s) (p : ℕ) (ρ : ℝ) {v : ℝ → WaveV s}
    {v' : WaveV s} {α₀ : ℝ} (hv : HasDerivAt v v' α₀) :
    HasDerivAt (fun α ↦ bifF hs p ρ (v α))
      (waveOddPowDerivTerm (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
        (rangeInput s ρ (v α₀)) (waveVToX (s - 1) (waveDtV s v'))) α₀ := by
  let L : WaveV s →L[ℝ] WaveX (s - 1) := (waveVToX (s - 1)).comp (waveDtV s)
  have hL : HasDerivAt (fun α ↦ L (v α)) (L v') α₀ := L.hasFDerivAt.comp_hasDerivAt α₀ hv
  have hb := hasDerivAt_waveBinomialRest (by linarith : 1 < s - 1) (2 * p + 1)
    (odd_two_mul_add_one p) ((-ρ) • sinSinMode (s - 1) 1 1) hL
  refine hb.congr_deriv ?_
  dsimp [L]; rw [← rangeInput_eq s ρ (v α₀)]

/-- Action of `L_{ω, α}` on the Lyapunov--Schmidt ansatz `ρ cos(t) sin(x) + v`. -/
theorem linWaveOp_ansatz_eq (m ω α s ρ : ℝ) (v : WaveV s) :
    linWaveOp m ω α s (ρ • cosSinMode s 1 1 + waveVToX s v) =
      ((m + 1 - ω ^ 2) * ρ) • cosSinMode (s - 3) 1 1 +
      (-(ω * α * ρ)) • sinSinMode (s - 3) 1 1 +
      waveVToX (s - 3) (linWaveOpV m ω α s v) := by
  rw [map_add, map_smul, linWaveOp_cosSinMode_one_one, waveVToX_linWaveOpV, smul_sub,
    smul_smul, smul_smul,
    sub_eq_add_neg ((ρ * (1 - ω ^ 2 + m)) • cosSinMode (s - 3) 1 1)]
  have hcos : (ρ * (1 - ω ^ 2 + m)) • cosSinMode (s - 3) 1 1 =
      ((m + 1 - ω ^ 2) * ρ) • cosSinMode (s - 3) 1 1 := by congr 1; ring
  have hsin : -((ρ * (ω * α)) • sinSinMode (s - 3) 1 1) =
      (-(ω * α * ρ)) • sinSinMode (s - 3) 1 1 := by rw [← neg_smul]; congr 1; ring
  rw [hcos, hsin]

/-- Exact Lyapunov--Schmidt equivalence: `u = ρ cos(t) sin(x) + v` solves the rescaled operator
wave equation in `WaveX (s - 3)` iff the scalar bifurcation equations and the range equation in
`WaveV (s - 3)` hold simultaneously (`2 < s`). -/
theorem linWaveOp_decomp_iff (m ω α : ℝ) {s : ℝ} (hs : 2 < s) (p : ℕ) (ρ : ℝ)
    (v : WaveV s) :
    linWaveOp m ω α s (ρ • cosSinMode s 1 1 + waveVToX s v) =
        (ω ^ (2 * p + 1)) • waveXInclusion (by linarith : s - 3 ≤ s - 1)
          (waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
            (waveDt s (ρ • cosSinMode s 1 1 + waveVToX s v))) ↔
      (-(ω * α * ρ) =
          -(ω ^ (2 * p + 1) * ρ ^ (2 * p + 1) * thetaNorm p) +
            ω ^ (2 * p + 1) * sinSinCoeff (bifF hs p ρ v)) ∧
      ((m + 1 - ω ^ 2) * ρ = ω ^ (2 * p + 1) * cosSinCoeff (bifF hs p ρ v)) ∧
      linWaveOpV m ω α s v =
        waveVInclusion (by linarith : s - 3 ≤ s - 1) (rangeNonlin hs p ω ρ v) := by
  let w : WaveX (s - 1) := waveOddPow (by linarith : 1 < s - 1) (2 * p + 1)
    (odd_two_mul_add_one p) (rangeInput s ρ v)
  have hwt : waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
      (waveDt s (ρ • cosSinMode s 1 1 + waveVToX s v)) = w := rfl
  have hw_eq : w = waveOddPow (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
      ((-ρ) • sinSinMode (s - 1) 1 1) + bifF hs p ρ v :=
    waveOddPow_rangeInput_eq hs p ρ v
  have hcos_w : cosSinCoeff w = cosSinCoeff (bifF hs p ρ v) := by
    rw [hw_eq, cosSinCoeff_add, waveOddPow_real_smul, cosSinCoeff_real_smul,
      cosSinCoeff_waveOddPow_sinSinMode, mul_zero, zero_add]
  have hsin_w : sinSinCoeff w = -(ρ ^ (2 * p + 1) * thetaNorm p) + sinSinCoeff (bifF hs p ρ v) := by
    rw [hw_eq, sinSinCoeff_add, waveOddPow_real_smul, (odd_two_mul_add_one p).neg_pow,
      sinSinCoeff_real_smul, sinSinCoeff_waveOddPow_sinSinMode]
    ring
  have hrhs : (ω ^ (2 * p + 1)) • waveXInclusion (by linarith : s - 3 ≤ s - 1) w =
      (ω ^ (2 * p + 1) * cosSinCoeff (bifF hs p ρ v)) • cosSinMode (s - 3) 1 1 +
      (-(ω ^ (2 * p + 1) * ρ ^ (2 * p + 1) * thetaNorm p) +
        ω ^ (2 * p + 1) * sinSinCoeff (bifF hs p ρ v)) • sinSinMode (s - 3) 1 1 +
      waveVToX (s - 3)
        (waveVInclusion (by linarith : s - 3 ≤ s - 1) (rangeNonlin hs p ω ρ v)) := by
    conv_lhs => rw [waveX_decomp_coeff w]
    rw [map_add, map_add, map_smul, map_smul, waveXInclusion_cosSinMode, waveXInclusion_sinSinMode,
      waveVToX_comp_waveVInclusion, smul_add, smul_add, smul_smul, smul_smul,
      ← (waveVToX (s - 3)).map_smul, ← (waveVInclusion (by linarith : s - 3 ≤ s - 1)).map_smul,
      hcos_w, hsin_w]
    simp only [rangeNonlin_def, w]
    congr 1; congr 1
    congr 1; ring
  rw [linWaveOp_ansatz_eq, hwt, hrhs]
  constructor
  · intro h
    obtain ⟨hcos, hsin, hv⟩ := waveX_decomp_unique h
    exact ⟨hsin, hcos, hv⟩
  · rintro ⟨hsin, hcos, hv⟩
    rw [hcos, hsin, hv]

/-- Integral-normalized equivalence between the scalar bifurcation system and the normalized
`(0, 2π)^2` integrals when `ω ≠ 0` and `ρ ≠ 0`. -/
theorem bifEq_iff_integral {ω ρ α s : ℝ} (hω : ω ≠ 0) (hρ : ρ ≠ 0) (hs : 2 < s) (m : ℝ) (p : ℕ)
    (v : WaveV s) :
    ((-(ω * α * ρ) =
          -(ω ^ (2 * p + 1) * ρ ^ (2 * p + 1) * thetaNorm p) +
            ω ^ (2 * p + 1) * sinSinCoeff (bifF hs p ρ v)) ∧
        ((m + 1 - ω ^ 2) * ρ = ω ^ (2 * p + 1) * cosSinCoeff (bifF hs p ρ v))) ↔
      (α = ω ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) -
          (ω ^ (2 * p) / ρ) * ((Real.pi ^ 2)⁻¹ *
            ∫ z in twoPiBox, evalReal (bifF hs p ρ v) z * (Real.sin (z 0) * Real.sin (z 1)))) ∧
      (m + 1 - ω ^ 2 = (ω ^ (2 * p + 1) / ρ) * ((Real.pi ^ 2)⁻¹ *
        ∫ z in twoPiBox, evalReal (bifF hs p ρ v) z * (Real.cos (z 0) * Real.sin (z 1)))) := by
  have hs1 : 1 < s - 1 := by linarith
  rw [sinSinCoeff_eq_integral hs1, cosSinCoeff_eq_integral hs1]
  set S := sinSinCoeff (bifF hs p ρ v)
  set C := cosSinCoeff (bifF hs p ρ v)
  have h1 : -(ω * α * ρ) =
      -(ω ^ (2 * p + 1) * ρ ^ (2 * p + 1) * thetaNorm p) + ω ^ (2 * p + 1) * S ↔
      α = ω ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) - (ω ^ (2 * p) / ρ) * S := by
    rw [pow_succ ω (2 * p), pow_succ ρ (2 * p)]
    constructor <;> intro h
    · calc α = -(-(ω * α * ρ)) / (ω * ρ) := by field_simp [hω, hρ]
        _ = -(-(ω ^ (2 * p) * ω * (ρ ^ (2 * p) * ρ) * thetaNorm p) +
              ω ^ (2 * p) * ω * S) / (ω * ρ) := by rw [h]
        _ = ω ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) - (ω ^ (2 * p) / ρ) * S := by
            field_simp [hω, hρ]; ring
    · rw [h]; field_simp [hρ]; ring
  have h2 : (m + 1 - ω ^ 2) * ρ = ω ^ (2 * p + 1) * C ↔
      m + 1 - ω ^ 2 = (ω ^ (2 * p + 1) / ρ) * C := by
    constructor <;> intro h
    · calc m + 1 - ω ^ 2 = ((m + 1 - ω ^ 2) * ρ) / ρ := by field_simp [hρ]
        _ = (ω ^ (2 * p + 1) * C) / ρ := by rw [h]
        _ = (ω ^ (2 * p + 1) / ρ) * C := by ring
    · rw [h]; field_simp [hρ]
  exact and_congr h1 h2

end BifurcationReduction

/-! ### 2. Remainder Estimates -/

section RemainderEstimates

/-- Uniform remainder constant depending only on `(p, k₀)`. -/
def bifFConst (p k₀ : ℕ) : ℝ :=
  (2 * p + 1 : ℝ) * waveAlgBound k₀ ^ (2 * p) *
    (‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) ^ (2 * p)

theorem bifFConst_def (p k₀ : ℕ) :
    bifFConst p k₀ = (2 * p + 1 : ℝ) * waveAlgBound k₀ ^ (2 * p) *
      (‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) ^ (2 * p) := rfl

theorem bifFConst_pos (p k₀ : ℕ) : 0 < bifFConst p k₀ := by
  have ha := waveAlgBound_pos k₀
  have hs : 0 ≤ ‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ := norm_nonneg _
  dsimp [bifFConst]; positivity

private lemma norm_bifF_le_of_mem {s ρ : ℝ} {p k₀ : ℕ} (hp : 1 ≤ p) (hk₀ : 2 ≤ k₀)
    (hs0 : (k₀ : ℝ) + 10 ≤ s) (hs1 : s ≤ (k₀ : ℝ) + 20) (hs : 2 < s) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    {v : WaveV s} (hv : v ∈ rangeBall s p ρ) :
    ‖bifF hs p ρ v‖ ≤ bifFConst p k₀ * ρ ^ (2 * p + 2) := by
  let a : WaveX (s - 1) := (-ρ) • sinSinMode (s - 1) 1 1
  let b : WaveX (s - 1) := waveVToX (s - 1) (waveDtV s v)
  have ha_norm : ‖a‖ ≤ ‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ * ρ := by
    dsimp [a]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hρ0, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_sinSinMode_sub_one_le hs1) hρ0
  have hb_norm : ‖b‖ ≤ ρ ^ 2 := by
    have h1 : ‖b‖ ≤ ‖v‖ := by dsimp only [b]; rw [norm_waveVToX]; exact norm_waveDtV_le s v
    have hv_bd : ‖v‖ ≤ ρ ^ (2 * p) * Real.sqrt ρ := mem_rangeBall_iff.1 hv
    have h2p : ρ ^ (2 * p) ≤ ρ ^ 2 := pow_le_pow_of_le_one hρ0 hρ1 (by omega)
    have hsq : Real.sqrt ρ ≤ 1 := Real.sqrt_le_one.2 hρ1
    exact h1.trans (hv_bd.trans ((mul_le_mul h2p hsq (Real.sqrt_nonneg _) (sq_nonneg _)).trans_eq
      (mul_one _)))
  have hb_rho : ‖b‖ ≤ ρ := hb_norm.trans (by
    simpa [pow_one] using pow_le_pow_of_le_one hρ0 hρ1 (by norm_num : 1 ≤ 2))
  have hab : ‖a‖ + ‖b‖ ≤ (‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) * ρ := by linarith
  have halg := algConst_sub_one_le_waveAlgBound hk₀ hs0 hs1
  have halg_nn := PeriodicBox.algConst_nonneg box2PiLen (s - 1)
  have hbr := norm_waveBinomialRest_le (by linarith : 1 < s - 1) (2 * p + 1)
    (odd_two_mul_add_one p) a b
  rw [Nat.add_sub_cancel] at hbr
  have hawb := (waveAlgBound_pos k₀).le
  have hsin_nn : 0 ≤ (‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) * ρ := by positivity
  have h2p_nn : (0 : ℝ) ≤ (2 * p + 1 : ℕ) := Nat.cast_nonneg _
  calc ‖bifF hs p ρ v‖
      ≤ ((2 * p + 1 : ℕ) : ℝ) * waveAlgBound k₀ ^ (2 * p) *
          ((‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) * ρ) ^ (2 * p) * ρ ^ 2 := by
          refine hbr.trans ?_; gcongr
    _ = bifFConst p k₀ * ρ ^ (2 * p + 2) := by
        dsimp [bifFConst]; rw [mul_pow, pow_add]; push_cast; ring

/-- Divided remainder norm bound `‖bifF hs p ρ v‖ / ρ ≤ bifFConst p k₀ * ρ^{2p + 1}` for
`v ∈ rangeBall s p ρ`. -/
theorem norm_bifF_div_rho_le_of_mem {s ρ : ℝ} {p k₀ : ℕ} (hp : 1 ≤ p) (hk₀ : 2 ≤ k₀)
    (hs0 : (k₀ : ℝ) + 10 ≤ s) (hs1 : s ≤ (k₀ : ℝ) + 20) (hs : 2 < s) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {v : WaveV s} (hv : v ∈ rangeBall s p ρ) :
    ‖bifF hs p ρ v‖ / ρ ≤ bifFConst p k₀ * ρ ^ (2 * p + 1) := by
  have hle := norm_bifF_le_of_mem hp hk₀ hs0 hs1 hs hρ0.le hρ1 hv
  rw [div_le_iff₀ hρ0]
  calc ‖bifF hs p ρ v‖ ≤ bifFConst p k₀ * ρ ^ (2 * p + 2) := hle
    _ = bifFConst p k₀ * ρ ^ (2 * p + 1) * ρ := by rw [pow_succ]; ring

/-- Divided pointwise evaluation bound `|evalReal (bifF hs p ρ v) z| / ρ ≤
(waveAlgBound k₀ * bifFConst p k₀) * ρ^{2p + 1}` for `v ∈ rangeBall s p ρ`. -/
theorem abs_evalReal_bifF_div_rho_le_of_mem {s ρ : ℝ} {p k₀ : ℕ} (hp : 1 ≤ p) (hk₀ : 2 ≤ k₀)
    (hs0 : (k₀ : ℝ) + 10 ≤ s) (hs1 : s ≤ (k₀ : ℝ) + 20) (hs : 2 < s) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    {v : WaveV s} (hv : v ∈ rangeBall s p ρ) (z : Fin 2 → ℝ) :
    |evalReal (bifF hs p ρ v) z| / ρ ≤ (waveAlgBound k₀ * bifFConst p k₀) * ρ ^ (2 * p + 1) := by
  have hev := abs_evalReal_le (by linarith : 1 < s - 1) (bifF hs p ρ v) z
  have hemb := embeddingConst_sub_one_le_waveAlgBound hk₀ hs0 hs1
  have hnorm := norm_bifF_div_rho_le_of_mem hp hk₀ hs0 hs1 hs hρ0 hρ1 hv
  calc |evalReal (bifF hs p ρ v) z| / ρ
      ≤ (PeriodicBox.embeddingConst box2PiLen (s - 1) * ‖bifF hs p ρ v‖) / ρ :=
        div_le_div_of_nonneg_right hev hρ0.le
    _ ≤ (waveAlgBound k₀ * ‖bifF hs p ρ v‖) / ρ := by gcongr
    _ = waveAlgBound k₀ * (‖bifF hs p ρ v‖ / ρ) := by ring
    _ ≤ waveAlgBound k₀ * (bifFConst p k₀ * ρ ^ (2 * p + 1)) :=
        mul_le_mul_of_nonneg_left hnorm (waveAlgBound_pos k₀).le
    _ = (waveAlgBound k₀ * bifFConst p k₀) * ρ ^ (2 * p + 1) := by ring

/-- Remainder estimate `‖F(ρ, v)‖_{V^{s-1}} / ρ ≤ C(k₀, m, p) ρ^{2p+1}` and pointwise
`|F(ρ, t, x)| / ρ ≤ C(k₀, m, p) ρ^{2p+1}` at the range solution. -/
theorem Fest {m : ℝ} (hm : 0 < m) (hm_irr : Irrational m) {p k₀ : ℕ} (hp : 1 ≤ p)
    (hk₀ : 2 ≤ k₀) :
    ∃ δ > 0, ∃ M > 0, M ≤ 1 ∧ ∃ C > 0, ∀ {ω W₀ W₁ α ρ s : ℝ},
      0 < W₀ → 1 < W₀ ^ 2 → W₀ ^ 2 < 1 + m → 1 + m < W₁ ^ 2 → W₁ ^ 2 < m + 2 →
      W₁ ^ 2 - W₀ ^ 2 < δ → W₀ ≤ ω → ω ≤ W₁ → 0 < ρ → ρ < M →
      W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 ≤ α →
      (k₀ : ℝ) + 10 ≤ s → s ≤ (k₀ : ℝ) + 20 →
      ∀ hs : 2 < s,
        ‖bifF hs p ρ (rangeSol m ω α s hs p ρ)‖ / ρ ≤ C * ρ ^ (2 * p + 1) ∧
        ∀ z : Fin 2 → ℝ,
          |evalReal (bifF hs p ρ (rangeSol m ω α s hs p ρ)) z| / ρ ≤ C * ρ ^ (2 * p + 1) := by
  obtain ⟨δ, hδ, M, hM, hM1, hcon⟩ := contraction hm hm_irr hp hk₀
  let C : ℝ := (1 + waveAlgBound k₀) * bifFConst p k₀
  have hawb := waveAlgBound_pos k₀
  have hF := bifFConst_pos p k₀
  refine ⟨δ, hδ, M, hM, hM1, C, by positivity, ?_⟩
  intro ω W₀ W₁ α ρ s hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ_lt hω0 hω1 hρ0 hρM hα hs0 hs1 hs
  obtain ⟨hmap, hlip, _⟩ := hcon hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ_lt hω0 hω1 hρ0 hρM hα
    hs0 hs1 hs
  obtain ⟨hv_mem, _, _⟩ := rangeSol_spec_of_contraction hs hρ0.le hmap hlip
  have hρ1 : ρ ≤ 1 := (hρM.trans_le hM1).le
  have h1 := norm_bifF_div_rho_le_of_mem hp hk₀ hs0 hs1 hs hρ0 hρ1 hv_mem
  have h2 := abs_evalReal_bifF_div_rho_le_of_mem hp hk₀ hs0 hs1 hs hρ0 hρ1 hv_mem
  refine ⟨h1.trans ?_, fun z ↦ (h2 z).trans ?_⟩ <;>
  · have hC1 : bifFConst p k₀ ≤ C := by dsimp [C]; nlinarith
    have hC2 : waveAlgBound k₀ * bifFConst p k₀ ≤ C := by dsimp [C]; nlinarith
    gcongr

end RemainderEstimates

/-! ### 3. Damping Bifurcation Contraction `\mathcal{B}` and Continuity of `α(ω, ρ)` -/

section AlphaFixedPoint

/-- Constant `(2 / π) * bifFConst p k₀` bounding normalized Fourier coefficients of `bifF / ρ`. -/
def bifBCoeffConst (p k₀ : ℕ) : ℝ := (2 / Real.pi) * bifFConst p k₀

theorem bifBCoeffConst_def (p k₀ : ℕ) :
    bifBCoeffConst p k₀ = (2 / Real.pi) * bifFConst p k₀ := rfl

theorem bifBCoeffConst_pos (p k₀ : ℕ) : 0 < bifBCoeffConst p k₀ := by
  have := bifFConst_pos p k₀
  dsimp [bifBCoeffConst]
  positivity

/-- Damping fixed-point map
`\mathcal{B}(α) = ω^{2p} thetaNorm p ρ^{2p} - (ω^{2p} / ρ) sinSinCoeff(F)`. -/
def bifMapB (m ω s : ℝ) (hs : 2 < s) (p : ℕ) (ρ α : ℝ) : ℝ :=
  ω ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) -
    (ω ^ (2 * p) / ρ) * sinSinCoeff (bifF hs p ρ (rangeSol m ω α s hs p ρ))

theorem bifMapB_def (m ω s : ℝ) (hs : 2 < s) (p : ℕ) (ρ α : ℝ) :
    bifMapB m ω s hs p ρ α = ω ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) -
      (ω ^ (2 * p) / ρ) * sinSinCoeff (bifF hs p ρ (rangeSol m ω α s hs p ρ)) := rfl

/-- Closed invariant damping interval `[W₀^{2p} thetaNorm p ρ^{2p}/2,
W₁^{2p} thetaNorm p ρ^{2p} + C_B W₁^{2p} ρ^{2p+1}]`. -/
def bifInterval (W₀ W₁ ρ : ℝ) (p k₀ : ℕ) : Set ℝ :=
  Set.Icc ((1 / 2 : ℝ) * W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p))
    (W₁ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) +
      bifBCoeffConst p k₀ * W₁ ^ (2 * p) * ρ ^ (2 * p + 1))

theorem bifInterval_def (W₀ W₁ ρ : ℝ) (p k₀ : ℕ) :
    bifInterval W₀ W₁ ρ p k₀ = Set.Icc ((1 / 2 : ℝ) * W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p))
      (W₁ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) +
        bifBCoeffConst p k₀ * W₁ ^ (2 * p) * ρ ^ (2 * p + 1)) := rfl

/-- Inclusion of `bifInterval W₀ W₁ ρ p k₀` into `[W₀^{2p} thetaNorm p ρ^{2p} / 4, ∞)` when
`0 ≤ W₀` and `0 ≤ ρ`. -/
theorem bifInterval_subset_Ici {W₀ W₁ ρ : ℝ} {p k₀ : ℕ} (hW₀ : 0 ≤ W₀) (hρ : 0 ≤ ρ) :
    bifInterval W₀ W₁ ρ p k₀ ⊆ Set.Ici (W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4) := by
  intro α hα
  rw [bifInterval_def, mem_Icc] at hα
  rw [mem_Ici]
  have hθ := (thetaNorm_pos p).le
  have hnn : 0 ≤ W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) := by positivity
  linarith [hα.1]

/-- Membership of the left endpoint `(1 / 2) W₀^{2p} thetaNorm p ρ^{2p}` in
`bifInterval W₀ W₁ ρ p k₀` when `0 ≤ W₀ ≤ W₁` and `0 ≤ ρ`. -/
theorem left_mem_bifInterval {W₀ W₁ ρ : ℝ} {p k₀ : ℕ} (hW₀ : 0 ≤ W₀) (hW01 : W₀ ≤ W₁)
    (hρ : 0 ≤ ρ) :
    (1 / 2 : ℝ) * W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) ∈ bifInterval W₀ W₁ ρ p k₀ := by
  rw [bifInterval_def, mem_Icc]
  refine ⟨le_rfl, ?_⟩
  have hW : W₀ ^ (2 * p) ≤ W₁ ^ (2 * p) := pow_le_pow_left₀ hW₀ hW01 _
  have hW₁_nn : 0 ≤ W₁ := hW₀.trans hW01
  have hθ := (thetaNorm_pos p).le
  have hB := (bifBCoeffConst_pos p k₀).le
  have hnn : 0 ≤ W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) := by positivity
  have htail : 0 ≤ bifBCoeffConst p k₀ * W₁ ^ (2 * p) * ρ ^ (2 * p + 1) := by positivity
  have h1 :
      W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) ≤ W₁ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) := by
    gcongr
  linarith

private lemma abs_sub_bifMapB_main_le {ω W₀ W₁ ρ s : ℝ} {p k₀ : ℕ} (hp : 1 ≤ p) (hk₀ : 2 ≤ k₀)
    (hW₀ : 0 < W₀) (hω0 : W₀ ≤ ω) (hω1 : ω ≤ W₁) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hs0 : (k₀ : ℝ) + 10 ≤ s) (hs1 : s ≤ (k₀ : ℝ) + 20) (hs : 2 < s) {v : WaveV s}
    (hv : v ∈ rangeBall s p ρ) :
    |(ω ^ (2 * p) / ρ) * sinSinCoeff (bifF hs p ρ v)| ≤
      bifBCoeffConst p k₀ * W₁ ^ (2 * p) * ρ ^ (2 * p + 1) := by
  have hω_pos : 0 < ω := lt_of_lt_of_le hW₀ hω0
  have hsin := abs_sinSinCoeff_le (by linarith : 0 ≤ s - 1) (bifF hs p ρ v)
  have hF := norm_bifF_div_rho_le_of_mem hp hk₀ hs0 hs1 hs hρ0 hρ1 hv
  have hωp : ω ^ (2 * p) ≤ W₁ ^ (2 * p) := pow_le_pow_left₀ hω_pos.le hω1 _
  have hdiv : |sinSinCoeff (bifF hs p ρ v)| / ρ ≤ bifBCoeffConst p k₀ * ρ ^ (2 * p + 1) := by
    calc |sinSinCoeff (bifF hs p ρ v)| / ρ
        ≤ ((2 / Real.pi) * ‖bifF hs p ρ v‖) / ρ := div_le_div_of_nonneg_right hsin hρ0.le
      _ = (2 / Real.pi) * (‖bifF hs p ρ v‖ / ρ) := by ring
      _ ≤ (2 / Real.pi) * (bifFConst p k₀ * ρ ^ (2 * p + 1)) := by gcongr
      _ = bifBCoeffConst p k₀ * ρ ^ (2 * p + 1) := by dsimp [bifBCoeffConst]; ring
  rw [abs_mul, abs_div, abs_of_nonneg (pow_nonneg hω_pos.le _), abs_of_nonneg hρ0.le]
  calc (ω ^ (2 * p) / ρ) * |sinSinCoeff (bifF hs p ρ v)|
      = ω ^ (2 * p) * (|sinSinCoeff (bifF hs p ρ v)| / ρ) := by ring
    _ ≤ W₁ ^ (2 * p) * (bifBCoeffConst p k₀ * ρ ^ (2 * p + 1)) :=
        mul_le_mul hωp hdiv (by positivity) (pow_nonneg (hW₀.le.trans hω0 |>.trans hω1) _)
    _ = bifBCoeffConst p k₀ * W₁ ^ (2 * p) * ρ ^ (2 * p + 1) := by ring

private lemma bifMapB_mapsTo_of_ball {m ω W₀ W₁ ρ s : ℝ} {p k₀ : ℕ} (hW₀ : 0 < W₀)
    (hW₀_gt : 1 < W₀ ^ 2) (hW₁_lt : W₁ ^ 2 < m + 2) (hω0 : W₀ ≤ ω) (hω1 : ω ≤ W₁)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hp : 1 ≤ p) (hk₀ : 2 ≤ k₀) (hs0 : (k₀ : ℝ) + 10 ≤ s)
    (hs1 : s ≤ (k₀ : ℝ) + 20) (hs : 2 < s)
    (hρ_lb : ρ ≤ thetaNorm p / (2 * ((m + 2) ^ p * bifBCoeffConst p k₀ + 1)))
    (hsol_mem : ∀ α ∈ bifInterval W₀ W₁ ρ p k₀, rangeSol m ω α s hs p ρ ∈ rangeBall s p ρ) :
    MapsTo (bifMapB m ω s hs p ρ) (bifInterval W₀ W₁ ρ p k₀) (bifInterval W₀ W₁ ρ p k₀) := by
  intro α hα
  have hθ := thetaNorm_pos p
  have hB := bifBCoeffConst_pos p k₀
  have hm2 : 0 ≤ m + 2 := (sq_nonneg W₁).trans hW₁_lt.le
  have hW₀_1 : 1 < W₀ := (one_lt_sq_iff₀ hW₀.le).1 hW₀_gt
  have hW₀_pow : 1 ≤ W₀ ^ (2 * p) := one_le_pow₀ hW₀_1.le
  have hW₁_pow : W₁ ^ (2 * p) ≤ (m + 2) ^ p := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hW₁_lt.le p
  have hω_pos : 0 < ω := lt_of_lt_of_le hW₀ hω0
  have hrem := abs_sub_bifMapB_main_le hp hk₀ hW₀ hω0 hω1 hρ0 hρ1 hs0 hs1 hs (hsol_mem α hα)
  have hrem_abs := abs_le.1 hrem
  have htail_le : bifBCoeffConst p k₀ * W₁ ^ (2 * p) * ρ ≤
      (1 / 2 : ℝ) * W₀ ^ (2 * p) * thetaNorm p := by
    have h1 : ((m + 2) ^ p * bifBCoeffConst p k₀) * ρ ≤ thetaNorm p / 2 := by
      have hlt1 : ((m + 2) ^ p * bifBCoeffConst p k₀) * ρ ≤
          ((m + 2) ^ p * bifBCoeffConst p k₀) *
            (thetaNorm p / (2 * ((m + 2) ^ p * bifBCoeffConst p k₀ + 1))) :=
        mul_le_mul_of_nonneg_left hρ_lb (by positivity)
      refine hlt1.trans ?_
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith
    calc bifBCoeffConst p k₀ * W₁ ^ (2 * p) * ρ
        ≤ bifBCoeffConst p k₀ * (m + 2) ^ p * ρ := by gcongr
      _ = ((m + 2) ^ p * bifBCoeffConst p k₀) * ρ := by ring
      _ ≤ thetaNorm p / 2 := h1
      _ = (1 / 2 : ℝ) * 1 * thetaNorm p := by ring
      _ ≤ (1 / 2 : ℝ) * W₀ ^ (2 * p) * thetaNorm p := by gcongr
  rw [bifInterval_def, mem_Icc, bifMapB_def]
  have hω_pow_lo : W₀ ^ (2 * p) ≤ ω ^ (2 * p) := pow_le_pow_left₀ hW₀.le hω0 _
  have hω_pow_hi : ω ^ (2 * p) ≤ W₁ ^ (2 * p) := pow_le_pow_left₀ hω_pos.le hω1 _
  refine ⟨?_, ?_⟩
  · calc (1 / 2 : ℝ) * W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p)
        = (W₀ ^ (2 * p) * thetaNorm p - (1 / 2 : ℝ) * W₀ ^ (2 * p) * thetaNorm p) *
            ρ ^ (2 * p) := by ring
      _ ≤ (W₀ ^ (2 * p) * thetaNorm p - bifBCoeffConst p k₀ * W₁ ^ (2 * p) * ρ) *
            ρ ^ (2 * p) := by gcongr
      _ = W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) -
            bifBCoeffConst p k₀ * W₁ ^ (2 * p) * ρ ^ (2 * p + 1) := by rw [pow_succ]; ring
      _ ≤ ω ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) -
            (ω ^ (2 * p) / ρ) * sinSinCoeff (bifF hs p ρ (rangeSol m ω α s hs p ρ)) := by
          have hlt1 : W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) ≤
              ω ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) := by gcongr
          linarith [hrem_abs.2]
  · have hlt2 : ω ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) ≤
        W₁ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) := by gcongr
    linarith [hrem_abs.1]

private lemma bifMapB_hasDerivAt_bound {m ω W₀ W₁ ρ s C_v : ℝ} {p k₀ : ℕ} (hW₀ : 0 < W₀)
    (hW₁_lt : W₁ ^ 2 < m + 2) (hω0 : W₀ ≤ ω) (hω1 : ω ≤ W₁) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hp : 1 ≤ p) (hk₀ : 2 ≤ k₀) (hs0 : (k₀ : ℝ) + 10 ≤ s) (hs1 : s ≤ (k₀ : ℝ) + 20)
    (hs : 2 < s) (hC_v_nn : 0 ≤ C_v)
    (hρ_lip : Real.sqrt ρ ≤ 1 / (2 * ((m + 2) ^ p * bifBCoeffConst p k₀ * C_v + 1)))
    (hder : ∀ α ∈ bifInterval W₀ W₁ ρ p k₀, ∃ v' : WaveV s,
      HasDerivAt (fun a ↦ rangeSol m ω a s hs p ρ) v' α ∧ ‖v'‖ ≤ C_v * Real.sqrt ρ)
    (hsol_mem : ∀ α ∈ bifInterval W₀ W₁ ρ p k₀, rangeSol m ω α s hs p ρ ∈ rangeBall s p ρ) :
    ∀ α ∈ bifInterval W₀ W₁ ρ p k₀,
      ∃ b' : ℝ, HasDerivAt (bifMapB m ω s hs p ρ) b' α ∧ |b'| ≤ 1 / 2 := by
  intro α hα
  have hW₁_pow : W₁ ^ (2 * p) ≤ (m + 2) ^ p := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hW₁_lt.le p
  have hω_pos : 0 < ω := lt_of_lt_of_le hW₀ hω0
  obtain ⟨v', hv', hv'_bd⟩ := hder α hα
  have hv_mem := hsol_mem α hα
  have hF_drv := hasDerivAt_bifF hs p ρ hv'
  let L : WaveX (s - 1) →L[ℝ] ℝ := sinSinCoeffCLM (by linarith : 0 ≤ s - 1)
  have hS_drv : HasDerivAt (fun a ↦ L (bifF hs p ρ (rangeSol m ω a s hs p ρ)))
      (L (waveOddPowDerivTerm (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
        (rangeInput s ρ (rangeSol m ω α s hs p ρ)) (waveVToX (s - 1) (waveDtV s v')))) α :=
    L.hasFDerivAt.comp_hasDerivAt α hF_drv
  have hB_drv : HasDerivAt (bifMapB m ω s hs p ρ)
      (-(ω ^ (2 * p) / ρ * L (waveOddPowDerivTerm (by linarith : 1 < s - 1) (2 * p + 1)
        (odd_two_mul_add_one p) (rangeInput s ρ (rangeSol m ω α s hs p ρ))
        (waveVToX (s - 1) (waveDtV s v'))))) α := by
    have hc := (hS_drv.const_mul (ω ^ (2 * p) / ρ)).const_sub
      (ω ^ (2 * p) * thetaNorm p * ρ ^ (2 * p))
    exact hc.congr_of_eventuallyEq (Eventually.of_forall fun a ↦ by simp [bifMapB_def, L])
  refine ⟨_, hB_drv, ?_⟩
  set term := waveOddPowDerivTerm (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p)
    (rangeInput s ρ (rangeSol m ω α s hs p ρ)) (waveVToX (s - 1) (waveDtV s v'))
  have hterm_le : ‖term‖ ≤ bifFConst p k₀ * ρ ^ (2 * p) * (C_v * Real.sqrt ρ) := by
    have h1 := norm_waveOddPowDerivTerm_le (by linarith : 1 < s - 1) (2 * p + 1)
      (odd_two_mul_add_one p) (rangeInput s ρ (rangeSol m ω α s hs p ρ))
      (waveVToX (s - 1) (waveDtV s v'))
    rw [Nat.add_sub_cancel] at h1
    have hin : ‖rangeInput s ρ (rangeSol m ω α s hs p ρ)‖ ≤
        (‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) * ρ := by
      have hx1 := norm_rangeInput_le hs1 hρ0.le (rangeSol m ω α s hs p ρ)
      have hv1 : ‖rangeSol m ω α s hs p ρ‖ ≤ ρ := by
        have := mem_rangeBall_iff.1 hv_mem
        have h2p : ρ ^ (2 * p) ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
        have hsq : Real.sqrt ρ ≤ 1 := Real.sqrt_le_one.2 hρ1
        rw [pow_one] at h2p
        exact this.trans ((mul_le_mul h2p hsq (Real.sqrt_nonneg _) hρ0.le).trans_eq (mul_one ρ))
      linarith
    have hdv : ‖waveVToX (s - 1) (waveDtV s v')‖ ≤ C_v * Real.sqrt ρ := by
      rw [norm_waveVToX]; exact (norm_waveDtV_le s v').trans hv'_bd
    have halg := algConst_sub_one_le_waveAlgBound hk₀ hs0 hs1
    have halg_nn := PeriodicBox.algConst_nonneg box2PiLen (s - 1)
    have hawb := (waveAlgBound_pos k₀).le
    have hsin_nn : 0 ≤ (‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) * ρ := by positivity
    have h2p_nn : (0 : ℝ) ≤ (2 * p + 1 : ℕ) := Nat.cast_nonneg _
    calc ‖term‖
        ≤ ((2 * p + 1 : ℕ) : ℝ) * waveAlgBound k₀ ^ (2 * p) *
            ((‖sinSinMode ((k₀ : ℝ) + 19) 1 1‖ + 1) * ρ) ^ (2 * p) * (C_v * Real.sqrt ρ) := by
          refine h1.trans ?_; gcongr
      _ = bifFConst p k₀ * ρ ^ (2 * p) * (C_v * Real.sqrt ρ) := by
          dsimp [bifFConst]; rw [mul_pow]; push_cast; ring
  have hL_le : |L term| ≤ (2 / Real.pi) * (bifFConst p k₀ * ρ ^ (2 * p) * (C_v * Real.sqrt ρ)) :=
    (abs_sinSinCoeff_le (by linarith : 0 ≤ s - 1) term).trans
      (mul_le_mul_of_nonneg_left hterm_le (by positivity))
  have hm2 : 0 ≤ m + 2 := (sq_nonneg W₁).trans hW₁_lt.le
  let D : ℝ := (m + 2) ^ p * bifBCoeffConst p k₀ * C_v
  have hD_nn : 0 ≤ D := by have := (bifBCoeffConst_pos p k₀).le; positivity
  have hD_sqrt : D * Real.sqrt ρ ≤ 1 / 2 := by
    have h1 : D * Real.sqrt ρ ≤ D * (1 / (2 * (D + 1))) := mul_le_mul_of_nonneg_left hρ_lip hD_nn
    refine h1.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) zero_lt_two]
    linarith
  have hdiv_pow : ρ ^ (2 * p) / ρ = ρ ^ (2 * p - 1) := by
    conv_lhs => rw [show 2 * p = (2 * p - 1) + 1 by omega, pow_succ]
    field_simp [hρ0.ne']
  have hpow_le : ρ ^ (2 * p - 1) ≤ 1 := pow_le_one₀ hρ0.le hρ1
  have hω_pow : ω ^ (2 * p) ≤ (m + 2) ^ p := (pow_le_pow_left₀ hω_pos.le hω1 _).trans hW₁_pow
  have hB := (bifBCoeffConst_pos p k₀).le
  rw [abs_neg, abs_mul, abs_div, abs_of_nonneg (pow_nonneg hω_pos.le _), abs_of_nonneg hρ0.le]
  calc (ω ^ (2 * p) / ρ) * |L term|
      ≤ (ω ^ (2 * p) / ρ) * ((2 / Real.pi) *
          (bifFConst p k₀ * ρ ^ (2 * p) * (C_v * Real.sqrt ρ))) :=
        mul_le_mul_of_nonneg_left hL_le (by positivity)
    _ = ω ^ (2 * p) * bifBCoeffConst p k₀ * C_v * (ρ ^ (2 * p) / ρ) * Real.sqrt ρ := by
        dsimp [bifBCoeffConst]; ring
    _ ≤ (m + 2) ^ p * bifBCoeffConst p k₀ * C_v * 1 * Real.sqrt ρ := by rw [hdiv_pow]; gcongr
    _ = D * Real.sqrt ρ := by dsimp [D]; ring
    _ ≤ 1 / 2 := hD_sqrt

/-- Self-mapping and `1 / 2`-contraction of `bifMapB` on `bifInterval W₀ W₁ ρ p k₀` for
irrational `m > 0`, `1 ≤ p`, `2 ≤ k₀`, `s ∈ [k₀ + 10, k₀ + 20]`, narrow `[W₀, W₁]` around
`√(1 + m)`, and small `0 < ρ < M`. -/
theorem bifMapB_contraction {m : ℝ} (hm : 0 < m) (hm_irr : Irrational m) {p k₀ : ℕ}
    (hp : 1 ≤ p) (hk₀ : 2 ≤ k₀) :
    ∃ δ > 0, ∃ M > 0, M ≤ 1 ∧ ∀ {ω W₀ W₁ ρ s : ℝ},
      0 < W₀ → 1 < W₀ ^ 2 → W₀ ^ 2 < 1 + m → 1 + m < W₁ ^ 2 → W₁ ^ 2 < m + 2 →
      W₁ ^ 2 - W₀ ^ 2 < δ → W₀ ≤ ω → ω ≤ W₁ → 0 < ρ → ρ < M →
      (k₀ : ℝ) + 10 ≤ s → s ≤ (k₀ : ℝ) + 20 →
      ∀ hs : 2 < s,
        MapsTo (bifMapB m ω s hs p ρ) (bifInterval W₀ W₁ ρ p k₀) (bifInterval W₀ W₁ ρ p k₀) ∧
        ∀ α₁ ∈ bifInterval W₀ W₁ ρ p k₀, ∀ α₂ ∈ bifInterval W₀ W₁ ρ p k₀,
          |bifMapB m ω s hs p ρ α₁ - bifMapB m ω s hs p ρ α₂| ≤ (1 / 2 : ℝ) * |α₁ - α₂| := by
  obtain ⟨δ₀, hδ₀, M₀, hM₀, hM₀_1, hcon⟩ := contraction hm hm_irr hp hk₀
  obtain ⟨δ₁, hδ₁, M₁, hM₁, hM₁_1, C_v, hC_v, hder⟩ := est_der_rangeeq hm hm_irr hp hk₀
  have hθ := thetaNorm_pos p
  have hB := bifBCoeffConst_pos p k₀
  let M_lb : ℝ := thetaNorm p / (2 * ((m + 2) ^ p * bifBCoeffConst p k₀ + 1))
  let D : ℝ := (m + 2) ^ p * bifBCoeffConst p k₀ * C_v
  let M_lip : ℝ := (1 / (2 * (D + 1))) ^ 2
  let M : ℝ := min (min M₀ M₁) (min M_lb M_lip)
  have hM : 0 < M := by dsimp [M, M_lb, M_lip]; positivity
  have hM1 : M ≤ 1 := ((min_le_left _ _).trans (min_le_left _ _)).trans hM₀_1
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, M, hM, hM1, ?_⟩
  intro ω W₀ W₁ ρ s hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ hω0 hω1 hρ0 hρM hs0 hs1 hs
  have hρ_M₀ : ρ < M₀ := hρM.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_M₁ : ρ < M₁ := hρM.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρ1 : ρ ≤ 1 := (hρM.trans_le hM1).le
  have hδ_0 : W₁ ^ 2 - W₀ ^ 2 < δ₀ := hδ.trans_le (min_le_left _ _)
  have hδ_1 : W₁ ^ 2 - W₀ ^ 2 < δ₁ := hδ.trans_le (min_le_right _ _)
  have hsol_mem : ∀ α ∈ bifInterval W₀ W₁ ρ p k₀, rangeSol m ω α s hs p ρ ∈ rangeBall s p ρ :=
    fun α hα ↦
      let ⟨hmp, hlp, _⟩ := hcon hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ_0 hω0 hω1 hρ0 hρ_M₀
        (bifInterval_subset_Ici hW₀.le hρ0.le hα) hs0 hs1 hs
      (rangeSol_spec_of_contraction hs hρ0.le hmp hlp).1
  have hρ_lb : ρ ≤ M_lb := hρM.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hmap := bifMapB_mapsTo_of_ball hW₀ hW₀_gt hW₁_lt hω0 hω1 hρ0 hρ1 hp hk₀ hs0 hs1 hs
    hρ_lb hsol_mem
  have hρ_lip : Real.sqrt ρ ≤ 1 / (2 * (D + 1)) := by
    have h1 : ρ ≤ (1 / (2 * (D + 1))) ^ 2 :=
      hρM.le.trans ((min_le_right _ _).trans (min_le_right _ _))
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hder_int : ∀ α ∈ bifInterval W₀ W₁ ρ p k₀, ∃ v' : WaveV s,
      HasDerivAt (fun a ↦ rangeSol m ω a s hs p ρ) v' α ∧ ‖v'‖ ≤ C_v * Real.sqrt ρ := by
    intro α hα
    have h1 : (1 / 2 : ℝ) * W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) ≤ α := by
      rw [bifInterval_def, mem_Icc] at hα; exact hα.1
    have hpos : 0 < W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) := by
      have := pow_pos hW₀ (2 * p); have := pow_pos hρ0 (2 * p); positivity
    exact hder hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ_1 hω0 hω1 hρ0 hρ_M₁ (by linarith) hs0 hs1 hs
  have hdrv := bifMapB_hasDerivAt_bound hW₀ hW₁_lt hω0 hω1 hρ0 hρ1 hp hk₀ hs0 hs1 hs hC_v.le
    hρ_lip hder_int hsol_mem
  choose b' hdrv_at hdrv_bd using hdrv
  classical
  let g' : ℝ → ℝ := fun α ↦ if h : α ∈ bifInterval W₀ W₁ ρ p k₀ then b' α h else 0
  have hlip : ∀ α₁ ∈ bifInterval W₀ W₁ ρ p k₀, ∀ α₂ ∈ bifInterval W₀ W₁ ρ p k₀,
      |bifMapB m ω s hs p ρ α₁ - bifMapB m ω s hs p ρ α₂| ≤ (1 / 2 : ℝ) * |α₁ - α₂| := by
    intro α₁ hα₁ α₂ hα₂
    rw [abs_sub_comm (bifMapB _ _ _ _ _ _ α₁), abs_sub_comm α₁ α₂,
      ← Real.norm_eq_abs (bifMapB _ _ _ _ _ _ α₂ - _), ← Real.norm_eq_abs (α₂ - α₁)]
    refine Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := g')
      (fun α hα ↦ by
        rw [← bifInterval_def] at hα
        dsimp only [g']; rw [dite_eq_left hα]; exact (hdrv_at α hα).hasDerivWithinAt)
      (fun α hα ↦ by
        rw [← bifInterval_def] at hα
        dsimp only [g']; rw [dite_eq_left hα, Real.norm_eq_abs]; exact hdrv_bd α hα)
      (convex_Icc _ _) hα₁ hα₂
  exact ⟨hmap, hlip⟩

/-- Unique fixed point `α(ω, ρ)` of `\mathcal{B}` inside `bifInterval W₀ W₁ ρ p k₀`. -/
def bifAlpha (m ω s : ℝ) (hs : 2 < s) (p k₀ : ℕ) (ρ W₀ W₁ : ℝ) : ℝ := by
  classical
  exact if h : ∃ (hmem : (1 / 2 : ℝ) * W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) ∈
      bifInterval W₀ W₁ ρ p k₀)
      (hmap : MapsTo (bifMapB m ω s hs p ρ) (bifInterval W₀ W₁ ρ p k₀) (bifInterval W₀ W₁ ρ p k₀)),
      ContractingWith (1 / 2 : NNReal) (hmap.restrict _ _ _) then
    ContractingWith.efixedPoint' (bifMapB m ω s hs p ρ)
      isClosed_Icc.isComplete h.2.choose h.2.choose_spec
      ((1 / 2 : ℝ) * W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p)) h.choose (edist_ne_top _ _)
  else 0

/-- Specification of `bifAlpha`: lies in `bifInterval`, solves `\mathcal{B}(α) = α`, and is the
unique fixed point inside `bifInterval`. -/
theorem bifAlpha_spec_of_contraction {m ω s ρ W₀ W₁ : ℝ} {hs : 2 < s} {p k₀ : ℕ}
    (hmem₀ : (1 / 2 : ℝ) * W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) ∈ bifInterval W₀ W₁ ρ p k₀)
    (hmap : MapsTo (bifMapB m ω s hs p ρ) (bifInterval W₀ W₁ ρ p k₀) (bifInterval W₀ W₁ ρ p k₀))
    (hlip : ∀ α₁ ∈ bifInterval W₀ W₁ ρ p k₀, ∀ α₂ ∈ bifInterval W₀ W₁ ρ p k₀,
      |bifMapB m ω s hs p ρ α₁ - bifMapB m ω s hs p ρ α₂| ≤ (1 / 2 : ℝ) * |α₁ - α₂|) :
    bifAlpha m ω s hs p k₀ ρ W₀ W₁ ∈ bifInterval W₀ W₁ ρ p k₀ ∧
      bifMapB m ω s hs p ρ (bifAlpha m ω s hs p k₀ ρ W₀ W₁) =
        bifAlpha m ω s hs p k₀ ρ W₀ W₁ ∧
      ∀ α ∈ bifInterval W₀ W₁ ρ p k₀, bifMapB m ω s hs p ρ α = α →
        α = bifAlpha m ω s hs p k₀ ρ W₀ W₁ := by
  classical
  have hcw : ContractingWith (1 / 2 : NNReal) (hmap.restrict _ _ _) :=
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      simpa [Subtype.dist_eq, Real.dist_eq, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] using
        hlip a ha b hb⟩
  have hcond : ∃ (hmem : (1 / 2 : ℝ) * W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) ∈
      bifInterval W₀ W₁ ρ p k₀)
      (hmap' : MapsTo (bifMapB m ω s hs p ρ) (bifInterval W₀ W₁ ρ p k₀) (bifInterval W₀ W₁ ρ p k₀)),
      ContractingWith (1 / 2 : NNReal) (hmap'.restrict _ _ _) := ⟨hmem₀, hmap, hcw⟩
  have hdef : bifAlpha m ω s hs p k₀ ρ W₀ W₁ =
      ContractingWith.efixedPoint' (bifMapB m ω s hs p ρ)
        isClosed_Icc.isComplete hcond.2.choose hcond.2.choose_spec
        ((1 / 2 : ℝ) * W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p)) hcond.choose
        (edist_ne_top _ _) := by
    dsimp only [bifAlpha]; rw [dite_eq_left hcond]
  have hmem : bifAlpha m ω s hs p k₀ ρ W₀ W₁ ∈ bifInterval W₀ W₁ ρ p k₀ := by
    rw [hdef]; exact ContractingWith.efixedPoint_mem' _ _ _ _ _
  have hfix : bifMapB m ω s hs p ρ (bifAlpha m ω s hs p k₀ ρ W₀ W₁) =
      bifAlpha m ω s hs p k₀ ρ W₀ W₁ := by
    rw [hdef]; exact ContractingWith.efixedPoint_isFixedPt' _ _ _ _ _
  refine ⟨hmem, hfix, fun α hα hfa ↦ ?_⟩
  have hle : |bifAlpha m ω s hs p k₀ ρ W₀ W₁ - α| ≤
      2 * |bifMapB m ω s hs p ρ α - bifMapB m ω s hs p ρ α| := by
    have htri : |bifAlpha m ω s hs p k₀ ρ W₀ W₁ - α| ≤
        |bifMapB m ω s hs p ρ (bifAlpha m ω s hs p k₀ ρ W₀ W₁) - bifMapB m ω s hs p ρ α| +
        |bifMapB m ω s hs p ρ α - bifMapB m ω s hs p ρ α| := by
      rw [hfix, hfa]; simp
    have hlip_a := hlip _ hmem _ hα
    linarith [abs_nonneg (bifMapB m ω s hs p ρ α - bifMapB m ω s hs p ρ α)]
  rw [sub_self, abs_zero, mul_zero] at hle
  exact (sub_eq_zero.1 (abs_eq_zero.1 (le_antisymm hle (abs_nonneg _)))).symm

/-- Continuity of `ω ↦ bifAlpha m ω s hs p k₀ ρ W₀ W₁` on `[W₀, W₁]` under contraction hypotheses
on `rangeMap` and `bifMapB`. -/
theorem continuousOn_bifAlpha {m W₀ W₁ ρ s : ℝ} {p k₀ : ℕ} (hm : 0 < m) (hW₀ : 0 < W₀)
    (hW01 : W₀ ≤ W₁) (hW₁_lt : W₁ ^ 2 < m + 2) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hp : 1 ≤ p)
    (hs1 : s ≤ (k₀ : ℝ) + 20) (hs : 2 < s)
    (hcon_r : ∀ {ω α : ℝ}, W₀ ≤ ω → ω ≤ W₁ →
      W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 ≤ α →
      MapsTo (rangeMap m ω α s hs p ρ) (rangeBall s p ρ) (rangeBall s p ρ) ∧
      (∀ v ∈ rangeBall s p ρ, ∀ w ∈ rangeBall s p ρ,
        ‖rangeMap m ω α s hs p ρ v - rangeMap m ω α s hs p ρ w‖ ≤ (1 / 2 : ℝ) * ‖v - w‖))
    (hcon_b : ∀ {ω : ℝ}, W₀ ≤ ω → ω ≤ W₁ →
      MapsTo (bifMapB m ω s hs p ρ) (bifInterval W₀ W₁ ρ p k₀) (bifInterval W₀ W₁ ρ p k₀) ∧
      ∀ α₁ ∈ bifInterval W₀ W₁ ρ p k₀, ∀ α₂ ∈ bifInterval W₀ W₁ ρ p k₀,
        |bifMapB m ω s hs p ρ α₁ - bifMapB m ω s hs p ρ α₂| ≤ (1 / 2 : ℝ) * |α₁ - α₂|) :
    ContinuousOn (fun ω ↦ bifAlpha m ω s hs p k₀ ρ W₀ W₁) (Set.Icc W₀ W₁) := by
  have hmem₀ := left_mem_bifInterval (k₀ := k₀) (p := p) hW₀.le hW01 hρ0.le
  have hcont_r := continuousOn_rangeSol hm hW₀ hW₁_lt hρ0 hρ1 hp hs1 hs hcon_r
  intro ω₀ hω₀
  rcases hω₀ with ⟨hω₀_0, hω₀_1⟩
  obtain ⟨hmap₀, hlip₀⟩ := hcon_b hω₀_0 hω₀_1
  obtain ⟨hα₀_mem, hα₀_fix, _⟩ := bifAlpha_spec_of_contraction hmem₀ hmap₀ hlip₀
  set α₀ := bifAlpha m ω₀ s hs p k₀ ρ W₀ W₁
  have hα₀_ici : α₀ ∈ Set.Ici (W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4) :=
    bifInterval_subset_Ici hW₀.le hρ0.le hα₀_mem
  have hmap_ω : MapsTo (fun ω : ℝ ↦ (ω, α₀)) (Set.Icc W₀ W₁)
      (Set.Icc W₀ W₁ ×ˢ Set.Ici (W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4)) :=
    fun ω hω ↦ ⟨hω, hα₀_ici⟩
  have hcont_ω : ContinuousWithinAt
      (fun ω ↦ rangeSol m ω α₀ s hs p ρ) (Set.Icc W₀ W₁) ω₀ :=
    ContinuousWithinAt.comp (f := fun ω : ℝ ↦ (ω, α₀))
      (g := fun q : ℝ × ℝ ↦ rangeSol m q.1 q.2 s hs p ρ)
      (hcont_r (ω₀, α₀) ⟨⟨hω₀_0, hω₀_1⟩, hα₀_ici⟩)
      (Continuous.continuousWithinAt (continuous_id.prodMk (continuous_const (y := α₀))))
      hmap_ω
  let L : WaveX (s - 1) →L[ℝ] ℝ := sinSinCoeffCLM (by linarith : 0 ≤ s - 1)
  have hcont_B : ContinuousWithinAt (fun ω ↦ bifMapB m ω s hs p ρ α₀) (Set.Icc W₀ W₁) ω₀ := by
    have hpow : ContinuousWithinAt (fun ω : ℝ ↦ ω ^ (2 * p)) (Set.Icc W₀ W₁) ω₀ :=
      (continuous_pow (2 * p)).continuousWithinAt
    have hsin : ContinuousWithinAt
        (fun ω ↦ L (bifF hs p ρ (rangeSol m ω α₀ s hs p ρ))) (Set.Icc W₀ W₁) ω₀ :=
      (L.continuous.comp (continuous_bifF hs p ρ)).continuousAt.comp_continuousWithinAt hcont_ω
    exact ((hpow.mul continuousWithinAt_const).mul continuousWithinAt_const).sub
      ((hpow.div_const ρ).mul hsin)
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hev : ∀ᶠ ω in 𝓝[Set.Icc W₀ W₁] ω₀,
      2 * |bifMapB m ω s hs p ρ α₀ - bifMapB m ω₀ s hs p ρ α₀| < ε := by
    have ht : Tendsto (fun ω ↦ 2 * |bifMapB m ω s hs p ρ α₀ - bifMapB m ω₀ s hs p ρ α₀|)
        (𝓝[Set.Icc W₀ W₁] ω₀) (𝓝 0) := by
      have h0 : Tendsto (fun ω ↦ |bifMapB m ω s hs p ρ α₀ - bifMapB m ω₀ s hs p ρ α₀|)
          (𝓝[Set.Icc W₀ W₁] ω₀) (𝓝 0) := by
        simpa [Real.dist_eq] using tendsto_iff_norm_sub_tendsto_zero.1 hcont_B
      simpa using (tendsto_const_nhds (x := (2 : ℝ))).mul h0
    exact ht.eventually (gt_mem_nhds hε)
  filter_upwards [self_mem_nhdsWithin, hev] with ω ⟨hω0, hω1⟩ hbd
  obtain ⟨hmap, hlip⟩ := hcon_b hω0 hω1
  obtain ⟨hα_mem, hα_fix, _⟩ := bifAlpha_spec_of_contraction hmem₀ hmap hlip
  have htri : |bifAlpha m ω s hs p k₀ ρ W₀ W₁ - α₀| ≤
      |bifMapB m ω s hs p ρ (bifAlpha m ω s hs p k₀ ρ W₀ W₁) - bifMapB m ω s hs p ρ α₀| +
      |bifMapB m ω s hs p ρ α₀ - bifMapB m ω₀ s hs p ρ α₀| := by
    have heq : bifAlpha m ω s hs p k₀ ρ W₀ W₁ - α₀ =
        (bifMapB m ω s hs p ρ (bifAlpha m ω s hs p k₀ ρ W₀ W₁) - bifMapB m ω s hs p ρ α₀) +
        (bifMapB m ω s hs p ρ α₀ - bifMapB m ω₀ s hs p ρ α₀) := by
      rw [hα_fix, hα₀_fix]; ring
    rw [heq]; exact abs_add_le _ _
  have hlip_w := hlip _ hα_mem _ hα₀_mem
  have hle2 : |bifAlpha m ω s hs p k₀ ρ W₀ W₁ - α₀| ≤
      2 * |bifMapB m ω s hs p ρ α₀ - bifMapB m ω₀ s hs p ρ α₀| := by linarith
  rw [Real.dist_eq]
  exact hle2.trans_lt hbd

end AlphaFixedPoint

/-! ### 4. Frequency Map `\mathcal{G}` and Solution Branch -/

section FrequencyAndBifurcation

/-- Frequency map `\mathcal{G}(ξ) = m + 1 - (ξ^{(2p+1)/2} / ρ) cosSinCoeff(F(ρ, √ξ, α(√ξ, ρ)))`
for `ξ = ω² ∈ [W₀², W₁²]`. -/
def bifMapG (m s : ℝ) (hs : 2 < s) (p k₀ : ℕ) (ρ W₀ W₁ ξ : ℝ) : ℝ :=
  m + 1 - ((Real.sqrt ξ) ^ (2 * p + 1) / ρ) *
    cosSinCoeff (bifF hs p ρ (rangeSol m (Real.sqrt ξ)
      (bifAlpha m (Real.sqrt ξ) s hs p k₀ ρ W₀ W₁) s hs p ρ))

theorem bifMapG_def (m s : ℝ) (hs : 2 < s) (p k₀ : ℕ) (ρ W₀ W₁ ξ : ℝ) :
    bifMapG m s hs p k₀ ρ W₀ W₁ ξ = m + 1 - ((Real.sqrt ξ) ^ (2 * p + 1) / ρ) *
      cosSinCoeff (bifF hs p ρ (rangeSol m (Real.sqrt ξ)
        (bifAlpha m (Real.sqrt ξ) s hs p k₀ ρ W₀ W₁) s hs p ρ)) := rfl

/-- Continuity of `ξ ↦ bifMapG m s hs p k₀ ρ W₀ W₁ ξ` on `[W₀², W₁²]`. -/
theorem continuousOn_bifMapG {m W₀ W₁ ρ s : ℝ} {p k₀ : ℕ} (hm : 0 < m) (hW₀ : 0 < W₀)
    (hW01 : W₀ ≤ W₁) (hW₁_lt : W₁ ^ 2 < m + 2) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hp : 1 ≤ p)
    (hs1 : s ≤ (k₀ : ℝ) + 20) (hs : 2 < s)
    (hcon_r : ∀ {ω α : ℝ}, W₀ ≤ ω → ω ≤ W₁ →
      W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 ≤ α →
      MapsTo (rangeMap m ω α s hs p ρ) (rangeBall s p ρ) (rangeBall s p ρ) ∧
      (∀ v ∈ rangeBall s p ρ, ∀ w ∈ rangeBall s p ρ,
        ‖rangeMap m ω α s hs p ρ v - rangeMap m ω α s hs p ρ w‖ ≤ (1 / 2 : ℝ) * ‖v - w‖))
    (hcon_b : ∀ {ω : ℝ}, W₀ ≤ ω → ω ≤ W₁ →
      MapsTo (bifMapB m ω s hs p ρ) (bifInterval W₀ W₁ ρ p k₀) (bifInterval W₀ W₁ ρ p k₀) ∧
      ∀ α₁ ∈ bifInterval W₀ W₁ ρ p k₀, ∀ α₂ ∈ bifInterval W₀ W₁ ρ p k₀,
        |bifMapB m ω s hs p ρ α₁ - bifMapB m ω s hs p ρ α₂| ≤ (1 / 2 : ℝ) * |α₁ - α₂|) :
    ContinuousOn (bifMapG m s hs p k₀ ρ W₀ W₁) (Set.Icc (W₀ ^ 2) (W₁ ^ 2)) := by
  have hmem₀ := left_mem_bifInterval (k₀ := k₀) (p := p) hW₀.le hW01 hρ0.le
  have hcont_r := continuousOn_rangeSol hm hW₀ hW₁_lt hρ0 hρ1 hp hs1 hs hcon_r
  have hcont_α := continuousOn_bifAlpha hm hW₀ hW01 hW₁_lt hρ0 hρ1 hp hs1 hs hcon_r hcon_b
  have hsqrt_map : MapsTo Real.sqrt (Set.Icc (W₀ ^ 2) (W₁ ^ 2)) (Set.Icc W₀ W₁) := by
    intro ξ hξ
    rw [mem_Icc] at hξ ⊢
    exact ⟨by simpa [Real.sqrt_sq hW₀.le] using Real.sqrt_le_sqrt hξ.1,
      by simpa [Real.sqrt_sq (hW₀.le.trans hW01)] using Real.sqrt_le_sqrt hξ.2⟩
  have hcont_sqrt : ContinuousOn Real.sqrt (Set.Icc (W₀ ^ 2) (W₁ ^ 2)) :=
    Real.continuous_sqrt.continuousOn
  have hcont_α_xi : ContinuousOn (fun ξ ↦ bifAlpha m (Real.sqrt ξ) s hs p k₀ ρ W₀ W₁)
      (Set.Icc (W₀ ^ 2) (W₁ ^ 2)) :=
    hcont_α.comp hcont_sqrt hsqrt_map
  have hpair_map : MapsTo (fun ξ ↦ (Real.sqrt ξ, bifAlpha m (Real.sqrt ξ) s hs p k₀ ρ W₀ W₁))
      (Set.Icc (W₀ ^ 2) (W₁ ^ 2))
      (Set.Icc W₀ W₁ ×ˢ Set.Ici (W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4)) := by
    intro ξ hξ
    have hω := hsqrt_map hξ
    obtain ⟨hmp, hlp⟩ := hcon_b hω.1 hω.2
    obtain ⟨hα_mem, _, _⟩ := bifAlpha_spec_of_contraction hmem₀ hmp hlp
    exact ⟨hω, bifInterval_subset_Ici hW₀.le hρ0.le hα_mem⟩
  have hcont_pair :
      ContinuousOn (fun ξ ↦ (Real.sqrt ξ, bifAlpha m (Real.sqrt ξ) s hs p k₀ ρ W₀ W₁))
        (Set.Icc (W₀ ^ 2) (W₁ ^ 2)) :=
    hcont_sqrt.prodMk hcont_α_xi
  have hcont_v : ContinuousOn (fun ξ ↦ rangeSol m (Real.sqrt ξ)
      (bifAlpha m (Real.sqrt ξ) s hs p k₀ ρ W₀ W₁) s hs p ρ) (Set.Icc (W₀ ^ 2) (W₁ ^ 2)) :=
    (ContinuousOn.comp (f := fun ξ ↦ (Real.sqrt ξ, bifAlpha m (Real.sqrt ξ) s hs p k₀ ρ W₀ W₁))
      (g := fun q : ℝ × ℝ ↦ rangeSol m q.1 q.2 s hs p ρ) hcont_r hcont_pair hpair_map)
  let L : WaveX (s - 1) →L[ℝ] ℝ := cosSinCoeffCLM (by linarith : 0 ≤ s - 1)
  have hL_cont : Continuous (fun v : WaveV s ↦ L (bifF hs p ρ v)) :=
    L.continuous.comp (continuous_bifF hs p ρ)
  have hcont_cos : ContinuousOn (fun ξ ↦ L (bifF hs p ρ (rangeSol m (Real.sqrt ξ)
      (bifAlpha m (Real.sqrt ξ) s hs p k₀ ρ W₀ W₁) s hs p ρ))) (Set.Icc (W₀ ^ 2) (W₁ ^ 2)) :=
    hL_cont.comp_continuousOn hcont_v
  have hcont_pow : ContinuousOn (fun ξ : ℝ ↦ Real.sqrt ξ ^ (2 * p + 1) / ρ)
      (Set.Icc (W₀ ^ 2) (W₁ ^ 2)) :=
    ((Real.continuous_sqrt.pow (2 * p + 1)).div_const ρ).continuousOn
  have hcont_prod := hcont_pow.mul hcont_cos
  have hcont_sub := (continuousOn_const (c := m + 1)).sub hcont_prod
  refine hcont_sub.congr fun ξ _ ↦ ?_
  simp [bifMapG_def, L]

private lemma bifAlpha_interval_spec {m W₀ W₁ ρ s : ℝ} {p k₀ : ℕ} (hW₀ : 0 < W₀)
    (hW₀_gt : 1 < W₀ ^ 2) (hW01 : W₀ ≤ W₁) (hW₁_lt : W₁ ^ 2 < m + 2) (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hs : 2 < s)
    (hcr : ∀ {ω α : ℝ}, W₀ ≤ ω → ω ≤ W₁ → W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 ≤ α →
      MapsTo (rangeMap m ω α s hs p ρ) (rangeBall s p ρ) (rangeBall s p ρ) ∧
      ∀ v ∈ rangeBall s p ρ, ∀ w ∈ rangeBall s p ρ,
        ‖rangeMap m ω α s hs p ρ v - rangeMap m ω α s hs p ρ w‖ ≤ (1 / 2 : ℝ) * ‖v - w‖)
    (hcb : ∀ {ω : ℝ}, W₀ ≤ ω → ω ≤ W₁ →
      MapsTo (bifMapB m ω s hs p ρ) (bifInterval W₀ W₁ ρ p k₀) (bifInterval W₀ W₁ ρ p k₀) ∧
      ∀ α₁ ∈ bifInterval W₀ W₁ ρ p k₀, ∀ α₂ ∈ bifInterval W₀ W₁ ρ p k₀,
        |bifMapB m ω s hs p ρ α₁ - bifMapB m ω s hs p ρ α₂| ≤ (1 / 2 : ℝ) * |α₁ - α₂|) :
    ∀ ω' ∈ Set.Icc W₀ W₁,
      0 < bifAlpha m ω' s hs p k₀ ρ W₀ W₁ ∧
      (1 / 2 : ℝ) * thetaNorm p * ρ ^ (2 * p) ≤ bifAlpha m ω' s hs p k₀ ρ W₀ W₁ ∧
      bifAlpha m ω' s hs p k₀ ρ W₀ W₁ ≤
        ((m + 2) ^ p * thetaNorm p + bifBCoeffConst p k₀ * (m + 2) ^ p) * ρ ^ (2 * p) ∧
      rangeSol m ω' (bifAlpha m ω' s hs p k₀ ρ W₀ W₁) s hs p ρ ∈ rangeBall s p ρ ∧
      rangeMap m ω' (bifAlpha m ω' s hs p k₀ ρ W₀ W₁) s hs p ρ
        (rangeSol m ω' (bifAlpha m ω' s hs p k₀ ρ W₀ W₁) s hs p ρ) =
        rangeSol m ω' (bifAlpha m ω' s hs p k₀ ρ W₀ W₁) s hs p ρ ∧
      bifAlpha m ω' s hs p k₀ ρ W₀ W₁ = ω' ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) -
        (ω' ^ (2 * p) / ρ) *
          sinSinCoeff (bifF hs p ρ
            (rangeSol m ω' (bifAlpha m ω' s hs p k₀ ρ W₀ W₁) s hs p ρ)) := by
  have hmem₀ := left_mem_bifInterval (k₀ := k₀) (p := p) hW₀.le hW01 hρ0.le
  have hW₀_1 : 1 < W₀ := (one_lt_sq_iff₀ hW₀.le).1 hW₀_gt
  have hW₀_pow : 1 ≤ W₀ ^ (2 * p) := one_le_pow₀ hW₀_1.le
  have hW₁_pow : W₁ ^ (2 * p) ≤ (m + 2) ^ p := by
    rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hW₁_lt.le p
  have hθ := thetaNorm_pos p
  have hB := bifBCoeffConst_pos p k₀
  have hm2 : 0 ≤ m + 2 := (sq_nonneg W₁).trans hW₁_lt.le
  intro ω' ⟨hω0', hω1'⟩
  obtain ⟨hmpB', hlpB'⟩ := hcb hω0' hω1'
  obtain ⟨hα'_mem, hα'_fix, _⟩ := bifAlpha_spec_of_contraction hmem₀ hmpB' hlpB'
  set α' := bifAlpha m ω' s hs p k₀ ρ W₀ W₁
  obtain ⟨hmpr', hlpr'⟩ := hcr hω0' hω1' (bifInterval_subset_Ici hW₀.le hρ0.le hα'_mem)
  obtain ⟨hv'_mem, hv'_fix, _⟩ := rangeSol_spec_of_contraction hs hρ0.le hmpr' hlpr'
  have hα'_lb : (1 / 2 : ℝ) * thetaNorm p * ρ ^ (2 * p) ≤ α' := by
    have h1 := (mem_Icc.1 hα'_mem).1
    have h2 : (1 / 2 : ℝ) * 1 * thetaNorm p * ρ ^ (2 * p) ≤
        (1 / 2 : ℝ) * W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) := by gcongr
    linarith
  have hα'_ub :
      α' ≤ ((m + 2) ^ p * thetaNorm p + bifBCoeffConst p k₀ * (m + 2) ^ p) * ρ ^ (2 * p) := by
    have h1 := (mem_Icc.1 hα'_mem).2
    have h2 : W₁ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) +
        bifBCoeffConst p k₀ * W₁ ^ (2 * p) * ρ ^ (2 * p + 1) ≤
        (m + 2) ^ p * thetaNorm p * ρ ^ (2 * p) +
          bifBCoeffConst p k₀ * (m + 2) ^ p * ρ ^ (2 * p) := by
      have hρp : ρ ^ (2 * p + 1) ≤ ρ ^ (2 * p) :=
        pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
      gcongr
    linarith
  have hα'_pos : 0 < α' := lt_of_lt_of_le (by have := pow_pos hρ0 (2 * p); positivity) hα'_lb
  have hbe1' : α' = ω' ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) -
      (ω' ^ (2 * p) / ρ) * sinSinCoeff (bifF hs p ρ (rangeSol m ω' α' s hs p ρ)) := by
    simpa [bifMapB_def] using hα'_fix.symm
  exact ⟨hα'_pos, hα'_lb, hα'_ub, hv'_mem, hv'_fix, hbe1'⟩

private lemma abs_bifMapG_sub_le {m W₀ W₁ ρ s : ℝ} {p k₀ : ℕ} (hW₀ : 0 < W₀)
    (hW01 : W₀ ≤ W₁) (hW₁_lt : W₁ ^ 2 < m + 2) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hp : 1 ≤ p)
    (hk₀ : 2 ≤ k₀) (hs0 : (k₀ : ℝ) + 10 ≤ s) (hs1 : s ≤ (k₀ : ℝ) + 20) (hs : 2 < s)
    (hball : ∀ ω ∈ Set.Icc W₀ W₁,
      rangeSol m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ ∈ rangeBall s p ρ) :
    ∀ ξ ∈ Set.Icc (W₀ ^ 2) (W₁ ^ 2),
      |bifMapG m s hs p k₀ ρ W₀ W₁ ξ - (m + 1)| ≤
        Real.sqrt (m + 2) ^ (2 * p + 1) * bifBCoeffConst p k₀ * ρ ^ (2 * p + 1) := by
  intro ξ hξ
  set ω := Real.sqrt ξ
  have hω0 : W₀ ≤ ω := by simpa [ω, Real.sqrt_sq hW₀.le] using Real.sqrt_le_sqrt hξ.1
  have hω1 : ω ≤ W₁ := by
    simpa [ω, Real.sqrt_sq (hW₀.le.trans hW01)] using Real.sqrt_le_sqrt hξ.2
  have hω_pos : 0 < ω := lt_of_lt_of_le hW₀ hω0
  have hω_le : ω ≤ Real.sqrt (m + 2) :=
    Real.le_sqrt_of_sq_le ((pow_le_pow_left₀ hω_pos.le hω1 2).trans_eq' rfl |>.trans hW₁_lt.le)
  have hv_mem := hball ω ⟨hω0, hω1⟩
  set α := bifAlpha m ω s hs p k₀ ρ W₀ W₁
  have hcos := abs_cosSinCoeff_le (by linarith : 0 ≤ s - 1) (bifF hs p ρ (rangeSol m ω α s hs p ρ))
  have hF := norm_bifF_div_rho_le_of_mem hp hk₀ hs0 hs1 hs hρ0 hρ1 hv_mem
  have hωp : ω ^ (2 * p + 1) ≤ Real.sqrt (m + 2) ^ (2 * p + 1) :=
    pow_le_pow_left₀ hω_pos.le hω_le _
  rw [bifMapG_def, show m + 1 - (ω ^ (2 * p + 1) / ρ) *
      cosSinCoeff (bifF hs p ρ (rangeSol m ω α s hs p ρ)) - (m + 1) =
      -((ω ^ (2 * p + 1) / ρ) * cosSinCoeff (bifF hs p ρ (rangeSol m ω α s hs p ρ))) by ring,
    abs_neg, abs_mul, abs_div, abs_of_nonneg (pow_nonneg hω_pos.le _), abs_of_nonneg hρ0.le]
  calc (ω ^ (2 * p + 1) / ρ) * |cosSinCoeff (bifF hs p ρ (rangeSol m ω α s hs p ρ))|
      = ω ^ (2 * p + 1) * (|cosSinCoeff (bifF hs p ρ (rangeSol m ω α s hs p ρ))| / ρ) := by ring
    _ ≤ Real.sqrt (m + 2) ^ (2 * p + 1) *
          ((2 / Real.pi) * (‖bifF hs p ρ (rangeSol m ω α s hs p ρ)‖ / ρ)) := by
        refine mul_le_mul hωp ?_ (by positivity) (by positivity)
        calc |cosSinCoeff _| / ρ ≤ ((2 / Real.pi) * ‖bifF _ _ _ _‖) / ρ :=
              div_le_div_of_nonneg_right hcos hρ0.le
          _ = (2 / Real.pi) * (‖bifF _ _ _ _‖ / ρ) := by ring
    _ ≤ Real.sqrt (m + 2) ^ (2 * p + 1) *
          ((2 / Real.pi) * (bifFConst p k₀ * ρ ^ (2 * p + 1))) := by gcongr
    _ = Real.sqrt (m + 2) ^ (2 * p + 1) * bifBCoeffConst p k₀ * ρ ^ (2 * p + 1) := by
        dsimp [bifBCoeffConst]; ring

/-- Fixed-interval solution of the scalar bifurcation system on a prescribed frequency band
`[W₀, W₁]` straddling `√(1 + m)` inside `(1, √(m + 2))` with `W₁² - W₀² < δ`: yields continuity
and pointwise fixed-point bounds for `ω ↦ bifAlpha m ω s hs p k₀ ρ W₀ W₁` across `[W₀, W₁]`
together with a frequency root `ω ∈ [W₀, W₁]` for sufficiently small `ρ > 0`. -/
theorem bes_sol_on_interval {m : ℝ} (hm : 0 < m) (hm_irr : Irrational m) {p k₀ : ℕ} (hp : 1 ≤ p)
    (hk₀ : 2 ≤ k₀) :
    ∃ δ > 0, ∀ {W₀ W₁ : ℝ}, 0 < W₀ → 0 < W₁ → 1 < W₀ ^ 2 → W₀ ^ 2 < 1 + m →
      1 + m < W₁ ^ 2 → W₁ ^ 2 < m + 2 → W₁ ^ 2 - W₀ ^ 2 < δ →
      ∃ M > 0, M ≤ 1 ∧ ∀ {ρ s : ℝ}, 0 < ρ → ρ < M →
        (k₀ : ℝ) + 10 ≤ s → s ≤ (k₀ : ℝ) + 20 →
        ∀ hs : 2 < s,
          ContinuousOn (fun ω ↦ bifAlpha m ω s hs p k₀ ρ W₀ W₁) (Set.Icc W₀ W₁) ∧
          (∀ ω ∈ Set.Icc W₀ W₁,
            0 < bifAlpha m ω s hs p k₀ ρ W₀ W₁ ∧
            (1 / 2 : ℝ) * thetaNorm p * ρ ^ (2 * p) ≤ bifAlpha m ω s hs p k₀ ρ W₀ W₁ ∧
            bifAlpha m ω s hs p k₀ ρ W₀ W₁ ≤
              ((m + 2) ^ p * thetaNorm p + bifBCoeffConst p k₀ * (m + 2) ^ p) * ρ ^ (2 * p) ∧
            rangeSol m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ ∈ rangeBall s p ρ ∧
            rangeMap m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ
              (rangeSol m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ) =
              rangeSol m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ ∧
            bifAlpha m ω s hs p k₀ ρ W₀ W₁ = ω ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) -
              (ω ^ (2 * p) / ρ) *
                sinSinCoeff (bifF hs p ρ
                  (rangeSol m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ))) ∧
          ∃ ω ∈ Set.Icc W₀ W₁, ∃ α > 0,
            α = bifAlpha m ω s hs p k₀ ρ W₀ W₁ ∧
            (1 / 2 : ℝ) * thetaNorm p * ρ ^ (2 * p) ≤ α ∧
            α ≤ ((m + 2) ^ p * thetaNorm p + bifBCoeffConst p k₀ * (m + 2) ^ p) * ρ ^ (2 * p) ∧
            |ω ^ 2 - (1 + m)| ≤
              Real.sqrt (m + 2) ^ (2 * p + 1) * bifBCoeffConst p k₀ * ρ ^ (2 * p + 1) ∧
            rangeSol m ω α s hs p ρ ∈ rangeBall s p ρ ∧
            rangeMap m ω α s hs p ρ (rangeSol m ω α s hs p ρ) = rangeSol m ω α s hs p ρ ∧
            α = ω ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) -
              (ω ^ (2 * p) / ρ) * sinSinCoeff (bifF hs p ρ (rangeSol m ω α s hs p ρ)) ∧
            m + 1 - ω ^ 2 = (ω ^ (2 * p + 1) / ρ) *
              cosSinCoeff (bifF hs p ρ (rangeSol m ω α s hs p ρ)) := by
  obtain ⟨δ₀, hδ₀, M₀, hM₀, hM₀_1, hcon_r⟩ := contraction hm hm_irr hp hk₀
  obtain ⟨δ₁, hδ₁, M₁, hM₁, hM₁_1, hcon_b⟩ := bifMapB_contraction hm hm_irr hp hk₀
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  intro W₀ W₁ hW₀ hW₁ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ
  have hδ_0 : W₁ ^ 2 - W₀ ^ 2 < δ₀ := hδ.trans_le (min_le_left _ _)
  have hδ_1 : W₁ ^ 2 - W₀ ^ 2 < δ₁ := hδ.trans_le (min_le_right _ _)
  have hW01 : W₀ ≤ W₁ := by
    rw [← Real.sqrt_sq hW₀.le, ← Real.sqrt_sq hW₁.le]
    exact Real.sqrt_le_sqrt (hW₀_sq.le.trans hW₁_sq.le)
  have hB := bifBCoeffConst_pos p k₀
  let gap : ℝ := min (W₁ ^ 2 - (1 + m)) ((1 + m) - W₀ ^ 2)
  have hgap : 0 < gap := lt_min (by linarith) (by linarith)
  let M₂ : ℝ := gap / (Real.sqrt (m + 2) ^ (2 * p + 1) * bifBCoeffConst p k₀ + 1)
  have hM₂ : 0 < M₂ := by positivity
  let M : ℝ := min (min M₀ M₁) (min M₂ 1)
  have hM : 0 < M := by dsimp [M]; positivity
  have hM1 : M ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨M, hM, hM1, ?_⟩
  intro ρ s hρ0 hρM hs0 hs1 hs
  have hρ_M₀ : ρ < M₀ := hρM.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hρ_M₁ : ρ < M₁ := hρM.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hρ_M₂ : ρ < M₂ := hρM.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hρ1 : ρ ≤ 1 := (hρM.trans_le hM1).le
  have hcr : ∀ {ω α : ℝ}, W₀ ≤ ω → ω ≤ W₁ →
      W₀ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) / 4 ≤ α →
      MapsTo (rangeMap m ω α s hs p ρ) (rangeBall s p ρ) (rangeBall s p ρ) ∧
      (∀ v ∈ rangeBall s p ρ, ∀ w ∈ rangeBall s p ρ,
        ‖rangeMap m ω α s hs p ρ v - rangeMap m ω α s hs p ρ w‖ ≤ (1 / 2 : ℝ) * ‖v - w‖) :=
    fun hω0 hω1 hα ↦
      let h := hcon_r hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ_0 hω0 hω1 hρ0 hρ_M₀ hα hs0 hs1 hs
      ⟨h.1, h.2.1⟩
  have hcb : ∀ {ω : ℝ}, W₀ ≤ ω → ω ≤ W₁ →
      MapsTo (bifMapB m ω s hs p ρ) (bifInterval W₀ W₁ ρ p k₀) (bifInterval W₀ W₁ ρ p k₀) ∧
      ∀ α₁ ∈ bifInterval W₀ W₁ ρ p k₀, ∀ α₂ ∈ bifInterval W₀ W₁ ρ p k₀,
        |bifMapB m ω s hs p ρ α₁ - bifMapB m ω s hs p ρ α₂| ≤ (1 / 2 : ℝ) * |α₁ - α₂| :=
    fun hω0 hω1 ↦ hcon_b hW₀ hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ_1 hω0 hω1 hρ0 hρ_M₁ hs0 hs1 hs
  have hcontα : ContinuousOn (fun ω ↦ bifAlpha m ω s hs p k₀ ρ W₀ W₁) (Set.Icc W₀ W₁) :=
    continuousOn_bifAlpha hm hW₀ hW01 hW₁_lt hρ0 hρ1 hp hs1 hs hcr hcb
  have hcontG := continuousOn_bifMapG hm hW₀ hW01 hW₁_lt hρ0 hρ1 hp hs1 hs hcr hcb
  have hpt := bifAlpha_interval_spec hW₀ hW₀_gt hW01 hW₁_lt hρ0 hρ1 hs hcr hcb
  have hG_bd := abs_bifMapG_sub_le hW₀ hW01 hW₁_lt hρ0 hρ1 hp hk₀ hs0 hs1 hs
    (fun ω hω ↦ (hpt ω hω).2.2.2.1)
  have htail_gap : Real.sqrt (m + 2) ^ (2 * p + 1) * bifBCoeffConst p k₀ * ρ ^ (2 * p + 1) ≤
      gap := by
    have hpow1 : ρ ^ (2 * p + 1) ≤ ρ := by
      simpa [pow_one] using pow_le_pow_of_le_one hρ0.le hρ1 (by omega : 1 ≤ 2 * p + 1)
    calc Real.sqrt (m + 2) ^ (2 * p + 1) * bifBCoeffConst p k₀ * ρ ^ (2 * p + 1)
        ≤ Real.sqrt (m + 2) ^ (2 * p + 1) * bifBCoeffConst p k₀ * ρ := by gcongr
      _ ≤ (Real.sqrt (m + 2) ^ (2 * p + 1) * bifBCoeffConst p k₀) * M₂ :=
          mul_le_mul_of_nonneg_left hρ_M₂.le (by positivity)
      _ ≤ gap := by dsimp [M₂]; rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  have hW_sq_le : W₀ ^ 2 ≤ W₁ ^ 2 := hW₀_sq.le.trans hW₁_sq.le
  have hleft_ge : 0 ≤ bifMapG m s hs p k₀ ρ W₀ W₁ (W₀ ^ 2) - W₀ ^ 2 := by
    have hb := (abs_le.1 (hG_bd (W₀ ^ 2) (left_mem_Icc.2 hW_sq_le))).1
    have hg : gap ≤ (1 + m) - W₀ ^ 2 := min_le_right _ _
    linarith
  have hright_le : bifMapG m s hs p k₀ ρ W₀ W₁ (W₁ ^ 2) - W₁ ^ 2 ≤ 0 := by
    have hb := (abs_le.1 (hG_bd (W₁ ^ 2) (right_mem_Icc.2 hW_sq_le))).2
    have hg : gap ≤ W₁ ^ 2 - (1 + m) := min_le_left _ _
    linarith
  have hiv := intermediate_value_Icc' hW_sq_le (hcontG.sub continuousOn_id)
    (show (0 : ℝ) ∈ Set.Icc (bifMapG m s hs p k₀ ρ W₀ W₁ (W₁ ^ 2) - W₁ ^ 2)
      (bifMapG m s hs p k₀ ρ W₀ W₁ (W₀ ^ 2) - W₀ ^ 2) from ⟨hright_le, hleft_ge⟩)
  obtain ⟨ξ, hξ, hξ_eq⟩ := hiv
  have hGξ : bifMapG m s hs p k₀ ρ W₀ W₁ ξ = ξ := sub_eq_zero.1 hξ_eq
  let ω := Real.sqrt ξ
  have hω0 : W₀ ≤ ω := by simpa [ω, Real.sqrt_sq hW₀.le] using Real.sqrt_le_sqrt hξ.1
  have hω1 : ω ≤ W₁ := by
    simpa [ω, Real.sqrt_sq (hW₀.le.trans hW01)] using Real.sqrt_le_sqrt hξ.2
  have hω_sq : ω ^ 2 = ξ := Real.sq_sqrt ((sq_nonneg W₀).trans hξ.1)
  set α := bifAlpha m ω s hs p k₀ ρ W₀ W₁
  obtain ⟨hα_pos, hα_lb, hα_ub, hv_mem, hv_fix, hbe1⟩ := hpt ω ⟨hω0, hω1⟩
  have hω_sq_bd : |ω ^ 2 - (1 + m)| ≤
      Real.sqrt (m + 2) ^ (2 * p + 1) * bifBCoeffConst p k₀ * ρ ^ (2 * p + 1) := by
    rw [hω_sq, ← hGξ, add_comm 1 m]; exact hG_bd ξ hξ
  have hbe2 : m + 1 - ω ^ 2 = (ω ^ (2 * p + 1) / ρ) *
      cosSinCoeff (bifF hs p ρ (rangeSol m ω α s hs p ρ)) := by
    have h := hGξ
    rw [bifMapG_def] at h
    change m + 1 - (ω ^ (2 * p + 1) / ρ) *
      cosSinCoeff (bifF hs p ρ (rangeSol m ω α s hs p ρ)) = ξ at h
    linarith [h, hω_sq]
  exact ⟨hcontα, hpt, ω, ⟨hω0, hω1⟩, α, hα_pos, rfl, hα_lb, hα_ub, hω_sq_bd, hv_mem, hv_fix,
    hbe1, hbe2⟩

/-- Complete solution of the bifurcation equations: fixes `(W₀, W₁)` with `W₀ < W₁` straddling
`√(1 + m)` inside `(1, √(m + 2))` and yields `M ∈ (0, 1]`, constants `c, C > 0`, and branches
`(ω_fn, α_fn)` on `(0, M)` such that `ω ↦ bifAlpha m ω s hs p k₀ ρ W₀ W₁` is continuous on
`[W₀, W₁]` and solves the damping equation across all `ω ∈ [W₀, W₁]`, `(ω_fn ρ, α_fn ρ)` solves
both bifurcation equations with `α_fn ρ = bifAlpha m (ω_fn ρ) s hs p k₀ ρ W₀ W₁`,
`c ρ^{2p} ≤ α_fn ρ ≤ C ρ^{2p}`, `|ω_fn ρ ^ 2 - (1 + m)| ≤ C ρ^{2p + 1}`, and `α_fn ρ → 0`,
`ω_fn ρ → √(1 + m)` as `ρ → 0⁺`. -/
theorem bes_sol {m : ℝ} (hm : 0 < m) (hm_irr : Irrational m) {p k₀ : ℕ} (hp : 1 ≤ p)
    (hk₀ : 2 ≤ k₀) {s : ℝ} (hs0 : (k₀ : ℝ) + 10 ≤ s) (hs1 : s ≤ (k₀ : ℝ) + 20) :
    ∃ W₀ W₁ : ℝ, 0 < W₀ ∧ W₀ < W₁ ∧ 1 < W₀ ^ 2 ∧ W₀ ^ 2 < 1 + m ∧
      1 + m < W₁ ^ 2 ∧ W₁ ^ 2 < m + 2 ∧
      ∃ M > 0, M ≤ 1 ∧ ∃ c > 0, ∃ C > 0, ∃ ω_fn α_fn : ℝ → ℝ, ∃ hs : 2 < s,
        (∀ {ρ : ℝ}, 0 < ρ → ρ < M →
          ContinuousOn (fun ω ↦ bifAlpha m ω s hs p k₀ ρ W₀ W₁) (Set.Icc W₀ W₁) ∧
          (∀ ω ∈ Set.Icc W₀ W₁,
            0 < bifAlpha m ω s hs p k₀ ρ W₀ W₁ ∧
            c * ρ ^ (2 * p) ≤ bifAlpha m ω s hs p k₀ ρ W₀ W₁ ∧
            bifAlpha m ω s hs p k₀ ρ W₀ W₁ ≤ C * ρ ^ (2 * p) ∧
            rangeSol m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ ∈ rangeBall s p ρ ∧
            rangeMap m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ
              (rangeSol m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ) =
              rangeSol m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ ∧
            bifAlpha m ω s hs p k₀ ρ W₀ W₁ = ω ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) -
              (ω ^ (2 * p) / ρ) *
                sinSinCoeff (bifF hs p ρ
                  (rangeSol m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ))) ∧
          ω_fn ρ ∈ Set.Icc W₀ W₁ ∧
          α_fn ρ = bifAlpha m (ω_fn ρ) s hs p k₀ ρ W₀ W₁ ∧
          c * ρ ^ (2 * p) ≤ α_fn ρ ∧ α_fn ρ ≤ C * ρ ^ (2 * p) ∧
          |ω_fn ρ ^ 2 - (1 + m)| ≤ C * ρ ^ (2 * p + 1) ∧
          rangeSol m (ω_fn ρ) (α_fn ρ) s hs p ρ ∈ rangeBall s p ρ ∧
          rangeMap m (ω_fn ρ) (α_fn ρ) s hs p ρ
            (rangeSol m (ω_fn ρ) (α_fn ρ) s hs p ρ) =
              rangeSol m (ω_fn ρ) (α_fn ρ) s hs p ρ ∧
          α_fn ρ = ω_fn ρ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) -
            (ω_fn ρ ^ (2 * p) / ρ) *
              sinSinCoeff (bifF hs p ρ (rangeSol m (ω_fn ρ) (α_fn ρ) s hs p ρ)) ∧
          m + 1 - ω_fn ρ ^ 2 = (ω_fn ρ ^ (2 * p + 1) / ρ) *
            cosSinCoeff (bifF hs p ρ (rangeSol m (ω_fn ρ) (α_fn ρ) s hs p ρ))) ∧
        Tendsto α_fn (𝓝[>] 0) (𝓝 0) ∧
        Tendsto ω_fn (𝓝[>] 0) (𝓝 (Real.sqrt (1 + m))) := by
  classical
  have hk₀_2 : (2 : ℝ) ≤ k₀ := by exact_mod_cast hk₀
  have hs : 2 < s := by linarith
  obtain ⟨δ, hδ, hbes⟩ := bes_sol_on_interval hm hm_irr hp hk₀
  obtain ⟨W₀, W₁, hW₀, hW01_lt, hW₀_gt, hW₀_sq, hW₁_sq, hW₁_lt, hδ_lt⟩ :=
    exists_freq_interval hm hδ
  have hW₁_pos : 0 < W₁ := hW₀.trans hW01_lt
  obtain ⟨M, hM, hM1, hsol⟩ := hbes hW₀ hW₁_pos hW₀_gt hW₀_sq hW₁_sq hW₁_lt hδ_lt
  let c : ℝ := (1 / 2 : ℝ) * thetaNorm p
  have hθ := thetaNorm_pos p
  have hB := bifBCoeffConst_pos p k₀
  let C : ℝ := max ((m + 2) ^ p * thetaNorm p + bifBCoeffConst p k₀ * (m + 2) ^ p)
    (Real.sqrt (m + 2) ^ (2 * p + 1) * bifBCoeffConst p k₀)
  have hc : 0 < c := by dsimp [c]; positivity
  have hC : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hspec : ∀ ρ : ℝ, 0 < ρ → ρ < M →
      ∃ ω ∈ Set.Icc W₀ W₁,
        |ω ^ 2 - (1 + m)| ≤ C * ρ ^ (2 * p + 1) ∧
        m + 1 - ω ^ 2 = (ω ^ (2 * p + 1) / ρ) *
          cosSinCoeff (bifF hs p ρ
            (rangeSol m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ)) := by
    intro ρ hρ0 hρM
    obtain ⟨_, _, ω, hω, α, _, hα_eq, _, _, hω_bd, _, _, _, hbe2⟩ := hsol hρ0 hρM hs0 hs1 hs
    refine ⟨ω, hω, hω_bd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (pow_nonneg hρ0.le _)), ?_⟩
    simpa [hα_eq] using hbe2
  let ω_fn : ℝ → ℝ := fun ρ ↦ if h : 0 < ρ ∧ ρ < M then (hspec ρ h.1 h.2).choose else W₀
  let α_fn : ℝ → ℝ := fun ρ ↦ bifAlpha m (ω_fn ρ) s hs p k₀ ρ W₀ W₁
  have hbranch_pt : ∀ {ρ : ℝ}, 0 < ρ → ρ < M →
      ω_fn ρ ∈ Set.Icc W₀ W₁ ∧ 0 < α_fn ρ ∧
      c * ρ ^ (2 * p) ≤ α_fn ρ ∧ α_fn ρ ≤ C * ρ ^ (2 * p) ∧
      |ω_fn ρ ^ 2 - (1 + m)| ≤ C * ρ ^ (2 * p + 1) ∧
      rangeSol m (ω_fn ρ) (α_fn ρ) s hs p ρ ∈ rangeBall s p ρ ∧
      rangeMap m (ω_fn ρ) (α_fn ρ) s hs p ρ (rangeSol m (ω_fn ρ) (α_fn ρ) s hs p ρ) =
        rangeSol m (ω_fn ρ) (α_fn ρ) s hs p ρ ∧
      α_fn ρ = ω_fn ρ ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) -
        (ω_fn ρ ^ (2 * p) / ρ) *
          sinSinCoeff (bifF hs p ρ (rangeSol m (ω_fn ρ) (α_fn ρ) s hs p ρ)) ∧
      m + 1 - ω_fn ρ ^ 2 = (ω_fn ρ ^ (2 * p + 1) / ρ) *
        cosSinCoeff (bifF hs p ρ (rangeSol m (ω_fn ρ) (α_fn ρ) s hs p ρ)) := by
    intro ρ hρ0 hρM
    have hcond : 0 < ρ ∧ ρ < M := ⟨hρ0, hρM⟩
    have hω_eq : ω_fn ρ = (hspec ρ hρ0 hρM).choose := by
      dsimp only [ω_fn]; rw [dite_eq_left hcond]
    obtain ⟨hω_mem, hω_bd, hbe2⟩ := (hspec ρ hρ0 hρM).choose_spec
    have hω_mem' : ω_fn ρ ∈ Set.Icc W₀ W₁ := hω_eq ▸ hω_mem
    obtain ⟨_, hpt, _⟩ := hsol hρ0 hρM hs0 hs1 hs
    obtain ⟨hα_pos, hα_lb, hα_ub, hv_mem, hv_fix, hbe1⟩ := hpt (ω_fn ρ) hω_mem'
    have hα_ub' : α_fn ρ ≤ C * ρ ^ (2 * p) :=
      hα_ub.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hρ0.le _))
    refine ⟨hω_mem', hα_pos, hα_lb, hα_ub', ?_, hv_mem, hv_fix, hbe1, ?_⟩
    · simpa [hω_eq] using hω_bd
    · simpa [α_fn, hω_eq] using hbe2
  refine ⟨W₀, W₁, hW₀, hW01_lt, hW₀_gt, hW₀_sq, hW₁_sq, hW₁_lt, M, hM, hM1, c, hc, C, hC,
    ω_fn, α_fn, hs, ?_, ?_, ?_⟩
  · intro ρ hρ0 hρM
    obtain ⟨hcont, hpt_raw, _⟩ := hsol hρ0 hρM hs0 hs1 hs
    have hpt : ∀ ω ∈ Set.Icc W₀ W₁,
        0 < bifAlpha m ω s hs p k₀ ρ W₀ W₁ ∧
        c * ρ ^ (2 * p) ≤ bifAlpha m ω s hs p k₀ ρ W₀ W₁ ∧
        bifAlpha m ω s hs p k₀ ρ W₀ W₁ ≤ C * ρ ^ (2 * p) ∧
        rangeSol m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ ∈ rangeBall s p ρ ∧
        rangeMap m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ
          (rangeSol m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ) =
          rangeSol m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ ∧
        bifAlpha m ω s hs p k₀ ρ W₀ W₁ = ω ^ (2 * p) * thetaNorm p * ρ ^ (2 * p) -
          (ω ^ (2 * p) / ρ) *
            sinSinCoeff (bifF hs p ρ
              (rangeSol m ω (bifAlpha m ω s hs p k₀ ρ W₀ W₁) s hs p ρ)) := by
      intro ω hω
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hpt_raw ω hω
      exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (pow_nonneg hρ0.le _)), h4, h5, h6⟩
    obtain ⟨hω_mem, _, hα_lb, hα_ub, hω_bd, hv_mem, hv_fix, hbe1, hbe2⟩ := hbranch_pt hρ0 hρM
    exact ⟨hcont, hpt, hω_mem, rfl, hα_lb, hα_ub, hω_bd, hv_mem, hv_fix, hbe1, hbe2⟩
  · have hmem : Set.Ioo 0 M ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hM
    have h0 : Tendsto (fun ρ : ℝ ↦ C * ρ ^ (2 * p)) (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ρ : ℝ ↦ C * ρ ^ (2 * p)) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ (2 * p))) :=
        (continuous_const.mul (continuous_pow (2 * p))).tendsto 0
      rw [zero_pow (by positivity), mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have h1 : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h0 ?_ ?_
    · filter_upwards [hmem] with ρ ⟨hρ0, hρM⟩
      exact (hbranch_pt hρ0 hρM).2.1.le
    · filter_upwards [hmem] with ρ ⟨hρ0, hρM⟩
      exact (hbranch_pt hρ0 hρM).2.2.2.1
  · have hmem : Set.Ioo 0 M ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hM
    have hsq_tend : Tendsto (fun ρ : ℝ ↦ ω_fn ρ ^ 2) (𝓝[>] 0) (𝓝 (1 + m)) := by
      have h0 : Tendsto (fun ρ : ℝ ↦ C * ρ ^ (2 * p + 1)) (𝓝[>] 0) (𝓝 0) := by
        have ht : Tendsto (fun ρ : ℝ ↦ C * ρ ^ (2 * p + 1)) (𝓝 0)
            (𝓝 (C * (0 : ℝ) ^ (2 * p + 1))) :=
          (continuous_const.mul (continuous_pow (2 * p + 1))).tendsto 0
        rw [zero_pow (by positivity), mul_zero] at ht
        exact ht.mono_left nhdsWithin_le_nhds
      rw [Metric.tendsto_nhds]
      intro ε hε
      filter_upwards [hmem, h0.eventually (gt_mem_nhds hε)] with ρ ⟨hρ0, hρM⟩ hbd
      have hbd1 := (hbranch_pt hρ0 hρM).2.2.2.2.1
      rw [Real.dist_eq]
      exact hbd1.trans_lt hbd
    have hrt : Tendsto (fun ρ : ℝ ↦ Real.sqrt (ω_fn ρ ^ 2)) (𝓝[>] 0) (𝓝 (Real.sqrt (1 + m))) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsq_tend
    refine hrt.congr' ?_
    filter_upwards [hmem] with ρ ⟨hρ0, hρM⟩
    have hω0 : W₀ ≤ ω_fn ρ := (hbranch_pt hρ0 hρM).1.1
    exact Real.sqrt_sq (hW₀.le.trans hω0)

end FrequencyAndBifurcation

/-! ### 5. Concrete Non-Triviality Witnesses -/

section Witnesses

/-- Pointwise non-vanishing witness for `bifF`: at `v = sin(2t) sin(x) ∈ WaveV s`, the
nonlinear remainder satisfies `evalReal (bifF hs p ρ v) (0, π / 2) = 2^{2p+1} ≠ 0` for all
`p : ℕ` and `ρ : ℝ`. -/
theorem bifF_sinSinMode_two_one_ne_zero {s : ℝ} (hs : 2 < s) (p : ℕ) (ρ : ℝ) :
    evalReal (bifF hs p ρ ⟨(sinSinMode s 2 1).1, sinSinMode_two_one_mem_waveVSubmodule s⟩)
        ![0, Real.pi / 2] = (2 : ℝ) ^ (2 * p + 1) ∧
      bifF hs p ρ ⟨(sinSinMode s 2 1).1, sinSinMode_two_one_mem_waveVSubmodule s⟩ ≠ 0 := by
  let v : WaveV s := ⟨(sinSinMode s 2 1).1, sinSinMode_two_one_mem_waveVSubmodule s⟩
  let a : WaveX (s - 1) := (-ρ) • sinSinMode (s - 1) 1 1
  have hv_dt : waveVToX (s - 1) (waveDtV s v) = (2 : ℝ) • cosSinMode (s - 1) 2 1 := by
    have hvx : waveVToX s v = sinSinMode s 2 1 := waveX_ext fun _ ↦ rfl
    rw [waveVToX_waveDtV, hvx, waveDt_sinSinMode]
    norm_num
  have hev_a : evalReal a ![0, Real.pi / 2] = 0 := by
    simp [a]
  have hev_b : evalReal (waveVToX (s - 1) (waveDtV s v)) ![0, Real.pi / 2] = 2 := by
    rw [hv_dt]; simp
  have hev_F : evalReal (bifF hs p ρ v) ![0, Real.pi / 2] = (2 : ℝ) ^ (2 * p + 1) := by
    have hadd := congrArg (fun u : WaveX (s - 1) ↦ evalReal u ![0, Real.pi / 2])
      (waveOddPow_add (by linarith : 1 < s - 1) (2 * p + 1) (odd_two_mul_add_one p) a
        (waveVToX (s - 1) (waveDtV s v)))
    rw [evalReal_waveOddPow, evalReal_add (by linarith : 1 < s - 1),
      evalReal_add (by linarith : 1 < s - 1), evalReal_waveOddPow, hev_a, hev_b, zero_add,
      zero_pow (by positivity)] at hadd
    change _ = 0 + evalReal (bifF hs p ρ v) ![0, Real.pi / 2] at hadd
    linarith
  refine ⟨hev_F, fun hz ↦ ?_⟩
  rw [hz, evalReal_zero] at hev_F
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * p + 1) := by positivity
  linarith

end Witnesses

end Papers.arxiv_2302_12092

end
