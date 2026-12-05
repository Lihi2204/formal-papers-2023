module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Xingqi Zhang,
   "Revealing the Impact of Beamforming in ISAC", arXiv:2307.15023 (v1),
   https://arxiv.org/abs/2307.15023. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_15023/README.md.
-/

public import Papers.arxiv_2307_15023.Defs
public import Papers.arxiv_2307_15023.ExtremeDesigns
public import Papers.arxiv_2307_15023.FDSACComparison
public import Papers.arxiv_2307_15023.ParetoAsymptotics
public import Papers.arxiv_2307_15023.ParetoDesign
public import Papers.arxiv_2307_15023.SubspaceTradeoff

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.HasLaw
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.Cdf

/-!
# Counterexample to Constant-`α` Ergodic Rate-Region Inclusion (Theorem 8 / Remark 11)

Proves a genuine counterexample refuting the literal constant-`α` ergodic rate-region inclusion
`ergodicFDSACRateRegion ⊆ ergodicISACConstAlphaRateRegion` of Theorem 8 under Remark 11 (Eq. (15))
of Ouyang, Liu, and Zhang, *Revealing the Impact of Beamforming in ISAC* (`arXiv:2307.15023v1`),
under standard Lean axioms.

The counterexample uses the paper's Section V broadside ULA steering vector
`h_s = (1, …, 1) ∈ ℂ^M` with `N = 1`, `L = 1`, `p = 1`, large antenna count `M`, large sensing
path gain `α_s`, small FDSAC bandwidth share `κ`, and small communication path gain `α_c`.

## Main declarations

- `hasLaw_orth_norm_sq_ula_rayleighChannel`: unitary invariance via Householder reflection showing
  the squared norm orthogonal to the ULA S-C beamformer follows `gammaMeasure (M - 1) α_c⁻¹`.
- `paretoInstCommRate_le_scInstCommRate_add_min`: pointwise upper bound on the Pareto-optimal
  instantaneous communication rate in terms of the S-C rate and capped C-C rate.
- `paretoInstSensingRate_le_min_max`: pointwise upper bound on the Pareto-optimal instantaneous
  sensing rate in terms of the S-C rate, C-C rate, and scaled C-C communication rate.
- `exists_not_ergodicFDSACRateRegion_subset_ergodicISACConstAlphaRateRegion`: existence of valid
  system parameters with broadside ULA `h_s` where `ergodicFDSACRateRegion` is not contained in
  `ergodicISACConstAlphaRateRegion`.

## Source correspondence

- `Manuscript.tex`, Section III-C (Remark 11, Eq. (15)), Section IV
  (Theorem 8), and Section V (ULA steering vector `b(0)`).
-/

namespace Papers.arxiv_2307_15023

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace Matrix Topology

public section

/-! ### Step 0: ULA Steering Vector and Householder Unitary Reduction -/

private noncomputable def ulaVec (M : ℕ) : EuclideanSpace ℂ (Fin M) :=
  WithLp.toLp 2 (fun _ : Fin M ↦ (1 : ℂ))

private lemma norm_sq_ulaVec (M : ℕ) : ‖ulaVec M‖ ^ 2 = (M : ℝ) := by
  rw [ulaVec, EuclideanSpace.norm_sq_eq]; simp

private lemma norm_ulaVec (M : ℕ) : ‖ulaVec M‖ = Real.sqrt (M : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg (ulaVec M)), norm_sq_ulaVec]

private lemma ulaVec_ne_zero {M : ℕ} (hM : 1 ≤ M) : ulaVec M ≠ 0 := by
  intro h0
  have h := norm_sq_ulaVec M
  rw [h0, norm_zero, zero_pow two_ne_zero] at h
  linarith [show (0 : ℝ) < (M : ℝ) by positivity]

private lemma scBeamformer_ulaVec_ofLp {M : ℕ} (i : Fin M) :
    (scBeamformer (ulaVec M)).ofLp i = (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) := by
  rw [scBeamformer_def, norm_ulaVec]; simp [ulaVec, Complex.real_smul]

private lemma householder_unitary {M : ℕ} {w : EuclideanSpace ℂ (Fin M)} (hw : ‖w‖ = 1) :
    let P : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j ↦ w.ofLp i * star (w.ofLp j)
    let H : Matrix (Fin M) (Fin M) ℂ := 1 - (2 : ℂ) • P
    Hᴴ = H ∧ H * Hᴴ = 1 := by
  intro P H
  have hHer : Pᴴ = P := by ext i j; simp [P, Matrix.conjTranspose_apply, mul_comm]
  have hwn : ∑ k : Fin M, star (w.ofLp k) * w.ofLp k = 1 := by
    have hsq : ∑ k : Fin M, ‖w.ofLp k‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hw, one_pow]
    calc ∑ k : Fin M, star (w.ofLp k) * w.ofLp k
        = ∑ k : Fin M, ((‖w.ofLp k‖ ^ 2 : ℝ) : ℂ) := Finset.sum_congr rfl fun k _ ↦ by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      _ = ((∑ k : Fin M, ‖w.ofLp k‖ ^ 2 : ℝ) : ℂ) := by push_cast; rfl
      _ = 1 := by rw [hsq]; norm_num
  have hIdem : P * P = P := by
    ext i j; simp only [Matrix.mul_apply, P, Matrix.of_apply]
    calc ∑ k : Fin M, w.ofLp i * star (w.ofLp k) * (w.ofLp k * star (w.ofLp j))
        = w.ofLp i * (∑ k : Fin M, star (w.ofLp k) * w.ofLp k) * star (w.ofLp j) := by
            rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
      _ = w.ofLp i * star (w.ofLp j) := by rw [hwn, mul_one]
  have hH_her : Hᴴ = H := by
    dsimp only [H]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_smul, hHer]; simp
  refine ⟨hH_her, ?_⟩
  rw [hH_her]; dsimp only [H]
  rw [sub_mul, one_mul, Matrix.smul_mul, mul_sub, mul_one, Matrix.mul_smul, hIdem]
  ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring

private lemma householder_mulVec_apply {M : ℕ} (w x : EuclideanSpace ℂ (Fin M)) :
    let P : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j ↦ w.ofLp i * star (w.ofLp j)
    let H : Matrix (Fin M) (Fin M) ℂ := 1 - (2 : ℂ) • P
    WithLp.toLp 2 (H *ᵥ x.ofLp) = x - (2 : ℂ) • (inner ℂ w x • w) := by
  intro P H; ext i
  simp only [H, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
    Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  congr 1
  have hPx : (P *ᵥ x.ofLp) i = inner ℂ w x * w.ofLp i := by
    simp only [Matrix.mulVec, dotProduct, P, Matrix.of_apply,
      EuclideanSpace.inner_eq_star_dotProduct, Pi.star_apply]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hPx]

private lemma inner_unitary_mulVec {M : ℕ} {U : Matrix (Fin M) (Fin M) ℂ} (hU : Uᴴ * U = 1)
    (x y : EuclideanSpace ℂ (Fin M)) :
    inner ℂ (WithLp.toLp 2 (U *ᵥ x.ofLp)) (WithLp.toLp 2 (U *ᵥ y.ofLp)) = inner ℂ x y := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  change (U *ᵥ y.ofLp) ⬝ᵥ star (U *ᵥ x.ofLp) = y.ofLp ⬝ᵥ star x.ofLp
  rw [dotProduct_comm, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU,
    Matrix.vecMul_one, dotProduct_comm]

/-- Under `rayleighChannelMeasure M αc` (`M ≥ 2`, `αc > 0`), the squared norm orthogonal to the
broadside ULA sensing-centric beamformer follows `gammaMeasure (M - 1) αc⁻¹`. -/
theorem hasLaw_orth_norm_sq_ula_rayleighChannel {M : ℕ} (hM : 2 ≤ M) {αc : ℝ} (hα : 0 < αc) :
    let hs : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
    HasLaw (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖hc‖ ^ 2 - ‖inner ℂ (scBeamformer hs) hc‖ ^ 2)
      (gammaMeasure ((M - 1 : ℕ) : ℝ) αc⁻¹) (rayleighChannelMeasure M αc) := by
  intro hs
  let i0 : Fin M := ⟨0, by omega⟩
  let e0 : EuclideanSpace ℂ (Fin M) := EuclideanSpace.single i0 (1 : ℂ)
  let u : EuclideanSpace ℂ (Fin M) := scBeamformer hs
  have hhs_eq : hs = ulaVec M := rfl
  have hu_norm : ‖u‖ = 1 := scBeamformer_norm_eq_one (ulaVec_ne_zero (by omega))
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hinv_lt1 : (Real.sqrt (M : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ <| by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by exact_mod_cast (show 1 < M by omega))
  have hinner_e0_u : inner ℂ e0 u = (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [EuclideanSpace.inner_single_left]; simp only [map_one, one_mul, u, hhs_eq]
    exact scBeamformer_ulaVec_ofLp i0
  have hinner_u_e0 : inner ℂ u e0 = (((Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [← inner_conj_symm, hinner_e0_u, Complex.conj_ofReal]
  let v : EuclideanSpace ℂ (Fin M) := u - e0
  have hv_sq : ‖v‖ ^ 2 = 2 * (1 - (Real.sqrt (M : ℝ))⁻¹) := by
    have hvv : inner ℂ v v = (((2 * (1 - (Real.sqrt (M : ℝ))⁻¹) : ℝ) : ℂ)) := by
      dsimp only [v]
      rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_self_eq_norm_sq_to_K,
        inner_self_eq_norm_sq_to_K, hu_norm, he0_norm, hinner_e0_u, hinner_u_e0]
      push_cast; ring
    rw [inner_self_eq_norm_sq_to_K] at hvv
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hvv)
  have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) fun h0 ↦ by
    have : 0 < ‖v‖ ^ 2 := by rw [hv_sq]; linarith
    rw [← h0, zero_pow two_ne_zero] at this; linarith
  let w : EuclideanSpace ℂ (Fin M) := (‖v‖⁻¹ : ℝ) • v
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hw_coe : w = ((‖v‖⁻¹ : ℝ) : ℂ) • v := by dsimp only [w]; rw [Complex.coe_smul]
  let P : Matrix (Fin M) (Fin M) ℂ := Matrix.of fun i j ↦ w.ofLp i * star (w.ofLp j)
  let H : Matrix (Fin M) (Fin M) ℂ := 1 - (2 : ℂ) • P
  have hH_unit := householder_unitary hw_norm
  have hH_left : Hᴴ * H = 1 := by have h1 := hH_unit.2; rw [hH_unit.1] at h1 ⊢; exact h1
  have hHu : WithLp.toLp 2 (H *ᵥ u.ofLp) = e0 := by
    rw [householder_mulVec_apply w u]
    have hvu : inner ℂ v u = (((1 - (Real.sqrt (M : ℝ))⁻¹ : ℝ) : ℂ)) := by
      dsimp only [v]; rw [inner_sub_left, inner_self_eq_norm_sq_to_K, hu_norm, hinner_e0_u]
      push_cast; ring
    have hwu : inner ℂ w u = (((‖v‖⁻¹ * (1 - (Real.sqrt (M : ℝ))⁻¹) : ℝ) : ℂ)) := by
      rw [hw_coe, inner_smul_left, Complex.conj_ofReal, hvu]; push_cast; rfl
    have hcoeff : (2 : ℂ) * inner ℂ w u * ((‖v‖⁻¹ : ℝ) : ℂ) = 1 := by
      rw [hwu]; norm_cast
      calc 2 * (‖v‖⁻¹ * (1 - (Real.sqrt (M : ℝ))⁻¹)) * ‖v‖⁻¹
          = (2 * (1 - (Real.sqrt (M : ℝ))⁻¹)) / ‖v‖ ^ 2 := by ring
        _ = ‖v‖ ^ 2 / ‖v‖ ^ 2 := by rw [← hv_sq]
        _ = 1 := div_self (sq_pos_of_pos hv_pos).ne'
    have h2 : (2 : ℂ) • (inner ℂ w u • w) = v := by
      nth_rw 2 [hw_coe]; rw [smul_smul, smul_smul, hcoeff, one_smul]
    rw [h2]; simp [v]
  let g : EuclideanSpace ℂ (Fin M) → EuclideanSpace ℂ (Fin M) :=
    fun hc ↦ WithLp.toLp 2 (H *ᵥ hc.ofLp)
  let f : EuclideanSpace ℂ (Fin M) → ℝ := fun hc ↦ ‖hc‖ ^ 2 - ‖inner ℂ e0 hc‖ ^ 2
  have hg_meas : Measurable g := by
    have hofLp : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦ hc.ofLp) :=
      (PiLp.continuous_ofLp 2 (fun _ : Fin M ↦ ℂ)).measurable
    have hmul : Measurable (fun z : Fin M → ℂ ↦ H *ᵥ z) := by
      refine Measurable.of_eval fun i ↦ ?_
      simp only [Matrix.mulVec, dotProduct]
      exact Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)
    exact (PiLp.continuous_toLp 2 (fun _ : Fin M ↦ ℂ)).measurable.comp (hmul.comp hofLp)
  have hf_meas : Measurable f :=
    ((continuous_norm.pow 2).sub
      ((continuous_norm.comp (continuous_const.inner continuous_id)).pow 2)).measurable
  have hcomp : (f ∘ g) = fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖hc‖ ^ 2 - ‖inner ℂ u hc‖ ^ 2 := by
    ext hc; simp only [Function.comp_apply, f, g]
    have hnorm : ‖WithLp.toLp 2 (H *ᵥ hc.ofLp)‖ ^ 2 = ‖hc‖ ^ 2 := by
      have hi := inner_unitary_mulVec hH_left hc hc
      rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hi
      exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hi)
    have hinner : inner ℂ e0 (WithLp.toLp 2 (H *ᵥ hc.ofLp)) = inner ℂ u hc := by
      rw [← hHu]; exact inner_unitary_mulVec hH_left u hc
    rw [hnorm, hinner]
  refine ⟨(hcomp ▸ hf_meas.comp hg_meas).aemeasurable, ?_⟩
  rw [← hcomp, ← Measure.map_map hf_meas hg_meas,
    map_unitary_rayleighChannelMeasure hα.le hH_unit.2]
  exact (hasLaw_orth_norm_sq_single_rayleighChannel hM hα).map_eq

/-! ### Step 1: Pointwise Upper Bounds on Pareto Instantaneous Rates -/

/-- Pointwise upper bound on the Pareto-optimal instantaneous communication rate for `N = L = p = 1`
and `α ∈ (0, 1)`. -/
theorem paretoInstCommRate_le_scInstCommRate_add_min {M : ℕ} {αs α : ℝ}
    (hαs : 0 < αs) (hα0 : 0 < α) (hα1 : α < 1)
    {hs hc : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) (hc0 : hc ≠ 0) :
    paretoInstCommRate 1 1 1 αs α hs hc ≤
      scInstCommRate 1 hs hc +
        min (ccInstCommRate 1 hc) (((1 - α) / α) * scSensingRate 1 1 1 αs hs) := by
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hcc_nn : 0 ≤ ccInstCommRate 1 hc := by
    rw [ccInstCommRate_def]; exact Real.logb_nonneg one_lt_two (by nlinarith [sq_nonneg ‖hc‖])
  have hsc_c_nn : 0 ≤ scInstCommRate 1 hs hc := by
    rw [scInstCommRate_def, commRate_def]
    exact Real.logb_nonneg one_lt_two (by nlinarith [sq_nonneg ‖inner ℂ (scBeamformer hs) hc‖])
  have hsc_s_nn : 0 ≤ scSensingRate 1 1 1 αs hs := by
    rw [scSensingRate_eq 1 1 1 αs hs0]; simp only [Nat.cast_one, inv_one, one_mul, mul_one]
    exact Real.logb_nonneg one_lt_two (by nlinarith [sq_nonneg ‖hs‖])
  set R1 := Real.logb 2 (1 + paretoAlpha11 1 hc) / (1 - α)
  set R2 := Real.logb 2 (1 + paretoAlpha22 1 1 1 αs hs) / ((1 : ℕ) * α)
  by_cases hcc : α * R1 ≤ ccInstSensingRate 1 1 1 αs hs hc
  · have hbw := paretoBeamformer_eq_ccBeamformer_of_le (N := 1) (L := 1) (p := 1) (αs := αs)
      hα (Or.inr ⟨hα1, hcc⟩)
    have hcc_le_sc : ccInstSensingRate 1 1 1 αs hs hc ≤ scSensingRate 1 1 1 αs hs := by
      rw [ccInstSensingRate_def]
      exact sensingRate_le_scSensingRate 1 1 zero_le_one hαs.le hs0 (ccBeamformer_norm_eq_one hc0)
    have hleT : ccInstCommRate 1 hc ≤ ((1 - α) / α) * scSensingRate 1 1 1 αs hs := by
      have hcc_eq : ccInstCommRate 1 hc = ((1 - α) / α) * (α * R1) := by
        rw [ccInstCommRate_def, ← paretoAlpha11_def]; dsimp only [R1]
        field_simp [hα0.ne', h1α.ne']
      rw [hcc_eq]
      exact mul_le_mul_of_nonneg_left (hcc.trans hcc_le_sc) (div_nonneg h1α.le hα0.le)
    rw [paretoInstCommRate_def, hbw, commRate_ccBeamformer 1 hc0, min_eq_left hleT]; linarith
  push Not at hcc
  by_cases hsc : (1 - α) * R2 ≤ scInstCommRate 1 hs hc
  · have hbw := paretoBeamformer_eq_scBeamformer_of_le (N := 1) (L := 1) (p := 1) (αs := αs)
      hα (Or.inr ⟨hα0, hcc, hsc⟩)
    rw [paretoInstCommRate_def, hbw, scInstCommRate_def]
    linarith [le_min hcc_nn (mul_nonneg (div_nonneg h1α.le hα0.le) hsc_s_nn)]
  push Not at hsc
  have hr := paretoBeamformer_interior_rates_eq le_rfl le_rfl zero_lt_one hαs hα0 hα1 hc0 hs0
    hcc hsc
  have hle_T : paretoInstCommRate 1 1 1 αs α hs hc ≤
      ((1 - α) / α) * scSensingRate 1 1 1 αs hs := by
    have hrel : paretoInstCommRate 1 1 1 αs α hs hc =
        ((1 - α) / α) * paretoInstSensingRate 1 1 1 αs α hs hc := by
      rw [paretoInstCommRate_def, paretoInstSensingRate_def, hr.1, hr.2]; field_simp [hα0.ne']
    rw [hrel]
    exact mul_le_mul_of_nonneg_left
      (paretoInstSensingRate_le_scSensingRate le_rfl le_rfl zero_lt_one hαs hα hc0 hs0)
      (div_nonneg h1α.le hα0.le)
  have hmin := le_min
    (paretoInstCommRate_le_ccInstCommRate le_rfl le_rfl zero_lt_one hαs hα hc0 hs0) hle_T
  linarith

/-- Pointwise upper bound on the Pareto-optimal instantaneous sensing rate for `N = L = p = 1`
and `α ∈ (0, 1)`. -/
theorem paretoInstSensingRate_le_min_max {M : ℕ} {αs α : ℝ}
    (hαs : 0 < αs) (hα0 : 0 < α) (hα1 : α < 1)
    {hs hc : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) (hc0 : hc ≠ 0) :
    paretoInstSensingRate 1 1 1 αs α hs hc ≤
      min (scSensingRate 1 1 1 αs hs)
        (max (ccInstSensingRate 1 1 1 αs hs hc) ((α / (1 - α)) * ccInstCommRate 1 hc)) := by
  have hα : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0.le, hα1.le⟩
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  refine le_min (paretoInstSensingRate_le_scSensingRate le_rfl le_rfl zero_lt_one hαs hα hc0 hs0) ?_
  set R1 := Real.logb 2 (1 + paretoAlpha11 1 hc) / (1 - α)
  set R2 := Real.logb 2 (1 + paretoAlpha22 1 1 1 αs hs) / ((1 : ℕ) * α)
  by_cases hcc : α * R1 ≤ ccInstSensingRate 1 1 1 αs hs hc
  · have hbw := paretoBeamformer_eq_ccBeamformer_of_le (N := 1) (L := 1) (p := 1) (αs := αs)
      hα (Or.inr ⟨hα1, hcc⟩)
    rw [paretoInstSensingRate_def, hbw, ccInstSensingRate_def]; exact le_max_left _ _
  push Not at hcc
  by_cases hsc : (1 - α) * R2 ≤ scInstCommRate 1 hs hc
  · have hbw := paretoBeamformer_eq_scBeamformer_of_le (N := 1) (L := 1) (p := 1) (αs := αs)
      hα (Or.inr ⟨hα0, hcc, hsc⟩)
    have hsc_le_cc : scInstCommRate 1 hs hc ≤ ccInstCommRate 1 hc := by
      rw [scInstCommRate_def]
      exact commRate_le_ccInstCommRate zero_le_one hc (scBeamformer_norm_eq_one hs0)
    have hR2_eq : scSensingRate 1 1 1 αs hs = (α / (1 - α)) * ((1 - α) * R2) := by
      rw [scSensingRate_eq 1 1 1 αs hs0]; dsimp only [R2]; rw [paretoAlpha22_def]
      simp only [Nat.cast_one, inv_one, one_mul]; field_simp [hα0.ne', h1α.ne']
    rw [paretoInstSensingRate_def, hbw, ← scSensingRate_def, hR2_eq]
    exact (mul_le_mul_of_nonneg_left (hsc.trans hsc_le_cc) (div_nonneg hα0.le h1α.le)).trans
      (le_max_right _ _)
  push Not at hsc
  have hr := paretoBeamformer_interior_rates_eq le_rfl le_rfl zero_lt_one hαs hα0 hα1 hc0 hs0
    hcc hsc
  have hrel : paretoInstSensingRate 1 1 1 αs α hs hc =
      (α / (1 - α)) * paretoInstCommRate 1 1 1 αs α hs hc := by
    rw [paretoInstSensingRate_def, paretoInstCommRate_def, hr.1, hr.2]; field_simp [h1α.ne']
  rw [hrel]
  exact (mul_le_mul_of_nonneg_left
    (paretoInstCommRate_le_ccInstCommRate le_rfl le_rfl zero_lt_one hαs hα hc0 hs0)
    (div_nonneg hα0.le h1α.le)).trans (le_max_right _ _)

/-! ### Step 2: Elementary Stirling and Gamma Upper-Tail Expectation Lower Bound -/

private lemma log_one_add_ge_sub_sq_div_two {u : ℝ} (hu : 0 ≤ u) :
    u - u ^ 2 / 2 ≤ Real.log (1 + u) := by
  let h : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt h (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have h1t : 1 + t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have h1 : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id t).const_add 1).log h1t
    have h2 : HasDerivAt (fun s ↦ s - s ^ 2 / 2) (1 - t) t := by
      have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        have h0 := (hasDerivAt_pow 2 t).div_const 2
        have heq : (2 : ℕ) * t ^ (2 - 1) / 2 = t := by norm_num
        rwa [heq] at h0
      exact (hasDerivAt_id t).fun_sub hsq
    have hsub := h1.fun_sub h2
    have heq : 1 / (1 + t) - (1 - t) = t ^ 2 / (1 + t) := by field_simp [h1t]; ring
    rwa [heq] at hsub
  have hmono : MonotoneOn h (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := interior_subset ht
      rw [(hderiv t ht0).deriv]
      positivity)
  have h0 : h 0 ≤ h u := hmono (Set.mem_Ici.mpr le_rfl) hu hu
  simp only [h, add_zero, Real.log_one, zero_pow two_ne_zero, zero_div, sub_self] at h0; linarith

private lemma two_mul_le_two_add_mul_log {x : ℝ} (hx : 0 ≤ x) :
    2 * x ≤ (2 + x) * Real.log (1 + x) := by
  let g : ℝ → ℝ := fun t ↦ (2 + t) * Real.log (1 + t) - 2 * t
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt g (Real.log (1 + t) - t / (1 + t)) t :=
    fun t ht ↦ by
      have h1t : 0 < 1 + t := by linarith [Set.mem_Ici.mp ht]
      have h1 : HasDerivAt (fun s ↦ 2 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 2
      have h2 : HasDerivAt (fun s ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log h1t.ne'
      have h3 : HasDerivAt (fun s ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
      have hsub := (h1.fun_mul h2).fun_sub h3
      have heq : 1 * Real.log (1 + t) + (2 + t) * (1 / (1 + t)) - 2 =
          Real.log (1 + t) - t / (1 + t) := by field_simp [h1t.ne']; ring
      rwa [heq] at hsub
  have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have ht0 : 0 ≤ t := interior_subset ht; have h1t : 0 < 1 + t := by linarith
      rw [(hderiv t ht0).deriv]
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1t)
      rw [Real.log_inv] at hinv
      have hdiv : (1 + t)⁻¹ - 1 = -(t / (1 + t)) := by field_simp [h1t.ne']; ring
      linarith)
  have h0 : g 0 ≤ g x := hmono (Set.mem_Ici.mpr le_rfl) hx hx
  simp only [g, add_zero, Real.log_one, mul_zero, sub_self] at h0; linarith

private lemma factorial_le_stirling {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤ Real.exp 1 * (n : ℝ) ^ ((n : ℝ) + 1 / 2) * Real.exp (-(n : ℝ)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Nat.factorial_one, Nat.cast_one, Real.one_rpow, mul_one]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hstep_log : 1 ≤ ((k : ℝ) + 1 / 2) * Real.log (((k : ℝ) + 1) / (k : ℝ)) := by
      have hx := two_mul_le_two_add_mul_log (x := (k : ℝ)⁻¹) (inv_nonneg.mpr hk_pos.le)
      have h1x : 1 + (k : ℝ)⁻¹ = ((k : ℝ) + 1) / (k : ℝ) := by field_simp [hk_pos.ne']
      rw [h1x] at hx
      have hmul := mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ (k : ℝ) / 2 by positivity)
      have hl : (k : ℝ) / 2 * (2 * (k : ℝ)⁻¹) = 1 := by field_simp [hk_pos.ne']
      have hr : (k : ℝ) / 2 * ((2 + (k : ℝ)⁻¹) * Real.log (((k : ℝ) + 1) / (k : ℝ))) =
          ((k : ℝ) + 1 / 2) * Real.log (((k : ℝ) + 1) / (k : ℝ)) := by field_simp [hk_pos.ne']
      linarith
    have hexp_step : Real.exp 1 * (k : ℝ) ^ ((k : ℝ) + 1 / 2) ≤
        ((k : ℝ) + 1) ^ ((k : ℝ) + 1 / 2) := by
      have h1 : Real.exp 1 ≤ (((k : ℝ) + 1) / (k : ℝ)) ^ ((k : ℝ) + 1 / 2) := by
        rw [Real.rpow_def_of_pos (div_pos hk1_pos hk_pos), mul_comm]
        exact Real.exp_le_exp.mpr hstep_log
      rwa [Real.div_rpow hk1_pos.le hk_pos.le, le_div_iff₀ (Real.rpow_pos_of_pos hk_pos _)] at h1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hexp_eq : Real.exp (-(k : ℝ)) = Real.exp 1 * Real.exp (-((k : ℝ) + 1)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrpow_eq : ((k : ℝ) + 1) ^ (((k : ℝ) + 1) + 1 / 2) =
        ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ ((k : ℝ) + 1 / 2) := by
      rw [show ((k : ℝ) + 1) + 1 / 2 = 1 + ((k : ℝ) + 1 / 2) by ring,
        Real.rpow_add hk1_pos, Real.rpow_one]
    calc ((k : ℝ) + 1) * (k.factorial : ℝ)
        ≤ ((k : ℝ) + 1) * (Real.exp 1 * (k : ℝ) ^ ((k : ℝ) + 1 / 2) * Real.exp (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_left ih hk1_pos.le
      _ = ((k : ℝ) + 1) * Real.exp 1 * (Real.exp 1 * (k : ℝ) ^ ((k : ℝ) + 1 / 2)) *
            Real.exp (-((k : ℝ) + 1)) := by rw [hexp_eq]; ring
      _ ≤ ((k : ℝ) + 1) * Real.exp 1 * ((k : ℝ) + 1) ^ ((k : ℝ) + 1 / 2) *
            Real.exp (-((k : ℝ) + 1)) := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_step (by positivity)) (Real.exp_pos _).le
      _ = Real.exp 1 * ((k : ℝ) + 1) ^ (((k : ℝ) + 1) + 1 / 2) * Real.exp (-((k : ℝ) + 1)) := by
          rw [hrpow_eq]; ring

private lemma integral_min_gammaMeasure_le {M : ℕ} (hM : 25 ≤ M) :
    let u0 : ℝ := (M : ℝ) + (5 / 2 : ℝ) * Real.sqrt (M : ℝ)
    let c0 : ℝ := Real.exp (-9) / 4
    ∫ x, min x u0 ∂(gammaMeasure (M : ℝ) 1) ≤ (M : ℝ) - c0 * Real.sqrt (M : ℝ) := by
  intro u0 c0
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hsqrt_ge5 : (5 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 5 by norm_num)]
    exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hM)
  have hint_id : Integrable (fun x : ℝ ↦ x) (gammaMeasure (M : ℝ) 1) := by
    simpa [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure hM_pos zero_lt_one 1
  have hint_pos : Integrable (fun x : ℝ ↦ max (x - u0) 0) (gammaMeasure (M : ℝ) 1) := by
    refine hint_id.mono'
      ((continuous_id.sub continuous_const).max continuous_const).measurable.aestronglyMeasurable ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (M : ℝ) 1] with x hx
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    have hu0_nn : 0 ≤ u0 := by positivity
    exact max_le (by linarith) hx.le
  have hsplit : (fun x : ℝ ↦ min x u0) = fun x : ℝ ↦ x - max (x - u0) 0 := by
    ext x; rcases le_total x u0 with hle | hge
    · rw [min_eq_left hle, max_eq_right (sub_nonpos.mpr hle), sub_zero]
    · rw [min_eq_right hge, max_eq_left (sub_nonneg.mpr hge)]; ring
  rw [hsplit, integral_sub hint_id hint_pos,
    TauCeti.Probability.integral_id_gammaMeasure hM_pos zero_lt_one, div_one]
  suffices htail : c0 * Real.sqrt (M : ℝ) ≤
      ∫ x, max (x - u0) 0 ∂(gammaMeasure (M : ℝ) 1) by linarith
  rw [TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi hM_pos zero_lt_one]
  set a : ℝ := (M : ℝ) + 3 * Real.sqrt (M : ℝ)
  set b : ℝ := (M : ℝ) + 4 * Real.sqrt (M : ℝ)
  have hsub : Set.Icc a b ⊆ Set.Ioi (0 : ℝ) := fun x hx ↦
    Set.mem_Ioi.mpr (by have := hx.1; dsimp only [a] at this; linarith)
  let g : ℝ → ℝ := fun x ↦
    ((1 : ℝ) ^ (M : ℝ) / Real.Gamma (M : ℝ) * x ^ ((M : ℝ) - 1) * Real.exp (-(1 * x))) •
      max (x - u0) 0
  have hint_g : IntegrableOn g (Set.Ioi 0) :=
    (TauCeti.Probability.integrable_gammaMeasure_iff_integrableOn_Ioi hM_pos zero_lt_one _).mp
      hint_pos
  have hG_pos : 0 < Real.Gamma (M : ℝ) := Real.Gamma_pos_of_pos hM_pos
  have hle_Ioi : ∫ x in Set.Icc a b, g x ≤ ∫ x in Set.Ioi (0 : ℝ), g x :=
    setIntegral_mono_set hint_g
      (ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ by
        dsimp only [g]; rw [smul_eq_mul]
        exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg (by positivity) hG_pos.le)
          (Real.rpow_nonneg (Set.mem_Ioi.mp hx).le _)) (Real.exp_pos _).le) (le_max_right _ _))
      (Eventually.of_forall hsub)
  have hGamma : Real.Gamma (M : ℝ) ≤
      Real.exp 1 * (M : ℝ) ^ ((M : ℝ) - 1 / 2) * Real.exp (-(M : ℝ)) := by
    have hM1 : (M : ℝ) = ((M - 1 : ℕ) : ℝ) + 1 := by
      have : M - 1 + 1 = M := by omega
      exact_mod_cast this.symm
    have hfac_rel : (M : ℝ) * ((M - 1).factorial : ℝ) = (M.factorial : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (show M ≠ 0 by omega)
    have hpow : (M : ℝ) ^ ((M : ℝ) + 1 / 2) = (M : ℝ) * (M : ℝ) ^ ((M : ℝ) - 1 / 2) := by
      rw [show (M : ℝ) + 1 / 2 = 1 + ((M : ℝ) - 1 / 2) by ring, Real.rpow_add hM_pos, Real.rpow_one]
    conv_lhs => rw [hM1, Real.Gamma_nat_eq_factorial]
    refine le_of_mul_le_mul_left ?_ hM_pos
    rw [hfac_rel]
    calc (M.factorial : ℝ)
        ≤ Real.exp 1 * (M : ℝ) ^ ((M : ℝ) + 1 / 2) * Real.exp (-(M : ℝ)) :=
          factorial_le_stirling (by omega)
      _ = (M : ℝ) * (Real.exp 1 * (M : ℝ) ^ ((M : ℝ) - 1 / 2) * Real.exp (-(M : ℝ))) := by
          rw [hpow]; ring
  have hg_lb : ∀ x ∈ Set.Icc a b, c0 ≤ g x := fun x hx ↦ by
    have hx_pos : 0 < x := hsub hx
    set t : ℝ := x - (M : ℝ)
    have ht_lo : 3 * Real.sqrt (M : ℝ) ≤ t := by dsimp only [t, a] at *; linarith [hx.1]
    have ht_hi : t ≤ 4 * Real.sqrt (M : ℝ) := by dsimp only [t, b] at *; linarith [hx.2]
    have ht_nn : 0 ≤ t := by linarith
    have hx_le_2M : x ≤ 2 * (M : ℝ) := by
      have h4 : 4 * Real.sqrt (M : ℝ) ≤ (M : ℝ) := by nlinarith [Real.sq_sqrt hM_pos.le, hsqrt_ge5]
      dsimp only [t] at ht_hi; linarith
    have hlog_lb : -8 ≤ (M : ℝ) * Real.log (x / (M : ℝ)) - t := by
      rw [show x / (M : ℝ) = 1 + t / (M : ℝ) by dsimp only [t]; field_simp [hM_pos.ne']; ring]
      have h2 := mul_le_mul_of_nonneg_left
        (log_one_add_ge_sub_sq_div_two (div_nonneg ht_nn hM_pos.le)) hM_pos.le
      have hsimp : (M : ℝ) * (t / (M : ℝ) - (t / (M : ℝ)) ^ 2 / 2) - t =
          -(t ^ 2 / (2 * (M : ℝ))) := by field_simp [hM_pos.ne']; ring
      have ht2 : t ^ 2 ≤ 16 * (M : ℝ) := by
        have hsq := pow_le_pow_left₀ ht_nn ht_hi 2
        rw [mul_pow, Real.sq_sqrt hM_pos.le] at hsq; linarith
      have hdiv8 : t ^ 2 / (2 * (M : ℝ)) ≤ 8 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith
    have hpow_exp : Real.exp (-8) * ((M : ℝ) ^ (M : ℝ) * Real.exp (-(M : ℝ))) ≤
        x ^ (M : ℝ) * Real.exp (-x) := by
      have hexp1 := Real.exp_le_exp.mpr hlog_lb
      have hrew : Real.exp ((M : ℝ) * Real.log (x / (M : ℝ)) - t) =
          (x ^ (M : ℝ) * Real.exp (-x)) / ((M : ℝ) ^ (M : ℝ) * Real.exp (-(M : ℝ))) := by
        rw [Real.exp_sub, Real.rpow_def_of_pos hx_pos, Real.rpow_def_of_pos hM_pos,
          Real.log_div hx_pos.ne' hM_pos.ne', mul_sub, Real.exp_sub,
          show t = x - (M : ℝ) from rfl, Real.exp_sub, Real.exp_neg, Real.exp_neg,
          mul_comm (Real.log x), mul_comm (Real.log (M : ℝ))]
        field_simp [(Real.exp_pos _).ne']
      rwa [hrew, le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos hM_pos _) (Real.exp_pos _))] at hexp1
    have hden_lb : Real.exp (-9) / (2 * Real.sqrt (M : ℝ)) ≤
        x ^ ((M : ℝ) - 1) * Real.exp (-x) / Real.Gamma (M : ℝ) := by
      have hx_rpow : x ^ (M : ℝ) = x * x ^ ((M : ℝ) - 1) := by
        conv_lhs => rw [show (M : ℝ) = 1 + ((M : ℝ) - 1) by ring]
        rw [Real.rpow_add hx_pos, Real.rpow_one]
      have hnum : x ^ (M : ℝ) * Real.exp (-x) ≤
          (2 * (M : ℝ)) * (x ^ ((M : ℝ) - 1) * Real.exp (-x)) := by
        rw [hx_rpow, mul_assoc]
        exact mul_le_mul_of_nonneg_right hx_le_2M
          (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.exp_pos _).le)
      rw [div_le_div_iff₀ (by positivity) hG_pos]
      have hG_mul : Real.exp (-9) * Real.Gamma (M : ℝ) ≤
          Real.exp (-8) * ((M : ℝ) ^ ((M : ℝ) - 1 / 2) * Real.exp (-(M : ℝ))) := by
        have hexp9 : Real.exp (-9) * Real.exp 1 = Real.exp (-8) := by rw [← Real.exp_add]; norm_num
        calc Real.exp (-9) * Real.Gamma (M : ℝ)
            ≤ Real.exp (-9) * (Real.exp 1 * (M : ℝ) ^ ((M : ℝ) - 1 / 2) * Real.exp (-(M : ℝ))) :=
              mul_le_mul_of_nonneg_left hGamma (Real.exp_pos (-9)).le
          _ = (Real.exp (-9) * Real.exp 1) * ((M : ℝ) ^ ((M : ℝ) - 1 / 2) * Real.exp (-(M : ℝ))) :=
              by ring
          _ = Real.exp (-8) * ((M : ℝ) ^ ((M : ℝ) - 1 / 2) * Real.exp (-(M : ℝ))) := by rw [hexp9]
      have hsp : Real.sqrt (M : ℝ) * (M : ℝ) ^ ((M : ℝ) - 1 / 2) = (M : ℝ) ^ (M : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM_pos]; congr 1; ring
      have hstep : Real.exp (-9) * Real.Gamma (M : ℝ) * (2 * (M : ℝ)) ≤
          2 * Real.sqrt (M : ℝ) * (x ^ (M : ℝ) * Real.exp (-x)) := by
        calc Real.exp (-9) * Real.Gamma (M : ℝ) * (2 * (M : ℝ))
            ≤ Real.exp (-8) * ((M : ℝ) ^ ((M : ℝ) - 1 / 2) * Real.exp (-(M : ℝ))) *
                (2 * (M : ℝ)) := mul_le_mul_of_nonneg_right hG_mul (by positivity)
          _ = 2 * Real.sqrt (M : ℝ) *
                (Real.exp (-8) * ((Real.sqrt (M : ℝ) * (M : ℝ) ^ ((M : ℝ) - 1 / 2)) *
                  Real.exp (-(M : ℝ)))) := by
                have h2M : 2 * (M : ℝ) = 2 * (Real.sqrt (M : ℝ) * Real.sqrt (M : ℝ)) := by
                  rw [Real.mul_self_sqrt hM_pos.le]
                rw [h2M]; ring
          _ = 2 * Real.sqrt (M : ℝ) *
                (Real.exp (-8) * ((M : ℝ) ^ (M : ℝ) * Real.exp (-(M : ℝ)))) := by rw [hsp]
          _ ≤ 2 * Real.sqrt (M : ℝ) * (x ^ (M : ℝ) * Real.exp (-x)) :=
              mul_le_mul_of_nonneg_left hpow_exp (by positivity)
      exact le_of_mul_le_mul_right (by
        have h1 := mul_le_mul_of_nonneg_left hnum (show 0 ≤ 2 * Real.sqrt (M : ℝ) by positivity)
        linarith) (by positivity : 0 < 2 * (M : ℝ))
    have hmax_lb : (1 / 2 : ℝ) * Real.sqrt (M : ℝ) ≤ max (x - u0) 0 := by
      have hsub_u0 : (1 / 2 : ℝ) * Real.sqrt (M : ℝ) ≤ x - u0 := by
        dsimp only [u0, a] at *; linarith [hx.1]
      exact hsub_u0.trans (le_max_left _ _)
    dsimp only [g, c0]; rw [smul_eq_mul, one_rpow, one_mul]
    rw [show Real.exp (-9) / 4 = (Real.exp (-9) / (2 * Real.sqrt (M : ℝ))) *
          ((1 / 2 : ℝ) * Real.sqrt (M : ℝ)) by field_simp [hsqrt_pos.ne']; ring,
      show 1 / Real.Gamma (M : ℝ) * x ^ ((M : ℝ) - 1) * Real.exp (-x) =
        x ^ ((M : ℝ) - 1) * Real.exp (-x) / Real.Gamma (M : ℝ) by ring]
    exact mul_le_mul hden_lb hmax_lb (by positivity)
      (div_nonneg (mul_nonneg (Real.rpow_nonneg hx_pos.le _) (Real.exp_pos _).le) hG_pos.le)
  have hconst_le : c0 * Real.sqrt (M : ℝ) ≤ ∫ x in Set.Icc a b, g x := by
    have h1 := setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (hint_g.mono_set hsub) measurableSet_Icc hg_lb
    have hvol : volume.real (Set.Icc a b) = Real.sqrt (M : ℝ) := by
      rw [Real.volume_real_Icc_of_le (by dsimp only [a, b]; linarith)]; dsimp only [a, b]; ring
    rwa [setIntegral_const, hvol, smul_eq_mul, mul_comm] at h1
  exact hconst_le.trans hle_Ioi

/-! ### Step 3: Elementary Chebyshev + Independence Lower Bound on Event `B` -/

private noncomputable def goodEvent (M : ℕ) (αc : ℝ) : Set (EuclideanSpace ℂ (Fin M)) :=
  let u := scBeamformer (ulaVec M)
  {hc | αc⁻¹ * ‖inner ℂ u hc‖ ^ 2 ≤ 3 ∧
    (M : ℝ) / 2 ≤ αc⁻¹ * (‖hc‖ ^ 2 - ‖inner ℂ u hc‖ ^ 2) ∧
    αc⁻¹ * (‖hc‖ ^ 2 - ‖inner ℂ u hc‖ ^ 2) ≤ (M : ℝ) + 2 * Real.sqrt (M : ℝ)}

private lemma measurableSet_goodEvent (M : ℕ) (αc : ℝ) : MeasurableSet (goodEvent M αc) := by
  let u := scBeamformer (ulaVec M)
  have hZ1 : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦ αc⁻¹ * ‖inner ℂ u hc‖ ^ 2) :=
    measurable_const.mul
      (((continuous_norm.comp (continuous_const.inner continuous_id)).pow 2).measurable)
  have hZ2 : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦
      αc⁻¹ * (‖hc‖ ^ 2 - ‖inner ℂ u hc‖ ^ 2)) :=
    measurable_const.mul (((continuous_norm.pow 2).sub
      ((continuous_norm.comp (continuous_const.inner continuous_id)).pow 2)).measurable)
  have heq : goodEvent M αc =
      (fun hc ↦ αc⁻¹ * ‖inner ℂ u hc‖ ^ 2) ⁻¹' Set.Iic 3 ∩
      (fun hc ↦ αc⁻¹ * (‖hc‖ ^ 2 - ‖inner ℂ u hc‖ ^ 2)) ⁻¹'
        Set.Icc ((M : ℝ) / 2) ((M : ℝ) + 2 * Real.sqrt (M : ℝ)) := by
    ext hc; simp [goodEvent, u]
  rw [heq]; exact (measurableSet_Iic.preimage hZ1).inter (measurableSet_Icc.preimage hZ2)

private lemma hasLaw_scaled_norm_sq {M : ℕ} (hM : 1 ≤ M) {αc : ℝ} (hα : 0 < αc) :
    HasLaw (fun hc : EuclideanSpace ℂ (Fin M) ↦ αc⁻¹ * ‖hc‖ ^ 2)
      (gammaMeasure (M : ℝ) 1) (rayleighChannelMeasure M αc) := by
  have hmeas0 : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖hc‖ ^ 2) :=
    (continuous_norm.pow 2).measurable
  refine ⟨(measurable_const.mul hmeas0).aemeasurable, ?_⟩
  have hcomp : (fun hc : EuclideanSpace ℂ (Fin M) ↦ αc⁻¹ * ‖hc‖ ^ 2) =
      (fun x : ℝ ↦ αc⁻¹ * x) ∘ (fun hc ↦ ‖hc‖ ^ 2) := rfl
  rw [hcomp, ← Measure.map_map (measurable_const_mul αc⁻¹) hmeas0,
    (hasLaw_norm_sq_rayleighChannel (M := M) (by omega) hα).map_eq]
  simpa [div_self (inv_ne_zero hα.ne')] using
    TauCeti.Probability.gammaMeasure_map_const_mul (a := (M : ℝ)) (r := αc⁻¹) (inv_pos.mpr hα)

private lemma integral_comp_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ν : Measure ℝ} {Z : Ω → ℝ} {φ : ℝ → ℝ}
    (hZ : HasLaw Z ν P) (hφ : AEStronglyMeasurable φ ν) :
    ∫ ω, φ (Z ω) ∂P = ∫ x, φ x ∂ν := by
  rw [← hZ.map_eq, integral_map hZ.aemeasurable (hZ.map_eq.symm ▸ hφ)]

private lemma measureReal_goodEvent_ge {M : ℕ} (hM : 144 ≤ M) {αc : ℝ} (hα : 0 < αc) :
    (3 / 5 : ℝ) ≤ (rayleighChannelMeasure M αc).real (goodEvent M αc) := by
  set P := rayleighChannelMeasure M αc
  let u := scBeamformer (ulaVec M)
  have hu_norm : ‖u‖ = 1 := scBeamformer_norm_eq_one (ulaVec_ne_zero (by omega))
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
  have hmeas_p : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖inner ℂ u hc‖ ^ 2) :=
    ((continuous_norm.comp (continuous_const.inner continuous_id)).pow 2).measurable
  have hmeas_q : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦
      ‖hc‖ ^ 2 - ‖inner ℂ u hc‖ ^ 2) :=
    ((continuous_norm.pow 2).sub
      ((continuous_norm.comp (continuous_const.inner continuous_id)).pow 2)).measurable
  let Z1 : EuclideanSpace ℂ (Fin M) → ℝ := fun hc ↦ αc⁻¹ * ‖inner ℂ u hc‖ ^ 2
  let Z2 : EuclideanSpace ℂ (Fin M) → ℝ := fun hc ↦ αc⁻¹ * (‖hc‖ ^ 2 - ‖inner ℂ u hc‖ ^ 2)
  have hZ1_meas : Measurable Z1 := (measurable_const_mul αc⁻¹).comp hmeas_p
  have hZ2_meas : Measurable Z2 := (measurable_const_mul αc⁻¹).comp hmeas_q
  have hlaw_Z1 : HasLaw Z1 (gammaMeasure 1 1) P := by
    have h0 := hasLaw_norm_inner_sq_rayleighChannel (M := M) hα hu0
    rw [hu_norm, one_pow, mul_one] at h0
    refine ⟨hZ1_meas.aemeasurable, ?_⟩
    rw [show Z1 = (fun x : ℝ ↦ αc⁻¹ * x) ∘ (fun hc ↦ ‖inner ℂ u hc‖ ^ 2) from rfl,
      ← Measure.map_map (measurable_const_mul αc⁻¹) hmeas_p, h0.map_eq]
    simpa [div_self (inv_ne_zero hα.ne')] using
      TauCeti.Probability.gammaMeasure_map_const_mul (a := 1) (r := αc⁻¹) (inv_pos.mpr hα)
  have hlaw_Z2 : HasLaw Z2 (gammaMeasure ((M - 1 : ℕ) : ℝ) 1) P := by
    have h0 : P.map (fun hc ↦ ‖hc‖ ^ 2 - ‖inner ℂ u hc‖ ^ 2) =
        gammaMeasure ((M - 1 : ℕ) : ℝ) αc⁻¹ :=
      (hasLaw_orth_norm_sq_ula_rayleighChannel (M := M) (by omega) hα).map_eq
    refine ⟨hZ2_meas.aemeasurable, ?_⟩
    rw [show Z2 = (fun x : ℝ ↦ αc⁻¹ * x) ∘ (fun hc ↦ ‖hc‖ ^ 2 - ‖inner ℂ u hc‖ ^ 2) from rfl,
      ← Measure.map_map (measurable_const_mul αc⁻¹) hmeas_q, h0]
    simpa [div_self (inv_ne_zero hα.ne')] using
      TauCeti.Probability.gammaMeasure_map_const_mul (a := ((M - 1 : ℕ) : ℝ)) (r := αc⁻¹)
        (inv_pos.mpr hα)
  have hind : IndepFun Z1 Z2 P :=
    (indepFun_proj_orth_rayleighChannel hα hu_norm).comp
      (measurable_const_mul αc⁻¹) (measurable_const_mul αc⁻¹)
  have hP1 : (19 / 20 : ℝ) ≤ P.real (Z1 ⁻¹' Set.Iic 3) := by
    have hcdf := TauCeti.Probability.measureReal_le_of_hasLaw_gammaMeasure
      zero_lt_one zero_lt_one hlaw_Z1 3
    change P.real {hc | Z1 hc ≤ 3} ≥ 19 / 20
    rw [hcdf, one_mul, TauCeti.regularizedGamma_one (by norm_num)]
    have he1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he3 : (20 : ℝ) ≤ Real.exp 3 := by
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      have hsq : (2.718 : ℝ) ^ 2 < (Real.exp 1) ^ 2 := by nlinarith
      rw [h3]; nlinarith
    have hexp_neg : Real.exp (-3) ≤ 1 / 20 := by
      rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he3
    linarith
  set l : ℝ := (M : ℝ) / 2
  set r : ℝ := (M : ℝ) + 2 * Real.sqrt (M : ℝ)
  have hP2 : (13 / 20 : ℝ) ≤ P.real (Z2 ⁻¹' Set.Icc l r) := by
    set a : ℝ := ((M - 1 : ℕ) : ℝ)
    have hM_ge : (144 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have ha_eq : a = (M : ℝ) - 1 := by dsimp only [a]; rw [Nat.cast_sub (by omega), Nat.cast_one]
    have ha_pos : 0 < a := by rw [ha_eq]; linarith
    set μ : Measure ℝ := gammaMeasure a 1
    have hμ_prob : IsProbabilityMeasure μ := by
      refine ⟨?_⟩
      rw [← hlaw_Z2.map_eq, Measure.map_apply hZ2_meas MeasurableSet.univ, Set.preimage_univ,
        measure_univ]
    have hP_eq : P.real (Z2 ⁻¹' Set.Icc l r) = μ.real (Set.Icc l r) := by
      simp only [Measure.real, ← hlaw_Z2.map_eq, Measure.map_apply hZ2_meas measurableSet_Icc]
    rw [hP_eq]
    have hint1 : Integrable (fun x : ℝ ↦ x) μ := by
      simpa [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure ha_pos zero_lt_one 1
    have hint2 : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
      TauCeti.Probability.integrable_pow_gammaMeasure ha_pos zero_lt_one 2
    have hint_sub : Integrable (fun x : ℝ ↦ x ^ 2 - (2 * a) * x) μ :=
      hint2.sub (hint1.const_mul (2 * a))
    have hsq_eq : (fun x : ℝ ↦ (x - a) ^ 2) = fun x ↦ (x ^ 2 - (2 * a) * x) + a ^ 2 := by
      ext x; ring
    have hint_sq : Integrable (fun x : ℝ ↦ (x - a) ^ 2) μ := by
      rw [hsq_eq]; exact hint_sub.add (integrable_const (a ^ 2))
    have hint_eq : ∫ x, (x - a) ^ 2 ∂μ = a := by
      rw [hsq_eq, integral_add hint_sub (integrable_const (a ^ 2)),
        integral_sub hint2 (hint1.const_mul (2 * a)), integral_const_mul, integral_const,
        probReal_univ, smul_eq_mul, one_mul,
        TauCeti.Probability.integral_sq_gammaMeasure ha_pos zero_lt_one,
        TauCeti.Probability.integral_id_gammaMeasure ha_pos zero_lt_one]
      norm_num; ring
    have hmarkov : ∀ {S : Set ℝ}, MeasurableSet S → ∀ {c : ℝ}, 0 ≤ c →
        (∀ x ∈ S, c ≤ (x - a) ^ 2) → c * μ.real S ≤ a := by
      intro S hS c hc hle
      have h1 : ∫ x, S.indicator (fun _ ↦ c) x ∂μ ≤ ∫ x, (x - a) ^ 2 ∂μ := by
        refine integral_mono ((integrable_const c).indicator hS) hint_sq fun x ↦ ?_
        by_cases hx : x ∈ S
        · simpa [hx] using hle x hx
        · simpa [hx] using sq_nonneg (x - a)
      rwa [integral_indicator_const c hS, smul_eq_mul, mul_comm, hint_eq] at h1
    have hlow : μ.real (Set.Iio l) ≤ 1 / 10 := by
      set c1 : ℝ := ((M : ℝ) / 2 - 1) ^ 2
      have hc1_pos : 0 < c1 := sq_pos_of_pos (by linarith)
      have hm := hmarkov measurableSet_Iio hc1_pos.le fun x hx ↦ by
        have hxlt : x < (M : ℝ) / 2 := Set.mem_Iio.mp hx
        have hsq := pow_le_pow_left₀ (by linarith)
          (show (M : ℝ) / 2 - 1 ≤ a - x by rw [ha_eq]; linarith) 2
        dsimp only [c1]; nlinarith
      exact ((le_div_iff₀' hc1_pos).mpr hm).trans
        ((div_le_iff₀ hc1_pos).mpr (by dsimp only [c1]; rw [ha_eq]; nlinarith))
    have hhigh : μ.real (Set.Ioi r) ≤ 1 / 4 := by
      set c2 : ℝ := (2 * Real.sqrt (M : ℝ) + 1) ^ 2
      have hc2_pos : 0 < c2 := sq_pos_of_pos (by positivity)
      have hm := hmarkov measurableSet_Ioi hc2_pos.le fun x hx ↦ by
        have hxgt : (M : ℝ) + 2 * Real.sqrt (M : ℝ) < x := Set.mem_Ioi.mp hx
        exact pow_le_pow_left₀ (by positivity)
          (show 2 * Real.sqrt (M : ℝ) + 1 ≤ x - a by rw [ha_eq]; linarith) 2
      have hc2_bd : 4 * a ≤ c2 := by
        dsimp only [c2]; rw [ha_eq]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ (M : ℝ) by linarith), Real.sqrt_nonneg (M : ℝ)]
      exact ((le_div_iff₀' hc2_pos).mpr hm).trans ((div_le_iff₀ hc2_pos).mpr (by linarith))
    have hcompl : Set.Icc l r = (Set.Iio l ∪ Set.Ioi r)ᶜ := by
      ext x; simp only [Set.mem_Icc, Set.mem_compl_iff, Set.mem_union, Set.mem_Iio, Set.mem_Ioi,
        not_or, not_lt]
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_Iio.union measurableSet_Ioi)]
    linarith [measureReal_union_le (μ := μ) (Set.Iio l) (Set.Ioi r)]
  have hgood_eq : goodEvent M αc = Z1 ⁻¹' Set.Iic 3 ∩ Z2 ⁻¹' Set.Icc l r := by
    ext hc; simp [goodEvent, Z1, Z2, u, l, r]
  rw [hgood_eq]
  have hinter : P (Z1 ⁻¹' Set.Iic 3 ∩ Z2 ⁻¹' Set.Icc l r) =
      P (Z1 ⁻¹' Set.Iic 3) * P (Z2 ⁻¹' Set.Icc l r) :=
    (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) (Set.Iic 3) (Set.Icc l r)
      measurableSet_Iic measurableSet_Icc
  have hinter_real : P.real (Z1 ⁻¹' Set.Iic 3 ∩ Z2 ⁻¹' Set.Icc l r) =
      P.real (Z1 ⁻¹' Set.Iic 3) * P.real (Z2 ⁻¹' Set.Icc l r) := by
    simp only [Measure.real, hinter, ENNReal.toReal_mul]
  rw [hinter_real]; nlinarith

/-! ### Step 4: Modular Rate Bounds and Main Counterexample Theorem -/

private lemma integral_le_sub_mul_measureReal_of_le {M : ℕ} {αc R δ : ℝ}
    {f : EuclideanSpace ℂ (Fin M) → ℝ} {B : Set (EuclideanSpace ℂ (Fin M))}
    (hB : MeasurableSet B)
    (hf : Integrable f (rayleighChannelMeasure M αc))
    (hbound : ∀ᵐ hc ∂(rayleighChannelMeasure M αc), f hc ≤ R)
    (hgood : ∀ hc ∈ B, f hc ≤ R - δ) :
    ∫ hc, f hc ∂(rayleighChannelMeasure M αc) ≤
      R - δ * (rayleighChannelMeasure M αc).real B := by
  set P := rayleighChannelMeasure M αc
  have hle : ∫ hc, f hc ∂P ≤ ∫ hc, (R - B.indicator (fun _ ↦ δ) hc) ∂P := by
    refine integral_mono_ae hf ((integrable_const R).sub ((integrable_const δ).indicator hB)) ?_
    filter_upwards [hbound] with hc hhc
    by_cases hmem : hc ∈ B
    · simpa [hmem] using hgood hc hmem
    · simpa [hmem] using hhc
  rwa [integral_sub (integrable_const R) ((integrable_const δ).indicator hB),
    integral_const, probReal_univ, smul_eq_mul, one_mul,
    integral_indicator_const δ hB, smul_eq_mul, mul_comm] at hle

private lemma scErgodicCommRate_le_div_log_two {M : ℕ} {αc : ℝ} (hα : 0 < αc)
    {hs : EuclideanSpace ℂ (Fin M)} (hs0 : hs ≠ 0) :
    scErgodicCommRate 1 αc hs ≤ αc / Real.log 2 := by
  set P := rayleighChannelMeasure M αc
  let u := scBeamformer hs
  have hu_norm : ‖u‖ = 1 := scBeamformer_norm_eq_one hs0
  have hu0 : u ≠ 0 := by intro h; rw [h, norm_zero] at hu_norm; norm_num at hu_norm
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlaw := hasLaw_norm_inner_sq_rayleighChannel (M := M) hα hu0
  rw [hu_norm, one_pow, mul_one] at hlaw
  have hmeas_p : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦ ‖inner ℂ u hc‖ ^ 2) :=
    ((continuous_norm.comp (continuous_const.inner continuous_id)).pow 2).measurable
  have hint_rhs : Integrable (fun hc : EuclideanSpace ℂ (Fin M) ↦
      (1 / Real.log 2) * ‖inner ℂ u hc‖ ^ 2) P := by
    have hpow : Integrable (fun x : ℝ ↦ (1 / Real.log 2) * x) (gammaMeasure 1 αc⁻¹) := by
      simpa [pow_one] using
        (TauCeti.Probability.integrable_pow_gammaMeasure zero_lt_one (inv_pos.mpr hα) 1).const_mul
          (1 / Real.log 2)
    rw [← hlaw.map_eq] at hpow
    exact (integrable_map_measure hpow.aestronglyMeasurable hmeas_p.aemeasurable).mp hpow
  rw [scErgodicCommRate_def]
  have hmono : ∫ hc, scInstCommRate 1 hs hc ∂P ≤
      ∫ hc, (1 / Real.log 2) * ‖inner ℂ u hc‖ ^ 2 ∂P := by
    refine integral_mono (integrable_scInstCommRate hα zero_le_one hs0) hint_rhs fun hc ↦ ?_
    rw [scInstCommRate_def, commRate_def, one_mul, Real.logb, div_eq_mul_inv, one_div, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + ‖inner ℂ u hc‖ ^ 2 by positivity)])
      (inv_nonneg.mpr hlog2.le)
  have hrhs_eq : ∫ hc, (1 / Real.log 2) * ‖inner ℂ u hc‖ ^ 2 ∂P = αc / Real.log 2 := by
    rw [integral_comp_of_hasLaw hlaw (φ := fun x : ℝ ↦ (1 / Real.log 2) * x)
        (measurable_const_mul (1 / Real.log 2)).aestronglyMeasurable,
      integral_const_mul, TauCeti.Probability.integral_id_gammaMeasure zero_lt_one (inv_pos.mpr hα),
      div_inv_eq_mul, one_mul]
    ring
  linarith

private lemma ccInstSensingRate_le_on_goodEvent {M : ℕ} (hM : 144 ≤ M)
    {αc αs : ℝ} (hαc : 0 < αc) (hαs : 1 ≤ αs)
    {hc : EuclideanSpace ℂ (Fin M)} (hB : hc ∈ goodEvent M αc) :
    ccInstSensingRate 1 1 1 αs (ulaVec M) hc ≤
      scSensingRate 1 1 1 αs (ulaVec M) - (Real.logb 2 (M : ℝ) - 4) := by
  let hs := ulaVec M
  let u := scBeamformer hs
  have hhs0 : hs ≠ 0 := ulaVec_ne_zero (by omega)
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hαs_pos : 0 < αs := by linarith
  have hhc_sq_pos : 0 < ‖hc‖ ^ 2 := by
    have h2 : (M : ℝ) / 2 ≤ αc⁻¹ * ‖hc‖ ^ 2 := by
      have : 0 ≤ αc⁻¹ * ‖inner ℂ u hc‖ ^ 2 := by positivity
      linarith [hB.2.1]
    exact (mul_pos_iff_of_pos_left (inv_pos.mpr hαc)).mp (lt_of_lt_of_le (by positivity) h2)
  have hhc_pos : 0 < ‖hc‖ := lt_of_le_of_ne (norm_nonneg hc) fun h0 ↦ by
    rw [← h0, zero_pow two_ne_zero] at hhc_sq_pos; linarith
  have hratio : ‖inner ℂ u hc‖ ^ 2 / ‖hc‖ ^ 2 ≤ 6 / (M : ℝ) := by
    rw [div_le_div_iff₀ hhc_sq_pos hM_pos]
    have h1 : ‖inner ℂ u hc‖ ^ 2 ≤ 3 * αc := by
      have := mul_le_mul_of_nonneg_left hB.1 hαc.le
      rw [← mul_assoc, mul_inv_cancel₀ hαc.ne', one_mul] at this; linarith
    have h2 : ((M : ℝ) / 2) * αc ≤ ‖hc‖ ^ 2 := by
      have hsub : (M : ℝ) / 2 ≤ αc⁻¹ * ‖hc‖ ^ 2 := by
        have : 0 ≤ αc⁻¹ * ‖inner ℂ u hc‖ ^ 2 := by positivity
        linarith [hB.2.1]
      have := mul_le_mul_of_nonneg_left hsub hαc.le
      rw [← mul_assoc, mul_inv_cancel₀ hαc.ne', one_mul] at this; linarith
    nlinarith
  have hinner_cc : ‖inner ℂ (ccBeamformer hc) hs‖ ^ 2 =
      (M : ℝ) * (‖inner ℂ u hc‖ ^ 2 / ‖hc‖ ^ 2) := by
    have hhs_smul : hs = ‖hs‖ • u := by
      dsimp only [u]
      rw [scBeamformer_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hhs0), one_smul]
    have h1 : ‖inner ℂ (ccBeamformer hc) hs‖ = ‖hc‖⁻¹ * (‖hs‖ * ‖inner ℂ u hc‖) := by
      rw [ccBeamformer_def, ← Complex.coe_smul, inner_smul_left, norm_mul, Complex.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hhc_pos.le)]
      congr 1
      conv_lhs => rw [hhs_smul]
      rw [← Complex.coe_smul, inner_smul_right, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (norm_nonneg hs), norm_inner_symm]
    rw [h1, mul_pow, mul_pow, norm_sq_ulaVec]; ring
  rw [ccInstSensingRate_def, sensingRate_def, scSensingRate_eq 1 1 1 αs hhs0, norm_sq_ulaVec]
  simp only [Nat.cast_one, inv_one, one_mul, mul_one]; rw [hinner_cc]
  have harg_le : 1 + αs * ((M : ℝ) * (‖inner ℂ u hc‖ ^ 2 / ‖hc‖ ^ 2)) ≤
      (16 / (M : ℝ)) * (1 + αs * (M : ℝ)) := by
    have h1 : αs * ((M : ℝ) * (‖inner ℂ u hc‖ ^ 2 / ‖hc‖ ^ 2)) ≤ 6 * αs := by
      have hm := mul_le_mul_of_nonneg_left hratio hM_pos.le
      rw [show (M : ℝ) * (6 / (M : ℝ)) = 6 by field_simp [hM_pos.ne']] at hm; nlinarith
    rw [show (16 / (M : ℝ)) * (1 + αs * (M : ℝ)) = 16 / (M : ℝ) + 16 * αs by
      field_simp [hM_pos.ne']]
    linarith [show 0 ≤ 16 / (M : ℝ) by positivity]
  have hlog_le := Real.logb_le_logb_of_le one_lt_two (by positivity) harg_le
  have hlog_split : Real.logb 2 ((16 / (M : ℝ)) * (1 + αs * (M : ℝ))) =
      Real.logb 2 (1 + αs * (M : ℝ)) - (Real.logb 2 (M : ℝ) - 4) := by
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_div (by norm_num) hM_pos.ne',
      show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.logb_pow,
      Real.logb_self_eq_one one_lt_two]
    ring
  linarith

private lemma fdsacErgodicCommRate_lb {M : ℕ} (hM : 1 ≤ M) {αc κ μ : ℝ}
    (hαc : 0 < αc) (hκ : 0 < κ) (hμ : 0 < μ) :
    (αc / Real.log 2) * (μ * (M : ℝ) - (μ ^ 2 * αc * (M : ℝ) * ((M : ℝ) + 1)) / (2 * κ)) ≤
      fdsacErgodicCommRate M 1 αc κ μ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [fdsacErgodicCommRate_eq_mul_ccErgodicCommRate M 1 αc hκ μ, ccErgodicCommRate_def]
  set lam : ℝ := (μ / κ) * αc
  have hlam_pos : 0 < lam := by positivity
  have hlaw_X := hasLaw_scaled_norm_sq hM hαc
  have hmeas_log : Measurable (fun x : ℝ ↦ Real.logb 2 (1 + lam * x)) :=
    (Real.measurable_log.comp
      (measurable_const.add (measurable_const.mul measurable_id))).div_const _
  have hrew : ∫ hc, ccInstCommRate ((μ / κ) * 1) hc ∂(rayleighChannelMeasure M αc) =
      ∫ x, Real.logb 2 (1 + lam * x) ∂(gammaMeasure (M : ℝ) 1) := by
    have hfun : (fun hc : EuclideanSpace ℂ (Fin M) ↦ ccInstCommRate ((μ / κ) * 1) hc) =
        fun hc ↦ Real.logb 2 (1 + lam * (αc⁻¹ * ‖hc‖ ^ 2)) := by
      ext hc; simp only [ccInstCommRate_def, mul_one, lam]; congr 2; field_simp [hαc.ne']
    rw [hfun]
    exact integral_comp_of_hasLaw hlaw_X hmeas_log.aestronglyMeasurable
  rw [hrew]
  have hint_p1 : Integrable (fun x : ℝ ↦ x) (gammaMeasure (M : ℝ) 1) := by
    simpa [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure hM_pos zero_lt_one 1
  have hint_p2 : Integrable (fun x : ℝ ↦ x ^ 2) (gammaMeasure (M : ℝ) 1) :=
    TauCeti.Probability.integrable_pow_gammaMeasure hM_pos zero_lt_one 2
  have hint_log : Integrable (fun x : ℝ ↦ Real.logb 2 (1 + lam * x)) (gammaMeasure (M : ℝ) 1) := by
    refine (hint_p1.const_mul (lam / Real.log 2)).mono' hmeas_log.aestronglyMeasurable ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (M : ℝ) 1] with x hx
    rw [Real.norm_of_nonneg (Real.logb_nonneg one_lt_two (by nlinarith)), Real.logb,
      div_le_iff₀ hlog2]
    have hmul : lam / Real.log 2 * x * Real.log 2 = lam * x := by field_simp [hlog2.ne']
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + lam * x by positivity)]
  have hint_lb : Integrable (fun x : ℝ ↦ (lam * x - lam ^ 2 * x ^ 2 / 2) / Real.log 2)
      (gammaMeasure (M : ℝ) 1) :=
    ((hint_p1.const_mul lam).sub ((hint_p2.const_mul (lam ^ 2)).div_const 2)).div_const _
  have hmono : ∫ x, (lam * x - lam ^ 2 * x ^ 2 / 2) / Real.log 2 ∂(gammaMeasure (M : ℝ) 1) ≤
      ∫ x, Real.logb 2 (1 + lam * x) ∂(gammaMeasure (M : ℝ) 1) := by
    refine integral_mono_ae hint_lb hint_log ?_
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (M : ℝ) 1] with x hx
    rw [Real.logb]
    refine div_le_div_of_nonneg_right ?_ hlog2.le
    have h := log_one_add_ge_sub_sq_div_two (show 0 ≤ lam * x by positivity)
    rwa [mul_pow] at h
  have hcalc : ∫ x, (lam * x - lam ^ 2 * x ^ 2 / 2) / Real.log 2 ∂(gammaMeasure (M : ℝ) 1) =
      (lam * (M : ℝ) - lam ^ 2 * ((M : ℝ) * ((M : ℝ) + 1)) / 2) / Real.log 2 := by
    rw [integral_div,
      integral_sub (hint_p1.const_mul lam) ((hint_p2.const_mul (lam ^ 2)).div_const 2),
      integral_div, integral_const_mul, integral_const_mul,
      TauCeti.Probability.integral_id_gammaMeasure hM_pos zero_lt_one,
      TauCeti.Probability.integral_sq_gammaMeasure hM_pos zero_lt_one]
    norm_num
  have hstep := mul_le_mul_of_nonneg_left (hcalc ▸ hmono) hκ.le
  have halg : κ * ((lam * (M : ℝ) - lam ^ 2 * ((M : ℝ) * ((M : ℝ) + 1)) / 2) / Real.log 2) =
      (αc / Real.log 2) * (μ * (M : ℝ) - (μ ^ 2 * αc * (M : ℝ) * ((M : ℝ) + 1)) / (2 * κ)) := by
    dsimp only [lam]; field_simp [hκ.ne', hlog2.ne']
  rwa [halg] at hstep

private lemma paretoErgodicCommRate_case1_ub {M : ℕ} (hM : 25 ≤ M)
    {αc αs α : ℝ} (hαc : 0 < αc) (hαs : 0 < αs) (hα0 : 0 < α) (hα1 : α < 1)
    (hT : ((1 - α) / α) * scSensingRate 1 1 1 αs (ulaVec M) ≤
      ((M : ℝ) + (5 / 2 : ℝ) * Real.sqrt (M : ℝ)) * (αc / Real.log 2)) :
    paretoErgodicCommRate 1 1 1 αc αs α (ulaVec M) ≤
      (αc / Real.log 2) * (1 + (M : ℝ) - (Real.exp (-9) / 4) * Real.sqrt (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hhs0 : ulaVec M ≠ 0 := ulaVec_ne_zero (by omega)
  set u0 : ℝ := (M : ℝ) + (5 / 2 : ℝ) * Real.sqrt (M : ℝ)
  have hlaw_X := hasLaw_scaled_norm_sq (M := M) (by omega) hαc
  have hmeas_X : Measurable (fun hc : EuclideanSpace ℂ (Fin M) ↦ αc⁻¹ * ‖hc‖ ^ 2) :=
    measurable_const.mul (continuous_norm.pow 2).measurable
  have hmeas_φ : Measurable (fun x : ℝ ↦ (αc / Real.log 2) * min x u0) :=
    measurable_const.mul (measurable_id.min measurable_const)
  have hint_min : Integrable (fun hc : EuclideanSpace ℂ (Fin M) ↦
      (αc / Real.log 2) * min (αc⁻¹ * ‖hc‖ ^ 2) u0) (rayleighChannelMeasure M αc) := by
    have hid : Integrable (fun x : ℝ ↦ x) (gammaMeasure (M : ℝ) 1) := by
      simpa [pow_one] using TauCeti.Probability.integrable_pow_gammaMeasure hM_pos zero_lt_one 1
    have hdom : Integrable (fun x : ℝ ↦ (αc / Real.log 2) * min x u0) (gammaMeasure (M : ℝ) 1) := by
      refine (hid.const_mul (αc / Real.log 2)).mono' hmeas_φ.aestronglyMeasurable ?_
      filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (M : ℝ) 1] with x hx
      rw [Real.norm_of_nonneg
        (mul_nonneg (div_nonneg hαc.le hlog2.le) (le_min hx.le (by positivity)))]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (div_nonneg hαc.le hlog2.le)
    rw [← hlaw_X.map_eq] at hdom
    exact (integrable_map_measure hdom.aestronglyMeasurable hmeas_X.aemeasurable).mp hdom
  have hint_sc := integrable_scInstCommRate hαc zero_le_one hhs0
  have hint_par := integrable_paretoInstCommRate (M := M) (by omega) le_rfl le_rfl zero_lt_one
    hαc hαs ⟨hα0.le, hα1.le⟩ hhs0
  have hpar_le : paretoErgodicCommRate 1 1 1 αc αs α (ulaVec M) ≤
      scErgodicCommRate 1 αc (ulaVec M) +
        ∫ hc, (αc / Real.log 2) * min (αc⁻¹ * ‖hc‖ ^ 2) u0 ∂(rayleighChannelMeasure M αc) := by
    rw [paretoErgodicCommRate_def, scErgodicCommRate_def, ← integral_add hint_sc hint_min]
    refine integral_mono_ae hint_par (hint_sc.add hint_min) ?_
    filter_upwards [ae_ne_zero_rayleighChannel (by omega) hαc] with hc hc0
    have h1 := paretoInstCommRate_le_scInstCommRate_add_min hαs hα0 hα1 hhs0 hc0
    have hcc_lin : ccInstCommRate 1 hc ≤ (αc / Real.log 2) * (αc⁻¹ * ‖hc‖ ^ 2) := by
      rw [ccInstCommRate_def, one_mul, Real.logb]
      rw [show (αc / Real.log 2) * (αc⁻¹ * ‖hc‖ ^ 2) = ‖hc‖ ^ 2 / Real.log 2 by
        field_simp [hαc.ne', hlog2.ne']]
      exact div_le_div_of_nonneg_right
        (by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + ‖hc‖ ^ 2 by positivity)]) hlog2.le
    have hmin_le : min (ccInstCommRate 1 hc) (((1 - α) / α) * scSensingRate 1 1 1 αs (ulaVec M)) ≤
        (αc / Real.log 2) * min (αc⁻¹ * ‖hc‖ ^ 2) u0 := by
      rw [mul_min_of_nonneg _ _ (div_nonneg hαc.le hlog2.le)]
      exact min_le_min hcc_lin (by linarith)
    linarith
  have hmin_int : ∫ hc, (αc / Real.log 2) * min (αc⁻¹ * ‖hc‖ ^ 2) u0
      ∂(rayleighChannelMeasure M αc) ≤
      (αc / Real.log 2) * ((M : ℝ) - (Real.exp (-9) / 4) * Real.sqrt (M : ℝ)) := by
    rw [integral_comp_of_hasLaw hlaw_X (φ := fun x : ℝ ↦ (αc / Real.log 2) * min x u0)
        hmeas_φ.aestronglyMeasurable, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_min_gammaMeasure_le hM)
      (div_nonneg hαc.le hlog2.le)
  have hsc_ub := scErgodicCommRate_le_div_log_two hαc hhs0
  linarith

private lemma paretoAvgSensingRate_case2_ub {M : ℕ} (hM : 144 ≤ M)
    {αc αs α : ℝ} (hαc : 0 < αc) (hαs : 1 ≤ αs) (hα0 : 0 < α) (hα1 : α < 1)
    (hRss_lb : Real.logb 2 (M : ℝ) ≤
      (1 / (8 * Real.sqrt (M : ℝ))) * scSensingRate 1 1 1 αs (ulaVec M))
    (hT : ((M : ℝ) + (5 / 2 : ℝ) * Real.sqrt (M : ℝ)) * (αc / Real.log 2) <
      ((1 - α) / α) * scSensingRate 1 1 1 αs (ulaVec M)) :
    paretoAvgSensingRate 1 1 1 αc αs α (ulaVec M) ≤
      scSensingRate 1 1 1 αs (ulaVec M) - (3 / 5 : ℝ) * (Real.logb 2 (M : ℝ) - 4) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hsqrt_ge12 : (12 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 12 by norm_num)]
    exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hM)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hαs_pos : 0 < αs := by linarith
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hhs0 : ulaVec M ≠ 0 := ulaVec_ne_zero (by omega)
  set Rss := scSensingRate 1 1 1 αs (ulaVec M)
  set T := ((1 - α) / α) * Rss
  set u0 := (M : ℝ) + (5 / 2 : ℝ) * Real.sqrt (M : ℝ)
  have hlogbM_gt4 : 4 < Real.logb 2 (M : ℝ) := by
    rw [show (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; ring]
    exact Real.logb_lt_logb one_lt_two (by norm_num)
      (by norm_num; exact_mod_cast (show 16 < M by omega))
  have hRss_pos : 0 < Rss :=
    (mul_pos_iff_of_pos_left (by positivity)).mp (lt_of_lt_of_le (by linarith) hRss_lb)
  have hT_pos : 0 < T := mul_pos (div_pos h1α hα0) hRss_pos
  have hfrac : (M : ℝ) + (9 / 4 : ℝ) * Real.sqrt (M : ℝ) ≤
      (1 - 1 / (8 * Real.sqrt (M : ℝ))) * u0 := by
    have hdiv1 : (1 / (8 * Real.sqrt (M : ℝ))) * (M : ℝ) = (1 / 8 : ℝ) * Real.sqrt (M : ℝ) := by
      have hsq := Real.mul_self_sqrt hM_pos.le
      field_simp [hsqrt_pos.ne']; nlinarith
    have hdiv2 : (1 / (8 * Real.sqrt (M : ℝ))) * ((5 / 2 : ℝ) * Real.sqrt (M : ℝ)) = 5 / 16 := by
      field_simp [hsqrt_pos.ne']; ring
    have hexp : (1 - 1 / (8 * Real.sqrt (M : ℝ))) * u0 =
        (M : ℝ) + (5 / 2 : ℝ) * Real.sqrt (M : ℝ) - (1 / (8 * Real.sqrt (M : ℝ))) * (M : ℝ) -
          (1 / (8 * Real.sqrt (M : ℝ))) * ((5 / 2 : ℝ) * Real.sqrt (M : ℝ)) := by
      dsimp only [u0]; ring
    rw [hexp, hdiv1, hdiv2]; linarith
  have h1sub_nn : 0 ≤ 1 - 1 / (8 * Real.sqrt (M : ℝ)) := by
    have : 1 / (8 * Real.sqrt (M : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have havg_ub : paretoAvgSensingRate 1 1 1 αc αs α (ulaVec M) ≤
      Rss - (Real.logb 2 (M : ℝ) - 4) * (rayleighChannelMeasure M αc).real (goodEvent M αc) := by
    rw [paretoAvgSensingRate_def]
    refine integral_le_sub_mul_measureReal_of_le (measurableSet_goodEvent M αc)
      (integrable_paretoInstSensingRate (M := M) (by omega) le_rfl le_rfl zero_lt_one hαc hαs_pos
        ⟨hα0.le, hα1.le⟩ hhs0) ?_ ?_
    · filter_upwards [ae_ne_zero_rayleighChannel (by omega) hαc] with hc hc0
      exact paretoInstSensingRate_le_scSensingRate le_rfl le_rfl zero_lt_one hαs_pos
        ⟨hα0.le, hα1.le⟩ hc0 hhs0
    · intro hc hhc
      have hhc0 : hc ≠ 0 := fun h0 ↦ by have hge := hhc.2.1; simp [h0] at hge; linarith
      have hstep1 := paretoInstSensingRate_le_min_max hαs_pos hα0 hα1 hhs0 hhc0
      have hcc_sens := ccInstSensingRate_le_on_goodEvent hM hαc hαs hhc
      have hX_ub : αc⁻¹ * ‖hc‖ ^ 2 ≤ (M : ℝ) + (9 / 4 : ℝ) * Real.sqrt (M : ℝ) := by
        have hsum : αc⁻¹ * ‖hc‖ ^ 2 = αc⁻¹ * ‖inner ℂ (scBeamformer (ulaVec M)) hc‖ ^ 2 +
            αc⁻¹ * (‖hc‖ ^ 2 - ‖inner ℂ (scBeamformer (ulaVec M)) hc‖ ^ 2) := by ring
        linarith [hhc.1, hhc.2.2]
      have hcc_ub : ccInstCommRate 1 hc ≤
          (αc / Real.log 2) * ((M : ℝ) + (9 / 4 : ℝ) * Real.sqrt (M : ℝ)) := by
        rw [ccInstCommRate_def, one_mul, Real.logb]
        have h1 : Real.log (1 + ‖hc‖ ^ 2) / Real.log 2 ≤ ‖hc‖ ^ 2 / Real.log 2 :=
          div_le_div_of_nonneg_right
            (by linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + ‖hc‖ ^ 2 by positivity)])
            hlog2.le
        rw [show ‖hc‖ ^ 2 / Real.log 2 = (αc / Real.log 2) * (αc⁻¹ * ‖hc‖ ^ 2) by
          field_simp [hαc.ne', hlog2.ne']] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left hX_ub (div_nonneg hαc.le hlog2.le))
      have hcc_div : ccInstCommRate 1 hc / T ≤ 1 - 1 / (8 * Real.sqrt (M : ℝ)) := by
        rw [div_le_iff₀ hT_pos]
        have h1 : (αc / Real.log 2) * ((M : ℝ) + (9 / 4 : ℝ) * Real.sqrt (M : ℝ)) ≤
            (1 - 1 / (8 * Real.sqrt (M : ℝ))) * (u0 * (αc / Real.log 2)) := by
          have := mul_le_mul_of_nonneg_left hfrac (div_nonneg hαc.le hlog2.le); linarith
        exact hcc_ub.trans (h1.trans (mul_le_mul_of_nonneg_left hT.le h1sub_nn))
      have hscaled : (α / (1 - α)) * ccInstCommRate 1 hc ≤ Rss - (Real.logb 2 (M : ℝ) - 4) := by
        rw [show (α / (1 - α)) * ccInstCommRate 1 hc = Rss * (ccInstCommRate 1 hc / T) by
          dsimp only [T]; field_simp [hα0.ne', h1α.ne', hRss_pos.ne']]
        have hmul := mul_le_mul_of_nonneg_left hcc_div hRss_pos.le
        have hexp : Rss * (1 - 1 / (8 * Real.sqrt (M : ℝ))) =
            Rss - (1 / (8 * Real.sqrt (M : ℝ))) * Rss := by ring
        linarith
      exact (hstep1.trans (min_le_right _ _)).trans (max_le hcc_sens hscaled)
  have hB_ge := measureReal_goodEvent_ge hM hαc
  nlinarith

/-- Counterexample refuting the literal constant-`α` ergodic rate-region inclusion
`ergodicFDSACRateRegion ⊆ ergodicISACConstAlphaRateRegion`, instantiated on the broadside ULA
steering vector `h_s = (1, …, 1)`. -/
theorem exists_not_ergodicFDSACRateRegion_subset_ergodicISACConstAlphaRateRegion :
    ∃ (M N L : ℕ) (p αc αs : ℝ),
      1 ≤ M ∧ 1 ≤ N ∧ 1 ≤ L ∧ 0 < p ∧ 0 < αc ∧ 0 < αs ∧
      let hs : EuclideanSpace ℂ (Fin M) := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))
      hs ≠ 0 ∧
      ¬ (ergodicFDSACRateRegion N L p αc αs hs ⊆
          ergodicISACConstAlphaRateRegion N L p αc αs hs) := by
  set c0 : ℝ := Real.exp (-9) / 4
  have hc0_pos : 0 < c0 := by positivity
  have hc0_lt : c0 < 1 / 4 := by
    dsimp only [c0]; linarith [Real.exp_lt_one_iff.mpr (show (-9 : ℝ) < 0 by norm_num)]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsqrt_tend : Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil ((max b 0) ^ 2), fun n hn ↦ by
      have h1 : (max b 0) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have h2 : max b 0 ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (le_max_right b 0)]; exact Real.sqrt_le_sqrt h1
      exact (le_max_left b 0).trans h2⟩
  have hlogb_tend : Tendsto (fun n : ℕ ↦ Real.logb 2 (n : ℝ)) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hlog2
  have hM_ev : ∀ᶠ n : ℕ in atTop,
      144 ≤ n ∧ 2 < (2 / 5 : ℝ) * c0 * Real.sqrt (n : ℝ) ∧
        5 + Real.logb 2 (2 / c0) < (1 / 10 : ℝ) * Real.logb 2 (n : ℝ) := by
    have h2 : ∀ᶠ n : ℕ in atTop, 2 < (2 / 5 : ℝ) * c0 * Real.sqrt (n : ℝ) :=
      (Tendsto.const_mul_atTop (show (0 : ℝ) < (2 / 5 : ℝ) * c0 by positivity)
        hsqrt_tend).eventually (eventually_gt_atTop 2)
    have h3 : ∀ᶠ n : ℕ in atTop,
        5 + Real.logb 2 (2 / c0) < (1 / 10 : ℝ) * Real.logb 2 (n : ℝ) :=
      (Tendsto.const_mul_atTop (show (0 : ℝ) < 1 / 10 by norm_num) hlogb_tend).eventually
        (eventually_gt_atTop (5 + Real.logb 2 (2 / c0)))
    filter_upwards [eventually_ge_atTop 144, h2, h3] with n hn1 hn2 hn3
    exact ⟨hn1, hn2, hn3⟩
  obtain ⟨M, hM_ge, hM_cond1, hM_cond2⟩ := hM_ev.exists
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hsqrt_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
  have hsqrt_ge12 : (12 : ℝ) ≤ Real.sqrt (M : ℝ) := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 12 by norm_num)]
    exact Real.sqrt_le_sqrt (by norm_num; exact_mod_cast hM_ge)
  set hs : EuclideanSpace ℂ (Fin M) := ulaVec M
  have hhs0 : hs ≠ 0 := ulaVec_ne_zero (by omega)
  set μ : ℝ := 1 - c0 / (2 * Real.sqrt (M : ℝ))
  have h1μ_pos : 0 < 1 - μ := by dsimp only [μ]; ring_nf; positivity
  have h1μ_lt1 : 1 - μ < 1 := by
    have : c0 / (2 * Real.sqrt (M : ℝ)) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    dsimp only [μ]; linarith
  have hμ_pos : 0 < μ := by linarith
  have hμ_lt1 : μ < 1 := by linarith
  set αs : ℝ := max 1 ((2 : ℝ) ^ (8 * Real.sqrt (M : ℝ) * Real.logb 2 (M : ℝ)))
  have hαs_ge1 : 1 ≤ αs := le_max_left _ _
  have hαs_pos : 0 < αs := by linarith
  set Rss : ℝ := scSensingRate 1 1 1 αs hs
  have hRss_eq : Rss = Real.logb 2 (1 + αs * (M : ℝ)) := by
    dsimp only [Rss]; rw [scSensingRate_eq 1 1 1 αs hhs0, norm_sq_ulaVec]
    simp only [Nat.cast_one, inv_one, one_mul, mul_one]
  have hlogbM_gt4 : 4 < Real.logb 2 (M : ℝ) := by
    rw [show (4 : ℝ) = Real.logb 2 ((2 : ℝ) ^ (4 : ℕ)) by
      rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two]; ring]
    exact Real.logb_lt_logb one_lt_two (by norm_num)
      (by norm_num; exact_mod_cast (show 16 < M by omega))
  have hRss_lb : Real.logb 2 (M : ℝ) ≤ (1 / (8 * Real.sqrt (M : ℝ))) * Rss := by
    have hpow_le : (2 : ℝ) ^ (8 * Real.sqrt (M : ℝ) * Real.logb 2 (M : ℝ)) ≤
        1 + αs * (M : ℝ) := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
      nlinarith [le_max_right (1 : ℝ) ((2 : ℝ) ^ (8 * Real.sqrt (M : ℝ) * Real.logb 2 (M : ℝ)))]
    have hlog : 8 * Real.sqrt (M : ℝ) * Real.logb 2 (M : ℝ) ≤ Rss := by
      rw [hRss_eq]
      have h2 := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos zero_lt_two _) hpow_le
      rwa [Real.logb_rpow zero_lt_two (by norm_num)] at h2
    rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have hRss_pos : 0 < Rss :=
    (mul_pos_iff_of_pos_left (by positivity)).mp (lt_of_lt_of_le (by linarith) hRss_lb)
  set κ : ℝ := min (1 / 4 : ℝ) (1 / (100 * (Rss + 1)))
  have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
  have hκ_lt1 : κ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hκRss : κ * Rss ≤ 1 / 100 := by
    have h1 : κ * Rss ≤ (1 / (100 * (Rss + 1))) * Rss :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hRss_pos.le
    have h2 : (1 / (100 * (Rss + 1))) * Rss ≤ 1 / 100 := by
      rw [one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact h1.trans h2
  set αc : ℝ := min (1 / 2 : ℝ)
    (((c0 / 10) * Real.sqrt (M : ℝ) * (2 * κ)) / (μ ^ 2 * (M : ℝ) * ((M : ℝ) + 1) + 1))
  have hαc_pos : 0 < αc := lt_min (by norm_num) (by positivity)
  have hαc_bound : (μ ^ 2 * αc * (M : ℝ) * ((M : ℝ) + 1)) / (2 * κ) ≤
      (c0 / 10) * Real.sqrt (M : ℝ) := by
    have hαc_le : αc ≤ ((c0 / 10) * Real.sqrt (M : ℝ) * (2 * κ)) /
        (μ ^ 2 * (M : ℝ) * ((M : ℝ) + 1) + 1) := min_le_right _ _
    have h1 := (le_div_iff₀ (show 0 < μ ^ 2 * (M : ℝ) * ((M : ℝ) + 1) + 1 by positivity)).mp hαc_le
    rw [div_le_iff₀ (by positivity)]; nlinarith [hαc_pos]
  refine ⟨M, 1, 1, 1, αc, αs, by omega, le_rfl, le_rfl, zero_lt_one, hαc_pos, hαs_pos, hhs0, ?_⟩
  intro hsub
  change ergodicFDSACRateRegion 1 1 1 αc αs hs ⊆
    ergodicISACConstAlphaRateRegion 1 1 1 αc αs hs at hsub
  set q : ℝ × ℝ := (fdsacSensingRate 1 1 1 αs κ μ hs, fdsacErgodicCommRate M 1 αc κ μ)
  have hq2_lb : (αc / Real.log 2) * ((M : ℝ) - (3 / 5 : ℝ) * c0 * Real.sqrt (M : ℝ)) ≤ q.2 := by
    have hμM : μ * (M : ℝ) = (M : ℝ) - (c0 / 2) * Real.sqrt (M : ℝ) := by
      have hdiv : (M : ℝ) / Real.sqrt (M : ℝ) = Real.sqrt (M : ℝ) := by
        rw [div_eq_iff hsqrt_pos.ne']; exact (Real.mul_self_sqrt hM_pos.le).symm
      dsimp only [μ]
      calc (1 - c0 / (2 * Real.sqrt (M : ℝ))) * (M : ℝ)
          = (M : ℝ) - (c0 / 2) * ((M : ℝ) / Real.sqrt (M : ℝ)) := by ring
        _ = (M : ℝ) - (c0 / 2) * Real.sqrt (M : ℝ) := by rw [hdiv]
    have hlb := fdsacErgodicCommRate_lb (M := M) (by omega) hαc_pos hκ_pos hμ_pos
    rw [hμM] at hlb
    have hstep := mul_le_mul_of_nonneg_left
      (show (M : ℝ) - (3 / 5 : ℝ) * c0 * Real.sqrt (M : ℝ) ≤
          (M : ℝ) - (c0 / 2) * Real.sqrt (M : ℝ) -
          (μ ^ 2 * αc * (M : ℝ) * ((M : ℝ) + 1)) / (2 * κ) by linarith [hαc_bound])
      (div_nonneg hαc_pos.le hlog2.le)
    exact hstep.trans hlb
  have hq1_lb : Rss - (1 / 2 : ℝ) * Real.logb 2 (M : ℝ) - Real.logb 2 (2 / c0) - 1 / 100 ≤ q.1 := by
    dsimp only [q]
    rw [fdsacSensingRate_eq_mul_scSensingRate 1 1 1 αs hκ_lt1.ne μ hhs0,
      scSensingRate_eq 1 1 (((1 - μ) / (1 - κ)) * 1) αs hhs0, norm_sq_ulaVec]
    simp only [Nat.cast_one, inv_one, one_mul, mul_one]
    have h1κ : 0 < 1 - κ := sub_pos.mpr hκ_lt1
    have harg : (1 - μ) * (1 + αs * (M : ℝ)) ≤ 1 + (1 - μ) / (1 - κ) * αs * (M : ℝ) := by
      have hrat : 1 - μ ≤ (1 - μ) / (1 - κ) := (le_div_iff₀ h1κ).mpr (by nlinarith)
      have := mul_le_mul_of_nonneg_right hrat (show 0 ≤ αs * (M : ℝ) by positivity)
      linarith
    have hlog_ge : Real.logb 2 (1 - μ) + Rss ≤
        Real.logb 2 (1 + (1 - μ) / (1 - κ) * αs * (M : ℝ)) := by
      rw [hRss_eq, ← Real.logb_mul h1μ_pos.ne' (by positivity)]
      exact Real.logb_le_logb_of_le one_lt_two (by positivity) harg
    have h1μ_log : Real.logb 2 (1 - μ) =
        -(1 / 2 : ℝ) * Real.logb 2 (M : ℝ) - Real.logb 2 (2 / c0) := by
      rw [show 1 - μ = ((2 / c0) * Real.sqrt (M : ℝ))⁻¹ by
            dsimp only [μ]; field_simp [hc0_pos.ne', hsqrt_pos.ne']; ring,
        Real.logb_inv, Real.logb_mul (by positivity) hsqrt_pos.ne', Real.sqrt_eq_rpow,
        Real.logb_rpow_eq_mul_logb_of_pos hM_pos]; ring
    have hlog_neg : Real.logb 2 (1 - μ) ≤ 0 := Real.logb_nonpos one_lt_two h1μ_pos.le h1μ_lt1.le
    have hmul := mul_le_mul_of_nonneg_left hlog_ge h1κ.le
    nlinarith [hκRss, h1μ_log]
  have hq_mem : q ∈ ergodicFDSACRateRegion 1 1 1 αc αs hs := by
    rw [mem_ergodicFDSACRateRegion_iff]
    refine ⟨κ, ⟨hκ_pos.le, hκ_lt1.le⟩, μ, ⟨hμ_pos.le, hμ_lt1.le⟩, ⟨?_, le_rfl⟩, ⟨?_, le_rfl⟩⟩
    · dsimp only [q]; rw [fdsacSensingRate_def]
      simp only [hκ_lt1.ne, ↓reduceIte, Nat.cast_one, div_one, mul_one]
      have h1κ : 0 < 1 - κ := sub_pos.mpr hκ_lt1
      exact mul_nonneg h1κ.le (Real.logb_nonneg one_lt_two (by
        have : 0 ≤ (1 - μ) / (1 - κ) * 1 * αs * ‖hs‖ ^ 2 := by positivity
        linarith))
    · dsimp only [q]; rw [fdsacErgodicCommRate_def]
      refine integral_nonneg fun hc ↦ ?_
      rw [fdsacInstCommRate_def]; simp only [hκ_pos.ne', ↓reduceIte, mul_one]
      exact mul_nonneg hκ_pos.le (Real.logb_nonneg one_lt_two (by
        have : 0 ≤ μ / κ * ‖hc‖ ^ 2 := by positivity
        linarith))
  obtain ⟨α, hα_mem, ⟨_, hq1_le⟩, ⟨_, hq2_le⟩⟩ :=
    (mem_ergodicISACConstAlphaRateRegion_iff ..).mp (hsub hq_mem)
  have hsens_contra : Rss - (3 / 5 : ℝ) * (Real.logb 2 (M : ℝ) - 4) < q.1 := by
    linarith [hq1_lb, hM_cond2]
  rcases eq_or_lt_of_le hα_mem.2 with rfl | hα1
  · rw [paretoErgodicCommRate_one] at hq2_le
    have hsc_ub := scErgodicCommRate_le_div_log_two hαc_pos hhs0
    have hM_big : (1 : ℝ) < (M : ℝ) - (3 / 5 : ℝ) * c0 * Real.sqrt (M : ℝ) := by
      nlinarith [Real.mul_self_sqrt hM_pos.le, hsqrt_ge12, hc0_lt]
    have hlt := mul_lt_mul_of_pos_left hM_big (div_pos hαc_pos hlog2)
    linarith
  rcases eq_or_lt_of_le hα_mem.1 with rfl | hα0
  · rw [paretoAvgSensingRate_zero, ccAvgSensingRate_def] at hq1_le
    have havg_ub : ∫ hc, ccInstSensingRate 1 1 1 αs hs hc ∂(rayleighChannelMeasure M αc) ≤
        Rss - (Real.logb 2 (M : ℝ) - 4) * (rayleighChannelMeasure M αc).real (goodEvent M αc) := by
      refine integral_le_sub_mul_measureReal_of_le (measurableSet_goodEvent M αc)
        (integrable_ccInstSensingRate (M := M) (by omega) 1 1 hαc_pos zero_le_one hαs_pos.le hs)
        ?_ (fun hc hhc ↦ ccInstSensingRate_le_on_goodEvent hM_ge hαc_pos hαs_ge1 hhc)
      filter_upwards [ae_ne_zero_rayleighChannel (by omega) hαc_pos] with hc hc0
      rw [ccInstSensingRate_def]
      exact sensingRate_le_scSensingRate 1 1 zero_le_one hαs_pos.le hhs0
        (ccBeamformer_norm_eq_one hc0)
    nlinarith [measureReal_goodEvent_ge hM_ge hαc_pos, hlogbM_gt4]
  by_cases hT : ((1 - α) / α) * Rss ≤
      ((M : ℝ) + (5 / 2 : ℝ) * Real.sqrt (M : ℝ)) * (αc / Real.log 2)
  · have hpar_ub := paretoErgodicCommRate_case1_ub (M := M) (by omega) hαc_pos hαs_pos hα0 hα1 hT
    have hstrict := mul_lt_mul_of_pos_left (show 1 + (M : ℝ) - c0 * Real.sqrt (M : ℝ) <
      (M : ℝ) - (3 / 5 : ℝ) * c0 * Real.sqrt (M : ℝ) by linarith [hM_cond1]) (div_pos hαc_pos hlog2)
    dsimp only [c0] at hstrict hq2_lb
    linarith
  · push Not at hT
    have havg_ub := paretoAvgSensingRate_case2_ub hM_ge hαc_pos hαs_ge1 hα0 hα1 hRss_lb hT
    linarith

end

end Papers.arxiv_2307_15023
