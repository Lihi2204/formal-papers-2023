module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dixi Wang, Cheng Yu, "Learning operators
   for identifying weak solutions to the Navier-Stokes equations", arXiv:2306.10685,
   https://arxiv.org/abs/2306.10685. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_10685.GalerkinLipschitz
public import Papers.arxiv_2306_10685.NetworkApproximation
public import Papers.arxiv_2306_10685.SensorBounds

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.Kronecker
import TauCeti.Analysis.Fourier.Monomial
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# 3D Main Operator Approximation Results (`arXiv:2306.10685`, Theorems 2.8–2.9)

This module formalizes the 3D operator learning and sensor-grid approximation theorems
(`thm:ICNS_3D_lowdim`, `lop83.tex:774-780`, and `thm:low bound`, `lop83.tex:805-816`) of
Dixi Wang and Cheng Yu, *"Learning operators for identifying weak solutions to the Navier-Stokes
equations"* (`arXiv:2306.10685`), together with general projection-error convergence, arbitrary-
dimension 3D convectively invariant shear subspaces, and unconditional non-degenerate joint-
hypothesis witnesses, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Projection-error convergence and general Lipschitz operator learning**:
   `tendsto_projErrH_zero`, `tendsto_projErrY_zero`, and `exists_fnn_approx_of_lipschitz`.
2. **Multi-mode 3D convectively invariant shear subspaces of arbitrary dimension**:
   `exists_invariant_multimode_shear_subspace`, constructed via spectral analysis of the
   dyadic-frequency eigenspaces $\lambda_n = 4^r$ and a 6-class shear classification.
3. **Theorem 2.8 (`thm:ICNS_3D_lowdim`, repaired)**:
   `approx_3d_galerkin_lowdim` (unconditionally for the $D$-mode 3D Galerkin operator) and
   `approx_3d_lerayHopf_invariant` (for exact 3D Leray-Hopf weak solutions on any convectively
   invariant mode set $I \subseteq \{0, \dots, D-1\}$).
4. **Theorem 2.9 (`thm:low bound`, repaired with hidden bias `b₁ ∈ ℝ^k`)**:
   `exists_sensor_approx_3d_galerkin` and `exists_sensor_approx_3d_lerayHopf_invariant`.
5. **Unconditional non-degenerate joint-hypothesis witnesses**:
   `nonvacuity_approx_3d_lerayHopf_invariant` and
   `nonvacuity_sensor_approx_3d_lerayHopf_invariant`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Real UnitAddTorus

namespace Papers.arxiv_2306_10685

/-! ### 1. Projection Error Convergence and General Lipschitz Operator Approximation -/

section ProjectionConvergenceAndLearning

/-- Dominated convergence of the population input projection error `projErrH d hd dH P → 0`
as `dH → ∞` for any Borel probability measure `P` supported on `closedBall 0 R`. -/
theorem tendsto_projErrH_zero {d : ℕ} (hd : 2 ≤ d)
    [MeasurableSpace (H d)] [BorelSpace (H d)]
    {P : Measure (H d)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : P (Metric.closedBall (0 : H d) R)ᶜ = 0) :
    Tendsto (fun dH ↦ projErrH d hd dH P) atTop (𝓝 0) := by
  have hR : 0 ≤ R := nonneg_of_probMeasure_closedBall_compl_eq_zero hsupp
  simp_rw [projErrH_def]
  have hzero : ∫ _ : H d, (0 : ℝ) ∂P = 0 := integral_zero (H d) ℝ
  rw [← hzero]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : H d ↦ R ^ 2)
    (fun dH ↦ (((continuous_id.sub (continuous_projH d hd dH)).norm).pow 2).aestronglyMeasurable)
    (integrable_const (R ^ 2)) (fun dH ↦ ?_) ?_
  · filter_upwards [ae_iff.2 hsupp] with x hx
    rw [mem_closedBall, dist_zero_right] at hx
    have hres : ‖x - projH d hd dH x‖ ≤ R := (norm_sub_projH_le d hd dH x).trans hx
    have hsq : ‖x - projH d hd dH x‖ ^ 2 ≤ R ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (x - projH d hd dH x)]) hres
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hsq
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    have ht : Tendsto (fun dH ↦ ‖x - projH d hd dH x‖ ^ 2) atTop (𝓝 (‖x - x‖ ^ 2)) :=
      ((tendsto_const_nhds.sub (tendsto_projH d hd x)).norm).pow 2
    simpa [sub_self] using ht

/-- Dominated convergence of the population output projection error `projErrY d hd T hT dY Ψ P → 0`
as `dY → ∞` for any operator `Ψ` that is Lipschitz on `closedBall 0 R`. -/
theorem tendsto_projErrY_zero {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (H d)] [BorelSpace (H d)]
    {P : Measure (H d)} [IsProbabilityMeasure P]
    {R : ℝ} (hsupp : P (Metric.closedBall (0 : H d) R)ᶜ = 0)
    {Ψ : H d → Y d T} {LΨ : ℝ≥0}
    (hΨ : LipschitzOnWith LΨ Ψ (Metric.closedBall (0 : H d) R)) :
    Tendsto (fun dY ↦ projErrY d hd T hT dY Ψ P) atTop (𝓝 0) := by
  have hΨ_meas : AEStronglyMeasurable Ψ P :=
    aestronglyMeasurable_of_lipschitzOnWith_closedBall hsupp hΨ
  have hΨ_bd : ∀ᵐ x ∂P, ‖Ψ x‖ ≤ ‖Ψ 0‖ + (LΨ : ℝ) * R :=
    ae_norm_le_of_lipschitzOnWith_closedBall hsupp hΨ
  let C : ℝ := ‖Ψ 0‖ + (LΨ : ℝ) * R
  have hR : 0 ≤ R := nonneg_of_probMeasure_closedBall_compl_eq_zero hsupp
  have hC : 0 ≤ C := add_nonneg (norm_nonneg _) (mul_nonneg LΨ.coe_nonneg hR)
  simp_rw [projErrY_def]
  have hzero : ∫ _ : H d, (0 : ℝ) ∂P = 0 := integral_zero (H d) ℝ
  rw [← hzero]
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : H d ↦ C ^ 2)
    (fun dY ↦ (((continuous_id.sub (continuous_projY d hd T hT dY)).norm).pow 2
      |>.comp_aestronglyMeasurable hΨ_meas))
    (integrable_const (C ^ 2)) (fun dY ↦ ?_) ?_
  · filter_upwards [hΨ_bd] with x hx
    have hres : ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ≤ C :=
      (norm_sub_projY_le d hd T hT dY (Ψ x)).trans hx
    have hsq : ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ^ 2 ≤ C ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (Ψ x - projY d hd T hT dY (Ψ x))]) hres
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hsq
  · refine Filter.Eventually.of_forall fun x ↦ ?_
    have ht : Tendsto (fun dY ↦ ‖Ψ x - projY d hd T hT dY (Ψ x)‖ ^ 2) atTop
        (𝓝 (‖Ψ x - Ψ x‖ ^ 2)) :=
      ((tendsto_const_nhds.sub (tendsto_projY d hd T hT (Ψ x))).norm).pow 2
    simpa [sub_self] using ht

/-- General Lipschitz operator learning theorem combining projection-error tail convergence with
the sharp `FNNClass` approximation estimate (`exists_fnn_approx_lipschitz_expectation`) and
explicit `dH`-only complexity constants. -/
theorem exists_fnn_approx_of_lipschitz {d : ℕ} (hd : 2 ≤ d) {T : ℝ} (hT : 0 < T)
    [MeasurableSpace (H d)] [BorelSpace (H d)]
    {P : Measure (H d)} [IsProbabilityMeasure P]
    {R : ℝ} (hR : 0 < R) (hsupp : P (Metric.closedBall (0 : H d) R)ᶜ = 0)
    {Ψ : H d → Y d T} {LΨ : ℝ≥0}
    (hΨ : LipschitzOnWith LΨ Ψ (Metric.closedBall (0 : H d) R))
    {ε : ℝ} (hε : 0 < ε) (dH₀ : ℕ) :
    ∃ (dH dY N : ℕ), max 1 dH₀ ≤ dH ∧ 0 < dY ∧ 0 < N ∧
      ∃ (L r : ℕ), ∃ Γ_NN ∈ FNNClass dH dY L r R,
        (L : ℝ) ≤ NeuralNetwork.ANN.lipRateDepthConst dH *
          (Real.log (R * (Real.sqrt dH * LΨ + 1) * Real.sqrt dY / (Real.sqrt ε / 2) + 1) + 1) ∧
        (r : ℝ) ≤ NeuralNetwork.ANN.lipRateParamConst dH *
          (R * (Real.sqrt dH * LΨ + 1) * Real.sqrt dY / (Real.sqrt ε / 2) + 1) ^ dH *
          (Real.log (R * (Real.sqrt dH * LΨ + 1) * Real.sqrt dY / (Real.sqrt ε / 2) + 1) + 1) ∧
        ∫ _ : Fin N → H d, ∫ x : H d,
            ‖psiNN d hd T hT dH dY Γ_NN x - Ψ x‖ ^ 2 ∂P ∂(Measure.pi fun _ ↦ P) < ε := by
  let δ : ℝ := Real.sqrt ε / 2
  have hδ : 0 < δ := by positivity
  have h2δ : 2 * δ ^ 2 = ε / 2 := by
    dsimp only [δ]; rw [div_pow, Real.sq_sqrt hε.le]; ring
  have htH : Tendsto (fun dH ↦ 4 * (LΨ : ℝ) ^ 2 * projErrH d hd dH P) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_projErrH_zero hd hsupp).const_mul (4 * (LΨ : ℝ) ^ 2)
  have hevH : ∀ᶠ dH in atTop,
      max 1 dH₀ ≤ dH ∧ 4 * (LΨ : ℝ) ^ 2 * projErrH d hd dH P < ε / 4 :=
    (eventually_ge_atTop (max 1 dH₀)).and (htH.eventually (gt_mem_nhds (by positivity)))
  obtain ⟨dH, hdH_ge, hdH_err⟩ := hevH.exists
  have hdH1 : 1 ≤ dH := (le_max_left 1 dH₀).trans hdH_ge
  have htY : Tendsto (fun dY ↦ 4 * projErrY d hd T hT dY Ψ P) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_projErrY_zero hd hT hsupp hΨ).const_mul 4
  have hevY : ∀ᶠ dY in atTop, 1 ≤ dY ∧ 4 * projErrY d hd T hT dY Ψ P < ε / 4 :=
    (eventually_ge_atTop 1).and (htY.eventually (gt_mem_nhds (by positivity)))
  obtain ⟨dY, hdY1, hdY_err⟩ := hevY.exists
  obtain ⟨L, r, Γ_NN, hΓ, hL, hr, hint⟩ :=
    exists_fnn_approx_lipschitz_expectation hd hT dH dY hdH1 hR hsupp hΨ hδ
  refine ⟨dH, dY, 1, hdH_ge, hdY1, Nat.one_pos, L, r, Γ_NN, hΓ, hL, hr, ?_⟩
  rw [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul]
  linarith

end ProjectionConvergenceAndLearning

/-! ### 2. Multi-Mode 3D Convectively Invariant Shear Subspaces of Arbitrary Dimension -/

section InvariantShearSubspaces

private theorem sum_three_sq_eq_four_pow :
    ∀ (r : ℕ) (k : Fin 3 → ℤ),
      (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 = (4 : ℤ) ^ r →
      ∃ a : Fin 3, (k a = (2 : ℤ) ^ r ∨ k a = -(2 : ℤ) ^ r) ∧ ∀ j : Fin 3, j ≠ a → k j = 0 := by
  intro r
  induction r with
  | zero =>
    intro k hk
    simp only [pow_zero] at hk ⊢
    have h0 : -1 ≤ k 0 ∧ k 0 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have h1 : -1 ≤ k 1 ∧ k 1 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    have h2 : -1 ≤ k 2 ∧ k 2 ≤ 1 := ⟨by nlinarith, by nlinarith⟩
    by_cases hk0 : k 0 = 0
    · by_cases hk1 : k 1 = 0
      · have hk0_sq : k 0 ^ 2 = 0 := by simp [hk0]
        have hk1_sq : k 1 ^ 2 = 0 := by simp [hk1]
        have hsq2 : k 2 ^ 2 = 1 := by linarith
        have hk2_ne : k 2 ≠ 0 := fun h ↦ by simp [h] at hsq2
        exact ⟨2, by omega, fun j hj ↦ by
          match j with | ⟨0, _⟩ => exact hk0 | ⟨1, _⟩ => exact hk1 | ⟨2, _⟩ => exact absurd rfl hj⟩
      · have hsq1 : k 1 ^ 2 = 1 := by
          have : k 1 = 1 ∨ k 1 = -1 := by omega
          rcases this with h | h <;> simp [h]
        have hk2 : k 2 = 0 := by nlinarith
        exact ⟨1, by omega, fun j hj ↦ by
          match j with | ⟨0, _⟩ => exact hk0 | ⟨1, _⟩ => exact absurd rfl hj | ⟨2, _⟩ => exact hk2⟩
    · have hsq0 : k 0 ^ 2 = 1 := by
        have : k 0 = 1 ∨ k 0 = -1 := by omega
        rcases this with h | h <;> simp [h]
      have hk1 : k 1 = 0 := by nlinarith
      have hk2 : k 2 = 0 := by nlinarith
      exact ⟨0, by omega, fun j hj ↦ by
        match j with | ⟨0, _⟩ => exact absurd rfl hj | ⟨1, _⟩ => exact hk1 | ⟨2, _⟩ => exact hk2⟩
  | succ r ih =>
    intro k hk
    have hsq_mod (x : ℤ) : x ^ 2 % 4 = if x % 2 = 0 then 0 else 1 := by
      have hx : 2 * (x / 2) + x % 2 = x := Int.mul_ediv_add_emod x 2
      rcases Int.emod_two_eq_zero_or_one x with hr | hr
      · rw [hr, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
        have : x ^ 2 = 4 * ((x / 2) ^ 2) := by
          calc x ^ 2 = (2 * (x / 2) + 0) ^ 2 := by rw [← hr, hx]
            _ = 4 * ((x / 2) ^ 2) := by ring
        rw [this]; omega
      · rw [hr, ite_eq_right_iff.mpr (by omega)]
        have : x ^ 2 = 4 * ((x / 2) ^ 2 + x / 2) + 1 := by
          calc x ^ 2 = (2 * (x / 2) + 1) ^ 2 := by rw [← hr, hx]
            _ = 4 * ((x / 2) ^ 2 + x / 2) + 1 := by ring
        rw [this]; omega
    have hsum_mod : ((k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2) % 4 = 0 := by rw [hk, pow_succ']; omega
    have hadd : ((k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2) % 4 =
        ((k 0) ^ 2 % 4 + (k 1) ^ 2 % 4 + (k 2) ^ 2 % 4) % 4 := by omega
    rw [hsum_mod, hsq_mod (k 0), hsq_mod (k 1), hsq_mod (k 2)] at hadd
    have heven : ∀ i : Fin 3, 2 ∣ k i := fun i ↦ by
      have hm0 : k 0 % 2 = 0 := by split_ifs at hadd <;> omega
      have hm1 : k 1 % 2 = 0 := by split_ifs at hadd <;> omega
      have hm2 : k 2 % 2 = 0 := by split_ifs at hadd <;> omega
      fin_cases i <;> exact Int.dvd_of_emod_eq_zero (by assumption)
    let m : Fin 3 → ℤ := fun i ↦ k i / 2
    have hkm (i : Fin 3) : k i = 2 * m i := (Int.mul_ediv_cancel' (heven i)).symm
    have hm_sq : (m 0) ^ 2 + (m 1) ^ 2 + (m 2) ^ 2 = (4 : ℤ) ^ r := by
      have h4 : 4 * ((m 0) ^ 2 + (m 1) ^ 2 + (m 2) ^ 2) = 4 * (4 : ℤ) ^ r := by
        calc 4 * ((m 0) ^ 2 + (m 1) ^ 2 + (m 2) ^ 2)
            = (2 * m 0) ^ 2 + (2 * m 1) ^ 2 + (2 * m 2) ^ 2 := by ring
          _ = (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 := by rw [← hkm 0, ← hkm 1, ← hkm 2]
          _ = 4 * (4 : ℤ) ^ r := by rw [hk, pow_succ']
      omega
    obtain ⟨a, ha, hj⟩ := ih m hm_sq
    refine ⟨a, ?_, fun j hja ↦ by rw [hkm j, hj j hja, mul_zero]⟩
    rcases ha with ha | ha
    · left; rw [hkm a, ha, pow_succ']
    · right; rw [hkm a, ha, pow_succ']; ring

private theorem contDiff_torusLift_mFourier_re (k : Fin 3 → ℤ) :
    ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift fun z ↦ (UnitAddTorus.mFourier k z).re) := by
  have h := Complex.reCLM.contDiff.comp (TauCeti.UnitAddTorus.contDiff_mFourier_coe k)
  convert h using 1; funext y; exact TauCeti.UnitAddTorus.torusLift_apply _ y

private theorem contDiff_torusLift_mFourier_im (k : Fin 3 → ℤ) :
    ContDiff ℝ ∞ (TauCeti.UnitAddTorus.torusLift fun z ↦ (UnitAddTorus.mFourier k z).im) := by
  have h := Complex.imCLM.contDiff.comp (TauCeti.UnitAddTorus.contDiff_mFourier_coe k)
  convert h using 1; funext y; exact TauCeti.UnitAddTorus.torusLift_apply _ y

private theorem scaledTorusPartDeriv_mFourier_re_im (k : Fin 3 → ℤ) (i : Fin 3)
    (z : UnitAddTorus (Fin 3)) :
    UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi)
        (fun w ↦ (UnitAddTorus.mFourier k w).re) i z =
      -(k i : ℝ) * (UnitAddTorus.mFourier k z).im ∧
    UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi)
        (fun w ↦ (UnitAddTorus.mFourier k w).im) i z =
      (k i : ℝ) * (UnitAddTorus.mFourier k z).re := by
  let α : ℂ := ((2 * Real.pi * (k i : ℝ) : ℝ) : ℂ) * I
  have hfun : (fun s : ℝ ↦ UnitAddTorus.mFourier k (z + Pi.single i (s : UnitAddCircle))) =
      fun s : ℝ ↦ UnitAddTorus.mFourier k z * cexp (α * (s : ℂ)) := funext fun s ↦ by
    have hpt : (Pi.single i (s : UnitAddCircle) : UnitAddTorus (Fin 3)) =
        fun j ↦ (((Pi.single i s : Fin 3 → ℝ) j : ℝ) : UnitAddCircle) :=
      funext fun j ↦ by by_cases hj : j = i <;> simp [hj]
    rw [UnitAddTorus.mFourier_apply_add, hpt, TauCeti.UnitAddTorus.mFourier_coe_apply]
    congr 2; rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj]) (by simp)]
    simp only [Pi.single_eq_same, α]; push_cast; ring
  have hexp : HasDerivAt
      (fun s : ℝ ↦ UnitAddTorus.mFourier k (z + Pi.single i (s : UnitAddCircle)))
      (UnitAddTorus.mFourier k z * α) 0 := hfun ▸ by
    simpa using ((HasDerivAt.cexp (by simpa using
      Complex.ofRealCLM.hasDerivAt.const_mul α)).congr_deriv (by simp)).const_mul
        (UnitAddTorus.mFourier k z)
  rw [UnitAddTorus.scaledTorusPartDeriv_apply, UnitAddTorus.scaledTorusPartDeriv_apply,
    TauCeti.UnitAddTorus.torusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply]
  change (2 * Real.pi)⁻¹ * deriv (Complex.reCLM ∘ _) 0 = _ ∧
    (2 * Real.pi)⁻¹ * deriv (Complex.imCLM ∘ _) 0 = _
  rw [(Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 hexp).deriv,
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 hexp).deriv]
  simp only [Complex.reCLM_apply, Complex.imCLM_apply, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, α]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  constructor <;> field_simp [hpi] <;> ring

private theorem torusCoeff_mFourier_re_im {k : Fin 3 → ℤ} (hk : k ≠ 0) (m : Fin 3 → ℤ) :
    UnitAddTorus.torusCosCoeff (fun z ↦ (UnitAddTorus.mFourier k z).re) m =
      (if m = k ∨ m = -k then (1 / 2 : ℝ) else 0) ∧
    UnitAddTorus.torusSinCoeff (fun z ↦ (UnitAddTorus.mFourier k z).re) m = 0 ∧
    UnitAddTorus.torusCosCoeff (fun z ↦ (UnitAddTorus.mFourier k z).im) m = 0 ∧
    UnitAddTorus.torusSinCoeff (fun z ↦ (UnitAddTorus.mFourier k z).im) m =
      (if m = k then -(1 / 2 : ℝ) else if m = -k then (1 / 2 : ℝ) else 0) := by
  have hkne : k ≠ -k := fun h ↦ hk (funext fun i ↦
    eq_zero_of_neg_eq (by simpa only [Pi.neg_apply] using (congrFun h i).symm))
  have mkI (n : Fin 3 → ℤ) : Integrable (fun z : UnitAddTorus (Fin 3) ↦
      UnitAddTorus.mFourier n z) :=
    (UnitAddTorus.mFourier n).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hI_re : ∫ z : UnitAddTorus (Fin 3),
      UnitAddTorus.mFourier (-m) z * ((UnitAddTorus.mFourier k z).re : ℂ) =
      (((if m = k then (1 : ℂ) else 0) + (if m = -k then (1 : ℂ) else 0)) / 2) := by
    have heq : (fun z : UnitAddTorus (Fin 3) ↦
        UnitAddTorus.mFourier (-m) z * ((UnitAddTorus.mFourier k z).re : ℂ)) =
        fun z ↦ (UnitAddTorus.mFourier (-m + k) z + UnitAddTorus.mFourier (-m + -k) z) / 2 :=
      funext fun z ↦ by
        have hs : ((UnitAddTorus.mFourier k z).re : ℂ) =
            (UnitAddTorus.mFourier k z + UnitAddTorus.mFourier (-k) z) / 2 := by
          rw [UnitAddTorus.mFourier_neg]; exact Complex.ext (by simp) (by simp)
        rw [hs, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_add]; ring
    rw [heq, integral_div, integral_add (mkI _) (mkI _),
      TauCeti.UnitAddTorus.integral_mFourier, TauCeti.UnitAddTorus.integral_mFourier,
      if_congr ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩ rfl rfl,
      if_congr ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩ rfl rfl]
  have hI_im : ∫ z : UnitAddTorus (Fin 3),
      UnitAddTorus.mFourier (-m) z * ((UnitAddTorus.mFourier k z).im : ℂ) =
      ((-I) * ((if m = k then (1 : ℂ) else 0) - (if m = -k then (1 : ℂ) else 0)) / 2) := by
    have heq : (fun z : UnitAddTorus (Fin 3) ↦
        UnitAddTorus.mFourier (-m) z * ((UnitAddTorus.mFourier k z).im : ℂ)) =
        fun z ↦ (-I * (UnitAddTorus.mFourier (-m + k) z -
          UnitAddTorus.mFourier (-m + -k) z)) / 2 :=
      funext fun z ↦ by
        have hs : ((UnitAddTorus.mFourier k z).im : ℂ) =
            (-I * (UnitAddTorus.mFourier k z - UnitAddTorus.mFourier (-k) z)) / 2 := by
          rw [UnitAddTorus.mFourier_neg]; exact Complex.ext (by simp) (by simp)
        rw [hs, UnitAddTorus.mFourier_add, UnitAddTorus.mFourier_add]; ring
    rw [heq, integral_div, integral_const_mul, integral_sub (mkI _) (mkI _),
      TauCeti.UnitAddTorus.integral_mFourier, TauCeti.UnitAddTorus.integral_mFourier,
      if_congr ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩ rfl rfl,
      if_congr ⟨neg_add_eq_zero.1, fun h ↦ by simp [h]⟩ rfl rfl]
  have hproj (g : UnitAddTorus (Fin 3) → ℝ) (hg : Continuous g) :
      UnitAddTorus.torusCosCoeff g m =
        (∫ z : UnitAddTorus (Fin 3), UnitAddTorus.mFourier (-m) z * (g z : ℂ)).re ∧
      UnitAddTorus.torusSinCoeff g m =
        (∫ z : UnitAddTorus (Fin 3), UnitAddTorus.mFourier (-m) z * (g z : ℂ)).im := by
    have hint : Integrable (fun z : UnitAddTorus (Fin 3) ↦
        UnitAddTorus.mFourier (-m) z * (g z : ℂ)) :=
      ((UnitAddTorus.mFourier (-m)).continuous.mul
        (Complex.continuous_ofReal.comp hg)).integrable_of_hasCompactSupport (.of_compactSpace _)
    refine ⟨?_, ?_⟩
    · rw [UnitAddTorus.torusCosCoeff_def, ← Complex.reCLM_apply,
        ← Complex.reCLM.integral_comp_comm hint]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp [Complex.mul_re])
    · rw [UnitAddTorus.torusSinCoeff_def, ← Complex.imCLM_apply,
        ← Complex.imCLM.integral_comp_comm hint]
      exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by simp [Complex.mul_im])
  have hp_re := hproj (fun z ↦ (UnitAddTorus.mFourier k z).re)
    (Complex.continuous_re.comp (UnitAddTorus.mFourier k).continuous)
  have hp_im := hproj (fun z ↦ (UnitAddTorus.mFourier k z).im)
    (Complex.continuous_im.comp (UnitAddTorus.mFourier k).continuous)
  rw [hp_re.1, hp_re.2, hp_im.1, hp_im.2, hI_re, hI_im]
  by_cases h1 : m = k
  · subst h1
    refine ⟨by simp [hkne], by simp [hkne], by simp [hkne], by simp [hkne]; ring⟩
  · by_cases h2 : m = -k
    · subst h2
      refine ⟨by simp [hkne.symm], by simp [hkne.symm], by simp [hkne.symm], by simp [hkne.symm]⟩
    · simp [h1, h2]

private def fourierModeSmooth (k : Fin 3 → ℤ) (v : Fin 3 → ℝ) (isSin : Bool)
    (z : UnitAddTorus (Fin 3)) (i : Fin 3) : ℝ :=
  v i * if isSin then (UnitAddTorus.mFourier k z).im else (UnitAddTorus.mFourier k z).re

private theorem isSmooth_fourierModeSmooth (k : Fin 3 → ℤ) (v : Fin 3 → ℝ) (isSin : Bool)
    (i : Fin 3) :
    UnitAddTorus.IsSmoothPeriodicTorus 3 (2 * Real.pi)
      (fun z ↦ fourierModeSmooth k v isSin z i) := by
  rw [UnitAddTorus.isSmoothPeriodicTorus_iff_contDiff_torusLift Real.two_pi_pos.ne']
  cases isSin
  · have h : TauCeti.UnitAddTorus.torusLift (fun z ↦ fourierModeSmooth k v false z i) =
        fun y ↦ v i * TauCeti.UnitAddTorus.torusLift
          (fun z ↦ (UnitAddTorus.mFourier k z).re) y :=
      funext fun y ↦ by simp [TauCeti.UnitAddTorus.torusLift_apply, fourierModeSmooth]
    exact h ▸ contDiff_const.mul (contDiff_torusLift_mFourier_re k)
  · have h : TauCeti.UnitAddTorus.torusLift (fun z ↦ fourierModeSmooth k v true z i) =
        fun y ↦ v i * TauCeti.UnitAddTorus.torusLift
          (fun z ↦ (UnitAddTorus.mFourier k z).im) y :=
      funext fun y ↦ by simp [TauCeti.UnitAddTorus.torusLift_apply, fourierModeSmooth]
    exact h ▸ contDiff_const.mul (contDiff_torusLift_mFourier_im k)

private theorem div_fourierModeSmooth {k : Fin 3 → ℤ} {v : Fin 3 → ℝ}
    (hv : ∑ i : Fin 3, (k i : ℝ) * v i = 0) (isSin : Bool) (z : UnitAddTorus (Fin 3)) :
    UnitAddTorus.smoothPeriodicDiv 3 (2 * Real.pi) (fourierModeSmooth k v isSin) z = 0 := by
  rw [UnitAddTorus.smoothPeriodicDiv_apply]
  have hsmul (c : ℝ) (g : UnitAddTorus (Fin 3) → ℝ)
      (hg : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift g)) (i : Fin 3) :
      UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi) (fun w ↦ c * g w) i z =
        c * UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi) g i z := by
    have hd := ((TauCeti.UnitAddTorus.hasDerivAt_torus_single hg i z 0).const_mul c).deriv
    simp only [QuotientAddGroup.mk_zero, Pi.single_zero, add_zero] at hd
    rw [UnitAddTorus.scaledTorusPartDeriv_apply, UnitAddTorus.scaledTorusPartDeriv_apply,
      TauCeti.UnitAddTorus.torusPartDeriv_apply, hd]; ring
  have hpart (i : Fin 3) :
      UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi)
          (fun w ↦ fourierModeSmooth k v isSin w i) i z =
        ((k i : ℝ) * v i) *
          if isSin then (UnitAddTorus.mFourier k z).re else -(UnitAddTorus.mFourier k z).im := by
    cases isSin
    · change UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi)
          (fun w ↦ v i * (UnitAddTorus.mFourier k w).re) i z = _
      rw [hsmul _ _ ((contDiff_torusLift_mFourier_re k).of_le (by simp)),
        (scaledTorusPartDeriv_mFourier_re_im k i z).1]; simp; ring
    · change UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi)
          (fun w ↦ v i * (UnitAddTorus.mFourier k w).im) i z = _
      rw [hsmul _ _ ((contDiff_torusLift_mFourier_im k).of_le (by simp)),
        (scaledTorusPartDeriv_mFourier_re_im k i z).2]; simp; ring
  simp_rw [hpart, ← Finset.sum_mul, hv, zero_mul]

private theorem mean_fourierModeSmooth {k : Fin 3 → ℤ} (hk : k ≠ 0) (v : Fin 3 → ℝ) (isSin : Bool)
    (i : Fin 3) :
    ∫ z, fourierModeSmooth k v isSin z i ∂(UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)) =
      0 := by
  have hint : Integrable (UnitAddTorus.mFourier k) (volume : Measure (UnitAddTorus (Fin 3))) :=
    (UnitAddTorus.mFourier k).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [UnitAddTorus.integral_periodicBoxMeasure_real Real.two_pi_pos.le]
  simp only [fourierModeSmooth, integral_const_mul]
  cases isSin
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show (fun z ↦ (UnitAddTorus.mFourier k z).re) = fun z ↦
        Complex.reCLM (UnitAddTorus.mFourier k z) from rfl,
      Complex.reCLM.integral_comp_comm hint, TauCeti.UnitAddTorus.integral_mFourier,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk), map_zero, mul_zero, mul_zero]
  · simp only [↓reduceIte]
    rw [show (fun z ↦ (UnitAddTorus.mFourier k z).im) = fun z ↦
        Complex.imCLM (UnitAddTorus.mFourier k z) from rfl,
      Complex.imCLM.integral_comp_comm hint, TauCeti.UnitAddTorus.integral_mFourier,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hk), map_zero, mul_zero, mul_zero]

private def fourierModeV {k : Fin 3 → ℤ} (hk : k ≠ 0) (v : Fin 3 → ℝ)
    (hv : ∑ i : Fin 3, (k i : ℝ) * v i = 0) (isSin : Bool) : V 3 :=
  smoothPeriodicDivFreeToV 3 (fourierModeSmooth k v isSin)
    (isSmooth_fourierModeSmooth k v isSin) (div_fourierModeSmooth hv isSin)
    (mean_fourierModeSmooth hk v isSin)

private theorem torusCoeff_fourierModeV {k : Fin 3 → ℤ} (hk : k ≠ 0) (v : Fin 3 → ℝ)
    (hv : ∑ i : Fin 3, (k i : ℝ) * v i = 0) (isSin : Bool) (i : Fin 3) (m : Fin 3 → ℤ) :
    UnitAddTorus.torusCosCoeff ((fourierModeV hk v hv isSin).toL2.comp i) m =
      (if isSin then 0 else if m = k ∨ m = -k then v i / 2 else 0) ∧
    UnitAddTorus.torusSinCoeff ((fourierModeV hk v hv isSin).toL2.comp i) m =
      (if isSin then if m = k then -(v i / 2) else if m = -k then v i / 2 else 0 else 0) := by
  have hae := (UnitAddTorus.ae_periodicBoxMeasure_iff Real.two_pi_pos).1
    (smoothPeriodicDivFreeToV_toL2_comp_ae_eq 3 (fourierModeSmooth k v isSin)
      (isSmooth_fourierModeSmooth k v isSin) (div_fourierModeSmooth hv isSin)
      (mean_fourierModeSmooth hk v isSin) i)
  dsimp only [fourierModeV]
  rw [UnitAddTorus.torusCosCoeff_congr_ae hae, UnitAddTorus.torusSinCoeff_congr_ae hae]
  have hmc := torusCoeff_mFourier_re_im hk m
  cases isSin
  · have hfun : (fun z ↦ fourierModeSmooth k v false z i) =
        v i • fun z ↦ (UnitAddTorus.mFourier k z).re :=
      funext fun z ↦ by simp [fourierModeSmooth]
    rw [hfun, UnitAddTorus.torusCosCoeff_smul, UnitAddTorus.torusSinCoeff_smul, hmc.1, hmc.2.1]
    exact ⟨by simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> ring, by simp⟩
  · have hfun : (fun z ↦ fourierModeSmooth k v true z i) =
        v i • fun z ↦ (UnitAddTorus.mFourier k z).im :=
      funext fun z ↦ by simp [fourierModeSmooth]
    rw [hfun, UnitAddTorus.torusCosCoeff_smul, UnitAddTorus.torusSinCoeff_smul, hmc.2.2.1,
      hmc.2.2.2]
    exact ⟨by simp, by simp only [↓reduceIte]; split_ifs <;> ring⟩

private theorem inner_fourierModeV_V {k : Fin 3 → ℤ} (hk : k ≠ 0) (v : Fin 3 → ℝ)
    (hv : ∑ i : Fin 3, (k i : ℝ) * v i = 0) (isSin : Bool) (w : V 3) :
    ⟪fourierModeV hk v hv isSin, w⟫_ℝ =
      UnitAddTorus.periodicFreqSq (2 * Real.pi) k *
        ⟪(fourierModeV hk v hv isSin).toL2, w.toL2⟫_ℝ := by
  rw [UnitAddTorus.PeriodicSolenoidalH1.inner_eq_periodicVecGradInner,
    UnitAddTorus.periodicVecGradInner_def, UnitAddTorus.PeriodicSolenoidalL2.inner_eq,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← UnitAddTorus.PeriodicSolenoidalH1.comp_def, ← UnitAddTorus.PeriodicSolenoidalH1.comp_def]
  have h1 := UnitAddTorus.hasSum_periodicGradInner
    ((fourierModeV hk v hv isSin).comp i) (w.comp i)
  have h2 := (UnitAddTorus.hasSum_inner_periodicBoxMeasure Real.two_pi_pos
    ((fourierModeV hk v hv isSin).toL2.comp i) (w.toL2.comp i)).mul_left
    (UnitAddTorus.periodicFreqSq (2 * Real.pi) k)
  refine h1.unique (h2.congr_fun fun m ↦ ?_)
  have huval : ((fourierModeV hk v hv isSin).comp i).val =
      (fourierModeV hk v hv isSin).toL2.comp i := by
    rw [← UnitAddTorus.PeriodicSobolev.toL2_apply, ← UnitAddTorus.PeriodicSolenoidalH1.toL2_comp]
  have hwval : (w.comp i).val = w.toL2.comp i := by
    rw [← UnitAddTorus.PeriodicSobolev.toL2_apply, ← UnitAddTorus.PeriodicSolenoidalH1.toL2_comp]
  rw [huval, hwval]
  by_cases hm1 : m = k
  · subst hm1; ring
  · by_cases hm2 : m = -k
    · subst hm2; rw [UnitAddTorus.periodicFreqSq_neg]; ring
    · have hz := torusCoeff_fourierModeV hk v hv isSin i m
      have hc0 : UnitAddTorus.torusCosCoeff ((fourierModeV hk v hv isSin).toL2.comp i) m = 0 := by
        rw [hz.1]; cases isSin <;> simp [hm1, hm2]
      have hs0 : UnitAddTorus.torusSinCoeff ((fourierModeV hk v hv isSin).toL2.comp i) m = 0 := by
        rw [hz.2]; cases isSin <;> simp [hm1, hm2]
      rw [hc0, hs0]; ring

private theorem inner_fourierModeV_L2 {k : Fin 3 → ℤ} (hk : k ≠ 0) (v : Fin 3 → ℝ)
    (hv : ∑ i : Fin 3, (k i : ℝ) * v i = 0) (isSin : Bool) (w : H 3) :
    ⟪(fourierModeV hk v hv isSin).toL2, w⟫_ℝ =
      (2 * Real.pi) ^ 3 * ∑ i : Fin 3, v i *
        if isSin then -(UnitAddTorus.torusSinCoeff (w.comp i) k)
        else UnitAddTorus.torusCosCoeff (w.comp i) k := by
  have hkne : k ≠ -k := fun h ↦ hk (funext fun i ↦
    eq_zero_of_neg_eq (by simpa only [Pi.neg_apply] using (congrFun h i).symm))
  rw [UnitAddTorus.PeriodicSolenoidalL2.inner_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hsum := UnitAddTorus.hasSum_inner_periodicBoxMeasure Real.two_pi_pos
    ((fourierModeV hk v hv isSin).toL2.comp i) (w.comp i)
  refine hsum.unique ?_
  have hzero : ∀ m ∉ ({k, -k} : Finset (Fin 3 → ℤ)),
      (2 * Real.pi) ^ 3 *
        (UnitAddTorus.torusCosCoeff ((fourierModeV hk v hv isSin).toL2.comp i) m *
            UnitAddTorus.torusCosCoeff (w.comp i) m +
          UnitAddTorus.torusSinCoeff ((fourierModeV hk v hv isSin).toL2.comp i) m *
            UnitAddTorus.torusSinCoeff (w.comp i) m) = 0 := fun m hm ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    have hz := torusCoeff_fourierModeV hk v hv isSin i m
    have hc0 : UnitAddTorus.torusCosCoeff ((fourierModeV hk v hv isSin).toL2.comp i) m = 0 := by
      rw [hz.1]; cases isSin <;> simp [hm.1, hm.2]
    have hs0 : UnitAddTorus.torusSinCoeff ((fourierModeV hk v hv isSin).toL2.comp i) m = 0 := by
      rw [hz.2]; cases isSin <;> simp [hm.1, hm.2]
    rw [hc0, hs0]; ring
  have hval : (∑ m ∈ ({k, -k} : Finset (Fin 3 → ℤ)),
      (2 * Real.pi) ^ 3 *
        (UnitAddTorus.torusCosCoeff ((fourierModeV hk v hv isSin).toL2.comp i) m *
            UnitAddTorus.torusCosCoeff (w.comp i) m +
          UnitAddTorus.torusSinCoeff ((fourierModeV hk v hv isSin).toL2.comp i) m *
            UnitAddTorus.torusSinCoeff (w.comp i) m)) =
      (2 * Real.pi) ^ 3 *
        (v i * if isSin then -(UnitAddTorus.torusSinCoeff (w.comp i) k)
          else UnitAddTorus.torusCosCoeff (w.comp i) k) := by
    rw [Finset.sum_pair hkne]
    have hzk := torusCoeff_fourierModeV hk v hv isSin i k
    have hznk := torusCoeff_fourierModeV hk v hv isSin i (-k)
    rw [hzk.1, hzk.2, hznk.1, hznk.2, UnitAddTorus.torusCosCoeff_neg,
      UnitAddTorus.torusSinCoeff_neg]
    cases isSin <;> simp [hkne.symm] <;> ring
  rw [← hval]
  exact hasSum_sum_of_ne_finset_zero hzero

private theorem exists_stokesEigenvalue_eq_four_pow (r : ℕ) :
    ∃ n : ℕ, UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) n = (4 : ℝ) ^ r := by
  let k : Fin 3 → ℤ := Pi.single 0 ((2 : ℤ) ^ r)
  have hk : k ≠ 0 := fun h ↦
    (pow_ne_zero r (by norm_num : (2 : ℤ) ≠ 0)) (by simpa [k] using congrFun h 0)
  let v : Fin 3 → ℝ := Pi.single 1 1
  have hv : ∑ i : Fin 3, (k i : ℝ) * v i = 0 := by rw [Fin.sum_univ_three]; simp [k, v]
  let u : V 3 := fourierModeV hk v hv false
  have hu_ne : u.toL2 ≠ 0 := fun h0 ↦ by
    have hinner := inner_fourierModeV_L2 hk v hv false u.toL2
    have h0' : ⟪u.toL2, u.toL2⟫_ℝ = 0 := by rw [h0, inner_zero_right]
    rw [h0'] at hinner
    have h1 : UnitAddTorus.torusCosCoeff (u.toL2.comp 1) k = 1 / 2 := by
      simpa [u, v] using (torusCoeff_fourierModeV hk v hv false 1 k).1
    rw [Fin.sum_univ_three] at hinner
    simp only [Bool.false_eq_true, ↓reduceIte, v, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), zero_mul, one_mul,
      zero_add, add_zero] at hinner
    rw [h1] at hinner
    have hpos : 0 < (2 * Real.pi) ^ 3 * (1 / 2 : ℝ) := by positivity
    linarith
  have hex : ∃ n : ℕ,
      ⟪u.toL2, UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) n⟫_ℝ ≠ 0 := by
    by_contra h; push Not at h
    have hrepr : (UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi)).repr u.toL2 = 0 := by
      ext n; rw [HilbertBasis.repr_apply_apply, real_inner_comm, h n]; rfl
    exact hu_ne ((UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi)).repr.injective
      (by simpa using hrepr))
  obtain ⟨n, hn⟩ := hex
  have hfreq : UnitAddTorus.periodicFreqSq (2 * Real.pi) k = (4 : ℝ) ^ r := by
    rw [UnitAddTorus.periodicFreqSq_twoPi, Fin.sum_univ_three]
    simp only [k, Pi.single_eq_same, Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0),
      Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0), Int.cast_pow, Int.cast_ofNat,
      Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num
  have h1 := inner_fourierModeV_V hk v hv false
    (UnitAddTorus.stokesEigenbasisH1 3 (by norm_num) (2 * Real.pi) n)
  have h2 := UnitAddTorus.inner_stokesEigenbasisH1_right 3 (by norm_num) (2 * Real.pi) u n
  rw [UnitAddTorus.stokesEigenbasisH1_toL2, hfreq] at h1
  exact ⟨n, (mul_right_cancel₀ hn (h1.symm.trans h2)).symm⟩

private theorem torusCoeff_stokesEigenbasis_eq_zero_of_freq_ne (n : ℕ) {k : Fin 3 → ℤ}
    (hk : UnitAddTorus.periodicFreqSq (2 * Real.pi) k ≠
      UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) n) (i : Fin 3) :
    UnitAddTorus.torusCosCoeff
        ((UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) n).comp i) k = 0 ∧
    UnitAddTorus.torusSinCoeff
        ((UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) n).comp i) k = 0 := by
  let e := UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) n
  have hdiv := (UnitAddTorus.isPeriodicDivFree_iff 3 e.1).1
    ((UnitAddTorus.mem_periodicSolenoidalL2Submodule_iff _).1 e.2)
  by_cases hk0 : k = 0
  · subst hk0
    have h0 := (UnitAddTorus.isPeriodicZeroMean_iff _).1 (hdiv.1 i)
    rw [← UnitAddTorus.PeriodicSolenoidalL2.comp_def] at h0
    exact ⟨h0, UnitAddTorus.torusSinCoeff_zero _⟩
  · have hvan (isSin : Bool) :
        ∀ j : Fin 3, (if isSin then UnitAddTorus.torusSinCoeff (e.comp j) k
          else UnitAddTorus.torusCosCoeff (e.comp j) k) = 0 := by
      let c : Fin 3 → ℝ := fun j ↦
        if isSin then UnitAddTorus.torusSinCoeff (e.comp j) k
        else UnitAddTorus.torusCosCoeff (e.comp j) k
      have hc_div : ∑ j : Fin 3, (k j : ℝ) * c j = 0 := by
        cases isSin
        · simpa only [c, Bool.false_eq_true, ↓reduceIte,
            UnitAddTorus.PeriodicSolenoidalL2.comp_def] using (hdiv.2 k).1
        · simpa only [c, ↓reduceIte,
            UnitAddTorus.PeriodicSolenoidalL2.comp_def] using (hdiv.2 k).2
      let u := fourierModeV hk0 c hc_div isSin
      have h1 := inner_fourierModeV_V hk0 c hc_div isSin
        (UnitAddTorus.stokesEigenbasisH1 3 (by norm_num) (2 * Real.pi) n)
      have h2 := UnitAddTorus.inner_stokesEigenbasisH1_right 3 (by norm_num) (2 * Real.pi) u n
      rw [UnitAddTorus.stokesEigenbasisH1_toL2] at h1
      have hinner0 : ⟪u.toL2, e⟫_ℝ = 0 := by
        by_contra hne
        exact hk (mul_right_cancel₀ hne (h1.symm.trans h2))
      have hformula := inner_fourierModeV_L2 hk0 c hc_div isSin e
      rw [hinner0] at hformula
      have hpi : (2 * Real.pi) ^ 3 ≠ 0 := pow_ne_zero 3 Real.two_pi_pos.ne'
      have hsum_raw := (mul_eq_zero.1 hformula.symm).resolve_left hpi
      have hsum0 : ∑ j : Fin 3, c j * c j = 0 := by
        cases isSin
        · simpa [c] using hsum_raw
        · have hneg : (∑ j : Fin 3, c j * (-c j)) = -(∑ j : Fin 3, c j * c j) := by
            rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
          have hraw' : ∑ j : Fin 3, c j * (-c j) = 0 := by simpa [c] using hsum_raw
          linarith
      intro j
      exact mul_self_eq_zero.1 (le_antisymm
        ((Finset.single_le_sum (fun l _ ↦ mul_self_nonneg (c l)) (Finset.mem_univ j)).trans
          hsum0.le)
        (mul_self_nonneg (c j)))
    exact ⟨by simpa using hvan false i, by simpa using hvan true i⟩

private theorem no_path_two_classification {M : Fin 3 → Fin 3 → Prop}
    (hdiag : ∀ i : Fin 3, ¬ M i i)
    (hpath : ∀ i j k : Fin 3, ¬ (M i j ∧ M j k)) :
    (∃ a : Fin 3, ∀ i j : Fin 3, M i j → j = a) ∨
      (∃ c : Fin 3, ∀ i j : Fin 3, M i j → i = c) := by
  classical
  by_contra h; push Not at h
  obtain ⟨h1, h2⟩ := h
  obtain ⟨i₀, j₀, hij₀, _⟩ := h1 0
  obtain ⟨i₁, j₁, hij₁, hne₁⟩ := h1 j₀
  have hi₀j₀ : i₀.1 ≠ j₀.1 := fun heq ↦ hdiag i₀ (Fin.ext heq ▸ hij₀)
  have hi₁j₁ : i₁.1 ≠ j₁.1 := fun heq ↦ hdiag i₁ (Fin.ext heq ▸ hij₁)
  have hj₀i₁ : j₀.1 ≠ i₁.1 := fun heq ↦ hpath i₀ j₀ j₁ ⟨hij₀, Fin.ext heq ▸ hij₁⟩
  have hj₁i₀ : j₁.1 ≠ i₀.1 := fun heq ↦ hpath i₁ j₁ j₀ ⟨hij₁, Fin.ext heq ▸ hij₀⟩
  have hj₁j₀ : j₁.1 ≠ j₀.1 := fun heq ↦ hne₁ (Fin.ext heq)
  have hi_eq : i₀ = i₁ := Fin.ext (by omega)
  subst hi_eq
  obtain ⟨i₂, j₂, hij₂, hi₂_ne⟩ := h2 i₀
  have hi₂i₀ : i₂.1 ≠ i₀.1 := fun heq ↦ hi₂_ne (Fin.ext heq)
  have hj₀i₂ : j₀.1 ≠ i₂.1 := fun heq ↦ hpath i₀ j₀ j₂ ⟨hij₀, Fin.ext heq ▸ hij₂⟩
  have hj₁i₂ : j₁.1 ≠ i₂.1 := fun heq ↦ hpath i₀ j₁ j₂ ⟨hij₁, Fin.ext heq ▸ hij₂⟩
  omega

private def IsShearClass (cls : Fin 3 ⊕ Fin 3) (n : ℕ) : Prop :=
  match cls with
  | Sum.inl a =>
    (∀ z : UnitAddTorus (Fin 3),
      UnitAddTorus.stokesEigenbasisSmoothRep 3 (by norm_num) (2 * Real.pi) n z a = 0) ∧
    (∀ i j : Fin 3, j ≠ a → ∀ z : UnitAddTorus (Fin 3),
      UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi)
        (fun w ↦ UnitAddTorus.stokesEigenbasisSmoothRep 3 (by norm_num) (2 * Real.pi) n w i)
        j z = 0)
  | Sum.inr c =>
    (∀ i : Fin 3, i ≠ c → ∀ z : UnitAddTorus (Fin 3),
      UnitAddTorus.stokesEigenbasisSmoothRep 3 (by norm_num) (2 * Real.pi) n z i = 0) ∧
    (∀ i : Fin 3, ∀ z : UnitAddTorus (Fin 3),
      UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi)
        (fun w ↦ UnitAddTorus.stokesEigenbasisSmoothRep 3 (by norm_num) (2 * Real.pi) n w i)
        c z = 0)

private def axisWave (r : ℕ) (j : Fin 3) : Fin 3 → ℤ :=
  Pi.single j ((2 : ℤ) ^ r)

private def axisCos (r n : ℕ) (i j : Fin 3) : ℝ :=
  2 * UnitAddTorus.torusCosCoeff
    ((UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) n).comp i) (axisWave r j)

private def axisSin (r n : ℕ) (i j : Fin 3) : ℝ :=
  -2 * UnitAddTorus.torusSinCoeff
    ((UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) n).comp i) (axisWave r j)

private theorem axisCos_axisSin_diag (r n : ℕ) (j : Fin 3) :
    axisCos r n j j = 0 ∧ axisSin r n j j = 0 := by
  let e := UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) n
  have hdiv := (UnitAddTorus.isPeriodicDivFree_iff 3 e.1).1
    ((UnitAddTorus.mem_periodicSolenoidalL2Submodule_iff _).1 e.2)
  have h1 := (hdiv.2 (axisWave r j)).1
  have h2 := (hdiv.2 (axisWave r j)).2
  rw [Finset.sum_eq_single j (fun l _ hl ↦ by simp [axisWave, Pi.single_eq_of_ne hl]) (by simp)]
    at h1 h2
  simp only [axisWave, Pi.single_eq_same, ← UnitAddTorus.PeriodicSolenoidalL2.comp_def] at h1 h2
  have hq : (((2 : ℤ) ^ r : ℤ) : ℝ) ≠ 0 := by positivity
  have hc0 := (mul_eq_zero.1 h1).resolve_left hq
  have hs0 := (mul_eq_zero.1 h2).resolve_left hq
  exact ⟨by simp only [axisCos, axisWave]; rw [hc0, mul_zero],
    by simp only [axisSin, axisWave]; rw [hs0, mul_zero]⟩

private theorem stokesEigenbasisSmoothRep_eq_axisPoly_of_four_pow {r n : ℕ}
    (hn : UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) n = (4 : ℝ) ^ r)
    (i : Fin 3) (z : UnitAddTorus (Fin 3)) :
    UnitAddTorus.stokesEigenbasisSmoothRep 3 (by norm_num) (2 * Real.pi) n z i =
      ∑ j : Fin 3, (axisCos r n i j * (UnitAddTorus.mFourier (axisWave r j) z).re +
        axisSin r n i j * (UnitAddTorus.mFourier (axisWave r j) z).im) := by
  let e := UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) n
  have hq_ne : (2 : ℤ) ^ r ≠ 0 := pow_ne_zero r (by norm_num)
  have hkv_ne (j : Fin 3) : axisWave r j ≠ 0 := fun h ↦
    hq_ne (by simpa [axisWave] using congrFun h j)
  let P : UnitAddTorus (Fin 3) → ℝ := fun z ↦
    ∑ j : Fin 3, (axisCos r n i j * (UnitAddTorus.mFourier (axisWave r j) z).re +
      axisSin r n i j * (UnitAddTorus.mFourier (axisWave r j) z).im)
  have hP_cont : Continuous P :=
    continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_const.mul (Complex.continuous_re.comp
        (UnitAddTorus.mFourier (axisWave r j)).continuous)).add
      (continuous_const.mul (Complex.continuous_im.comp
        (UnitAddTorus.mFourier (axisWave r j)).continuous))
  have hP_mem : MemLp P 2 (UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)) :=
    hP_cont.memLp_of_hasCompactSupport (.of_compactSpace _)
  have hP_coeff (m : Fin 3 → ℤ) :
      UnitAddTorus.torusCosCoeff P m = UnitAddTorus.torusCosCoeff (e.comp i) m ∧
      UnitAddTorus.torusSinCoeff P m = UnitAddTorus.torusSinCoeff (e.comp i) m := by
    let f_re (j : Fin 3) : UnitAddTorus (Fin 3) → ℝ :=
      axisCos r n i j • fun z ↦ (UnitAddTorus.mFourier (axisWave r j) z).re
    let f_im (j : Fin 3) : UnitAddTorus (Fin 3) → ℝ :=
      axisSin r n i j • fun z ↦ (UnitAddTorus.mFourier (axisWave r j) z).im
    have hi_re (j : Fin 3) : Integrable (f_re j) :=
      (continuous_const.mul (Complex.continuous_re.comp
        (UnitAddTorus.mFourier (axisWave r j)).continuous)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    have hi_im (j : Fin 3) : Integrable (f_im j) :=
      (continuous_const.mul (Complex.continuous_im.comp
        (UnitAddTorus.mFourier (axisWave r j)).continuous)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    have hterm_c (j : Fin 3) :
        UnitAddTorus.torusCosCoeff (f_re j + f_im j) m =
          if m = axisWave r j ∨ m = -axisWave r j then axisCos r n i j / 2 else 0 := by
      rw [UnitAddTorus.torusCosCoeff_add (hi_re j) (hi_im j)]
      dsimp only [f_re, f_im]
      rw [UnitAddTorus.torusCosCoeff_smul, UnitAddTorus.torusCosCoeff_smul,
        (torusCoeff_mFourier_re_im (hkv_ne j) m).1,
        (torusCoeff_mFourier_re_im (hkv_ne j) m).2.2.1]
      split_ifs <;> ring
    have hterm_s (j : Fin 3) :
        UnitAddTorus.torusSinCoeff (f_re j + f_im j) m =
          if m = axisWave r j then -(axisSin r n i j / 2)
          else if m = -axisWave r j then axisSin r n i j / 2 else 0 := by
      rw [UnitAddTorus.torusSinCoeff_add (hi_re j) (hi_im j)]
      dsimp only [f_re, f_im]
      rw [UnitAddTorus.torusSinCoeff_smul, UnitAddTorus.torusSinCoeff_smul,
        (torusCoeff_mFourier_re_im (hkv_ne j) m).2.1,
        (torusCoeff_mFourier_re_im (hkv_ne j) m).2.2.2]
      split_ifs <;> ring
    have hP_eq : P = (f_re 0 + f_im 0) + (f_re 1 + f_im 1) + (f_re 2 + f_im 2) :=
      funext fun z ↦ by simp [P, f_re, f_im, Fin.sum_univ_three]
    have hsum_c : UnitAddTorus.torusCosCoeff P m =
        ∑ j : Fin 3, if m = axisWave r j ∨ m = -axisWave r j then axisCos r n i j / 2 else 0 := by
      rw [hP_eq,
        UnitAddTorus.torusCosCoeff_add (((hi_re 0).add (hi_im 0)).add ((hi_re 1).add (hi_im 1)))
          ((hi_re 2).add (hi_im 2)),
        UnitAddTorus.torusCosCoeff_add ((hi_re 0).add (hi_im 0)) ((hi_re 1).add (hi_im 1)),
        hterm_c 0, hterm_c 1, hterm_c 2, Fin.sum_univ_three]
    have hsum_s : UnitAddTorus.torusSinCoeff P m =
        ∑ j : Fin 3, if m = axisWave r j then -(axisSin r n i j / 2)
          else if m = -axisWave r j then axisSin r n i j / 2 else 0 := by
      rw [hP_eq,
        UnitAddTorus.torusSinCoeff_add (((hi_re 0).add (hi_im 0)).add ((hi_re 1).add (hi_im 1)))
          ((hi_re 2).add (hi_im 2)),
        UnitAddTorus.torusSinCoeff_add ((hi_re 0).add (hi_im 0)) ((hi_re 1).add (hi_im 1)),
        hterm_s 0, hterm_s 1, hterm_s 2, Fin.sum_univ_three]
    have hkv_freq (j : Fin 3) :
        UnitAddTorus.periodicFreqSq (2 * Real.pi) (axisWave r j) = (4 : ℝ) ^ r := by
      rw [UnitAddTorus.periodicFreqSq_twoPi,
        Finset.sum_eq_single j (fun l _ hl ↦ by simp [axisWave, Pi.single_eq_of_ne hl]) (by simp)]
      simp only [axisWave, Pi.single_eq_same, Int.cast_pow, Int.cast_ofNat]
      rw [← pow_mul, mul_comm r 2, pow_mul]; norm_num
    by_cases hmf : UnitAddTorus.periodicFreqSq (2 * Real.pi) m = (4 : ℝ) ^ r
    · have hmint : (m 0) ^ 2 + (m 1) ^ 2 + (m 2) ^ 2 = (4 : ℤ) ^ r := by
        rw [UnitAddTorus.periodicFreqSq_twoPi, Fin.sum_univ_three] at hmf
        exact_mod_cast hmf
      obtain ⟨j₀, hj₀, hother⟩ := sum_three_sq_eq_four_pow r m hmint
      have hm_eq : m = axisWave r j₀ ∨ m = -axisWave r j₀ := by
        rcases hj₀ with h | h
        · left; ext l; by_cases hl : l = j₀
          · subst hl; simp [axisWave, h]
          · simp [axisWave, Pi.single_eq_of_ne hl, hother l hl]
        · right; ext l; by_cases hl : l = j₀
          · subst hl; simp [axisWave, h]
          · simp [axisWave, Pi.single_eq_of_ne hl, hother l hl]
      have hkv_disj (j : Fin 3) (hj : j ≠ j₀) : m ≠ axisWave r j ∧ m ≠ -axisWave r j := by
        refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
        · have hval := congrFun heq j
          simp only [axisWave, Pi.single_eq_same, hother j hj] at hval
          exact hq_ne hval.symm
        · have hval := congrFun heq j
          simp only [axisWave, Pi.neg_apply, Pi.single_eq_same, hother j hj] at hval
          exact hq_ne (neg_eq_zero.1 hval.symm)
      have hne_neg : axisWave r j₀ ≠ -axisWave r j₀ := fun h ↦ hkv_ne j₀ (funext fun l ↦
        eq_zero_of_neg_eq (by simpa only [Pi.neg_apply] using (congrFun h l).symm))
      rw [hsum_c, hsum_s,
        Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [(hkv_disj j hj).1, (hkv_disj j hj).2])
          (by simp),
        Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [(hkv_disj j hj).1, (hkv_disj j hj).2])
          (by simp)]
      rcases hm_eq with rfl | rfl
      · exact ⟨by simp [axisCos, e], by simp [axisSin, e]; ring⟩
      · exact ⟨by simp [axisCos, e, UnitAddTorus.torusCosCoeff_neg],
          by simp [axisSin, e, hne_neg.symm, UnitAddTorus.torusSinCoeff_neg]; ring⟩
    · have hz := torusCoeff_stokesEigenbasis_eq_zero_of_freq_ne n (hn ▸ hmf) i
      have hkv_ne_m (j : Fin 3) : m ≠ axisWave r j ∧ m ≠ -axisWave r j :=
        ⟨fun h ↦ hmf (h ▸ hkv_freq j),
         fun h ↦ hmf (by rw [h, UnitAddTorus.periodicFreqSq_neg, hkv_freq j])⟩
      rw [hsum_c, hsum_s, hz.1, hz.2]
      exact ⟨Finset.sum_eq_zero fun j _ ↦ by simp [(hkv_ne_m j).1, (hkv_ne_m j).2],
        Finset.sum_eq_zero fun j _ ↦ by simp [(hkv_ne_m j).1, (hkv_ne_m j).2]⟩
  have hL2_eq : e.comp i = hP_mem.toLp P := by
    have haeP := (UnitAddTorus.ae_periodicBoxMeasure_iff Real.two_pi_pos).1 hP_mem.coeFn_toLp
    refine UnitAddTorus.eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun m ↦ ?_) (fun m ↦ ?_)
    · rw [UnitAddTorus.torusCosCoeff_congr_ae haeP, (hP_coeff m).1]
    · rw [UnitAddTorus.torusSinCoeff_congr_ae haeP, (hP_coeff m).2]
  have hae_eq : (fun z ↦ UnitAddTorus.stokesEigenbasisSmoothRep 3 (by norm_num) (2 * Real.pi)
      n z i) =ᵐ[volume] P := by
    have h1 := UnitAddTorus.stokesEigenbasis_comp_ae_eq_smoothRep 3 (by norm_num) (2 * Real.pi) n i
    rw [show (UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) n).comp i =
        hP_mem.toLp P from hL2_eq] at h1
    exact (UnitAddTorus.ae_periodicBoxMeasure_iff Real.two_pi_pos).1
      (h1.symm.trans hP_mem.coeFn_toLp)
  have hW_cont : Continuous (fun z ↦
      UnitAddTorus.stokesEigenbasisSmoothRep 3 (by norm_num) (2 * Real.pi) n z i) :=
    (UnitAddTorus.isSmoothPeriodicTorus_stokesEigenbasisSmoothRep 3 (by norm_num)
      Real.two_pi_pos.ne' n i).continuous Real.two_pi_pos.ne'
  exact congrFun ((hW_cont.ae_eq_iff_eq volume hP_cont).1 hae_eq) z

private theorem scaledTorusPartDeriv_stokesEigenbasisSmoothRep_of_four_pow {r n : ℕ}
    (hn : UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) n = (4 : ℝ) ^ r)
    (i j : Fin 3) (z : UnitAddTorus (Fin 3)) :
    UnitAddTorus.scaledTorusPartDeriv 3 (2 * Real.pi)
        (fun w ↦ UnitAddTorus.stokesEigenbasisSmoothRep 3 (by norm_num) (2 * Real.pi) n w i) j z =
      (2 : ℝ) ^ r * (-axisCos r n i j * (UnitAddTorus.mFourier (axisWave r j) z).im +
        axisSin r n i j * (UnitAddTorus.mFourier (axisWave r j) z).re) := by
  have hfun : (fun w ↦ UnitAddTorus.stokesEigenbasisSmoothRep 3 (by norm_num) (2 * Real.pi) n w i) =
      fun w ↦ ∑ l : Fin 3, (axisCos r n i l * (UnitAddTorus.mFourier (axisWave r l) w).re +
        axisSin r n i l * (UnitAddTorus.mFourier (axisWave r l) w).im) :=
    funext fun w ↦ stokesEigenbasisSmoothRep_eq_axisPoly_of_four_pow hn i w
  rw [hfun]
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have hterm_deriv (l : Fin 3) :
      HasDerivAt (fun s : ℝ ↦
          axisCos r n i l *
              (UnitAddTorus.mFourier (axisWave r l) (z + Pi.single j (s : UnitAddCircle))).re +
            axisSin r n i l *
              (UnitAddTorus.mFourier (axisWave r l) (z + Pi.single j (s : UnitAddCircle))).im)
        ((2 * Real.pi) * (axisWave r l j : ℝ) *
          (-axisCos r n i l * (UnitAddTorus.mFourier (axisWave r l) z).im +
            axisSin r n i l * (UnitAddTorus.mFourier (axisWave r l) z).re)) 0 := by
    have hre := TauCeti.UnitAddTorus.hasDerivAt_torus_single
      ((contDiff_torusLift_mFourier_re (axisWave r l)).of_le (by simp)) j z 0
    have him := TauCeti.UnitAddTorus.hasDerivAt_torus_single
      ((contDiff_torusLift_mFourier_im (axisWave r l)).of_le (by simp)) j z 0
    simp only [QuotientAddGroup.mk_zero, Pi.single_zero, add_zero] at hre him
    have hre_val : TauCeti.UnitAddTorus.torusPartDeriv
        (fun w ↦ (UnitAddTorus.mFourier (axisWave r l) w).re) j z =
        -(2 * Real.pi * (axisWave r l j : ℝ)) * (UnitAddTorus.mFourier (axisWave r l) z).im := by
      have h := (scaledTorusPartDeriv_mFourier_re_im (axisWave r l) j z).1
      rw [UnitAddTorus.scaledTorusPartDeriv_apply] at h; field_simp [hpi] at h ⊢; linarith
    have him_val : TauCeti.UnitAddTorus.torusPartDeriv
        (fun w ↦ (UnitAddTorus.mFourier (axisWave r l) w).im) j z =
        (2 * Real.pi * (axisWave r l j : ℝ)) * (UnitAddTorus.mFourier (axisWave r l) z).re := by
      have h := (scaledTorusPartDeriv_mFourier_re_im (axisWave r l) j z).2
      rw [UnitAddTorus.scaledTorusPartDeriv_apply] at h; field_simp [hpi] at h ⊢; linarith
    rw [hre_val] at hre; rw [him_val] at him
    exact ((hre.const_mul (axisCos r n i l)).add (him.const_mul (axisSin r n i l))).congr_deriv
      (by ring)
  have hsum_d := HasDerivAt.fun_sum (u := Finset.univ) fun l (_ : l ∈ Finset.univ) ↦ hterm_deriv l
  rw [UnitAddTorus.scaledTorusPartDeriv_apply, TauCeti.UnitAddTorus.torusPartDeriv_apply]
  change (2 * Real.pi)⁻¹ * deriv (fun s : ℝ ↦ ∑ l : Fin 3, _) 0 = _
  rw [hsum_d.deriv, Finset.sum_eq_single j
    (fun l _ hl ↦ by simp [axisWave, Pi.single_eq_of_ne hl.symm]) (by simp)]
  simp only [axisWave, Pi.single_eq_same, Int.cast_pow, Int.cast_ofNat]
  field_simp [hpi]

private theorem sum_fin3_eq_of_ne {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (f : Fin 3 → ℝ) : ∑ l : Fin 3, f l = f i + f j + f k := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {i, j, k} := by
    ext l
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have h1 : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h)
    have h2 : i.1 ≠ k.1 := fun h ↦ hik (Fin.ext h)
    have h3 : j.1 ≠ k.1 := fun h ↦ hjk (Fin.ext h)
    by_cases hl1 : l = i
    · exact Or.inl hl1
    · by_cases hl2 : l = j
      · exact Or.inr (Or.inl hl2)
      · right; right
        have ha : l.1 ≠ i.1 := fun h ↦ hl1 (Fin.ext h)
        have hb : l.1 ≠ j.1 := fun h ↦ hl2 (Fin.ext h)
        exact Fin.ext (by omega)
  rw [huniv, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
  ring

private theorem exists_third_fin3 (i j : Fin 3) : ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by
  fin_cases i <;> fin_cases j <;> decide

private theorem axis_self_convection_dichotomy {q : ℝ} (hq : 0 < q) (a b : Fin 3 → Fin 3 → ℝ)
    (hdiag : ∀ i : Fin 3, a i i = 0 ∧ b i i = 0)
    (hself : ∀ (i : Fin 3) (t : Fin 3 → ℝ),
      ∑ j : Fin 3,
        (∑ l : Fin 3, (a j l * Real.cos (2 * Real.pi * q * t l) +
          b j l * Real.sin (2 * Real.pi * q * t l))) *
        (q * (-a i j * Real.sin (2 * Real.pi * q * t j) +
          b i j * Real.cos (2 * Real.pi * q * t j))) = 0) :
    (∃ a₀ : Fin 3, ∀ i j : Fin 3, j ≠ a₀ → a i j = 0 ∧ b i j = 0) ∨
      (∃ c₀ : Fin 3, ∀ i j : Fin 3, i ≠ c₀ → a i j = 0 ∧ b i j = 0) := by
  let h : Fin 3 → Fin 3 → ℝ → ℝ := fun i j t ↦
    a i j * Real.cos (2 * Real.pi * q * t) + b i j * Real.sin (2 * Real.pi * q * t)
  let h' : Fin 3 → Fin 3 → ℝ → ℝ := fun i j t ↦
    q * (-a i j * Real.sin (2 * Real.pi * q * t) + b i j * Real.cos (2 * Real.pi * q * t))
  have h_anti (i j : Fin 3) (t : ℝ) :
      h i j (t + 1 / (2 * q)) = -h i j t ∧ h' i j (t + 1 / (2 * q)) = -h' i j t := by
    have hang : 2 * Real.pi * q * (t + 1 / (2 * q)) = 2 * Real.pi * q * t + Real.pi := by
      field_simp [hq.ne']
    simp only [h, h', hang, Real.cos_add_pi, Real.sin_add_pi]
    exact ⟨by ring, by ring⟩
  have h_eval (i j : Fin 3) :
      h i j 0 = a i j ∧ h i j (1 / (4 * q)) = b i j ∧
      h' i j 0 = q * b i j ∧ h' i j (1 / (4 * q)) = -q * a i j := by
    have hq4 : 2 * Real.pi * q * (1 / (4 * q)) = Real.pi / 2 := by
      field_simp [hq.ne']; ring
    simp only [h, h', mul_zero, Real.cos_zero, Real.sin_zero, hq4, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    exact ⟨by ring, by ring, by ring, by ring⟩
  let M : Fin 3 → Fin 3 → Prop := fun i j ↦ a i j ≠ 0 ∨ b i j ≠ 0
  have hM_diag : ∀ i : Fin 3, ¬ M i i := fun i hM ↦
    hM.elim (fun h1 ↦ h1 (hdiag i).1) (fun h2 ↦ h2 (hdiag i).2)
  have htriple (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ti tj tk : ℝ) :
      (h j i ti + h j k tk) * h' i j tj + (h k i ti + h k j tj) * h' i k tk = 0 := by
    let t : Fin 3 → ℝ := fun l ↦ if l = i then ti else if l = j then tj else tk
    have ht_i : t i = ti := by simp [t]
    have ht_j : t j = tj := by simp [t, hij.symm]
    have ht_k : t k = tk := by simp [t, hik.symm, hjk.symm]
    have heq : ∑ m : Fin 3, (∑ l : Fin 3, h m l (t l)) * h' i m (t m) = 0 := hself i t
    rw [sum_fin3_eq_of_ne hij hik hjk] at heq
    have h0_ii : h' i i (t i) = 0 := by
      dsimp only [h']; rw [(hdiag i).1, (hdiag i).2]; ring
    have h0_jj : h j j (t j) = 0 := by
      dsimp only [h]; rw [(hdiag j).1, (hdiag j).2]; ring
    have h0_kk : h k k (t k) = 0 := by
      dsimp only [h]; rw [(hdiag k).1, (hdiag k).2]; ring
    have hsj : ∑ l : Fin 3, h j l (t l) = h j i ti + h j k tk := by
      rw [sum_fin3_eq_of_ne hij hik hjk, h0_jj, ht_i, ht_k]; ring
    have hsk : ∑ l : Fin 3, h k l (t l) = h k i ti + h k j tj := by
      rw [sum_fin3_eq_of_ne hij hik hjk, h0_kk, ht_i, ht_j]; ring
    rw [h0_ii, mul_zero, zero_add, hsj, hsk, ht_j, ht_k] at heq
    exact heq
  have hzero_pair {u v w x : Fin 3} (hprod : ∀ s t : ℝ, h u v s * h' w x t = 0) :
      ¬ (M w x ∧ M u v) := by
    rintro ⟨hMwx, hMuv⟩
    have h00 := hprod 0 0
    have h01 := hprod 0 (1 / (4 * q))
    have h10 := hprod (1 / (4 * q)) 0
    have h11 := hprod (1 / (4 * q)) (1 / (4 * q))
    rw [(h_eval u v).1, (h_eval w x).2.2.1] at h00
    rw [(h_eval u v).1, (h_eval w x).2.2.2] at h01
    rw [(h_eval u v).2.1, (h_eval w x).2.2.1] at h10
    rw [(h_eval u v).2.1, (h_eval w x).2.2.2] at h11
    rcases hMuv with huv | huv <;> rcases hMwx with hwx | hwx
    · exact mul_ne_zero huv (mul_ne_zero (neg_ne_zero.2 hq.ne') hwx) h01
    · exact mul_ne_zero huv (mul_ne_zero hq.ne' hwx) h00
    · exact mul_ne_zero huv (mul_ne_zero (neg_ne_zero.2 hq.ne') hwx) h11
    · exact mul_ne_zero huv (mul_ne_zero hq.ne' hwx) h10
  have hM_antisym : ∀ i j : Fin 3, ¬ (M i j ∧ M j i) := by
    intro i j hM
    have hij : i ≠ j := fun heq ↦ hM_diag i (heq ▸ hM.1)
    obtain ⟨k, hik, hjk⟩ := exists_third_fin3 i j
    refine hzero_pair (fun ti tj ↦ ?_) hM
    let δ := 1 / (2 * q)
    have e1 := htriple i j k hij hik hjk ti tj 0
    have e2 := htriple i j k hij hik hjk (ti + δ) tj 0
    have e3 := htriple i j k hij hik hjk ti (tj + δ) 0
    have e4 := htriple i j k hij hik hjk (ti + δ) (tj + δ) 0
    dsimp only [δ] at e2 e3 e4
    rw [(h_anti j i ti).1, (h_anti k i ti).1] at e2 e4
    rw [(h_anti i j tj).2, (h_anti k j tj).1] at e3 e4
    linarith
  have hM_path : ∀ i j k : Fin 3, ¬ (M i j ∧ M j k) := by
    intro i j k hM
    by_cases hik : i = k
    · subst hik; exact hM_antisym i j hM
    · have hij : i ≠ j := fun heq ↦ hM_diag i (heq ▸ hM.1)
      have hjk : j ≠ k := fun heq ↦ hM_diag j (heq ▸ hM.2)
      have hkj0 : a k j = 0 ∧ b k j = 0 := by
        have hnot : ¬ M k j := fun hMkj ↦ hM_antisym j k ⟨hM.2, hMkj⟩
        dsimp only [M] at hnot; push Not at hnot; exact hnot
      refine hzero_pair (fun tk tj ↦ ?_) hM
      let δ := 1 / (2 * q)
      have e1 := htriple i j k hij hik hjk 0 tj tk
      have e2 := htriple i j k hij hik hjk (0 + δ) tj tk
      have hhkj : h k j tj = 0 := by dsimp only [h]; rw [hkj0.1, hkj0.2]; ring
      dsimp only [δ] at e2
      rw [(h_anti j i 0).1, (h_anti k i 0).1] at e2
      rw [hhkj] at e1 e2
      linarith
  rcases no_path_two_classification hM_diag hM_path with ⟨a₀, ha₀⟩ | ⟨c₀, hc₀⟩
  · left; refine ⟨a₀, fun i j hja ↦ ?_⟩
    have hnot : ¬ M i j := fun hM ↦ hja (ha₀ i j hM)
    dsimp only [M] at hnot; push Not at hnot; exact hnot
  · right; refine ⟨c₀, fun i j hic ↦ ?_⟩
    have hnot : ¬ M i j := fun hM ↦ hic (hc₀ i j hM)
    dsimp only [M] at hnot; push Not at hnot; exact hnot

private theorem exists_shearClass_of_eigenvalue_four_pow {r n : ℕ}
    (hn : UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) n = (4 : ℝ) ^ r) :
    ∃ cls : Fin 3 ⊕ Fin 3, IsShearClass cls n := by
  have hself : ∀ (i : Fin 3) (t : Fin 3 → ℝ),
      ∑ j : Fin 3,
        (∑ l : Fin 3, (axisCos r n j l * Real.cos (2 * Real.pi * (2 : ℝ) ^ r * t l) +
          axisSin r n j l * Real.sin (2 * Real.pi * (2 : ℝ) ^ r * t l))) *
        ((2 : ℝ) ^ r * (-axisCos r n i j * Real.sin (2 * Real.pi * (2 : ℝ) ^ r * t j) +
          axisSin r n i j * Real.cos (2 * Real.pi * (2 : ℝ) ^ r * t j))) = 0 := by
    intro i t
    let z : UnitAddTorus (Fin 3) := fun l ↦ (t l : UnitAddCircle)
    have hmf (l : Fin 3) :
        (UnitAddTorus.mFourier (axisWave r l) z).re =
          Real.cos (2 * Real.pi * (2 : ℝ) ^ r * t l) ∧
        (UnitAddTorus.mFourier (axisWave r l) z).im =
          Real.sin (2 * Real.pi * (2 : ℝ) ^ r * t l) := by
      have hm := TauCeti.UnitAddTorus.mFourier_coe_apply (axisWave r l) t
      have harg : (∑ m : Fin 3, (axisWave r l m : ℂ) * (t m : ℂ)) =
        (((2 : ℝ) ^ r * t l : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single l (fun m _ hm ↦ by simp [axisWave,
          Pi.single_eq_of_ne hm]) (by simp)]
        simp [axisWave]
      change (UnitAddTorus.mFourier (axisWave r l) (fun m ↦ (t m : UnitAddCircle))).re = _ ∧
        (UnitAddTorus.mFourier (axisWave r l) (fun m ↦ (t m : UnitAddCircle))).im = _
      rw [hm, harg]
      have hexp : cexp (2 * ↑Real.pi * I * ↑((2 : ℝ) ^ r * t l)) =
          cexp (↑(2 * Real.pi * (2 : ℝ) ^ r * t l) * I) := by congr 1; push_cast; ring
      rw [hexp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      exact ⟨rfl, rfl⟩
    have hsc := UnitAddTorus.stokesEigenbasisSmoothRep_self_convection_eq_zero 3 (by norm_num)
      (2 * Real.pi) n z i
    rw [← hsc]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [stokesEigenbasisSmoothRep_eq_axisPoly_of_four_pow hn j z,
      scaledTorusPartDeriv_stokesEigenbasisSmoothRep_of_four_pow hn i j z]
    simp only [(hmf _).1, (hmf _).2]
  rcases axis_self_convection_dichotomy (by positivity : (0 : ℝ) < (2 : ℝ) ^ r)
      (axisCos r n) (axisSin r n) (axisCos_axisSin_diag r n) hself with ⟨a₀, ha₀⟩ | ⟨c₀, hc₀⟩
  · refine ⟨Sum.inl a₀, fun z ↦ ?_, fun i j hja z ↦ ?_⟩
    · rw [stokesEigenbasisSmoothRep_eq_axisPoly_of_four_pow hn a₀ z]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = a₀
      · subst hj; rw [(axisCos_axisSin_diag r n j).1, (axisCos_axisSin_diag r n j).2]; ring
      · rw [(ha₀ a₀ j hj).1, (ha₀ a₀ j hj).2]; ring
    · rw [scaledTorusPartDeriv_stokesEigenbasisSmoothRep_of_four_pow hn i j z,
        (ha₀ i j hja).1, (ha₀ i j hja).2]
      ring
  · refine ⟨Sum.inr c₀, fun i hic z ↦ ?_, fun i z ↦ ?_⟩
    · rw [stokesEigenbasisSmoothRep_eq_axisPoly_of_four_pow hn i z]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [(hc₀ i j hic).1, (hc₀ i j hic).2]; ring
    · rw [scaledTorusPartDeriv_stokesEigenbasisSmoothRep_of_four_pow hn i c₀ z]
      by_cases hi : i = c₀
      · subst hi; rw [(axisCos_axisSin_diag r n i).1, (axisCos_axisSin_diag r n i).2]; ring
      · rw [(hc₀ i c₀ hi).1, (hc₀ i c₀ hi).2]; ring

private theorem stokesConvective_eq_zero_of_same_shearClass {cls : Fin 3 ⊕ Fin 3} {j l : ℕ}
    (hj : IsShearClass cls j) (hl : IsShearClass cls l) (w : V 3) :
    UnitAddTorus.stokesConvective
      (UnitAddTorus.stokesEigenbasisH1 3 (by norm_num) (2 * Real.pi) j)
      (UnitAddTorus.stokesEigenbasisH1 3 (by norm_num) (2 * Real.pi) l) w = 0 := by
  let wj := UnitAddTorus.stokesEigenbasisSmoothRep 3 (by norm_num) (2 * Real.pi) j
  let wl := UnitAddTorus.stokesEigenbasisSmoothRep 3 (by norm_num) (2 * Real.pi) l
  have hrep_j (i : Fin 3) :
      (((UnitAddTorus.stokesEigenbasisH1 3 (by norm_num) (2 * Real.pi) j).comp i).val :
        UnitAddTorus (Fin 3) → ℝ) =ᵐ[UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)]
        fun z ↦ wj z i := by
    rw [← UnitAddTorus.PeriodicSobolev.toL2_apply, ← UnitAddTorus.PeriodicSolenoidalH1.toL2_comp,
      UnitAddTorus.stokesEigenbasisH1_toL2]
    exact UnitAddTorus.stokesEigenbasis_comp_ae_eq_smoothRep 3 (by norm_num) (2 * Real.pi) j i
  have hrep_l (i : Fin 3) :
      (((UnitAddTorus.stokesEigenbasisH1 3 (by norm_num) (2 * Real.pi) l).comp i).val :
        UnitAddTorus (Fin 3) → ℝ) =ᵐ[UnitAddTorus.periodicBoxMeasure 3 (2 * Real.pi)]
        fun z ↦ wl z i := by
    rw [← UnitAddTorus.PeriodicSobolev.toL2_apply, ← UnitAddTorus.PeriodicSolenoidalH1.toL2_comp,
      UnitAddTorus.stokesEigenbasisH1_toL2]
    exact UnitAddTorus.stokesEigenbasis_comp_ae_eq_smoothRep 3 (by norm_num) (2 * Real.pi) l i
  have hcont_l (i : Fin 3) : ContDiff ℝ 1 (TauCeti.UnitAddTorus.torusLift fun z ↦ wl z i) :=
    (UnitAddTorus.isSmoothPeriodicTorus_stokesEigenbasisSmoothRep 3 (by norm_num)
      Real.two_pi_pos.ne' l i).contDiff_one_torusLift Real.two_pi_pos.ne'
  rw [UnitAddTorus.stokesConvective_eq_of_smoothRep hrep_j hcont_l hrep_l
    (fun _ ↦ EventuallyEq.rfl)]
  refine Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ ?_
  dsimp only [wj, wl]
  cases cls with
  | inl a =>
    by_cases hpa : p = a
    · subst hpa; simp_rw [hj.1]; simp
    · simp_rw [hl.2 q p hpa]; simp
  | inr c =>
    by_cases hpc : p = c
    · subst hpc; simp_rw [hl.2 q]; simp
    · simp_rw [hj.1 p hpc]; simp

/-- Existence of multi-mode 3D convectively invariant shear subspaces of arbitrary finite
dimension `K`: there exist a `Finset ℕ` of `K` distinct 3D Stokes eigenmodes and a cutoff `D ≥ 1`
containing `I` such that `IsConvectivelyInvariantModeSet 3 _ I`. -/
theorem exists_invariant_multimode_shear_subspace (K : ℕ) :
    ∃ (I : Finset ℕ) (D : ℕ), I.card = K ∧ 1 ≤ D ∧ I ⊆ Finset.range D ∧
      IsConvectivelyInvariantModeSet 3 (by norm_num) I := by
  classical
  let modeOfPow : ℕ → ℕ := fun r ↦ Classical.choose (exists_stokesEigenvalue_eq_four_pow r)
  have hmode_ev (r : ℕ) :
      UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) (modeOfPow r) = (4 : ℝ) ^ r :=
    Classical.choose_spec (exists_stokesEigenvalue_eq_four_pow r)
  have hmode_inj : Function.Injective modeOfPow := by
    intro r₁ r₂ heq
    have hpow : (4 : ℝ) ^ r₁ = (4 : ℝ) ^ r₂ := by rw [← hmode_ev r₁, ← hmode_ev r₂, heq]
    exact (pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 4)).injective hpow
  let clsOfPow : ℕ → Fin 3 ⊕ Fin 3 := fun r ↦
    Classical.choose (exists_shearClass_of_eigenvalue_four_pow (hmode_ev r))
  have hcls (r : ℕ) : IsShearClass (clsOfPow r) (modeOfPow r) :=
    Classical.choose_spec (exists_shearClass_of_eigenvalue_four_pow (hmode_ev r))
  have hcard_le : Fintype.card (Fin 3 ⊕ Fin 3) * K ≤ Fintype.card (Fin (6 * K)) := by
    simp [Fintype.card_sum, Fintype.card_fin]
  obtain ⟨c, hc⟩ := Fintype.exists_le_card_fiber_of_mul_le_card
    (f := fun r : Fin (6 * K) ↦ clsOfPow r.1) hcard_le
  obtain ⟨F, hF_sub, hF_card⟩ := Finset.exists_subset_card_eq hc
  let I : Finset ℕ := F.image (modeOfPow ∘ Fin.val)
  have hI_card : I.card = K := by
    dsimp only [I]
    rw [Finset.card_image_of_injective F (hmode_inj.comp Fin.val_injective), hF_card]
  let D : ℕ := max 1 (I.sup id + 1)
  have hD1 : 1 ≤ D := le_max_left _ _
  have hID : I ⊆ Finset.range D := fun n hn ↦ by
    rw [Finset.mem_range]
    exact lt_of_le_of_lt (Finset.le_sup (f := id) hn)
      (lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right 1 _))
  have hI_inv : IsConvectivelyInvariantModeSet 3 (by norm_num) I := by
    rw [isConvectivelyInvariantModeSet_def]
    intro j hj l hl k _
    obtain ⟨rj, hrjF, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨rl, hrlF, rfl⟩ := Finset.mem_image.1 hl
    have hcj : clsOfPow rj.1 = c := (Finset.mem_filter.1 (hF_sub hrjF)).2
    have hcl : clsOfPow rl.1 = c := (Finset.mem_filter.1 (hF_sub hrlF)).2
    exact stokesConvective_eq_zero_of_same_shearClass (hcj ▸ hcls rj.1) (hcl ▸ hcls rl.1) _
  exact ⟨I, D, hI_card, hD1, hID, hI_inv⟩

end InvariantShearSubspaces

/-! ### 3. Theorem 2.8 (`thm:ICNS_3D_lowdim`, `lop83.tex:774-780`, repaired) -/

section Theorem28

set_option linter.unusedVariables false

/-- Quantitative `Y`-Lipschitz constant `(1 / √ν) * exp(C₃ R⁴ λ_{D-1} / ν⁴)` for the `D`-mode
3D Galerkin solution operator (`Lemma 3.1`, `lop83.tex:1000`). -/
def galerkin3DLipschitzConst (C₃ ν R : ℝ) (D : ℕ) : ℝ≥0 :=
  ((1 / Real.sqrt ν) *
    Real.exp (C₃ * R ^ 4 *
      UnitAddTorus.stokesEigenvalue 3 (by norm_num) (2 * Real.pi) (D - 1) / ν ^ 4)).toNNReal

/-- Theorem 2.8 (`thm:ICNS_3D_lowdim`, `lop83.tex:774-780`, Galerkin form): there exists a
universal constant `C₃ > 0` such that for any viscosity `ν > 0`, horizon `T > 0`, radius `R > 0`,
accuracy `ε > 0`, cutoff `D ≥ 1`, and Borel probability measure `P` supported on
`closedBall (0 : H 3) R`, the `D`-mode 3D Galerkin solution operator
`Ψ = galerkinSolOp 3 _ _ ν T hT.le D` is Lipschitz with constant
`(1 / √ν) * exp(C₃ R⁴ λ_{D-1} / ν⁴)` and admits an `FNNClass` approximation with `dH ≥ D`,
explicit `dH`-only complexity constants, and double expectation `< ε`. -/
theorem approx_3d_galerkin_lowdim :
    ∃ (C₃ : ℝ), 0 < C₃ ∧
      ∀ {ν T R ε : ℝ} (hν : 0 < ν) (hT : 0 < T) (hR : 0 < R) (hε : 0 < ε) {D : ℕ} (hD : 1 ≤ D)
        {mH : MeasurableSpace (H 3)} [@BorelSpace (H 3) _ mH]
        {P : @Measure (H 3) mH} [@IsProbabilityMeasure (H 3) mH P],
        P (Metric.closedBall (0 : H 3) R)ᶜ = 0 →
        let _ : MeasurableSpace (H 3) := mH
        let Ψ : H 3 → Y 3 T := galerkinSolOp 3 (by norm_num) (by norm_num) ν T hT.le D
        let L_D : ℝ≥0 := galerkin3DLipschitzConst C₃ ν R D
        LipschitzOnWith L_D Ψ (Metric.closedBall (0 : H 3) R) ∧
        ∃ (dH dY N : ℕ), D ≤ dH ∧ 0 < dY ∧ 0 < N ∧
          ∃ (L r : ℕ), ∃ Γ_NN ∈ FNNClass dH dY L r R,
            (L : ℝ) ≤ NeuralNetwork.ANN.lipRateDepthConst dH *
              (Real.log (R * (Real.sqrt dH * L_D + 1) * Real.sqrt dY / (Real.sqrt ε / 2) + 1) +
                1) ∧
            (r : ℝ) ≤ NeuralNetwork.ANN.lipRateParamConst dH *
              (R * (Real.sqrt dH * L_D + 1) * Real.sqrt dY / (Real.sqrt ε / 2) + 1) ^ dH *
              (Real.log (R * (Real.sqrt dH * L_D + 1) * Real.sqrt dY / (Real.sqrt ε / 2) + 1) +
                1) ∧
            ∫ _ : Fin N → H 3, ∫ x : H 3,
                ‖psiNN 3 (by norm_num) T hT dH dY Γ_NN x - Ψ x‖ ^ 2 ∂P
                  ∂(Measure.pi fun _ ↦ P) < ε := by
  obtain ⟨C₃, hC₃, hlip_all⟩ := exists_lipschitzOnWith_galerkinSolOp_three
  refine ⟨C₃, hC₃, fun {ν T R ε} hν hT hR hε {D} hD {mH} _ {P} _ hsupp ↦ ?_⟩
  let _ : MeasurableSpace (H 3) := mH
  have hlip := (hlip_all hν hT.le hR.le hD).1
  obtain ⟨dH, dY, N, hdH, hdY, hN, L, r, Γ_NN, hΓ, hL, hr, herr⟩ :=
    exists_fnn_approx_of_lipschitz (by norm_num) hT hR hsupp hlip hε D
  exact ⟨hlip, dH, dY, N, (le_max_right 1 D).trans hdH, hdY, hN, L, r, Γ_NN, hΓ, hL, hr, herr⟩

/-- Theorem 2.8 (`thm:ICNS_3D_lowdim`, `lop83.tex:774-780`, exact 3D Leray-Hopf form on
convectively invariant subspaces): there exists a universal constant `C₃ > 0` such that whenever
`P` is supported on `closedBall 0 R ∩ span(w_I)` for a convectively invariant mode set
`I ⊆ Finset.range D` (`1 ≤ D`), the `D`-mode Galerkin operator
`Ψ = galerkinSolOp 3 _ _ ν T hT.le D` coincides identically with every higher Galerkin order
`m ≥ D`, maps every `x ∈ span(w_I)` to an exact 3D Leray-Hopf weak solution, and admits an
`FNNClass` approximation with `dH ≥ D`, explicit `dH`-only complexity constants, and double
expectation `< ε`. -/
theorem approx_3d_lerayHopf_invariant :
    ∃ (C₃ : ℝ), 0 < C₃ ∧
      ∀ {ν T R ε : ℝ} (hν : 0 < ν) (hT : 0 < T) (hR : 0 < R) (hε : 0 < ε)
        {I : Finset ℕ} (_ : IsConvectivelyInvariantModeSet 3 (by norm_num) I)
        {D : ℕ} (hD : 1 ≤ D) (_ : I ⊆ Finset.range D)
        {mH : MeasurableSpace (H 3)} [@BorelSpace (H 3) _ mH]
        {P : @Measure (H 3) mH} [@IsProbabilityMeasure (H 3) mH P],
        P (Metric.closedBall (0 : H 3) R ∩
          (Submodule.span ℝ (UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) ''
            (I : Set ℕ)) : Set (H 3)))ᶜ = 0 →
        let _ : MeasurableSpace (H 3) := mH
        let Ψ : H 3 → Y 3 T := galerkinSolOp 3 (by norm_num) (by norm_num) ν T hT.le D
        (∀ x ∈ Submodule.span ℝ (UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) ''
            (I : Set ℕ)),
          IsLerayHopfWeakSol 3 ν T x (galerkinSol 3 (by norm_num) (by norm_num) ν T hT.le D x) ∧
          (Ψ x : ℝ → V 3) =ᵐ[timeMeasure T]
            galerkinSol 3 (by norm_num) (by norm_num) ν T hT.le D x ∧
          ∀ m : ℕ, D ≤ m → ∀ t ∈ Set.Icc 0 T,
            galerkinSol 3 (by norm_num) (by norm_num) ν T hT.le m x t =
              galerkinSol 3 (by norm_num) (by norm_num) ν T hT.le D x t) ∧
        let L_D : ℝ≥0 := galerkin3DLipschitzConst C₃ ν R D
        LipschitzOnWith L_D Ψ (Metric.closedBall (0 : H 3) R) ∧
        ∃ (dH dY N : ℕ), D ≤ dH ∧ 0 < dY ∧ 0 < N ∧
          ∃ (L r : ℕ), ∃ Γ_NN ∈ FNNClass dH dY L r R,
            (L : ℝ) ≤ NeuralNetwork.ANN.lipRateDepthConst dH *
              (Real.log (R * (Real.sqrt dH * L_D + 1) * Real.sqrt dY / (Real.sqrt ε / 2) + 1) +
                1) ∧
            (r : ℝ) ≤ NeuralNetwork.ANN.lipRateParamConst dH *
              (R * (Real.sqrt dH * L_D + 1) * Real.sqrt dY / (Real.sqrt ε / 2) + 1) ^ dH *
              (Real.log (R * (Real.sqrt dH * L_D + 1) * Real.sqrt dY / (Real.sqrt ε / 2) + 1) +
                1) ∧
            ∫ _ : Fin N → H 3, ∫ x : H 3,
                ‖psiNN 3 (by norm_num) T hT dH dY Γ_NN x - Ψ x‖ ^ 2 ∂P
                  ∂(Measure.pi fun _ ↦ P) < ε := by
  obtain ⟨C₃, hC₃, hall⟩ := approx_3d_galerkin_lowdim
  refine ⟨C₃, hC₃, fun {ν T R ε} hν hT hR hε {I} hI {D} hD hID {mH} _ {P} _ hsupp ↦ ?_⟩
  let _ : MeasurableSpace (H 3) := mH
  have hsupp_ball : P (Metric.closedBall (0 : H 3) R)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.2 Set.inter_subset_left) hsupp
  refine ⟨fun x hx ↦ ⟨?_, ?_, fun m hm t ht ↦ ?_⟩,
    hall hν hT hR hε hD hsupp_ball⟩
  · exact isLerayHopfWeakSol_galerkinSol_of_invariantModeSet 3 (by norm_num) (by norm_num)
      hν.le hT.le hI hID hx
  · exact galerkinSolOp_coeFn_ae 3 (by norm_num) (by norm_num) ν T hT.le D x
  · exact galerkinSol_eq_higher_of_invariant 3 (by norm_num) (by norm_num)
      hν.le hT.le hI hID hm hx ht

end Theorem28

/-! ### 4. Theorem 2.9 (`thm:low bound`, `lop83.tex:805-816`, repaired with hidden bias) -/

section Theorem29

set_option linter.unusedVariables false

/-- Theorem 2.9 (`thm:low bound`, `lop83.tex:805-816`, Galerkin form): there exists a universal
constant `C₃ > 0` such that for the `D`-mode 3D Galerkin solution operator
`Ψ = galerkinSolOp 3 _ _ ν T hT.le D` (`1 ≤ D`), there exists a threshold sensor resolution
`m₀ ≥ 1` above which the grid condition `sensorErrConst D R * L_D * trilinearBasisErr D m < ε / 2`
holds, and for every `m` satisfying this grid condition there exists a depth-2 ReLU network
`W₂ σ(W₁ · + b₁) + b₂` approximating `Ψ u₀` to within `ε` uniformly over the full
Assumption 2.4–2.5 ball `a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R`. -/
theorem exists_sensor_approx_3d_galerkin :
    ∃ C₃ > 0,
      ∀ {ν T R ε : ℝ} (hν : 0 < ν) (hT : 0 < T) (hR : 0 < R) (hε : 0 < ε) {D : ℕ} (hD : 1 ≤ D),
        let Ψ : H 3 → Y 3 T := galerkinSolOp 3 (by norm_num) (by norm_num) ν T hT.le D
        let L_D : ℝ≥0 := galerkin3DLipschitzConst C₃ ν R D
        (∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m, m₀ ≤ m →
          sensorErrConst D R * (L_D : ℝ) * trilinearBasisErr D m < ε / 2) ∧
        ∀ m : ℕ, sensorErrConst D R * (L_D : ℝ) * trilinearBasisErr D m < ε / 2 →
          ∃ (dY : ℕ), 0 < dY ∧
            ∃ (k : ℕ), 0 < k ∧ ∃ (W₁ : Matrix (Fin k) (Fin D) ℝ) (b₁ : Fin k → ℝ)
              (W₂ : Matrix (Fin dY) (Fin k) ℝ) (b₂ : EuclideanSpace ℝ (Fin dY)),
              ∀ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R,
                let u₀ : H 3 := decoderH 3 (by norm_num) D a
                ‖Ψ u₀ - decoderY 3 (by norm_num) T hT dY
                  (depth2ReluNet D dY k W₁ b₁ W₂ b₂ (encoderH 3 (by norm_num) D u₀))‖ < ε := by
  obtain ⟨C₃, hC₃, hlip_all⟩ := exists_lipschitzOnWith_galerkinSolOp_three
  refine ⟨C₃, hC₃, fun {ν T R ε} hν hT hR hε {D} hD ↦ ?_⟩
  have hlip := (hlip_all hν hT.le hR.le hD).1
  obtain ⟨m₀, hm₀1, hm₀⟩ :=
    exists_sensor_resolution_and_depth2_approx_of_lipschitz hT hR hlip hε
  refine ⟨⟨m₀, hm₀1, fun m hm ↦ (hm₀ m hm).1⟩, fun m hgrid ↦ ?_⟩
  exact exists_sensor_depth2_approx_of_lipschitz hT hR hlip hε hgrid

/-- Theorem 2.9 (`thm:low bound`, `lop83.tex:805-816`, exact 3D Leray-Hopf form on convectively
invariant mode sets `I ⊆ Finset.range D`): there exists a universal constant `C₃ > 0` certifying
both that every initial field `u₀ = decoderH 3 _ D a` supported on `I` yields an exact 3D
Leray-Hopf weak solution represented by `Ψ u₀` AND the threshold sensor resolution and uniform
`< ε` depth-2 ReLU approximation over the full ball
`a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R`. -/
theorem exists_sensor_approx_3d_lerayHopf_invariant :
    ∃ C₃ > 0,
      ∀ {ν T R ε : ℝ} (hν : 0 < ν) (hT : 0 < T) (hR : 0 < R) (hε : 0 < ε)
        {I : Finset ℕ} (_ : IsConvectivelyInvariantModeSet 3 (by norm_num) I)
        {D : ℕ} (hD : 1 ≤ D) (_ : I ⊆ Finset.range D),
        let Ψ : H 3 → Y 3 T := galerkinSolOp 3 (by norm_num) (by norm_num) ν T hT.le D
        (∀ a : EuclideanSpace ℝ (Fin D), (∀ i : Fin D, i.1 ∉ I → a i = 0) →
          let u₀ : H 3 := decoderH 3 (by norm_num) D a
          IsLerayHopfWeakSol 3 ν T u₀ (galerkinSol 3 (by norm_num) (by norm_num) ν T hT.le D u₀) ∧
            (Ψ u₀ : ℝ → V 3) =ᵐ[timeMeasure T]
              galerkinSol 3 (by norm_num) (by norm_num) ν T hT.le D u₀) ∧
        let L_D : ℝ≥0 := galerkin3DLipschitzConst C₃ ν R D
        (∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ m, m₀ ≤ m →
          sensorErrConst D R * (L_D : ℝ) * trilinearBasisErr D m < ε / 2) ∧
        ∀ m : ℕ, sensorErrConst D R * (L_D : ℝ) * trilinearBasisErr D m < ε / 2 →
          ∃ (dY : ℕ), 0 < dY ∧
            ∃ (k : ℕ), 0 < k ∧ ∃ (W₁ : Matrix (Fin k) (Fin D) ℝ) (b₁ : Fin k → ℝ)
              (W₂ : Matrix (Fin dY) (Fin k) ℝ) (b₂ : EuclideanSpace ℝ (Fin dY)),
              ∀ a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R,
                let u₀ : H 3 := decoderH 3 (by norm_num) D a
                ‖Ψ u₀ - decoderY 3 (by norm_num) T hT dY
                  (depth2ReluNet D dY k W₁ b₁ W₂ b₂ (encoderH 3 (by norm_num) D u₀))‖ < ε := by
  obtain ⟨C₃, hC₃, hall⟩ := exists_sensor_approx_3d_galerkin
  refine ⟨C₃, hC₃, fun {ν T R ε} hν hT hR hε {I} hI {D} hD hID ↦ ⟨fun a ha ↦ ?_,
    hall hν hT hR hε hD⟩⟩
  have hu₀_mem : decoderH 3 (by norm_num) D a ∈
      Submodule.span ℝ (UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) ''
        (I : Set ℕ)) := by
    rw [decoderH_def]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    by_cases hi : i.1 ∈ I
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i.1, Finset.mem_coe.2 hi, rfl⟩)
    · rw [ha i hi, zero_smul]; exact Submodule.zero_mem _
  exact ⟨isLerayHopfWeakSol_galerkinSol_of_invariantModeSet 3 (by norm_num) (by norm_num)
      hν.le hT.le hI hID hu₀_mem,
    galerkinSolOp_coeFn_ae 3 (by norm_num) (by norm_num) ν T hT.le D _⟩

end Theorem29

/-! ### 5. Unconditional Non-Degenerate Joint-Hypothesis Witnesses -/

section NonVacuityWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for `approx_3d_lerayHopf_invariant`:
exhibits concrete parameters `ν = T = R = ε = 1`, a 2-mode convectively invariant 3D shear
subspace (`I.card = 2`, `2 ≤ D`, `I ⊆ Finset.range D`), and a non-Dirac Borel probability measure
`P = (1/2) δ_{u₁} + (1/2) δ_{u₂}` supported on two distinct nonzero elements of
`closedBall 0 1 ∩ span(w_I)` (so `∀ x, P {x} ≠ 1`). -/
theorem nonvacuity_approx_3d_lerayHopf_invariant :
    let _ : MeasurableSpace (H 3) := borel (H 3)
    ∃ (ν T R ε : ℝ) (I : Finset ℕ) (D : ℕ) (P : Measure (H 3)),
      BorelSpace (H 3) ∧
      0 < ν ∧ 0 < T ∧ 0 < R ∧ 0 < ε ∧
      I.card = 2 ∧ 2 ≤ D ∧ I ⊆ Finset.range D ∧
      IsConvectivelyInvariantModeSet 3 (by norm_num) I ∧
      IsProbabilityMeasure P ∧
      (∀ x : H 3, P {x} ≠ 1) ∧
      P (Metric.closedBall (0 : H 3) R ∩
        (Submodule.span ℝ (UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi) ''
          (I : Set ℕ)) : Set (H 3)))ᶜ = 0 := by
  let _ : MeasurableSpace (H 3) := borel (H 3)
  have hBorel : BorelSpace (H 3) := ⟨rfl⟩
  obtain ⟨I, D, hIcard, _, hID, hIinv⟩ := exists_invariant_multimode_shear_subspace 2
  have hD2 : 2 ≤ D := by
    have hle := Finset.card_le_card hID; rw [hIcard, Finset.card_range] at hle; exact hle
  obtain ⟨j₁, j₂, hjne, hIeq⟩ := Finset.card_eq_two.1 hIcard
  let e := UnitAddTorus.stokesEigenbasis 3 (by norm_num) (2 * Real.pi)
  let u₁ : H 3 := e j₁
  let u₂ : H 3 := e j₂
  have horth := e.orthonormal
  have hu₁_norm : ‖u₁‖ = 1 := horth.1 j₁
  have hu₂_norm : ‖u₂‖ = 1 := horth.1 j₂
  have hu_ne : u₁ ≠ u₂ := fun h ↦ by
    have h0 : ⟪u₁, u₂⟫_ℝ = 0 := horth.2 hjne
    rw [h, real_inner_self_eq_norm_sq, hu₂_norm] at h0; norm_num at h0
  let S : Set (H 3) := Metric.closedBall (0 : H 3) 1 ∩
    (Submodule.span ℝ (e '' (I : Set ℕ)) : Set (H 3))
  have hu₁_mem : u₁ ∈ S :=
    ⟨by rw [mem_closedBall, dist_zero_right, hu₁_norm],
     Submodule.subset_span ⟨j₁, Finset.mem_coe.2 (by rw [hIeq]; simp), rfl⟩⟩
  have hu₂_mem : u₂ ∈ S :=
    ⟨by rw [mem_closedBall, dist_zero_right, hu₂_norm],
     Submodule.subset_span ⟨j₂, Finset.mem_coe.2 (by rw [hIeq]; simp), rfl⟩⟩
  let P : Measure (H 3) := (1 / 2 : ℝ≥0∞) • Measure.dirac u₁ + (1 / 2 : ℝ≥0∞) • Measure.dirac u₂
  have hP_prob : IsProbabilityMeasure P := by
    refine ⟨?_⟩
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (Set.mem_univ _), mul_one]
    exact ENNReal.add_halves 1
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ 1 := fun heq ↦ by
    have hbad := congrArg ENNReal.toReal heq; norm_num at hbad
  have hP_nonDirac : ∀ x : H 3, P {x} ≠ 1 := by
    intro x
    have hmeas : MeasurableSet ({x} : Set (H 3)) := measurableSet_singleton x
    simp only [P, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hmeas]
    by_cases h1 : u₁ = x
    · have h2 : u₂ ≠ x := fun h ↦ hu_ne (h1.trans h.symm)
      rw [Set.indicator_of_mem (Set.mem_singleton_iff.2 h1),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 h2),
        Pi.one_apply, mul_one, mul_zero, add_zero]
      exact hhalf_ne
    · by_cases h2 : u₂ = x
      · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 h1),
          Set.indicator_of_mem (Set.mem_singleton_iff.2 h2),
          Pi.one_apply, mul_zero, mul_one, zero_add]
        exact hhalf_ne
      · rw [Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 h1),
          Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 h2),
          mul_zero, add_zero]
        exact zero_ne_one
  have hS_meas : MeasurableSet Sᶜ := by
    have hcl : IsClosed (Submodule.span ℝ (e '' (I : Set ℕ)) : Set (H 3)) := by
      have : FiniteDimensional ℝ (Submodule.span ℝ (e '' (I : Set ℕ))) :=
        FiniteDimensional.span_of_finite ℝ ((Finset.finite_toSet I).image e)
      exact Submodule.isClosed_of_finiteDimensional _
    exact (isClosed_closedBall.inter hcl).measurableSet.compl
  have hP_supp : P Sᶜ = 0 := by
    have h1 : Measure.dirac u₁ Sᶜ = 0 := by
      rw [Measure.dirac_apply' _ hS_meas, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hu₁_mem)]
    have h2 : Measure.dirac u₂ Sᶜ = 0 := by
      rw [Measure.dirac_apply' _ hS_meas, Set.indicator_of_notMem (Set.notMem_compl_iff.2 hu₂_mem)]
    simp [P, h1, h2]
  exact ⟨1, 1, 1, 1, I, D, P, hBorel, one_pos, one_pos, one_pos, one_pos, hIcard, hD2, hID, hIinv,
    hP_prob, hP_nonDirac, hP_supp⟩

/-- Unconditional non-degenerate joint-hypothesis witness for
`exists_sensor_approx_3d_lerayHopf_invariant`: exhibits concrete parameters `ν = T = R = ε = 1`,
a 2-mode convectively invariant 3D shear subspace (`I.card = 2`, `2 ≤ D`, `I ⊆ Finset.range D`),
and an explicit nonzero coefficient vector `a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1`
supported on `I` whose decoded initial field `decoderH 3 _ D a` is nonzero. -/
theorem nonvacuity_sensor_approx_3d_lerayHopf_invariant :
    ∃ (ν T R ε : ℝ) (I : Finset ℕ) (D : ℕ) (a : EuclideanSpace ℝ (Fin D)),
      0 < ν ∧ 0 < T ∧ 0 < R ∧ 0 < ε ∧
      I.card = 2 ∧ 2 ≤ D ∧ I ⊆ Finset.range D ∧
      IsConvectivelyInvariantModeSet 3 (by norm_num) I ∧
      a ≠ 0 ∧
      a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R ∧
      (∀ i : Fin D, i.1 ∉ I → a i = 0) ∧
      decoderH 3 (by norm_num) D a ≠ 0 := by
  obtain ⟨I, D, hIcard, _, hID, hIinv⟩ := exists_invariant_multimode_shear_subspace 2
  have hD2 : 2 ≤ D := by
    have hle := Finset.card_le_card hID; rw [hIcard, Finset.card_range] at hle; exact hle
  obtain ⟨j₁, j₂, _, hIeq⟩ := Finset.card_eq_two.1 hIcard
  have hj₁I : j₁ ∈ I := by rw [hIeq]; simp
  have hj₁D : j₁ < D := Finset.mem_range.1 (hID hj₁I)
  let idx : Fin D := ⟨j₁, hj₁D⟩
  let a : EuclideanSpace ℝ (Fin D) :=
    WithLp.toLp 2 fun i : Fin D ↦ if i = idx then (1 : ℝ) else 0
  have ha_apply (i : Fin D) : a i = if i = idx then (1 : ℝ) else 0 := rfl
  have ha_ne : a ≠ 0 := fun h ↦ by
    have hidx := congrArg (fun v : EuclideanSpace ℝ (Fin D) ↦ v idx) h
    rw [ha_apply, ite_eq_left_iff.mpr (fun hne ↦ absurd rfl hne), PiLp.zero_apply] at hidx
    exact one_ne_zero hidx
  have ha_ball : a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) 1 := by
    rw [mem_closedBall, dist_zero_right]
    have hsq : ‖a‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have hterm : ∀ i : Fin D, ‖a i‖ ^ 2 = if i = idx then (1 : ℝ) else 0 := fun i ↦ by
        rw [ha_apply]; split_ifs <;> simp
      simp_rw [hterm]
      simp
    nlinarith [norm_nonneg a]
  have ha_supp : ∀ i : Fin D, i.1 ∉ I → a i = 0 := fun i hi ↦ by
    have hne : i ≠ idx := fun h ↦ hi (by rw [h]; exact hj₁I)
    rw [ha_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  have hdec_ne : decoderH 3 (by norm_num) D a ≠ 0 := fun h ↦ by
    have hnorm := norm_decoderH 3 (by norm_num) D a
    rw [h, norm_zero] at hnorm
    exact ha_ne (norm_eq_zero.1 hnorm.symm)
  exact ⟨1, 1, 1, 1, I, D, a, one_pos, one_pos, one_pos, one_pos, hIcard, hD2, hID, hIinv,
    ha_ne, ha_ball, ha_supp, hdec_ne⟩

end NonVacuityWitnesses

end Papers.arxiv_2306_10685
