module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Arya, Bharath K. Sriperumbudur,
   "Kernel $ε$-Greedy for Multi-Armed Bandits with Covariates", arXiv:2306.17329,
   https://arxiv.org/abs/2306.17329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2306_17329.FiltrationVariance

/-!
# Finite-Dimensional RKHS Estimation Error Bounds and Consistency Comparison

Finite-dimensional RKHS estimation bounds for online IPWKR (Sections 4, 7.2 of Arya and
Sriperumbudur, *Kernel $\epsilon$-Greedy for Multi-Armed Bandits with Covariates*), proved from
`IsEpsGreedyMABCFiltration` under standard Lean axioms (`theorem2_finite_rkhs_estimation_high_prob`,
`coercivityEstError`, `integral_sq_coercivityEstError_le`,
`integral_rpow_coercivityEstError_le_jensen`, `integral_rpow_coercivityEstError_le_tail`,
`counterexample_theorem2_unconditional_expectation`, `remark1*`).

Source correspondence: Theorem 2, Section 7.2,
Remark 1. Formalization note: eq. (10) integrates over
$\theta > 0$ without constraint (9) for $\|B_{i,t}\| \le 1/2$; on `EuclideanSpace ℝ (Fin 1)`
($\kappa = 1/p$, $\Sigma = I$), $\hat{\Sigma}_{i,t}$ degenerates with probability $(1-p)^t$.
-/

public section

open Filter Topology TopologicalSpace MeasureTheory ContinuousLinearMap InnerProductSpace Set
open scoped InnerProductSpace RealInnerProductSpace InnerProduct

namespace Papers.arxiv_2306_17329

section DeterministicFiniteBound

/-- Variance constant $\tilde{C}_0 = \sqrt{(L - 1) d \sigma^2 / \eta}$. -/
noncomputable def finiteEstConstZero (L d : ℕ) (σSq η : ℝ) : ℝ :=
  Real.sqrt (((L : ℝ) - 1) * (d : ℝ) * σSq / η)
theorem finiteEstConstZero_def (L d : ℕ) (σSq η : ℝ) : finiteEstConstZero L d σSq η =
    Real.sqrt (((L : ℝ) - 1) * (d : ℝ) * σSq / η) := by rfl
theorem finiteEstConstZero_nonneg (L d : ℕ) (σSq η : ℝ) :
    0 ≤ finiteEstConstZero L d σSq η := Real.sqrt_nonneg _
/-- Arm-specific bias constant $\tilde{C}_i = \|f_i\|_{\mathcal{H}} / \eta$. -/
noncomputable def finiteEstConstArm {H : Type*} [NormedAddCommGroup H] (f : H) (η : ℝ) : ℝ :=
  ‖f‖ / η
theorem finiteEstConstArm_def {H : Type*} [NormedAddCommGroup H] (f : H) (η : ℝ) :
    finiteEstConstArm f η = ‖f‖ / η := by rfl
theorem finiteEstConstArm_nonneg {H : Type*} [NormedAddCommGroup H] (f : H) {η : ℝ}
    (hη : 0 ≤ η) : 0 ≤ finiteEstConstArm f η := div_nonneg (norm_nonneg f) hη
/-- Regularization schedule $\lambda_{i,t} = [t^{-2} \sum_{s=1}^t \epsilon_s^{-1}]^{1/2}$. -/
noncomputable def regParamFinite {t : ℕ} (ε : Fin t → ℝ) : ℝ :=
  ((1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε s) ^ (1 / 2 : ℝ)
theorem regParamFinite_def {t : ℕ} (ε : Fin t → ℝ) : regParamFinite ε =
    ((1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε s) ^ (1 / 2 : ℝ) := by rfl
theorem regParamFinite_eq_sqrt {t : ℕ} (ε : Fin t → ℝ) : regParamFinite ε =
    Real.sqrt ((1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε s) := by
  rw [regParamFinite_def, Real.sqrt_eq_rpow]
theorem regParamFinite_nonneg {t : ℕ} (ε : Fin t → ℝ) : 0 ≤ regParamFinite ε := by
  rw [regParamFinite_eq_sqrt]; exact Real.sqrt_nonneg _
theorem regParamFinite_pos {t : ℕ} (ht : 0 < t) {ε : Fin t → ℝ} (hε : ∀ s : Fin t, 0 < ε s) :
    0 < regParamFinite ε := by
  rw [regParamFinite_eq_sqrt]; have : Nonempty (Fin t) := Fin.pos_iff_nonempty.mp ht
  exact Real.sqrt_pos.mpr (mul_pos (by positivity)
    (Finset.sum_pos (fun s _ ↦ one_div_pos.mpr (hε s)) Finset.univ_nonempty))
theorem regParamFinite_sq {t : ℕ} {ε : Fin t → ℝ} (hε : ∀ s : Fin t, 0 ≤ ε s) :
    (regParamFinite ε) ^ 2 = (1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε s := by
  rw [regParamFinite_eq_sqrt]; exact Real.sq_sqrt (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun s _ ↦ one_div_nonneg.mpr (hε s)))
private theorem sqrt_div_div_sqrt_eq (a δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    Real.sqrt (a / δ) / Real.sqrt η = Real.sqrt (a / η) / Real.sqrt δ := by
  by_cases ha : 0 ≤ a
  · rw [Real.sqrt_div ha, Real.sqrt_div ha, div_div, div_div, mul_comm (Real.sqrt δ)]
  · push Not at ha; rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ha.le hδ.le),
      Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ha.le hη.le), zero_div, zero_div]
/-- **Deterministic combining inequality** on $\{\mathcal{S}_1^2 \le 2\}$ and the whitened noise
event for $0 < \delta \le 1$. -/
theorem norm_ipwkrEstimator_sub_le_four_div_sqrt_delta {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {L d t : ℕ}
    (X_cov : Fin t → X) {w : Fin t → ℝ} (hw : ∀ s : Fin t, 0 ≤ w s) (Y e : Fin t → ℝ)
    {SigmaCov : H →L[ℝ] H} {σSq η δ : ℝ} (hSigma : HasMinEigenvalue SigmaCov η)
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) {ε : Fin t → ℝ} (hlam : 0 < regParamFinite ε) (f : H)
    (hY : ∀ s : Fin t, w s * Y s = w s * (f (X_cov s) + e s))
    (hS1 : (estScaleFactor (empiricalCovOp H X_cov w) SigmaCov (regParamFinite ε)) ^ 2 ≤ 2)
    (hNoise : ‖resolventSqrt SigmaCov (regParamFinite ε) (ipwNoiseVec H X_cov w e)‖ ≤
      Real.sqrt (((L : ℝ) - 1) * (d : ℝ) * σSq / δ) * regParamFinite ε) :
    ‖ipwkrEstimator H X_cov w Y (regParamFinite ε) - f‖ ≤ (4 / Real.sqrt δ) *
      max (finiteEstConstZero L d σSq η) (finiteEstConstArm f η) * regParamFinite ε := by
  set lam := regParamFinite ε; set C0 := finiteEstConstZero L d σSq η
  set Ci := finiteEstConstArm f η; have hη := hSigma.eta_pos; have hδs := Real.sqrt_pos.mpr hδ_pos
  have h1δ : 1 ≤ 1 / Real.sqrt δ := (le_div_iff₀ hδs).mpr (by simpa using Real.sqrt_le_sqrt hδ_le)
  have hEst : ‖ipwkrEstimator H X_cov w Y lam - f‖ ≤ 2 * (C0 / Real.sqrt δ + Ci) * lam := by
    calc ‖ipwkrEstimator H X_cov w Y lam - f‖
        ≤ estScaleFactor (empiricalCovOp H X_cov w) SigmaCov lam ^ 2 *
            estResidualNorm SigmaCov lam f (ipwNoiseVec H X_cov w e) / Real.sqrt η :=
          norm_ipwkrEstimator_sub_le_div_sqrt_eta H X_cov hw Y e hSigma hlam f hY
      _ ≤ 2 * estResidualNorm SigmaCov lam f (ipwNoiseVec H X_cov w e) / Real.sqrt η :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hS1 (estResidualNorm_nonneg _ _ _ _)) (Real.sqrt_nonneg η)
      _ ≤ 2 * (Real.sqrt (((L : ℝ) - 1) * (d : ℝ) * σSq / δ) * lam +
            (lam / Real.sqrt η) * ‖f‖) / Real.sqrt η :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            ((hSigma.estResidualNorm_le hlam.le f _).trans (add_le_add hNoise le_rfl))
            zero_le_two) (Real.sqrt_nonneg η)
      _ = 2 * (C0 / Real.sqrt δ + Ci) * lam := by
          rw [show 2 * (Real.sqrt (((L : ℝ) - 1) * (d : ℝ) * σSq / δ) * lam +
                (lam / Real.sqrt η) * ‖f‖) / Real.sqrt η =
              2 * (Real.sqrt (((L : ℝ) - 1) * (d : ℝ) * σSq / δ) / Real.sqrt η +
                (‖f‖ / Real.sqrt η) / Real.sqrt η) * lam by ring,
            sqrt_div_div_sqrt_eq _ δ η hδ_pos hη, div_div, Real.mul_self_sqrt hη.le]; rfl
  exact (hEst.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
    (div_le_div_of_nonneg_right (le_max_left C0 Ci) hδs.le)
    (((le_mul_of_one_le_right (finiteEstConstArm_nonneg f hη.le) h1δ).trans_eq
        (mul_one_div _ _)).trans
      (div_le_div_of_nonneg_right (le_max_right C0 Ci) hδs.le))) zero_le_two) hlam.le)).trans_eq
    (by ring)
end DeterministicFiniteBound

section TailAndJensenAbstract
private theorem tail_eq_on_Ioi {M ζ θ : ℝ} (hM : 0 < M) (hθ : M < θ) :
    min 1 (M ^ 2 / θ ^ 2) * ((1 + ζ) * θ ^ ζ) = ((1 + ζ) * M ^ 2) * θ ^ (ζ - 2) := by
  have hθ0 := hM.trans hθ
  rw [min_eq_right ((div_le_one (sq_pos_of_pos hθ0)).mpr (pow_le_pow_left₀ hM.le hθ.le 2)),
    ← Real.rpow_two θ, div_eq_mul_inv, ← Real.rpow_neg hθ0.le]
  linear_combination ((1 + ζ) * M ^ 2) *
    (by rw [← Real.rpow_add hθ0, sub_eq_add_neg] : θ ^ ζ * θ ^ (-(2 : ℝ)) = θ ^ (ζ - 2))
/-- Integrability of $\theta \mapsto \min(1, M^2 / \theta^2) (1 + \zeta) \theta^\zeta$ on
$(0, \infty)$ for $M > 0$ and $0 \le \zeta < 1$. -/
theorem integrableOn_tail_min_one_div_sq {M ζ : ℝ} (hM : 0 < M) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    IntegrableOn (fun θ : ℝ ↦ min 1 (M ^ 2 / θ ^ 2) * ((1 + ζ) * θ ^ ζ)) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi hM.le]
  have hc : ContinuousOn (fun θ : ℝ ↦ (1 + ζ) * θ ^ ζ) (Icc 0 M) :=
    continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hζ0)
  have hIoi : IntegrableOn (fun θ : ℝ ↦ ((1 + ζ) * M ^ 2) * θ ^ (ζ - 2)) (Ioi M) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : ζ - 2 < -1) hM).const_mul _
  exact ((hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun (fun θ hθ ↦ by
    rw [min_eq_left ((one_le_div (sq_pos_of_pos hθ.1)).mpr (pow_le_pow_left₀ hθ.1.le hθ.2 2)),
      one_mul]) measurableSet_Ioc).union
    (hIoi.congr_fun (fun θ hθ ↦ (tail_eq_on_Ioi hM hθ).symm) measurableSet_Ioi)
/-- **Exact tail-integral evaluation:** $\int_0^\infty \min(1, M^2 / \theta^2)(1+\zeta)
\theta^\zeta \, d\theta = \frac{2}{1 - \zeta} M^{1+\zeta}$ for $M > 0, 0 \le \zeta < 1$. -/
theorem integral_tail_min_one_div_sq_eq {M ζ : ℝ} (hM : 0 < M) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    (∫ θ : ℝ in Ioi 0, min 1 (M ^ 2 / θ ^ 2) * ((1 + ζ) * θ ^ ζ)) =
      (2 / (1 - ζ)) * M ^ (1 + ζ) := by
  have hint := integrableOn_tail_min_one_div_sq hM hζ0 hζ1
  rw [← Ioc_union_Ioi_eq_Ioi hM.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hM.le))]
  have hIoc : (∫ θ : ℝ in Ioc 0 M, min 1 (M ^ 2 / θ ^ 2) * ((1 + ζ) * θ ^ ζ)) = M ^ (1 + ζ) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun θ (hθ : θ ∈ Ioc 0 M) ↦ by
        rw [min_eq_left ((one_le_div (sq_pos_of_pos hθ.1)).mpr (pow_le_pow_left₀ hθ.1.le hθ.2 2)),
          one_mul]), ← intervalIntegral.integral_of_le hM.le, intervalIntegral.integral_const_mul,
      integral_rpow (Or.inl (by linarith : -1 < ζ)), Real.zero_rpow (by linarith), sub_zero,
      add_comm ζ 1, mul_div_cancel₀ _ (by linarith)]
  have hIoi : (∫ θ : ℝ in Ioi M, min 1 (M ^ 2 / θ ^ 2) * ((1 + ζ) * θ ^ ζ)) =
      ((1 + ζ) / (1 - ζ)) * M ^ (1 + ζ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun θ hθ ↦ tail_eq_on_Ioi hM hθ),
      MeasureTheory.integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : ζ - 2 < -1) hM,
      show ζ - 2 + 1 = -(1 - ζ) by ring, neg_div_neg_eq, ← Real.rpow_two M,
      show (1 + ζ) * M ^ (2 : ℝ) * (M ^ (-(1 - ζ)) / (1 - ζ)) =
        ((1 + ζ) / (1 - ζ)) * (M ^ (2 : ℝ) * M ^ (-(1 - ζ))) by ring,
      ← Real.rpow_add hM]; ring_nf
  have h1ζ : 1 - ζ ≠ 0 := by linarith
  rw [hIoc, hIoi]; field_simp; ring
/-- Constant $B(\tilde{C}_0, \tilde{C}_i, \zeta) =
\frac{2}{1 - \zeta} (4 \max\{\tilde{C}_0, \tilde{C}_i\})^{1 + \zeta}$. -/
noncomputable def finiteExpectationConstB (C0tilde Citilde ζ : ℝ) : ℝ :=
  (2 / (1 - ζ)) * (4 * max C0tilde Citilde) ^ (1 + ζ)
theorem finiteExpectationConstB_def (C0tilde Citilde ζ : ℝ) : finiteExpectationConstB C0tilde
    Citilde ζ = (2 / (1 - ζ)) * (4 * max C0tilde Citilde) ^ (1 + ζ) := by rfl
private theorem regParamFinite_rpow_eq {t : ℕ} {ε : Fin t → ℝ} (hlam : 0 < regParamFinite ε)
    (p : ℝ) : (regParamFinite ε) ^ p = ((1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε s) ^ (p / 2) := by
  have hs : 0 ≤ (1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε s := by
    by_contra hn; push Not at hn
    exact hlam.ne' (by rw [regParamFinite_eq_sqrt, Real.sqrt_eq_zero_of_nonpos hn.le])
  rw [regParamFinite_def, ← Real.rpow_mul hs]; congr 1; ring
/-- **Tail-integral $L^{1+\zeta}$ bound** from a truncated polynomial tail bound. -/
theorem theorem2_finite_rkhs_estimation_expectation_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {t : ℕ} {C0tilde Citilde ζ : ℝ}
    {ε : Fin t → ℝ} (hC : 0 < max C0tilde Citilde) (hlam : 0 < regParamFinite ε)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (Z : Ω → ℝ)
    (htail_int : IntegrableOn (fun θ : ℝ ↦ μ.real {ω | θ < Z ω} * ((1 + ζ) * θ ^ ζ)) (Ioi 0))
    (htail : ∀ θ : ℝ, 0 < θ → μ.real {ω | θ < Z ω} ≤
        min 1 ((4 * max C0tilde Citilde * regParamFinite ε) ^ 2 / θ ^ 2)) :
    (∫ θ : ℝ in Ioi 0, μ.real {ω | θ < Z ω} * ((1 + ζ) * θ ^ ζ)) ≤
      finiteExpectationConstB C0tilde Citilde ζ *
        ((1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε s) ^ ((1 + ζ) / 2) := by
  set M := 4 * max C0tilde Citilde * regParamFinite ε; have hM : 0 < M := by positivity
  refine (setIntegral_mono_on htail_int (integrableOn_tail_min_one_div_sq hM hζ0 hζ1)
    measurableSet_Ioi fun θ (hθ : 0 < θ) ↦ mul_le_mul_of_nonneg_right (htail θ hθ)
      (mul_nonneg (by linarith) (Real.rpow_nonneg hθ.le ζ))).trans_eq ?_
  rw [integral_tail_min_one_div_sq_eq hM hζ0 hζ1]; dsimp [M, finiteExpectationConstB]
  rw [Real.mul_rpow (by positivity) hlam.le, regParamFinite_rpow_eq hlam (1 + ζ), mul_assoc]
/-- **Jensen / weighted AM-GM $L^{1+\zeta}$ bound** ($0 \le \zeta \le 1$) from a second-moment
bound $\mathbb{E}[Z^2] \le (4 \max\{\tilde{C}_0, \tilde{C}_i\} \lambda_{i,t})^2$. -/
theorem theorem2_finite_rkhs_estimation_expectation_jensen
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {t : ℕ} {C0tilde Citilde ζ : ℝ} {ε : Fin t → ℝ}
    (hC : 0 < max C0tilde Citilde) (hlam : 0 < regParamFinite ε) (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1)
    (Z : Ω → ℝ) (hZ_nonneg : ∀ ω, 0 ≤ Z ω) (hZ_pow_int : Integrable (fun ω ↦ (Z ω) ^ (1 + ζ)) μ)
    (hZ_sq_int : Integrable (fun ω ↦ (Z ω) ^ 2) μ)
    (hZ_sq : (∫ ω, (Z ω) ^ 2 ∂μ) ≤ (4 * max C0tilde Citilde * regParamFinite ε) ^ 2) :
    (∫ ω, (Z ω) ^ (1 + ζ) ∂μ) ≤ (4 * max C0tilde Citilde) ^ (1 + ζ) *
        ((1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε s) ^ ((1 + ζ) / 2) := by
  set M := 4 * max C0tilde Citilde * regParamFinite ε; have hM : 0 < M := by positivity
  set p := (1 + ζ) / 2; have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hMp : (1 / M ^ 2) * M ^ (1 + ζ) = M ^ (ζ - 1) := by
    rw [one_div, ← Real.rpow_two M, ← Real.rpow_neg hM.le, ← Real.rpow_add hM]; congr 1; ring
  have hM2 : M ^ (ζ - 1) * M ^ 2 = M ^ (1 + ζ) := by
    rw [← Real.rpow_two M, ← Real.rpow_add hM]; congr 1; ring
  have hpoint : ∀ ω : Ω,
      (Z ω) ^ (1 + ζ) ≤ (1 - p) * M ^ (1 + ζ) + p * M ^ (ζ - 1) * (Z ω) ^ 2 := fun ω ↦ by
    have ham := Real.geom_mean_le_arith_mean2_weighted (by dsimp [p]; linarith) hp0 zero_le_one
      (sq_nonneg (Z ω / M)) (sub_add_cancel 1 p)
    have hpow : ((Z ω / M) ^ 2) ^ p = (Z ω) ^ (1 + ζ) / M ^ (1 + ζ) := by
      rw [← Real.rpow_two (Z ω / M), ← Real.rpow_mul (div_nonneg (hZ_nonneg ω) hM.le),
        show (2 : ℝ) * p = 1 + ζ by dsimp [p]; ring, Real.div_rpow (hZ_nonneg ω) hM.le]
    rw [Real.one_rpow, one_mul, mul_one, hpow] at ham
    have hm := mul_le_mul_of_nonneg_right ham (Real.rpow_nonneg hM.le (1 + ζ))
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hM (1 + ζ)).ne'] at hm
    exact hm.trans_eq (by linear_combination (p * (Z ω) ^ 2) * hMp)
  have hm_int : Integrable (fun ω ↦ (1 - p) * M ^ (1 + ζ) + p * M ^ (ζ - 1) * (Z ω) ^ 2) μ :=
    (integrable_const _).add (hZ_sq_int.const_mul _)
  have hint_le : (∫ ω, (Z ω) ^ (1 + ζ) ∂μ) ≤ M ^ (1 + ζ) := by
    refine (integral_mono hZ_pow_int hm_int hpoint).trans ?_
    rw [integral_add (integrable_const _) (hZ_sq_int.const_mul _), MeasureTheory.integral_const,
      probReal_univ, one_smul, MeasureTheory.integral_const_mul]
    exact (add_le_add_right (mul_le_mul_of_nonneg_left hZ_sq (mul_nonneg hp0
      (Real.rpow_nonneg hM.le (ζ - 1)))) _).trans_eq (by linear_combination p * hM2)
  dsimp [M] at hint_le
  rwa [Real.mul_rpow (by positivity) hlam.le, regParamFinite_rpow_eq hlam (1 + ζ)] at hint_le
end TailAndJensenAbstract

section CoercivityDef
variable {Ω X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ] {L T : ℕ}
/-- Coercivity-event estimation error
$\|\hat{f}_{i,t}(\omega) - f_i\|_{\mathcal{H}} \cdot I\{\|B_{i,t}(\omega)\| \le 1/2\}$. -/
noncomputable def coercivityEstError {t : ℕ} (ht_le : t ≤ T) (X_cov : Fin T → Ω → X)
    (A aHat : Fin T → Ω → Fin L) (ε : Fin T → ℝ) (e : Fin T → Ω → ℝ) (SigmaCov : H →L[ℝ] H)
    (fVec : Fin L → H) (i : Fin L) (ω : Ω) : ℝ :=
  if ‖covDeviationOp (empiricalCovOp H (fun s ↦ X_cov (Fin.castLE ht_le s) ω) (fun s ↦
      ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s)) (A (Fin.castLE ht_le s) ω))
        (aHat (Fin.castLE ht_le s) ω) i)) SigmaCov (regParamFinite (prefixFin ht_le ε))‖ ≤ 1 / 2
  then ‖ipwkrEstimator H (fun s ↦ X_cov (Fin.castLE ht_le s) ω) (fun s ↦ ipwWeight
      (epsGreedyPropensity L (ε (Fin.castLE ht_le s)) (A (Fin.castLE ht_le s) ω))
        (aHat (Fin.castLE ht_le s) ω) i) (fun s ↦ banditReward fVec (X_cov (Fin.castLE ht_le s) ω)
      (aHat (Fin.castLE ht_le s) ω) (e (Fin.castLE ht_le s) ω))
      (regParamFinite (prefixFin ht_le ε)) - fVec i‖ else 0
theorem coercivityEstError_def {t : ℕ} (ht_le : t ≤ T) (X_cov : Fin T → Ω → X)
    (A aHat : Fin T → Ω → Fin L) (ε : Fin T → ℝ) (e : Fin T → Ω → ℝ) (SigmaCov : H →L[ℝ] H)
    (fVec : Fin L → H) (i : Fin L) (ω : Ω) : coercivityEstError ht_le X_cov A aHat ε e SigmaCov
      fVec i ω = if ‖covDeviationOp (empiricalCovOp H (fun s ↦ X_cov (Fin.castLE ht_le s) ω)
        (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
          (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i)) SigmaCov
        (regParamFinite (prefixFin ht_le ε))‖ ≤ 1 / 2 then ‖ipwkrEstimator H (fun s ↦
          X_cov (Fin.castLE ht_le s) ω) (fun s ↦ ipwWeight (epsGreedyPropensity L
            (ε (Fin.castLE ht_le s)) (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i)
          (fun s ↦ banditReward fVec (X_cov (Fin.castLE ht_le s) ω) (aHat (Fin.castLE ht_le s) ω)
            (e (Fin.castLE ht_le s) ω)) (regParamFinite (prefixFin ht_le ε)) - fVec i‖
      else 0 := by rfl
theorem coercivityEstError_nonneg {t : ℕ} (ht_le : t ≤ T) (X_cov : Fin T → Ω → X)
    (A aHat : Fin T → Ω → Fin L) (ε : Fin T → ℝ) (e : Fin T → Ω → ℝ) (SigmaCov : H →L[ℝ] H)
    (fVec : Fin L → H) (i : Fin L) (ω : Ω) :
    0 ≤ coercivityEstError ht_le X_cov A aHat ε e SigmaCov fVec i ω := by
  rw [coercivityEstError_def]; split_ifs <;> positivity
end CoercivityDef

section FiltrationBounds
variable {Ω X H : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {L T : ℕ} {μ : Measure Ω}
  {ℱ : Filtration (Fin (T + 1)) m₀} {X_cov : Fin T → Ω → X} {A aHat : Fin T → Ω → Fin L}
  {ε : Fin T → ℝ} {e : Fin T → Ω → ℝ} {SigmaCov : H →L[ℝ] H} {σSq : ℝ}
private abbrev pX {t : ℕ} (ht : t ≤ T) (X_cov : Fin T → Ω → X) (ω : Ω) : Fin t → X :=
  fun s ↦ X_cov (Fin.castLE ht s) ω
private noncomputable abbrev pW {t : ℕ} (ht : t ≤ T) (A aHat : Fin T → Ω → Fin L)
    (ε : Fin T → ℝ) (i : Fin L) (ω : Ω) : Fin t → ℝ := fun s ↦
  ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht s)) (A (Fin.castLE ht s) ω))
    (aHat (Fin.castLE ht s) ω) i
private noncomputable abbrev pY {t : ℕ} (ht : t ≤ T) (X_cov : Fin T → Ω → X)
    (aHat : Fin T → Ω → Fin L) (e : Fin T → Ω → ℝ) (fVec : Fin L → H) (ω : Ω) : Fin t → ℝ :=
  fun s ↦ banditReward fVec (X_cov (Fin.castLE ht s) ω) (aHat (Fin.castLE ht s) ω)
    (e (Fin.castLE ht s) ω)
private noncomputable abbrev pN {t : ℕ} (ht : t ≤ T) (X_cov : Fin T → Ω → X)
    (A aHat : Fin T → Ω → Fin L) (ε : Fin T → ℝ) (e : Fin T → Ω → ℝ) (SigmaCov : H →L[ℝ] H)
    (lam : ℝ) (i : Fin L) (ω : Ω) : H := resolventSqrt SigmaCov lam
  (ipwNoiseVec H (pX ht X_cov ω) (pW ht A aHat ε i ω) (fun s ↦ e (Fin.castLE ht s) ω))
private noncomputable abbrev pB {t : ℕ} (ht : t ≤ T) (X_cov : Fin T → Ω → X)
    (A aHat : Fin T → Ω → Fin L) (ε : Fin T → ℝ) (SigmaCov : H →L[ℝ] H) (lam : ℝ) (i : Fin L)
    (ω : Ω) : H →L[ℝ] H :=
  covDeviationOp (empiricalCovOp H (pX ht X_cov ω) (pW ht A aHat ε i ω)) SigmaCov lam
private noncomputable abbrev pAvg {t : ℕ} (ht : t ≤ T) (ε : Fin T → ℝ) : ℝ :=
  (1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε (Fin.castLE ht s)
private theorem regParamFinite_prefixFin_pos
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq) {t : ℕ}
    (ht : 0 < t) (ht_le : t ≤ T) : 0 < regParamFinite (prefixFin ht_le ε) :=
  regParamFinite_pos ht fun _ ↦ by rw [prefixFin_apply]; exact hFilt.eps_pos _
private theorem regParamFinite_prefixFin_sq
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq) {t : ℕ}
    (ht_le : t ≤ T) : (regParamFinite (prefixFin ht_le ε)) ^ 2 = pAvg ht_le ε := by
  rw [regParamFinite_sq fun _ ↦ by rw [prefixFin_apply]; exact (hFilt.eps_pos _).le]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by rw [prefixFin_apply]
private theorem pAvg_nonneg (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {t : ℕ} (ht_le : t ≤ T) : 0 ≤ pAvg ht_le ε :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ one_div_nonneg.mpr (hFilt.eps_pos _).le)
private theorem sum_sub_one_div_eq {t : ℕ} (ht_le : t ≤ T) (L : ℕ) (ε : Fin T → ℝ) :
    ∑ s : Fin t, ((L : ℝ) - 1) / ε (Fin.castLE ht_le s) =
      ((L : ℝ) - 1) * ∑ s : Fin t, 1 / ε (Fin.castLE ht_le s) := by
  simp_rw [div_eq_mul_one_div ((L : ℝ) - 1), ← Finset.mul_sum]
private theorem stronglyMeasurable_ipwkrEstimator_direct [SeparableSpace H]
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq) (fVec : Fin L → H)
    (i : Fin L) {t : ℕ} (ht_le : t ≤ T) {lam : ℝ} (hlam : 0 < lam) : StronglyMeasurable[m₀]
    (fun ω ↦ ipwkrEstimator H (pX ht_le X_cov ω) (pW ht_le A aHat ε i ω)
      (pY ht_le X_cov aHat e fVec ω) lam) := by
  simpa only [prefixFin_apply] using (hFilt.base.stronglyMeasurable_ipwkrEstimator_prefix ht_le i
    (fun s ω ↦ banditReward fVec (X_cov s ω) (aHat s ω) (e s ω))
    (fun s ↦ hFilt.base.measurable_banditReward fVec s) hlam).mono (ℱ.le _)
private theorem integrable_sq_norm_resolventSqrt_ipwNoiseVec_direct [SeparableSpace H]
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) {t : ℕ} (ht_le : t ≤ T) (i : Fin L) (lam : ℝ) :
    Integrable (fun ω ↦ ‖pN ht_le X_cov A aHat ε e SigmaCov lam i ω‖ ^ 2) μ := by
  simpa only [prefixFin_apply] using
    hFilt.integrable_sq_norm_resolventSqrt_ipwNoiseVec hκ ht_le i lam
private theorem measureReal_gt_le_of_integral_sq_le [IsFiniteMeasure μ] {g : Ω → ℝ}
    (hg_int : Integrable (fun ω ↦ (g ω) ^ 2) μ) {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 < δ)
    (hvar : (∫ ω, (g ω) ^ 2 ∂μ) ≤ δ * M ^ 2) : μ.real {ω | M < g ω} ≤ δ := by
  rcases eq_or_lt_of_le hM with rfl | hM_pos
  · have hae0 := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun ω ↦ sq_nonneg (g ω))
      hg_int).mp (le_antisymm (by simpa using hvar) (integral_nonneg fun ω ↦ sq_nonneg (g ω)))
    have hnull : μ {ω | 0 < g ω} = 0 :=
      measure_mono_null (fun ω (hω : 0 < g ω) ↦ pow_ne_zero 2 hω.ne') (ae_iff.mp hae0)
    simp only [Measure.real, hnull, ENNReal.toReal_zero, hδ.le]
  · exact (measureReal_gt_le_integral_sq_div hg_int hM_pos).trans
      ((div_le_iff₀ (sq_pos_of_pos hM_pos)).mpr hvar)
private theorem integral_sq_norm_resolventSqrt_ipwNoiseVec_le_finrank [FiniteDimensional ℝ H]
    [IsProbabilityMeasure μ] (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ lam : ℝ} (hκ : IsBoundedRKHS H κ) (hSigma : 0 ≤ SigmaCov) {t : ℕ} (ht : 0 < t)
    (ht_le : t ≤ T) (i : Fin L) (hlam : 0 < lam) :
    (∫ ω, ‖pN ht_le X_cov A aHat ε e SigmaCov lam i ω‖ ^ 2 ∂μ) ≤
      ((L : ℝ) - 1) * (Module.finrank ℝ H : ℝ) * σSq * pAvg ht_le ε := by
  have hvar := hFilt.integral_sq_norm_resolventSqrt_ipwNoiseVec_le hSigma
    (summable_singularValue_of_finiteDimensional SigmaCov) hκ ht ht_le i hlam
  simp only [prefixFin_apply, sum_sub_one_div_eq] at hvar
  have hσ := hFilt.base.sigmaSq_nonneg (ht.trans_le ht_le)
  have hL1 : 0 ≤ (L : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ L by exact_mod_cast hFilt.two_le_arms]
  rw [show (σSq / (t : ℝ) ^ 2) * (((L : ℝ) - 1) * ∑ s : Fin t, 1 / ε (Fin.castLE ht_le s)) =
      ((L : ℝ) - 1) * σSq * pAvg ht_le ε by ring] at hvar
  exact (hvar.trans (mul_le_mul_of_nonneg_left (effectiveDimOne_le_finrank SigmaCov hlam)
    (mul_nonneg (mul_nonneg hL1 hσ) (pAvg_nonneg hFilt ht_le)))).trans_eq (by ring)
/-- **Tail form of Theorem 2** proved directly from
`IsEpsGreedyMABCFiltration` with zero callbacks. -/
theorem theorem2_finite_rkhs_estimation_high_prob_tail [FiniteDimensional ℝ H]
    [IsProbabilityMeasure μ] (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ η δ : ℝ} (hκ : IsBoundedRKHS H κ) (hSigma : HasMinEigenvalue SigmaCov η)
    (fVec : Fin L → H) (i : Fin L) {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T) (hδ : 0 < δ)
    (hConstraint : (1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε (Fin.castLE ht_le s) ≤
      δ * η / (4 * ((L : ℝ) - 1) * (Module.finrank ℝ H : ℝ) * κ)) : μ.real {ω | (4 / Real.sqrt δ)
      * max (finiteEstConstZero L (Module.finrank ℝ H) σSq η) (finiteEstConstArm (fVec i) η) *
      regParamFinite (prefixFin ht_le ε) < ‖ipwkrEstimator H (fun s ↦ X_cov (Fin.castLE ht_le s) ω)
        (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
          (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i)
        (fun s ↦ banditReward fVec (X_cov (Fin.castLE ht_le s) ω) (aHat (Fin.castLE ht_le s) ω)
          (e (Fin.castLE ht_le s) ω)) (regParamFinite (prefixFin ht_le ε)) - fVec i‖} ≤ 2 * δ := by
  set d := Module.finrank ℝ H; set lam := regParamFinite (prefixFin ht_le ε)
  set bound :=
    (4 / Real.sqrt δ) * max (finiteEstConstZero L d σSq η) (finiteEstConstArm (fVec i) η) * lam
  by_cases hδ1 : 1 < δ
  · exact (measureReal_mono (Set.subset_univ _)).trans (by rw [probReal_univ]; linarith)
  · push Not at hδ1; by_cases hd0 : d = 0
    · have : Subsingleton H := Module.finrank_zero_iff.mp hd0
      refine (measureReal_mono (s₂ := ∅) fun ω hω ↦ ?_).trans
        (by rw [measureReal_empty]; positivity)
      change bound < ‖_ - fVec i‖ at hω; rw [Subsingleton.elim (_ - fVec i) 0, norm_zero] at hω
      exact not_lt_of_ge (mul_nonneg (mul_nonneg (by positivity) ((finiteEstConstZero_nonneg L d σSq
        η).trans (le_max_left _ _))) (regParamFinite_nonneg _)) hω
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)
      have hlam_pos := regParamFinite_prefixFin_pos hFilt ht ht_le
      have hL1_pos : 0 < (L : ℝ) - 1 := by
        linarith [show (2 : ℝ) ≤ L by exact_mod_cast hFilt.two_le_arms]
      have hη_pos := hSigma.eta_pos; have hκ_pos := hκ.kappa_pos
      have hsum_nn := pAvg_nonneg hFilt ht_le
      have hCov_int : Integrable (fun ω ↦ ‖pB ht_le X_cov A aHat ε SigmaCov lam i ω‖ ^ 2) μ := by
        simpa only [prefixFin_apply] using hFilt.integrable_sq_norm_covDeviationOp hκ ht_le i lam
      have hCov_bound :
          (∫ ω, ‖pB ht_le X_cov A aHat ε SigmaCov lam i ω‖ ^ 2 ∂μ) ≤ δ * (1 / 2 : ℝ) ^ 2 := by
        have hvar := hFilt.integral_sq_norm_covDeviationOp_le hSigma.SigmaCov_nonneg
          (summable_singularValue_of_finiteDimensional SigmaCov) hκ ht ht_le i hlam_pos
        simp only [prefixFin_apply, sum_sub_one_div_eq] at hvar
        rw [mul_left_comm (1 / (t : ℝ) ^ 2)] at hvar
        have h1 : ((L : ℝ) - 1) * pAvg ht_le ε * effectiveDimOne SigmaCov lam *
            (‖resolventOp SigmaCov lam‖ * κ) ≤ ((L : ℝ) - 1) * d * κ / η * pAvg ht_le ε :=
          (mul_le_mul (mul_le_mul_of_nonneg_left (effectiveDimOne_le_finrank SigmaCov hlam_pos)
            (mul_nonneg hL1_pos.le hsum_nn)) (mul_le_mul_of_nonneg_right
            (hSigma.norm_resolventOp_le hlam_pos.le) hκ.kappa_nonneg)
            (by positivity) (by positivity)).trans_eq (by ring)
        refine (hvar.trans h1).trans
          ((mul_le_mul_of_nonneg_left hConstraint (by positivity)).trans_eq ?_)
        field_simp [hL1_pos.ne', hd_pos.ne', hκ_pos.ne', hη_pos.ne']; ring
      set M_noise := Real.sqrt (((L : ℝ) - 1) * d * σSq / δ) * lam
      have hNoise_bound :
          (∫ ω, ‖pN ht_le X_cov A aHat ε e SigmaCov lam i ω‖ ^ 2 ∂μ) ≤ δ * M_noise ^ 2 := by
        have hσ := hFilt.base.sigmaSq_nonneg (ht.trans_le ht_le)
        rw [show δ * M_noise ^ 2 = ((L : ℝ) - 1) * d * σSq * pAvg ht_le ε by
          dsimp [M_noise]
          rw [mul_pow, Real.sq_sqrt (by positivity), regParamFinite_prefixFin_sq hFilt ht_le]
          field_simp [hδ.ne']]
        exact integral_sq_norm_resolventSqrt_ipwNoiseVec_le_finrank
          hFilt hκ hSigma.SigmaCov_nonneg ht ht_le i hlam_pos
      refine (measureReal_mono (s₂ := {ω | (1 / 2 : ℝ) <
          ‖pB ht_le X_cov A aHat ε SigmaCov lam i ω‖} ∪
          {ω | M_noise < ‖pN ht_le X_cov A aHat ε e SigmaCov lam i ω‖}) fun ω hω ↦ ?_).trans
        ((measureReal_union_le _ _).trans ((add_le_add
          (measureReal_gt_le_of_integral_sq_le hCov_int (by norm_num) hδ hCov_bound)
          (measureReal_gt_le_of_integral_sq_le
            (integrable_sq_norm_resolventSqrt_ipwNoiseVec_direct hFilt hκ ht_le i lam)
            (mul_nonneg (Real.sqrt_nonneg _) hlam_pos.le) hδ hNoise_bound)).trans_eq
          (two_mul δ).symm))
      change bound < ‖ipwkrEstimator H _ _ _ lam - fVec i‖ at hω; by_contra hnot
      rw [Set.mem_union, not_or] at hnot
      exact not_le_of_gt hω (norm_ipwkrEstimator_sub_le_four_div_sqrt_delta (H := H)
        (pX ht_le X_cov ω) (fun s ↦ hFilt.base.ipwWeight_nonneg _ i ω) (pY ht_le X_cov aHat e
        fVec ω) (fun s ↦ e (Fin.castLE ht_le s) ω) hSigma hδ hδ1 hlam_pos (fVec i)
        (fun s ↦ ipwWeight_mul_banditReward_eq (H := H) _ fVec _ _ i _)
        (estScaleFactor_sq_le_two_of_norm_le_half (empiricalCovOp_nonneg H _ fun s ↦
          hFilt.base.ipwWeight_nonneg _ i ω) hSigma.SigmaCov_nonneg hlam_pos (not_lt.mp hnot.1))
        (not_lt.mp hnot.2))
/-- **High-probability finite-dimensional RKHS estimation error bound (Theorem 2, Part 1)**
proved directly from `IsEpsGreedyMABCFiltration` with zero callbacks. -/
theorem theorem2_finite_rkhs_estimation_high_prob [FiniteDimensional ℝ H]
    [IsProbabilityMeasure μ] (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ η δ : ℝ} (hκ : IsBoundedRKHS H κ) (hSigma : HasMinEigenvalue SigmaCov η)
    (fVec : Fin L → H) (i : Fin L) {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T) (hδ : 0 < δ)
    (hConstraint : (1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε (Fin.castLE ht_le s) ≤
      δ * η / (4 * ((L : ℝ) - 1) * (Module.finrank ℝ H : ℝ) * κ)) : 1 - 2 * δ ≤ μ.real
      {ω | ‖ipwkrEstimator H (fun s ↦ X_cov (Fin.castLE ht_le s) ω) (fun s ↦ ipwWeight
        (epsGreedyPropensity L (ε (Fin.castLE ht_le s)) (A (Fin.castLE ht_le s) ω))
        (aHat (Fin.castLE ht_le s) ω) i) (fun s ↦ banditReward fVec (X_cov (Fin.castLE ht_le s) ω)
        (aHat (Fin.castLE ht_le s) ω) (e (Fin.castLE ht_le s) ω))
        (regParamFinite (prefixFin ht_le ε)) - fVec i‖ ≤ (4 / Real.sqrt δ) *
          max (finiteEstConstZero L (Module.finrank ℝ H) σSq η) (finiteEstConstArm (fVec i) η) *
          regParamFinite (prefixFin ht_le ε)} := by
  have htail := theorem2_finite_rkhs_estimation_high_prob_tail
    hFilt hκ hSigma fVec i ht ht_le hδ hConstraint
  set fHat : Ω → ℝ := fun ω ↦ ‖ipwkrEstimator H (pX ht_le X_cov ω) (pW ht_le A aHat ε i ω)
    (pY ht_le X_cov aHat e fVec ω) (regParamFinite (prefixFin ht_le ε)) - fVec i‖
  set B : ℝ := (4 / Real.sqrt δ) *
    max (finiteEstConstZero L (Module.finrank ℝ H) σSq η) (finiteEstConstArm (fVec i) η) *
    regParamFinite (prefixFin ht_le ε)
  have hm : MeasurableSet {ω | fHat ω ≤ B} := ((stronglyMeasurable_ipwkrEstimator_direct hFilt
    fVec i ht_le (regParamFinite_prefixFin_pos hFilt ht ht_le)).sub
    stronglyMeasurable_const).norm.measurable measurableSet_Iic
  have hc : {ω | B < fHat ω} = {ω | fHat ω ≤ B}ᶜ := by
    ext ω; change B < fHat ω ↔ ¬ fHat ω ≤ B; exact not_le.symm
  change μ.real {ω | B < fHat ω} ≤ 2 * δ at htail; change 1 - 2 * δ ≤ μ.real {ω | fHat ω ≤ B}
  rw [hc, measureReal_compl hm, probReal_univ] at htail; linarith
theorem stronglyMeasurable_coercivityEstError [SeparableSpace H]
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    (fVec : Fin L → H) (i : Fin L) {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T) :
    StronglyMeasurable[m₀] (coercivityEstError ht_le X_cov A aHat ε e SigmaCov fVec i) := by
  have hB : StronglyMeasurable[m₀] (pB ht_le X_cov A aHat ε SigmaCov
      (regParamFinite (prefixFin ht_le ε)) i) := by
    simpa only [prefixFin_apply] using (hFilt.base.stronglyMeasurable_covDeviationOp_prefix
      ht_le i (regParamFinite (prefixFin ht_le ε))).mono (ℱ.le _)
  rw [funext (coercivityEstError_def ht_le X_cov A aHat ε e SigmaCov fVec i)]
  exact (Measurable.ite (hB.norm.measurable measurableSet_Iic)
    ((stronglyMeasurable_ipwkrEstimator_direct hFilt fVec i ht_le
      (regParamFinite_prefixFin_pos hFilt ht ht_le)).sub
      stronglyMeasurable_const).norm.measurable measurable_const).stronglyMeasurable
private theorem coercivityEstError_sq_le_noise_add_bias
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {η : ℝ} (hSigma : HasMinEigenvalue SigmaCov η) (fVec : Fin L → H) (i : Fin L)
    {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T) (ω : Ω) :
    let lam := regParamFinite (prefixFin ht_le ε)
    (coercivityEstError ht_le X_cov A aHat ε e SigmaCov fVec i ω) ^ 2 ≤ (8 / η) *
      ‖pN ht_le X_cov A aHat ε e SigmaCov lam i ω‖ ^ 2 + 8 * (finiteEstConstArm (fVec i) η) ^ 2
        * lam ^ 2 := by
  intro lam; have hη := hSigma.eta_pos; have hlam := regParamFinite_prefixFin_pos hFilt ht ht_le
  have hlin : coercivityEstError ht_le X_cov A aHat ε e SigmaCov fVec i ω ≤ (2 / Real.sqrt η) *
      ‖pN ht_le X_cov A aHat ε e SigmaCov lam i ω‖ + 2 * finiteEstConstArm (fVec i) η * lam := by
    rw [coercivityEstError_def]; split_ifs with hB
    · refine ((norm_ipwkrEstimator_sub_le_div_sqrt_eta H (pX ht_le X_cov ω)
        (fun s ↦ hFilt.base.ipwWeight_nonneg _ i ω) (pY ht_le X_cov aHat e fVec ω)
        (fun s ↦ e (Fin.castLE ht_le s) ω) hSigma hlam (fVec i)
        (fun s ↦ ipwWeight_mul_banditReward_eq (H := H) _ fVec _ _ i _)).trans
        (div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_right
          (estScaleFactor_sq_le_two_of_norm_le_half (empiricalCovOp_nonneg H _ fun s ↦
            hFilt.base.ipwWeight_nonneg _ i ω) hSigma.SigmaCov_nonneg hlam hB)
          (estResidualNorm_nonneg _ _ _ _)).trans (mul_le_mul_of_nonneg_left
          (hSigma.estResidualNorm_le hlam.le (fVec i) _) (by norm_num)))
          (Real.sqrt_nonneg η))).trans_eq ?_
      rw [finiteEstConstArm_def]; field_simp [(Real.sqrt_pos.mpr hη).ne']
      linear_combination (lam * ‖fVec i‖) * (Real.mul_self_sqrt hη.le).symm
    · exact add_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (by norm_num) (finiteEstConstArm_nonneg _ hη.le)) hlam.le)
  have hsq : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
    nlinarith [sq_nonneg (a - b)]
  refine ((pow_le_pow_left₀ (coercivityEstError_nonneg _ _ _ _ _ _ _ _ _ _) hlin 2).trans
    (hsq _ _)).trans_eq ?_
  simp only [mul_pow, div_pow, Real.sq_sqrt hη.le]; ring
theorem integrable_sq_coercivityEstError [SeparableSpace H] [IsProbabilityMeasure μ]
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ η : ℝ} (hκ : IsBoundedRKHS H κ) (hSigma : HasMinEigenvalue SigmaCov η)
    (fVec : Fin L → H) (i : Fin L) {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T) :
    Integrable (fun ω ↦ (coercivityEstError ht_le X_cov A aHat ε e SigmaCov fVec i ω) ^ 2) μ := by
  set lam := regParamFinite (prefixFin ht_le ε)
  refine (((integrable_sq_norm_resolventSqrt_ipwNoiseVec_direct hFilt hκ ht_le i lam).const_mul
    (8 / η)).add (integrable_const (8 * (finiteEstConstArm (fVec i) η) ^ 2 * lam ^ 2))).mono'
      ((stronglyMeasurable_coercivityEstError hFilt fVec i ht ht_le).pow 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le
        (coercivityEstError_sq_le_noise_add_bias hFilt hSigma fVec i ht ht_le ω))
/-- **Direct $L^2$ second-moment bound on the coercivity-event estimation error** from
`IsEpsGreedyMABCFiltration` (with zero callbacks). -/
theorem integral_sq_coercivityEstError_le [FiniteDimensional ℝ H] [IsProbabilityMeasure μ]
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ η : ℝ} (hκ : IsBoundedRKHS H κ) (hSigma : HasMinEigenvalue SigmaCov η)
    (fVec : Fin L → H) (i : Fin L) {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T) :
    (∫ ω, (coercivityEstError ht_le X_cov A aHat ε e SigmaCov fVec i ω) ^ 2 ∂μ) ≤
      (4 * max (finiteEstConstZero L (Module.finrank ℝ H) σSq η)
          (finiteEstConstArm (fVec i) η) * regParamFinite (prefixFin ht_le ε)) ^ 2 := by
  set d := Module.finrank ℝ H; set lam := regParamFinite (prefixFin ht_le ε)
  set C0 := finiteEstConstZero L d σSq η; set Ci := finiteEstConstArm (fVec i) η
  have hη := hSigma.eta_pos; have hlam := regParamFinite_prefixFin_pos hFilt ht ht_le
  have hL1 : 0 ≤ (L : ℝ) - 1 := by
    linarith [show (2 : ℝ) ≤ L by exact_mod_cast hFilt.two_le_arms]
  have hσ := hFilt.base.sigmaSq_nonneg (ht.trans_le ht_le)
  have hNoise_int := integrable_sq_norm_resolventSqrt_ipwNoiseVec_direct hFilt hκ ht_le i lam
  have hNoise_term : (8 / η) * (∫ ω, ‖pN ht_le X_cov A aHat ε e SigmaCov lam i ω‖ ^ 2 ∂μ) ≤
      8 * C0 ^ 2 * lam ^ 2 :=
    (mul_le_mul_of_nonneg_left (integral_sq_norm_resolventSqrt_ipwNoiseVec_le_finrank hFilt hκ
      hSigma.SigmaCov_nonneg ht ht_le i hlam) (by positivity : 0 ≤ 8 / η)).trans_eq (by
        rw [show C0 ^ 2 = ((L : ℝ) - 1) * d * σSq / η by
          dsimp [C0]
          rw [finiteEstConstZero_def, Real.sq_sqrt (by positivity)],
          regParamFinite_prefixFin_sq hFilt ht_le]; ring)
  have h2 : (∫ ω, ((8 / η) * ‖pN ht_le X_cov A aHat ε e SigmaCov lam i ω‖ ^ 2 +
        8 * Ci ^ 2 * lam ^ 2) ∂μ) = (8 / η) * (∫ ω, ‖pN ht_le X_cov A aHat ε e SigmaCov lam i
          ω‖ ^ 2 ∂μ) + 8 * Ci ^ 2 * lam ^ 2 := by
    rw [integral_add (hNoise_int.const_mul _) (integrable_const _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const, probReal_univ, one_smul]
  have hInt_le := ((integral_mono (integrable_sq_coercivityEstError hFilt hκ hSigma fVec i ht ht_le)
    ((hNoise_int.const_mul _).add (integrable_const _)) fun ω ↦
      coercivityEstError_sq_le_noise_add_bias hFilt hSigma fVec i ht ht_le ω).trans_eq h2).trans
    (add_le_add_left hNoise_term _)
  have hC0_le := pow_le_pow_left₀ (finiteEstConstZero_nonneg L d σSq η) (le_max_left C0 Ci) 2
  have hCi_le := pow_le_pow_left₀ (finiteEstConstArm_nonneg (fVec i) hη.le) (le_max_right C0 Ci) 2
  exact (hInt_le.trans (by gcongr : 8 * C0 ^ 2 * lam ^ 2 + 8 * Ci ^ 2 * lam ^ 2 ≤
    8 * (max C0 Ci) ^ 2 * lam ^ 2 + 8 * (max C0 Ci) ^ 2 * lam ^ 2)).trans_eq (by ring)
theorem integrable_rpow_coercivityEstError [SeparableSpace H] [IsProbabilityMeasure μ]
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ η ζ : ℝ} (hκ : IsBoundedRKHS H κ) (hSigma : HasMinEigenvalue SigmaCov η)
    (fVec : Fin L → H) (i : Fin L) {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) : Integrable (fun ω ↦
      (coercivityEstError ht_le X_cov A aHat ε e SigmaCov fVec i ω) ^ (1 + ζ)) μ := by
  refine ((integrable_const 1).add (integrable_sq_coercivityEstError hFilt hκ hSigma fVec i ht
    ht_le)).mono' ((stronglyMeasurable_coercivityEstError hFilt fVec i ht
      ht_le).measurable.pow_const (1 + ζ)).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  set z := coercivityEstError ht_le X_cov A aHat ε e SigmaCov fVec i ω
  have hz := coercivityEstError_nonneg ht_le X_cov A aHat ε e SigmaCov fVec i ω
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hz _)]
  rcases le_or_gt z 1 with hz1 | hz1
  · exact (Real.rpow_le_one hz hz1 (by linarith)).trans (le_add_of_nonneg_right (sq_nonneg z))
  · exact ((Real.rpow_le_rpow_of_exponent_le hz1.le (by linarith)).trans_eq
      (Real.rpow_two z)).trans (le_add_of_nonneg_left zero_le_one)
private theorem integral_rpow_eq_zero_of_integral_sq_le_zero {Z : Ω → ℝ}
    (hZ2_int : Integrable (fun ω ↦ (Z ω) ^ 2) μ) (hvar0 : (∫ ω, (Z ω) ^ 2 ∂μ) ≤ 0)
    {ζ : ℝ} (hζ : 0 < 1 + ζ) : (∫ ω, (Z ω) ^ (1 + ζ) ∂μ) = 0 := by
  have hsq_ae := (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    hZ2_int).mp (le_antisymm hvar0 (integral_nonneg fun _ ↦ sq_nonneg _))
  have hp_ae : (fun ω ↦ (Z ω) ^ (1 + ζ)) =ᵐ[μ] 0 := hsq_ae.mono fun ω hω ↦ by
    simp [sq_eq_zero_iff.mp hω, Real.zero_rpow hζ.ne']
  simpa using integral_congr_ae hp_ae
/-- **Concrete coercivity-event $L^{1+\zeta}$ bound via Jensen / weighted AM-GM** ($0 \le \zeta
\le 1$) directly from `IsEpsGreedyMABCFiltration`. -/
theorem integral_rpow_coercivityEstError_le_jensen [FiniteDimensional ℝ H]
    [IsProbabilityMeasure μ] (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ η ζ : ℝ} (hκ : IsBoundedRKHS H κ) (hSigma : HasMinEigenvalue SigmaCov η)
    (fVec : Fin L → H) (i : Fin L) {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) :
    (∫ ω, (coercivityEstError ht_le X_cov A aHat ε e SigmaCov fVec i ω) ^ (1 + ζ) ∂μ) ≤
      (4 * max (finiteEstConstZero L (Module.finrank ℝ H) σSq η)
          (finiteEstConstArm (fVec i) η)) ^ (1 + ζ) *
        ((1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε (Fin.castLE ht_le s)) ^ ((1 + ζ) / 2) := by
  set C0 := finiteEstConstZero L (Module.finrank ℝ H) σSq η; set Ci := finiteEstConstArm (fVec i) η
  have hsq_le := integral_sq_coercivityEstError_le hFilt hκ hSigma fVec i ht ht_le
  have hZ2_int := integrable_sq_coercivityEstError hFilt hκ hSigma fVec i ht ht_le
  have hZp_int := integrable_rpow_coercivityEstError hFilt hκ hSigma fVec i ht ht_le hζ0 hζ1
  rcases eq_or_lt_of_le ((finiteEstConstZero_nonneg _ _ _ _).trans (le_max_left C0 Ci)) with
      hC0 | hC_pos
  · have hC0' : max C0 Ci = 0 := hC0.symm; dsimp only [C0, Ci] at hC0'
    rw [integral_rpow_eq_zero_of_integral_sq_le_zero hZ2_int (by simpa [hC0'] using hsq_le)
      (by linarith), hC0', mul_zero, Real.zero_rpow (by linarith : 1 + ζ ≠ 0), zero_mul]
  · simpa only [prefixFin_apply] using theorem2_finite_rkhs_estimation_expectation_jensen
      hC_pos (regParamFinite_prefixFin_pos hFilt ht ht_le) hζ0 hζ1 _
      (coercivityEstError_nonneg ht_le X_cov A aHat ε e SigmaCov fVec i) hZp_int hZ2_int hsq_le
private theorem integral_rpow_eq_integral_tail [IsFiniteMeasure μ] {Z : Ω → ℝ}
    (hZ_nn : ∀ ω, 0 ≤ Z ω) (hZ_meas : Measurable Z) {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hZp_int : Integrable (fun ω ↦ (Z ω) ^ (1 + ζ)) μ) (htail_int :
      IntegrableOn (fun θ : ℝ ↦ μ.real {ω | θ < Z ω} * ((1 + ζ) * θ ^ ζ)) (Ioi 0)) :
    (∫ ω, (Z ω) ^ (1 + ζ) ∂μ) =
      ∫ θ : ℝ in Ioi 0, μ.real {ω | θ < Z ω} * ((1 + ζ) * θ ^ ζ) := by
  have hp_pos : 0 < 1 + ζ := by linarith
  have hlayer := (ofReal_integral_eq_lintegral_ofReal hZp_int (Eventually.of_forall fun ω ↦
    Real.rpow_nonneg (hZ_nn ω) _)).trans (lintegral_rpow_eq_lintegral_meas_lt_mul μ
      (Eventually.of_forall hZ_nn) hZ_meas.aemeasurable hp_pos)
  have hrhs_enn : ENNReal.ofReal (1 + ζ) * ∫⁻ θ in Ioi 0, μ {ω | θ < Z ω} *
      ENNReal.ofReal (θ ^ (1 + ζ - 1)) =
      ∫⁻ θ in Ioi 0, ENNReal.ofReal (μ.real {ω | θ < Z ω} * ((1 + ζ) * θ ^ ζ)) := by
    rw [← lintegral_const_mul' (ENNReal.ofReal (1 + ζ)) _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun measurableSet_Ioi fun θ (hθ : 0 < θ) ↦ ?_
    rw [show (1 + ζ - 1 : ℝ) = ζ by ring, ← ENNReal.ofReal_toReal (measure_ne_top μ _),
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul hp_pos.le]
    congr 1; change (1 + ζ) * (μ.real {ω | θ < Z ω} * θ ^ ζ) = _; ring
  have hrhs := ofReal_integral_eq_lintegral_ofReal htail_int ((ae_restrict_mem
    measurableSet_Ioi).mono fun θ (hθ : 0 < θ) ↦ mul_nonneg measureReal_nonneg
      (mul_nonneg hp_pos.le (Real.rpow_nonneg hθ.le ζ)))
  simpa only [ENNReal.toReal_ofReal (integral_nonneg fun ω ↦ Real.rpow_nonneg (hZ_nn ω) _),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun θ (hθ : 0 < θ) ↦
      mul_nonneg measureReal_nonneg (mul_nonneg hp_pos.le (Real.rpow_nonneg hθ.le ζ)))] using
    congr_arg ENNReal.toReal (hlayer.trans (hrhs_enn.trans hrhs.symm))
/-- **Concrete coercivity-event $L^{1+\zeta}$ bound via tail integration** ($0 \le \zeta < 1$)
from `IsEpsGreedyMABCFiltration` and Layercake `lintegral_rpow_eq_lintegral_meas_lt_mul`. -/
theorem integral_rpow_coercivityEstError_le_tail [FiniteDimensional ℝ H] [IsProbabilityMeasure μ]
    (hFilt : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ η ζ : ℝ} (hκ : IsBoundedRKHS H κ) (hSigma : HasMinEigenvalue SigmaCov η)
    (fVec : Fin L → H) (i : Fin L) {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    (∫ ω, (coercivityEstError ht_le X_cov A aHat ε e SigmaCov fVec i ω) ^ (1 + ζ) ∂μ) ≤
      finiteExpectationConstB (finiteEstConstZero L (Module.finrank ℝ H) σSq η)
          (finiteEstConstArm (fVec i) η) ζ *
        ((1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε (Fin.castLE ht_le s)) ^ ((1 + ζ) / 2) := by
  set C0 := finiteEstConstZero L (Module.finrank ℝ H) σSq η; set Ci := finiteEstConstArm (fVec i) η
  set Z := coercivityEstError ht_le X_cov A aHat ε e SigmaCov fVec i
  have hlam := regParamFinite_prefixFin_pos hFilt ht ht_le
  have hsq_le := integral_sq_coercivityEstError_le hFilt hκ hSigma fVec i ht ht_le
  have hZ2_int := integrable_sq_coercivityEstError hFilt hκ hSigma fVec i ht ht_le
  have hZp_int := integrable_rpow_coercivityEstError hFilt hκ hSigma fVec i ht ht_le hζ0 hζ1.le
  rcases eq_or_lt_of_le ((finiteEstConstZero_nonneg _ _ _ _).trans (le_max_left C0 Ci)) with
      hC0 | hC_pos
  · have hC0' : max C0 Ci = 0 := hC0.symm; dsimp only [C0, Ci] at hC0'
    rw [integral_rpow_eq_zero_of_integral_sq_le_zero hZ2_int (by simpa [Z, hC0'] using hsq_le)
      (by linarith), finiteExpectationConstB_def, hC0', mul_zero,
      Real.zero_rpow (by linarith : 1 + ζ ≠ 0), mul_zero, zero_mul]
  · set M := 4 * max C0 Ci * regParamFinite (prefixFin ht_le ε); have hM : 0 < M := by positivity
    have htail : ∀ θ : ℝ, 0 < θ → μ.real {ω | θ < Z ω} ≤ min 1 (M ^ 2 / θ ^ 2) := fun θ hθ ↦
      le_min ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
        ((measureReal_gt_le_integral_sq_div hZ2_int hθ).trans
          (div_le_div_of_nonneg_right hsq_le (sq_nonneg θ)))
    have hanti : Antitone (fun θ : ℝ ↦ μ.real {ω | θ < Z ω}) := fun _ _ hab ↦
      measureReal_mono fun _ hω ↦ hab.trans_lt hω
    have htail_int :
        IntegrableOn (fun θ : ℝ ↦ μ.real {ω | θ < Z ω} * ((1 + ζ) * θ ^ ζ)) (Ioi 0) := by
      refine (integrableOn_tail_min_one_div_sq hM hζ0 hζ1).mono' ((hanti.measurable.mul
        (measurable_const.mul (measurable_id.pow_const ζ))).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with θ (hθ : 0 < θ)
      have hp_nn : 0 ≤ (1 + ζ) * θ ^ ζ := mul_nonneg (by linarith) (Real.rpow_nonneg hθ.le ζ)
      rw [Real.norm_of_nonneg (mul_nonneg measureReal_nonneg hp_nn)]
      exact mul_le_mul_of_nonneg_right (htail θ hθ) hp_nn
    rw [integral_rpow_eq_integral_tail (coercivityEstError_nonneg ht_le X_cov A aHat ε e SigmaCov
      fVec i) (stronglyMeasurable_coercivityEstError hFilt fVec i ht ht_le).measurable hζ0 hZp_int
      htail_int]
    simpa only [prefixFin_apply] using theorem2_finite_rkhs_estimation_expectation_tail
      hC_pos hlam hζ0 hζ1 Z htail_int htail
end FiltrationBounds

section CounterexampleAndRemark1

open scoped Papers.arxiv_2306_17329

/-- Unit basis vector $e_0 = (1)$ in `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def finiteCounterexampleBasis : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 (1 : ℝ)
@[simp] theorem norm_finiteCounterexampleBasis : ‖finiteCounterexampleBasis‖ = 1 := by
  simp [finiteCounterexampleBasis]

/-- For $p > 0$, $p (x_1(p) \otimes x_1(p)) + (1 - p) (0 \otimes 0) = I \succeq \frac{1}{2} I$. -/
theorem finiteCounterexample_cov_hasMinEigenvalue {p : ℝ} (hp : 0 < p) :
    let x1 : EuclideanSpace ℝ (Fin 1) := (1 / Real.sqrt p) • finiteCounterexampleBasis
    let x0 : EuclideanSpace ℝ (Fin 1) := 0
    let SigmaCov : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      p • rankOne ℝ (rkhsFeature (EuclideanSpace ℝ (Fin 1)) x1)
            (rkhsFeature (EuclideanSpace ℝ (Fin 1)) x1) +
        (1 - p) • rankOne ℝ (rkhsFeature (EuclideanSpace ℝ (Fin 1)) x0)
            (rkhsFeature (EuclideanSpace ℝ (Fin 1)) x0)
    SigmaCov = 1 ∧ HasMinEigenvalue SigmaCov (1 / 2) := by
  intro x1 x0 SigmaCov
  have h1 : rankOne ℝ (rkhsFeature (EuclideanSpace ℝ (Fin 1)) x1)
      (rkhsFeature (EuclideanSpace ℝ (Fin 1)) x1) =
        (1 / p) • (1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
    rw [rkhsFeature_euclideanSpace]
    refine ContinuousLinearMap.ext fun v ↦ PiLp.ext (Fin.forall_fin_one.mpr ?_)
    dsimp only [x1, finiteCounterexampleBasis]
    simp only [rankOne_apply, inner_smul_left, starRingEnd_apply, star_trivial,
      EuclideanSpace.inner_single_left, one_mul, PiLp.smul_apply, smul_eq_mul,
      PiLp.single_eq_same, smul_apply, one_apply_eq_self, mul_one]
    rw [mul_comm (1 / Real.sqrt p) (v.ofLp 0), mul_assoc, one_div_mul_one_div, ← sq,
      Real.sq_sqrt hp.le, mul_comm]
  have h0 : rankOne ℝ (rkhsFeature (EuclideanSpace ℝ (Fin 1)) x0)
      (rkhsFeature (EuclideanSpace ℝ (Fin 1)) x0) = 0 := by
    rw [rkhsFeature_euclideanSpace]; refine ContinuousLinearMap.ext fun v ↦ ?_
    dsimp only [x0]; rw [rankOne_apply, zero_apply, smul_zero]
  have hSigma_eq : SigmaCov = 1 := by
    dsimp only [SigmaCov]
    rw [h1, h0, smul_zero, add_zero, smul_smul, mul_one_div_cancel hp.ne', one_smul]
  refine ⟨hSigma_eq, hSigma_eq.symm ▸ ?_⟩; rw [hasMinEigenvalue_def]; refine ⟨by norm_num, ?_⟩
  have hpos : (0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) ≤ (1 / 2 : ℝ) • 1 :=
    nonneg_iff_isPositive.mpr (isPositive_one.smul_of_nonneg (by norm_num))
  exact sub_nonneg.mp ((congrArg (0 ≤ ·) (ContinuousLinearMap.ext fun v ↦ by
    simp only [sub_apply, smul_apply, one_apply_eq_self]; module)).mpr hpos)

/-- When all sampled covariates equal $0 \in \mathbb{R}^1$, the IPWKR error for $f_1 = e_0$ is
$1$. -/
theorem finiteCounterexample_all_zero_norm_ipwkrEstimator_sub_eq_one {t : ℕ}
    (w Y : Fin t → ℝ) (lam : ℝ) :
    ‖ipwkrEstimator (EuclideanSpace ℝ (Fin 1))
        (fun _ : Fin t ↦ (0 : EuclideanSpace ℝ (Fin 1))) w Y lam -
      finiteCounterexampleBasis‖ = 1 := by
  have hsig0 : ipwSignalVec (EuclideanSpace ℝ (Fin 1))
      (fun _ : Fin t ↦ (0 : EuclideanSpace ℝ (Fin 1))) w Y = 0 := by
    rw [ipwSignalVec_def, rkhsFeature_euclideanSpace]
    simp only [smul_zero, Finset.sum_const_zero]
  rw [ipwkrEstimator_def, hsig0, map_zero, zero_sub, norm_neg, norm_finiteCounterexampleBasis]

/-- **Counterexample to the un-truncated expectation bound with a $\kappa$-independent constant**
on `EuclideanSpace ℝ (Fin 1)` ($d = 1, L = 2, f_1 = e_0, \sigma^2 = 0, \eta = 1/2$). -/
theorem counterexample_theorem2_unconditional_expectation
    (B : ℝ → ℝ → ℝ → ℝ → ℝ) {ζ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) :
    let C0tilde := finiteEstConstZero 2 1 0 (1 / 2)
    let C1tilde := finiteEstConstArm finiteCounterexampleBasis (1 / 2)
    ∃ (t : ℕ) (ε : Fin t → ℝ) (p : ℝ),
      0 < t ∧ (∀ s : Fin t, 0 < ε s ∧ ε s ≤ 1 / 2) ∧ 0 < p ∧ p < 1 ∧
      HasMinEigenvalue
        (p • rankOne ℝ (rkhsFeature (EuclideanSpace ℝ (Fin 1))
              ((1 / Real.sqrt p) • finiteCounterexampleBasis))
            (rkhsFeature (EuclideanSpace ℝ (Fin 1))
              ((1 / Real.sqrt p) • finiteCounterexampleBasis)) +
          (1 - p) • rankOne ℝ
              (rkhsFeature (EuclideanSpace ℝ (Fin 1)) (0 : EuclideanSpace ℝ (Fin 1)))
              (rkhsFeature (EuclideanSpace ℝ (Fin 1)) (0 : EuclideanSpace ℝ (Fin 1))))
        (1 / 2) ∧
      ∀ (w Y : Fin t → ℝ), B C0tilde C1tilde ζ (1 / 2) *
            ((1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε s) ^ ((1 + ζ) / 2) <
          (1 - p) ^ t * ‖ipwkrEstimator (EuclideanSpace ℝ (Fin 1))
              (fun _ : Fin t ↦ (0 : EuclideanSpace ℝ (Fin 1))) w Y (regParamFinite ε) -
            finiteCounterexampleBasis‖ ^ (1 + ζ) := by
  intro C0tilde C1tilde; set Bval := B C0tilde C1tilde ζ (1 / 2)
  set N : ℕ := Nat.ceil (max 1 ((4 * max Bval 1) ^ (2 / (1 + ζ)))) + 2
  have hN_pos : 0 < N := Nat.succ_pos _; have hNr : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let ε : Fin N → ℝ := fun _ ↦ 1 / 2; have hmB : (0 : ℝ) < max Bval 1 := by positivity
  have hN_pow : 4 * max Bval 1 < (N : ℝ) ^ ((1 + ζ) / 2) := by
    have h4B : 0 ≤ 4 * max Bval 1 := by positivity
    have h := Real.rpow_lt_rpow (Real.rpow_nonneg h4B _) (((le_max_right _ _).trans
      (Nat.le_ceil _)).trans_lt (by dsimp [N]; push_cast; linarith) :
        (4 * max Bval 1) ^ (2 / (1 + ζ)) < N) (by linarith : 0 < (1 + ζ) / 2)
    rwa [← Real.rpow_mul h4B, div_mul_div_cancel₀ (by linarith : 1 + ζ ≠ 0),
      div_self two_ne_zero, Real.rpow_one] at h
  have hRHS_lt :
      Bval * ((1 / (N : ℝ) ^ 2) * ∑ s : Fin N, 1 / ε s) ^ ((1 + ζ) / 2) < 1 / 2 := by
    rw [show (1 / (N : ℝ) ^ 2) * ∑ _s : Fin N, 1 / ε _s = 2 / N by
      simp only [ε, one_div_one_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]; field_simp [hNr.ne']]
    have h2N : (2 / (N : ℝ)) ^ ((1 + ζ) / 2) < 1 / (2 * max Bval 1) := by
      rw [Real.div_rpow (by norm_num) hNr.le]
      have h2 : (2 : ℝ) ^ ((1 + ζ) / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      refine ((div_le_div_of_nonneg_right (by simpa using h2)
        (Real.rpow_nonneg hNr.le _)).trans_lt (div_lt_div_of_pos_left (by norm_num)
        (by positivity) hN_pow)).trans_eq (by field_simp [hmB.ne']; ring)
    exact (mul_le_mul_of_nonneg_right (le_max_left Bval 1) (by positivity)).trans_lt
      ((mul_lt_mul_of_pos_left h2N hmB).trans_eq (by field_simp [hmB.ne']))
  have hcont : Continuous (fun p : ℝ ↦ (1 - p) ^ N) := (continuous_const.sub continuous_id).pow N
  obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp ((by simpa using
    (hcont.continuousAt (x := 0)).tendsto :
      Tendsto (fun p : ℝ ↦ (1 - p) ^ N) (𝓝 0) (𝓝 1)).eventually
        (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  set p := min (r / 2) (1 / 2); have hp_pos : 0 < p := lt_min (half_pos hr_pos) (by norm_num)
  refine ⟨N, ε, p, hN_pos, fun _ ↦ ⟨by norm_num, le_rfl⟩, hp_pos,
    (min_le_right _ _).trans_lt (by norm_num),
    (finiteCounterexample_cov_hasMinEigenvalue hp_pos).2, fun w Y ↦ ?_⟩
  rw [finiteCounterexample_all_zero_norm_ipwkrEstimator_sub_eq_one, Real.one_rpow, mul_one]
  exact hRHS_lt.trans (hr (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hp_pos]
    exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)))

/-- Rate factor $[d^2 \log(4 d / \delta) / (t \epsilon_t^4)]^{1/2}$ from Chen et al. (2021). -/
noncomputable def remark1ChenRate (d : ℕ) (δ : ℝ) (t : ℕ) (ε_t : ℝ) : ℝ :=
  ((d : ℝ) ^ 2 * Real.log (4 * (d : ℝ) / δ) / ((t : ℝ) * ε_t ^ 4)) ^ (1 / 2 : ℝ)
theorem remark1ChenRate_def (d : ℕ) (δ : ℝ) (t : ℕ) (ε_t : ℝ) : remark1ChenRate d δ t ε_t =
    ((d : ℝ) ^ 2 * Real.log (4 * (d : ℝ) / δ) / ((t : ℝ) * ε_t ^ 4)) ^ (1 / 2 : ℝ) := by rfl
/-- Rate factor $[(d / \delta) t^{-2} \sum_{s=1}^t \epsilon_s^{-1}]^{1/2}$ for finite-dim
IPWKR. -/
noncomputable def remark1IpwkrRate (d : ℕ) (δ : ℝ) {t : ℕ} (ε : Fin t → ℝ) : ℝ :=
  (((d : ℝ) / δ) * ((1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε s)) ^ (1 / 2 : ℝ)
theorem remark1IpwkrRate_def (d : ℕ) (δ : ℝ) {t : ℕ} (ε : Fin t → ℝ) : remark1IpwkrRate d δ ε =
    (((d : ℝ) / δ) * ((1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / ε s)) ^ (1 / 2 : ℝ) := by rfl
theorem remark1IpwkrRate_eq_sqrt_mul_regParamFinite (d : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {t : ℕ} {ε : Fin t → ℝ} (hε : ∀ s : Fin t, 0 ≤ ε s) :
    remark1IpwkrRate d δ ε = Real.sqrt ((d : ℝ) / δ) * regParamFinite ε := by
  rw [remark1IpwkrRate_def, regParamFinite_def, Real.sqrt_eq_rpow, Real.mul_rpow (by positivity)
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun s _ ↦ one_div_nonneg.mpr (hε s)))]

/-- For $\epsilon_s = (s + 1)^{-\beta}$ ($\beta \ge 0$) and $t \ge 1$,
$\frac{1}{t^2} \sum_{s=1}^t \frac{1}{\epsilon_s} \le t^{\beta - 1}$. -/
theorem remark1_avg_inv_eps_le_rpow {t : ℕ} (ht : 0 < t) {β : ℝ} (hβ : 0 ≤ β) :
    (1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / (((s : ℕ) : ℝ) + 1) ^ (-β) ≤ (t : ℝ) ^ (β - 1) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ by
    have hs : (0 : ℝ) < (s : ℕ) + 1 := by positivity
    rw [one_div, Real.rpow_neg hs.le, inv_inv]
    exact Real.rpow_le_rpow hs.le (by exact_mod_cast Nat.succ_le_of_lt s.isLt) hβ :
      ∑ s : Fin t, 1 / (((s : ℕ) : ℝ) + 1) ^ (-β) ≤ ∑ _s : Fin t, (t : ℝ) ^ β)
    (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [show (1 / (t : ℝ) ^ 2) * ((t : ℝ) * (t : ℝ) ^ β) = (t : ℝ) ^ (-1 : ℝ) * (t : ℝ) ^ β by
    rw [Real.rpow_neg_one]; field_simp [ht_pos.ne'], ← Real.rpow_add ht_pos]; ring_nf

/-- **Sufficient condition for consistency under $\epsilon_s = (s + 1)^{-\beta}$**
($0 \le \beta < 1$): $\frac{1}{t^2} \sum_{s=1}^t \frac{1}{\epsilon_s} \to 0$. -/
theorem remark1_sufficient_condition_consistency {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    Tendsto (fun t : ℕ ↦ (1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / (((s : ℕ) : ℝ) + 1) ^ (-β))
      atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ ↦ mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ one_div_nonneg.mpr (Real.rpow_nonneg (by positivity) (-β))))
    ((eventually_gt_atTop 0).mono fun _ ht ↦ remark1_avg_inv_eps_le_rpow ht hβ0)
    (by rw [show β - 1 = -(1 - β) by ring]
        exact (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - β)).comp tendsto_natCast_atTop_atTop)

/-- **Separation between online IPWKR and unregularized online WLS at $\epsilon_t = t^{-1/2}$**:
IPWKR decays as $O(t^{-1/2}) \to 0$, whereas the WLS rate term $(t \epsilon_t^4)^{-1} = t \to
+\infty$. -/
theorem remark1_faster_decay_separation :
    (∀ t : ℕ, 0 < t → (1 / (t : ℝ) ^ 2) *
      ∑ s : Fin t, 1 / (((s : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ (t : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    Tendsto (fun t : ℕ ↦
      (1 / (t : ℝ) ^ 2) * ∑ s : Fin t, 1 / (((s : ℕ) : ℝ) + 1) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) ∧
    (∀ t : ℕ, 0 < t → 1 / ((t : ℝ) * ((t : ℝ) ^ (-(1 / 2 : ℝ))) ^ 4) = (t : ℝ)) ∧
    Tendsto (fun t : ℕ ↦ 1 / ((t : ℝ) * ((t : ℝ) ^ (-(1 / 2 : ℝ))) ^ 4)) atTop atTop := by
  have hterm : ∀ {t : ℕ}, 0 < t → 1 / ((t : ℝ) * ((t : ℝ) ^ (-(1 / 2 : ℝ))) ^ 4) = (t : ℝ) := by
    intro t ht; have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
    rw [← Real.rpow_natCast ((t : ℝ) ^ (-(1 / 2 : ℝ))) 4, ← Real.rpow_mul ht_pos.le,
      show -(1 / 2 : ℝ) * (4 : ℕ) = (-2 : ℝ) by norm_num, Real.rpow_neg ht_pos.le,
      Real.rpow_two]; field_simp [ht_pos.ne']
  refine ⟨fun t ht ↦ ?_, remark1_sufficient_condition_consistency (by norm_num) (by norm_num),
    fun t ht ↦ hterm ht, Tendsto.congr' ((eventually_gt_atTop 0).mono fun t ht ↦ (hterm ht).symm)
      tendsto_natCast_atTop_atTop⟩
  have h := remark1_avg_inv_eps_le_rpow ht (β := 1 / 2) (by norm_num); norm_num at h ⊢; exact h

end CounterexampleAndRemark1

end Papers.arxiv_2306_17329
