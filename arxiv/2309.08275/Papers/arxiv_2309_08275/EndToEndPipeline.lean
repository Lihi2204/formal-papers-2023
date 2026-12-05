module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Sun, Weidong Mei, Lipeng Zhu, Rui Zhang,
   "User Power Measurement Based IRS Channel Estimation via Single-Layer Neural Network",
   arXiv:2309.08275 (v1), https://arxiv.org/abs/2309.08275v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_08275.BackpropTraining
public import Papers.arxiv_2309_08275.ChannelAndBenchmarks
public import Papers.arxiv_2309_08275.ReflectionOptimization

/-!
# End-to-End IRS Channel Estimation and Reflection Optimization Pipeline

This module connects the system model (`SystemModel`), RSRP user power measurement statistics
(`PowerMeasurement`), real-domain single-layer neural network reformulation (`SingleLayerNN`),
backpropagation gradient descent and validation selection (`BackpropTraining`), semidefinite
relaxation and successive refinement (`ReflectionOptimization`), and Section IV-A/B channel and
benchmark models (`ChannelAndBenchmarks`) of He Sun, Weidong Mei, Lipeng Zhu, and Rui Zhang,
*"User Power Measurement Based IRS Channel Estimation via Single-Layer Neural Network"*
(`arXiv:2309.08275v1`), under standard Lean axioms.

## Main declarations

- **Estimated objective and phase-ambiguity invariance**:
  `estMinSignalPower`, `estMinSignalPower_def`, `estMinSignalPower_le`,
  `le_estMinSignalPower_iff`, `estMinSignalPower_nonneg`, `estMinSignalPower_stackedChannel`,
  `signalPower_exp_smul_left`, `channelCov_exp_smul`,
  `estMinSignalPower_eq_minSignalPower_of_phaseEquiv`.
- **End-to-end NN + SDR + successive refinement and NN-SR pipelines**:
  `isP1Feasible_iterate_refineSweep`, `le_iterate_refineSweep`,
  `selectedComplexChannel_noiseless_gd`, `endToEnd_nn_sdr_sr_pipeline`,
  `endToEnd_nn_sr_rms_pipeline`.
- **Section IV-A simulation setup geometry and channel identities**:
  `simBsPos`, `simIrsPos`, `simUserPos`, `sim_bs_irs_dist_sq`, `sim_bs_irs_dist_pos`,
  `sim_bs_user_dist_pos`, `sim_irs_user_dist_sq_bounds`, `sim_irs_user_dist_pos`,
  `sim_upa_norm_sq`, `sim_rician_weights`, `sim_rician_expected_normSq`.
- **Joint intended-domain non-vacuity and convergence witness**:
  `benchmarkNetwork_refineSweep_eq`, `benchmarkNetwork_endToEnd_witness`,
  `intended_domain_joint_nonvacuity`.

## Source correspondence

- Section III-B & Section III-C (Channel estimation up to unknown common phase $\phi_k$,
  invariance of (P1), (P2), and (P2-SDR), and successive refinement convergence):
  `estMinSignalPower`, `estMinSignalPower_eq_minSignalPower_of_phaseEquiv`,
  `endToEnd_nn_sdr_sr_pipeline`.
- Section IV-A (Simulation setup: 3D BS/IRS/user coordinates, positive link distances,
  $8 \times 8$ UPA steering norm, and Rician factors $\varepsilon_{BI} = 10$,
  $\varepsilon_{IU_k} = 1$):
  `simBsPos`, `simIrsPos`, `simUserPos`, `sim_bs_irs_dist_pos`, `sim_bs_user_dist_pos`,
  `sim_irs_user_dist_pos`, `sim_upa_norm_sq`, `sim_rician_weights`,
  `sim_rician_expected_normSq`.
- Section IV-B & Section IV-C (NN-SR initialized at RMS and joint non-vacuity verification):
  `endToEnd_nn_sr_rms_pipeline`, `benchmarkNetwork_refineSweep_eq`,
  `intended_domain_joint_nonvacuity`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2309_08275

section PhaseAmbiguityInvariance

/-- Estimated minimum received signal power
$\min_{k \in \mathcal{K}} |\langle \boldsymbol{v}, \hat{\boldsymbol{h}}_k \rangle_{\mathbb{C}}|^2$
evaluated using estimated stacked channels $\hat{\boldsymbol{h}}_k \in \mathbb{C}^{N+1}$. -/
noncomputable def estMinSignalPower {K N : ℕ} [NeZero K]
    (w_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (θ : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k : Fin K ↦
    signalPower (w_hat k) (extReflectionVec θ)

/-- Definitional unfolding of `estMinSignalPower`. -/
lemma estMinSignalPower_def {K N : ℕ} [NeZero K]
    (w_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (θ : Fin N → ℝ) :
    estMinSignalPower w_hat θ =
      Finset.univ.inf' Finset.univ_nonempty fun k : Fin K ↦
        signalPower (w_hat k) (extReflectionVec θ) :=
  rfl

/-- `estMinSignalPower w_hat θ` bounds each user's estimated signal power from below. -/
lemma estMinSignalPower_le {K N : ℕ} [NeZero K]
    (w_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (θ : Fin N → ℝ) (k : Fin K) :
    estMinSignalPower w_hat θ ≤ signalPower (w_hat k) (extReflectionVec θ) :=
  Finset.inf'_le _ (Finset.mem_univ k)

/-- Universal lower-bound characterization of `estMinSignalPower`. -/
lemma le_estMinSignalPower_iff {K N : ℕ} [NeZero K]
    (w_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (θ : Fin N → ℝ) {r : ℝ} :
    r ≤ estMinSignalPower w_hat θ ↔
      ∀ k : Fin K, r ≤ signalPower (w_hat k) (extReflectionVec θ) := by
  rw [estMinSignalPower_def, Finset.le_inf'_iff]
  simp

/-- Estimated minimum received signal power is always nonnegative. -/
lemma estMinSignalPower_nonneg {K N : ℕ} [NeZero K]
    (w_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (θ : Fin N → ℝ) :
    0 ≤ estMinSignalPower w_hat θ :=
  (le_estMinSignalPower_iff w_hat θ).mpr fun _ ↦ signalPower_nonneg _ _

/-- Evaluating `estMinSignalPower` at exact stacked channels `stackedChannel net` coincides with
`minSignalPower net`. -/
@[simp, grind =]
lemma estMinSignalPower_stackedChannel {K N : ℕ} [NeZero K]
    (net : IrsMulticastNetwork K N) (θ : Fin N → ℝ) :
    estMinSignalPower (stackedChannel net) θ = minSignalPower net θ :=
  rfl

/-- Scaling a stacked channel vector by a unit-modulus phase factor $e^{j\phi}$ leaves its
received signal power unchanged. -/
theorem signalPower_exp_smul_left {N : ℕ} (φ : ℝ)
    (w v : EuclideanSpace ℂ (Fin (N + 1))) :
    signalPower (Complex.exp ((φ : ℂ) * Complex.I) • w) v = signalPower w v := by
  rw [signalPower_apply, signalPower_apply, inner_smul_right, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Scaling a stacked channel vector by a unit-modulus phase factor $e^{j\phi}$ leaves its
rank-one channel covariance matrix $\boldsymbol{h}\boldsymbol{h}^H$ invariant. -/
theorem channelCov_exp_smul {N : ℕ} (φ : ℝ) (w : EuclideanSpace ℂ (Fin (N + 1))) :
    channelCov (Complex.exp ((φ : ℂ) * Complex.I) • w) = channelCov w := by
  ext i j
  simp only [channelCov_apply, PiLp.smul_apply, smul_eq_mul, star_mul]
  have hunit :
      Complex.exp ((φ : ℂ) * Complex.I) * star (Complex.exp ((φ : ℂ) * Complex.I)) = 1 := by
    rw [← starRingEnd_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I]
    norm_num
  calc Complex.exp ((φ : ℂ) * Complex.I) * w i *
        (star (w j) * star (Complex.exp ((φ : ℂ) * Complex.I)))
    _ = (Complex.exp ((φ : ℂ) * Complex.I) * star (Complex.exp ((φ : ℂ) * Complex.I))) *
          (w i * star (w j)) := by ring
    _ = w i * star (w j) := by rw [hunit, one_mul]

/-- **Phase-Ambiguity Invariance of (P1), (P2), and (P2-SDR)**: if each estimated channel
$\hat{\boldsymbol{w}}_k$ agrees with the true stacked channel $\boldsymbol{h}_k$ up to a
user-specific global phase $\phi_k \in \mathbb{R}$, then every user's signal power, the minimum
user signal power objective, and the (P2) optimal value match the exact-CSI values and are
bounded above by the (P2-SDR) optimal value. -/
theorem estMinSignalPower_eq_minSignalPower_of_phaseEquiv {K N : ℕ} [NeZero K]
    (net : IrsMulticastNetwork K N) (w_hat : Fin K → EuclideanSpace ℂ (Fin (N + 1))) (α : ℕ)
    (hPhase : ∀ k : Fin K, ∃ φ : ℝ,
      stackedChannel net k = Complex.exp ((φ : ℂ) * Complex.I) • w_hat k) :
    (∀ (θ : Fin N → ℝ) (k : Fin K),
      signalPower (w_hat k) (extReflectionVec θ) =
        signalPower (stackedChannel net k) (extReflectionVec θ)) ∧
    (∀ θ : Fin N → ℝ, estMinSignalPower w_hat θ = minSignalPower net θ) ∧
    (p2OptVal w_hat α = p1OptVal net α ∧ p1OptVal net α ≤ sdrOptVal w_hat) := by
  have hpow : ∀ (θ : Fin N → ℝ) (k : Fin K),
      signalPower (w_hat k) (extReflectionVec θ) =
        signalPower (stackedChannel net k) (extReflectionVec θ) := by
    intro θ k
    obtain ⟨φ, hk⟩ := hPhase k
    rw [hk, signalPower_exp_smul_left]
  have hest : ∀ θ : Fin N → ℝ, estMinSignalPower w_hat θ = minSignalPower net θ := by
    intro θ
    rw [estMinSignalPower_def, minSignalPower_def]
    congr 1
    ext k
    exact hpow θ k
  have hp2 : p2OptVal w_hat α = p1OptVal net α := by
    have hp2_eq : p2OptVal w_hat α = p2OptVal (stackedChannel net) α := by
      rw [p2OptVal_def, p2OptVal_def]
      congr 1
      ext ξ
      simp only [Set.mem_ofPred_eq, isP2Feasible_iff_exists_theta]
      refine exists_congr fun _ ↦ exists_congr fun θ ↦
        and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      exact forall_congr' fun k ↦ by rw [hpow θ k]
    rw [hp2_eq, p1OptVal_eq_p2OptVal]
  exact ⟨hpow, hest, hp2, hp2 ▸ p2OptVal_le_sdrOptVal w_hat α⟩

end PhaseAmbiguityInvariance

section EndToEndPipelines

/-- Iterating `refineSweep f α` preserves discrete feasibility `IsP1Feasible α`. -/
lemma isP1Feasible_iterate_refineSweep {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ)
    {θ₀ : Fin N → ℝ} (hθ₀ : IsP1Feasible α θ₀) (t : ℕ) :
    IsP1Feasible α ((refineSweep f α)^[t] θ₀) := by
  induction t with
  | zero => exact hθ₀
  | succ k _ =>
    rw [Function.iterate_succ_apply']
    exact isP1Feasible_refineSweep f α _

/-- Iterating `refineSweep f α` monotonically non-decreases the objective value `f`. -/
lemma le_iterate_refineSweep {N : ℕ} (f : (Fin N → ℝ) → ℝ) (α : ℕ)
    {θ₀ : Fin N → ℝ} (hθ₀ : IsP1Feasible α θ₀) (t : ℕ) :
    f θ₀ ≤ f ((refineSweep f α)^[t] θ₀) := by
  induction t with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_refineSweep f (isP1Feasible_iterate_refineSweep f α hθ₀ k))

/-- In the noiseless measurement regime, initializing gradient descent at the realified stacked
channel yields `selectedComplexChannel = stackedChannel net k` for any validation horizon
$Z \ge 1$. -/
theorem selectedComplexChannel_noiseless_gd {K N M M₀ Z : ℕ} [NeZero Z]
    (net : IrsMulticastNetwork K N) (ρ : ℝ) (θs : Fin M → Fin N → ℝ)
    (meas : Fin K → Fin M → ℝ)
    (hmeas : ∀ (k : Fin K) (m : Fin M),
      meas k m = signalPower (stackedChannel net k) (extReflectionVec (θs m)))
    (k : Fin K) :
    selectedComplexChannel M₀ Z θs (meas k)
      (gdTrajectory ρ (lossGradient θs (meas k)) (realifyVec N (stackedChannel net k))) =
      stackedChannel net k := by
  rw [selectedComplexChannel_def, selectedParams_def,
    gdTrajectory_noiseless_fixed ρ θs (meas k) (stackedChannel net k) (hmeas k),
    nnOfParams_realifyVec, SingleLayerNN.complexWeights_ofChannel]

/-- **End-to-End Trained NN + SDR + Successive Refinement Theorem**: when each user's
validation-selected single-layer neural network matches the real-domain channel power across all
inputs $\boldsymbol{x} \in \mathbb{R}^{2N+2}$, (1) each validation-selected channel vector
recovers $\boldsymbol{h}_k$ up to a global phase $\phi_k \in [0, 2\pi)$, (2) the estimated
(P2) problem matches the true (P1) optimal value and is bounded above by the (P2-SDR) optimum,
and (3) initializing successive refinement at any quantized SDR vector
$\boldsymbol{\theta}_{\mathrm{init}} = \mathrm{quantize}(\boldsymbol{v}_{\mathrm{rand}})$
converges within at most $2^{\alpha N}$ sweeps to a feasible fixed point dominating
$\boldsymbol{\theta}_{\mathrm{init}}$ and bounded above by `p1OptVal net α`. -/
theorem endToEnd_nn_sdr_sr_pipeline {K N : ℕ} [NeZero K]
    (net : IrsMulticastNetwork K N) (α M M₀ Z : ℕ) [NeZero Z]
    (θs : Fin M → Fin N → ℝ) (meas : Fin K → Fin M → ℝ)
    (traj : Fin K → ℕ → EuclideanSpace ℝ (Fin (2 * N + 2)))
    (hFit : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin (2 * N + 2))),
      (nnOfParams (selectedParams M₀ Z θs (meas k) (traj k))).forward x =
        ‖WithLp.toLp 2 ((realChannelMatrix (stackedChannel net k)).vecMul x.ofLp)‖ ^ 2) :
    let wStar : Fin K → EuclideanSpace ℂ (Fin (N + 1)) :=
      fun k ↦ selectedComplexChannel M₀ Z θs (meas k) (traj k)
    (∀ k : Fin K, ∃ φ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧
      stackedChannel net k = Complex.exp ((φ : ℂ) * Complex.I) • wStar k) ∧
    (p2OptVal wStar α = p1OptVal net α ∧ p1OptVal net α ≤ sdrOptVal wStar) ∧
    (∀ v_rand : Fin N → ℂ,
      let θ_init : Fin N → ℝ := quantizeVector α v_rand
      ∃ t : ℕ, t ≤ 2 ^ (α * N) ∧
        let θ_final : Fin N → ℝ := (refineSweep (estMinSignalPower wStar) α)^[t] θ_init
        IsP1Feasible α θ_final ∧
        estMinSignalPower wStar θ_init ≤ estMinSignalPower wStar θ_final ∧
        minSignalPower net θ_init ≤ minSignalPower net θ_final ∧
        refineSweep (estMinSignalPower wStar) α θ_final = θ_final ∧
        minSignalPower net θ_final ≤ p1OptVal net α) := by
  intro wStar
  have h1 : ∀ k : Fin K, ∃ φ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧
      stackedChannel net k = Complex.exp ((φ : ℂ) * Complex.I) • wStar k :=
    fun k ↦ exists_exp_smul_selectedComplexChannel_of_forall_forward_eq M₀ Z θs (meas k)
      (traj k) (stackedChannel net k) (hFit k)
  obtain ⟨_, hest, hp2, hsdr⟩ := estMinSignalPower_eq_minSignalPower_of_phaseEquiv net wStar α
    (fun k ↦ let ⟨φ, _, _, hk⟩ := h1 k; ⟨φ, hk⟩)
  refine ⟨h1, ⟨hp2, hsdr⟩, fun v_rand ↦ ?_⟩
  intro θ_init
  have hinit : IsP1Feasible α θ_init := isP1Feasible_quantizeVector α v_rand
  obtain ⟨t, ht, hfix⟩ :=
    exists_fixedPoint_iterate_refineSweep (estMinSignalPower wStar) α θ_init hinit
  refine ⟨t, ht, ?_⟩
  intro θ_final
  have hfinal : IsP1Feasible α θ_final :=
    isP1Feasible_iterate_refineSweep (estMinSignalPower wStar) α hinit t
  have hmono_est : estMinSignalPower wStar θ_init ≤ estMinSignalPower wStar θ_final :=
    le_iterate_refineSweep (estMinSignalPower wStar) α hinit t
  have hmono_net : minSignalPower net θ_init ≤ minSignalPower net θ_final := by
    simpa only [hest] using hmono_est
  exact ⟨hfinal, hmono_est, hmono_net, hfix, le_p1OptVal_of_isP1Feasible net hfinal⟩

/-- **End-to-End NN-SR Initialized at RMS Theorem**: in the noiseless regime with $M \ge 1$
feasible training reflection configurations, initializing successive refinement at the Random-Max
Sampling (RMS) configuration $\boldsymbol{\theta}_{\mathrm{RMS}}$ yields within at most
$2^{\alpha N}$ sweeps a feasible reflection vector $\boldsymbol{\theta}_{\mathrm{final}}$ that
dominates every sampled configuration and $\boldsymbol{\theta}_{\mathrm{RMS}}$, is coordinate-wise
optimal on `estMinSignalPower wStar`, and is bounded above by `p1OptVal net α`. -/
theorem endToEnd_nn_sr_rms_pipeline {K N : ℕ} [NeZero K]
    (net : IrsMulticastNetwork K N) (α M M₀ Z : ℕ) [NeZero M] [NeZero Z]
    (θs : Fin M → Fin N → ℝ) (hθ : ∀ m : Fin M, IsP1Feasible α (θs m))
    (meas : Fin K → Fin M → ℝ)
    (hmeas : ∀ (k : Fin K) (m : Fin M),
      meas k m = signalPower (stackedChannel net k) (extReflectionVec (θs m)))
    (traj : Fin K → ℕ → EuclideanSpace ℝ (Fin (2 * N + 2)))
    (hFit : ∀ (k : Fin K) (x : EuclideanSpace ℝ (Fin (2 * N + 2))),
      (nnOfParams (selectedParams M₀ Z θs (meas k) (traj k))).forward x =
        ‖WithLp.toLp 2 ((realChannelMatrix (stackedChannel net k)).vecMul x.ofLp)‖ ^ 2) :
    let wStar : Fin K → EuclideanSpace ℂ (Fin (N + 1)) :=
      fun k ↦ selectedComplexChannel M₀ Z θs (meas k) (traj k)
    let θ_rms : Fin N → ℝ := rmsReflection θs (fun m k ↦ meas k m)
    ∃ t : ℕ, t ≤ 2 ^ (α * N) ∧
      let θ_final : Fin N → ℝ := (refineSweep (estMinSignalPower wStar) α)^[t] θ_rms
      IsP1Feasible α θ_final ∧
      (∀ m : Fin M, minSignalPower net (θs m) ≤ minSignalPower net θ_rms) ∧
      minSignalPower net θ_rms ≤ minSignalPower net θ_final ∧
      refineSweep (estMinSignalPower wStar) α θ_final = θ_final ∧
      (∀ (i : Fin N) (ψ : ℝ), ψ ∈ phaseAlphabet α →
        estMinSignalPower wStar (Function.update θ_final i ψ) ≤
          estMinSignalPower wStar θ_final) ∧
      minSignalPower net θ_final ≤ p1OptVal net α := by
  intro wStar θ_rms
  have h1 : ∀ k : Fin K, ∃ φ : ℝ, 0 ≤ φ ∧ φ < 2 * Real.pi ∧
      stackedChannel net k = Complex.exp ((φ : ℂ) * Complex.I) • wStar k :=
    fun k ↦ exists_exp_smul_selectedComplexChannel_of_forall_forward_eq M₀ Z θs (meas k)
      (traj k) (stackedChannel net k) (hFit k)
  obtain ⟨_, hest, _, _⟩ := estMinSignalPower_eq_minSignalPower_of_phaseEquiv net wStar α
    (fun k ↦ let ⟨φ, _, _, hk⟩ := h1 k; ⟨φ, hk⟩)
  have hrms_feas : IsP1Feasible α θ_rms :=
    isP1Feasible_rmsReflection hθ (fun m k ↦ meas k m)
  have hrms_dom : ∀ m : Fin M, minSignalPower net (θs m) ≤ minSignalPower net θ_rms :=
    fun m ↦ minSignalPower_le_rmsReflection net θs (fun m' k ↦ meas k m')
      (fun m' k ↦ hmeas k m') m
  obtain ⟨t, ht, hfix⟩ :=
    exists_fixedPoint_iterate_refineSweep (estMinSignalPower wStar) α θ_rms hrms_feas
  refine ⟨t, ht, ?_⟩
  intro θ_final
  have hfinal : IsP1Feasible α θ_final :=
    isP1Feasible_iterate_refineSweep (estMinSignalPower wStar) α hrms_feas t
  have hmono_est : estMinSignalPower wStar θ_rms ≤ estMinSignalPower wStar θ_final :=
    le_iterate_refineSweep (estMinSignalPower wStar) α hrms_feas t
  have hmono_net : minSignalPower net θ_rms ≤ minSignalPower net θ_final := by
    simpa only [hest] using hmono_est
  have hcoord : ∀ (i : Fin N) (ψ : ℝ), ψ ∈ phaseAlphabet α →
      estMinSignalPower wStar (Function.update θ_final i ψ) ≤
        estMinSignalPower wStar θ_final :=
    (refineSweep_eq_self_iff_coordOptimal (estMinSignalPower wStar) α θ_final hfinal).mp hfix
  exact ⟨hfinal, hrms_dom, hmono_net, hfix, hcoord, le_p1OptVal_of_isP1Feasible net hfinal⟩

end EndToEndPipelines

section SimulationGeometryAndWitnesses

/-- Squared Euclidean distance formula in 3D Cartesian space `EuclideanSpace ℝ (Fin 3)`. -/
private lemma dist_sq_toLp_fin3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    dist (WithLp.toLp 2 ![a₁, b₁, c₁]) (WithLp.toLp 2 ![a₂, b₂, c₂]) ^ 2 =
      (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 + (c₁ - c₂) ^ 2 := by
  rw [dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  rfl

/-- Positivity helper: a nonnegative real number whose square is positive is strictly positive. -/
private lemma pos_of_sq_pos {d : ℝ} (hd : 0 ≤ d) (hsq : 0 < d ^ 2) : 0 < d := by
  by_contra! hle
  have hzero : d = 0 := le_antisymm hle hd
  rw [hzero] at hsq
  norm_num at hsq

/-- Section IV-A base station (BS) 3D Cartesian position $(50, -200, 20)$ in meters. -/
noncomputable def simBsPos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![50, -200, 20]

/-- Definitional unfolding of `simBsPos`. -/
lemma simBsPos_def : simBsPos = WithLp.toLp 2 ![50, -200, 20] := rfl

/-- Coordinate evaluation of `simBsPos`. -/
@[simp, grind =]
lemma simBsPos_apply (i : Fin 3) : simBsPos i = ![50, -200, 20] i := rfl

/-- Section IV-A IRS reference point 3D Cartesian position $(-2, -1, 0)$ in meters. -/
noncomputable def simIrsPos : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-2, -1, 0]

/-- Definitional unfolding of `simIrsPos`. -/
lemma simIrsPos_def : simIrsPos = WithLp.toLp 2 ![-2, -1, 0] := rfl

/-- Coordinate evaluation of `simIrsPos`. -/
@[simp, grind =]
lemma simIrsPos_apply (i : Fin 3) : simIrsPos i = ![-2, -1, 0] i := rfl

/-- Section IV-A user 3D Cartesian position $(x, y, 0)$ in meters within the user deployment
plane $z = 0$. -/
noncomputable def simUserPos (x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, 0]

/-- Definitional unfolding of `simUserPos`. -/
lemma simUserPos_def (x y : ℝ) : simUserPos x y = WithLp.toLp 2 ![x, y, 0] := rfl

/-- Coordinate evaluation of `simUserPos`. -/
@[simp, grind =]
lemma simUserPos_apply (x y : ℝ) (i : Fin 3) : simUserPos x y i = ![x, y, 0] i := rfl

/-- Exact squared 3D Euclidean distance $d_1^2 = 52^2 + 199^2 + 20^2 = 42705$ between the BS at
$(50, -200, 20)$ and the IRS at $(-2, -1, 0)$. -/
theorem sim_bs_irs_dist_sq : dist simBsPos simIrsPos ^ 2 = 42705 := by
  rw [simBsPos_def, simIrsPos_def, dist_sq_toLp_fin3]
  norm_num

/-- The 3D distance $d_1$ between the Section IV-A BS and IRS positions is strictly positive. -/
theorem sim_bs_irs_dist_pos : 0 < dist simBsPos simIrsPos :=
  pos_of_sq_pos dist_nonneg (by rw [sim_bs_irs_dist_sq]; norm_num)

/-- For every user position $(x, y, 0)$ in the ground plane $z = 0$, the 3D BS-to-user distance
$d_{0,k}$ is strictly positive because $z_{\mathrm{BS}} = 20 \ne 0$. -/
theorem sim_bs_user_dist_pos (x y : ℝ) : 0 < dist simBsPos (simUserPos x y) := by
  refine pos_of_sq_pos dist_nonneg ?_
  rw [simBsPos_def, simUserPos_def, dist_sq_toLp_fin3]
  nlinarith [sq_nonneg (50 - x), sq_nonneg (-200 - y)]

/-- Two-sided squared distance bounds $5 \le d_{2,k}^2 \le 265$ for any user $(x, y, 0)$ in the
Section IV-A square deployment region $[0, 10]^2 \times \{0\}$. -/
theorem sim_irs_user_dist_sq_bounds (x y : ℝ)
    (hx0 : 0 ≤ x) (hx10 : x ≤ 10) (hy0 : 0 ≤ y) (hy10 : y ≤ 10) :
    5 ≤ dist simIrsPos (simUserPos x y) ^ 2 ∧
      dist simIrsPos (simUserPos x y) ^ 2 ≤ 265 := by
  rw [simIrsPos_def, simUserPos_def, dist_sq_toLp_fin3]
  constructor <;> nlinarith

/-- For every user $(x, y, 0)$ in the Section IV-A square deployment region $[0, 10]^2 \times
\{0\}$, the 3D IRS-to-user distance $d_{2,k}$ is strictly positive. -/
theorem sim_irs_user_dist_pos (x y : ℝ)
    (hx0 : 0 ≤ x) (hx10 : x ≤ 10) (hy0 : 0 ≤ y) (hy10 : y ≤ 10) :
    0 < dist simIrsPos (simUserPos x y) :=
  pos_of_sq_pos dist_nonneg
    (lt_of_lt_of_le (by norm_num) (sim_irs_user_dist_sq_bounds x y hx0 hx10 hy0 hy10).1)

/-- Section IV-A $8 \times 8$ UPA steering vector squared Euclidean norm identity
$\|\boldsymbol{u}_{64}(\vartheta, \varphi)\|^2 = 64$. -/
theorem sim_upa_norm_sq (ϑ φ : ℝ) :
    ‖upaSteeringVecFlat ϑ φ 8 8‖ ^ 2 = 64 := by
  rw [norm_sq_upaSteeringVecFlat]
  norm_num

/-- Section IV-A Rician LoS/NLoS power weight normalization identities for
$\varepsilon_{BI} = 10$ and $\varepsilon_{IU_k} = 1$. -/
theorem sim_rician_weights :
    Real.sqrt ((10 : ℝ) / (1 + 10)) ^ 2 + Real.sqrt (1 / (1 + 10)) ^ 2 = 1 ∧
      Real.sqrt ((1 : ℝ) / (1 + 1)) ^ 2 + Real.sqrt (1 / (1 + 1)) ^ 2 = 1 :=
  ⟨rician_power_weights_sum_eq_one (by norm_num : (0 : ℝ) ≤ 10),
    rician_power_weights_sum_eq_one (by norm_num : (0 : ℝ) ≤ 1)⟩

/-- Section IV-A expected squared Euclidean norm identity for an $8 \times 8$ UPA Rician channel
with $L = 5$ NLoS paths, Rician factor $\varepsilon \ge 0$, and IRS-link distance $d > 0$:
$\mathbb{E}[\|\boldsymbol{h}\|^2] = 64 \cdot 10^{-3} d^{-2}$. -/
theorem sim_rician_expected_normSq {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (ℙ : Measure Ω)] {ε d : ℝ} (hε : 0 ≤ ε) (hd : 0 < d)
    (lam ϑ₀ φ₀ : ℝ) {κ : Fin 5 → Ω → ℂ} (h_indep : ProbabilityTheory.iIndepFun κ ℙ)
    (h_gauss : ∀ l : Fin 5, IsCircularComplexGaussian (pathLossGain (pathLossIRS d)) (κ l))
    (ϑ φ : Fin 5 → ℝ) :
    ∫ ω, ‖ricianChannel ε (losChannel (pathLossIRS d) d lam ϑ₀ φ₀ 8 8)
        (nlosChannel (fun l ↦ κ l ω) ϑ φ 8 8)‖ ^ 2 ∂ℙ =
      64 * (10 : ℝ) ^ (-3 : ℝ) * d ^ (-2 : ℝ) := by
  rw [integral_normSq_ricianChannel (by decide : 0 < 5) hε (pathLossIRS d) d lam ϑ₀ φ₀
    h_indep h_gauss ϑ φ 8 8, pathLossGain_pathLossIRS_eq hd]
  norm_num
  ring

/-- Suboptimal $1$-bit feasible reflection $[\pi, \pi]^T$ on `benchmarkNetwork` yields zero minimum
received signal power. -/
private lemma benchmarkNetwork_minSignalPower_pi_pi :
    minSignalPower benchmarkNetwork ![Real.pi, Real.pi] = 0 := by
  let θ_sub : Fin 2 → ℝ := ![Real.pi, Real.pi]
  have hnet : benchmarkNetwork = ⟨WithLp.toLp 2 ![1, Complex.I],
      ![⟨1, WithLp.toLp 2 ![1, 0]⟩, ⟨-1, WithLp.toLp 2 ![0, Complex.I]⟩],
      1, zero_le_one, 1, zero_lt_one⟩ := rfl
  have hpow0 : signalPower (stackedChannel benchmarkNetwork 0) (extReflectionVec θ_sub) = 0 := by
    rw [signalPower_apply, ← effectiveChannel_eq_inner, effectiveChannel_def, hnet]
    simp [θ_sub, reflectionMatrix_def, dotProduct, Matrix.mulVec_diagonal,
      Fin.sum_univ_two, Complex.exp_pi_mul_I]
  exact le_antisymm ((minSignalPower_le benchmarkNetwork θ_sub 0).trans hpow0.le)
    (minSignalPower_nonneg benchmarkNetwork θ_sub)

/-- On `benchmarkNetwork` under $1$-bit phase quantization ($\alpha = 1$), one sweep of
`refineSweep` maps the suboptimal configuration $[\pi, \pi]^T$ (minimum power $0$) directly to
the globally optimal fixed point $[2\pi, \pi]^T$ (minimum power $4$). -/
theorem benchmarkNetwork_refineSweep_eq :
    refineSweep (minSignalPower benchmarkNetwork) 1 ![Real.pi, Real.pi] =
        ![2 * Real.pi, Real.pi] ∧
      refineSweep (minSignalPower benchmarkNetwork) 1 ![2 * Real.pi, Real.pi] =
        ![2 * Real.pi, Real.pi] := by
  let f : (Fin 2 → ℝ) → ℝ := minSignalPower benchmarkNetwork
  let θ_sub : Fin 2 → ℝ := ![Real.pi, Real.pi]
  let θ_opt : Fin 2 → ℝ := ![2 * Real.pi, Real.pi]
  have hopt : IsP1Optimal benchmarkNetwork 1 θ_opt := benchmarkNetwork_optimal_and_optVal.1
  have hopt_feas : IsP1Feasible 1 θ_opt := hopt.1
  have hopt_val : f θ_opt = 4 := by
    have h := (isP1Optimal_iff_minSignalPower_eq_p1OptVal benchmarkNetwork 1 θ_opt).mp hopt
    exact h.2.trans benchmarkNetwork_optimal_and_optVal.2
  have hsub_val : f θ_sub = 0 := benchmarkNetwork_minSignalPower_pi_pi
  have hfix_opt : refineSweep f 1 θ_opt = θ_opt := by
    rw [refineSweep_eq_self_iff_coordOptimal f 1 θ_opt hopt_feas]
    intro i ψ hψ
    refine hopt.2 (Function.update θ_opt i ψ) fun j ↦ ?_
    rcases eq_or_ne j i with rfl | hji
    · simpa using hψ
    · rw [Function.update_of_ne hji]
      exact hopt_feas j
  have hupd_sub : Function.update θ_sub 0 (2 * Real.pi) = θ_opt := by
    ext i
    fin_cases i <;> simp [θ_sub, θ_opt]
  have hstep0 : refineCoord f 1 θ_sub 0 = θ_opt := by
    have hnot : ¬(θ_sub 0 ∈ phaseAlphabet 1 ∧
        ∀ ψ ∈ phaseAlphabet 1, f (Function.update θ_sub 0 ψ) ≤ f θ_sub) := by
      rintro ⟨_, hle⟩
      have h2pi := hle (2 * Real.pi) (two_pi_mem_phaseAlphabet 1)
      rw [hupd_sub, hopt_val, hsub_val] at h2pi
      norm_num at h2pi
    rw [refineCoord_def, ite_eq_right hnot]
    set ψStar : ℝ := Classical.choose ((phaseAlphabet 1).exists_max_image
      (fun ψ : ℝ ↦ f (Function.update θ_sub 0 ψ)) (phaseAlphabet_nonempty 1))
    have hspec := Classical.choose_spec ((phaseAlphabet 1).exists_max_image
      (fun ψ : ℝ ↦ f (Function.update θ_sub 0 ψ)) (phaseAlphabet_nonempty 1))
    have hmem : ψStar ∈ phaseAlphabet 1 := hspec.1
    have hmax : 4 ≤ f (Function.update θ_sub 0 ψStar) := by
      have hm := hspec.2 (2 * Real.pi) (two_pi_mem_phaseAlphabet 1)
      rwa [hupd_sub, hopt_val] at hm
    rw [phaseAlphabet_one_eq, Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with hpi | h2pi
    · have hupd_pi : Function.update θ_sub 0 ψStar = θ_sub := by
        ext i
        fin_cases i <;> simp [θ_sub, hpi]
      rw [hupd_pi, hsub_val] at hmax
      norm_num at hmax
    · rw [h2pi, hupd_sub]
  have hstep1 : refineCoord f 1 θ_opt 1 = θ_opt := by
    rw [refineCoord_def]
    refine ite_eq_left ⟨hopt_feas 1, fun ψ hψ ↦ hopt.2 (Function.update θ_opt 1 ψ) fun j ↦ ?_⟩
    rcases eq_or_ne j 1 with rfl | hj1
    · simpa using hψ
    · rw [Function.update_of_ne hj1]
      exact hopt_feas j
  have hsweep_sub : refineSweep f 1 θ_sub = θ_opt := by
    rw [refineSweep_def, Fin.foldl_succ, Fin.foldl_succ, Fin.foldl_zero]
    change refineCoord f 1 (refineCoord f 1 θ_sub 0) 1 = θ_opt
    rw [hstep0, hstep1]
  exact ⟨hsweep_sub, hfix_opt⟩

/-- Instantiation of both end-to-end NN-SDR-SR and NN-SR-RMS pipelines on `benchmarkNetwork`
under $1$-bit phase quantization ($\alpha = 1$), verifying joint satisfiability of all pipeline
hypotheses on a non-degenerate $2$-user $2$-element IRS network. -/
theorem benchmarkNetwork_endToEnd_witness :
    let θs : Fin 2 → Fin 2 → ℝ := ![ ![2 * Real.pi, Real.pi], ![Real.pi, 2 * Real.pi] ]
    let meas : Fin 2 → Fin 2 → ℝ := fun k m ↦
      signalPower (stackedChannel benchmarkNetwork k) (extReflectionVec (θs m))
    let traj : Fin 2 → ℕ → EuclideanSpace ℝ (Fin 6) := fun k ↦
      gdTrajectory 1 (lossGradient θs (meas k)) (realifyVec 2 (stackedChannel benchmarkNetwork k))
    (∀ m : Fin 2, IsP1Feasible 1 (θs m)) ∧
    (∀ (k : Fin 2) (x : EuclideanSpace ℝ (Fin 6)),
      (nnOfParams (selectedParams 1 1 θs (meas k) (traj k))).forward x =
        ‖WithLp.toLp 2 ((realChannelMatrix (stackedChannel benchmarkNetwork k)).vecMul x.ofLp)‖ ^
          2) ∧
    (∀ k : Fin 2,
      selectedComplexChannel 1 1 θs (meas k) (traj k) = stackedChannel benchmarkNetwork k) := by
  intro θs meas traj
  have hfeas : ∀ m : Fin 2, IsP1Feasible 1 (θs m) := by
    intro m i
    fin_cases m <;> fin_cases i <;> simp [θs, phaseAlphabet_one_eq]
  have hfit : ∀ (k : Fin 2) (x : EuclideanSpace ℝ (Fin 6)),
      (nnOfParams (selectedParams 1 1 θs (meas k) (traj k))).forward x =
        ‖WithLp.toLp 2 ((realChannelMatrix (stackedChannel benchmarkNetwork k)).vecMul x.ofLp)‖ ^
          2 := by
    intro k x
    rw [selectedParams_def]
    dsimp only [traj]
    rw [gdTrajectory_noiseless_fixed 1 θs (meas k) (stackedChannel benchmarkNetwork k) fun _ ↦ rfl,
      nnOfParams_realifyVec]
    rfl
  exact ⟨hfeas, hfit, fun k ↦
    selectedComplexChannel_noiseless_gd benchmarkNetwork 1 θs meas (fun _ _ ↦ rfl) k⟩

/-- **Joint Intended-Domain Non-Vacuity Theorem**: on the non-degenerate $2$-user, $2$-element
benchmark network `benchmarkNetwork`, all hypotheses and conclusions of the channel model,
discrete optimization (P1), matrix reformulation (P2), semidefinite relaxation (P2-SDR), RSRP
user power measurement expectation and Chebyshev concentration ($Q = 10$, $\sigma^2 = 1$),
backpropagation Fréchet derivative and stationary gradient point, and successive refinement
fixed-point convergence are simultaneously satisfied without degeneracy or vacuity. -/
theorem intended_domain_joint_nonvacuity :
    (stackedChannel benchmarkNetwork 0 ≠ stackedChannel benchmarkNetwork 1 ∧
      0 < p1OptVal benchmarkNetwork 1 ∧
      IsP1Feasible 1 ![Real.pi, Real.pi] ∧
      IsP1Optimal benchmarkNetwork 1 ![2 * Real.pi, Real.pi] ∧
      minSignalPower benchmarkNetwork ![Real.pi, Real.pi] <
        minSignalPower benchmarkNetwork ![2 * Real.pi, Real.pi]) ∧
    (minSignalPower benchmarkNetwork ![2 * Real.pi, Real.pi] = p1OptVal benchmarkNetwork 1 ∧
      p1OptVal benchmarkNetwork 1 = p2OptVal (stackedChannel benchmarkNetwork) 1 ∧
      p2OptVal (stackedChannel benchmarkNetwork) 1 =
        sdrOptVal (stackedChannel benchmarkNetwork)) ∧
    ((∃ (Ω : Type) (_ : MeasureSpace Ω) (_ : IsProbabilityMeasure (ℙ : Measure Ω))
        (noise : Fin 10 → Ω → ℂ),
        ProbabilityTheory.iIndepFun noise ℙ ∧
        (∀ q : Fin 10, IsCircularComplexGaussian 1 (noise q)) ∧
        (∀ k : Fin 2,
          ∫ ω, rsrpMeasurement 10
              (effectiveChannel benchmarkNetwork ![2 * Real.pi, Real.pi] k) 1 noise ω ∂ℙ =
            signalPower (stackedChannel benchmarkNetwork k)
              (extReflectionVec ![2 * Real.pi, Real.pi]) + 1) ∧
        (∀ (k : Fin 2) (ε : ℝ), 0 < ε →
          ℙ {ω | ε ≤ |rsrpMeasurement 10
              (effectiveChannel benchmarkNetwork ![2 * Real.pi, Real.pi] k) 1 noise ω -
            (signalPower (stackedChannel benchmarkNetwork k)
              (extReflectionVec ![2 * Real.pi, Real.pi]) + 1)|} ≤
            ENNReal.ofReal ((2 * signalPower (stackedChannel benchmarkNetwork k)
              (extReflectionVec ![2 * Real.pi, Real.pi]) + 1) / ((10 : ℝ) * ε ^ 2)))) ∧
      (let θs : Fin 2 → Fin 2 → ℝ := ![ ![2 * Real.pi, Real.pi], ![Real.pi, 2 * Real.pi] ]
       let meas : Fin 2 → Fin 2 → ℝ := fun k m ↦
         signalPower (stackedChannel benchmarkNetwork k) (extReflectionVec (θs m))
       ∀ k : Fin 2,
         let γStar := realifyVec 2 (stackedChannel benchmarkNetwork k)
         lossGradient θs (meas k) γStar = 0 ∧
           HasFDerivAt (trainingLoss θs (meas k))
             (0 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ) γStar) ∧
      (refineSweep (minSignalPower benchmarkNetwork) 1 ![Real.pi, Real.pi] =
          ![2 * Real.pi, Real.pi] ∧
        refineSweep (minSignalPower benchmarkNetwork) 1 ![2 * Real.pi, Real.pi] =
          ![2 * Real.pi, Real.pi] ∧
        ∃ t : ℕ, t ≤ 2 ^ (1 * 2) ∧
          refineSweep (minSignalPower benchmarkNetwork) 1
            ((refineSweep (minSignalPower benchmarkNetwork) 1)^[t] ![Real.pi, Real.pi]) =
            (refineSweep (minSignalPower benchmarkNetwork) 1)^[t] ![Real.pi, Real.pi])) := by
  let θ_sub : Fin 2 → ℝ := ![Real.pi, Real.pi]
  let θ_opt : Fin 2 → ℝ := ![2 * Real.pi, Real.pi]
  have hne_ch : stackedChannel benchmarkNetwork 0 ≠ stackedChannel benchmarkNetwork 1 := by
    intro heq
    have hnet : benchmarkNetwork = ⟨WithLp.toLp 2 ![1, Complex.I],
        ![⟨1, WithLp.toLp 2 ![1, 0]⟩, ⟨-1, WithLp.toLp 2 ![0, Complex.I]⟩],
        1, zero_le_one, 1, zero_lt_one⟩ := rfl
    have h0 := congr_arg (fun v : EuclideanSpace ℂ (Fin 3) ↦ v 0) heq
    rw [hnet] at h0
    simp only [stackedChannel_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.sqrt_one, Complex.ofReal_one, one_mul] at h0
    norm_num at h0
  have hopt_val : p1OptVal benchmarkNetwork 1 = 4 := benchmarkNetwork_optimal_and_optVal.2
  have hp1_pos : 0 < p1OptVal benchmarkNetwork 1 := by rw [hopt_val]; norm_num
  have hsub_feas : IsP1Feasible 1 θ_sub := by
    intro i
    fin_cases i <;> simp [θ_sub, phaseAlphabet_one_eq]
  have hopt : IsP1Optimal benchmarkNetwork 1 θ_opt := benchmarkNetwork_optimal_and_optVal.1
  have hmin_opt : minSignalPower benchmarkNetwork θ_opt = 4 :=
    ((isP1Optimal_iff_minSignalPower_eq_p1OptVal benchmarkNetwork 1 θ_opt).mp hopt).2.trans
      hopt_val
  have hmin_sub : minSignalPower benchmarkNetwork θ_sub = 0 :=
    benchmarkNetwork_minSignalPower_pi_pi
  have hsep : minSignalPower benchmarkNetwork θ_sub < minSignalPower benchmarkNetwork θ_opt := by
    rw [hmin_sub, hmin_opt]
    norm_num
  have hchain1 : minSignalPower benchmarkNetwork θ_opt = p1OptVal benchmarkNetwork 1 :=
    hmin_opt.trans hopt_val.symm
  have hchain2 : p1OptVal benchmarkNetwork 1 = p2OptVal (stackedChannel benchmarkNetwork) 1 :=
    (p1OptVal_eq_p2OptVal benchmarkNetwork 1).symm
  have hchain3 :
      p2OptVal (stackedChannel benchmarkNetwork) 1 =
        sdrOptVal (stackedChannel benchmarkNetwork) := by
    rw [← hchain2, hopt_val, benchmarkNetwork_sdrOptVal.2.1]
  refine ⟨⟨hne_ch, hp1_pos, hsub_feas, hopt, hsep⟩, ⟨hchain1, hchain2, hchain3⟩, ?_, ?_, ?_⟩
  · obtain ⟨Ω, instMS, instPM, noise, hindep, hgauss⟩ :=
      exists_iIndepFun_isCircularComplexGaussian 10 zero_le_one
    refine ⟨Ω, instMS, instPM, noise, hindep, hgauss, fun k ↦ ?_, fun k ε hε ↦ ?_⟩
    · have hs : ‖(1 : ℂ)‖ ^ 2 = 1 := by norm_num
      have hnorm : ‖effectiveChannel benchmarkNetwork θ_opt k‖ ^ 2 =
          signalPower (stackedChannel benchmarkNetwork k) (extReflectionVec θ_opt) := by
        rw [effectiveChannel_eq_inner, signalPower_apply]
      rw [integral_rsrpMeasurement_eq 10 (effectiveChannel benchmarkNetwork θ_opt k) 1 hs hgauss,
        hnorm]
    · have hs : ‖(1 : ℂ)‖ ^ 2 = 1 := by norm_num
      have hnorm : ‖effectiveChannel benchmarkNetwork θ_opt k‖ ^ 2 =
          signalPower (stackedChannel benchmarkNetwork k) (extReflectionVec θ_opt) := by
        rw [effectiveChannel_eq_inner, signalPower_apply]
      have hprob := prob_abs_rsrpMeasurement_sub_ge 10
        (effectiveChannel benchmarkNetwork θ_opt k) 1 hs hindep hgauss hε
      rw [hnorm] at hprob
      simpa only [mul_one, one_pow, Nat.cast_ofNat] using hprob
  · intro θs meas k γStar
    have hgrad : lossGradient θs (meas k) γStar = 0 :=
      lossGradient_noiseless_eq_zero θs (meas k) (stackedChannel benchmarkNetwork k)
        fun _ ↦ rfl
    refine ⟨hgrad, ?_⟩
    have hf := hasFDerivAt_trainingLoss θs (meas k) γStar
    have hzero : innerSL ℝ (lossGradient θs (meas k) γStar) =
        (0 : EuclideanSpace ℝ (Fin 6) →L[ℝ] ℝ) := by
      rw [hgrad, map_zero]
    exact hzero ▸ hf
  · refine ⟨benchmarkNetwork_refineSweep_eq.1, benchmarkNetwork_refineSweep_eq.2,
      1, by decide, ?_⟩
    simp only [Function.iterate_one, benchmarkNetwork_refineSweep_eq.1,
      benchmarkNetwork_refineSweep_eq.2]

end SimulationGeometryAndWitnesses

end Papers.arxiv_2309_08275
