module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prathamesh Mayekar, Jonathan Scarlett,
   Vincent Y. F. Tan, "Communication-Constrained Bandits under Additive Gaussian Noise",
   arXiv:2304.12680 (v2), https://arxiv.org/abs/2304.12680. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12680.UCBRegret

/-!
# Centered Amplitude Scaling (`CAS`) and Zero-Side-Information UCB (`UCB0`)

This module formalizes Section 4.1 (`\CAS`) and Section 4.2 (Algorithm 1 `\ref{a:ZSUCB}` and
Theorem 4.1 `\ref{t:UCB0}`) of Mayekar, Scarlett, and Tan (`arXiv:2304.12680v2`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2304.12680».casEncode`, `Papers.«arxiv-2304.12680».casDecode`: Centered Amplitude
  Scaling encoder $C_{\mathrm{CAS}}(X, S; \theta) = \theta (X - S)$ and decoder
  $D_{\mathrm{CAS}}(Y, S; \theta) = Y / \theta + S$.
* `Papers.«arxiv-2304.12680».casEncode_second_moment_le`: second-moment power constraint bound
  $\mathbb{E}[C_{\mathrm{CAS}}(X, S; \theta)^2] \le P$ for $\theta = \sqrt{P} / M$.
* `Papers.«arxiv-2304.12680».casDecode_subgaussian`: sub-Gaussian variance factor
  $c + \sigma^2 / \theta^2$ of
  $D_{\mathrm{CAS}}(C_{\mathrm{CAS}}(X, S; \theta) + Z, S; \theta) - \mu$.
* `Papers.«arxiv-2304.12680».ucb0Algorithm`, `Papers.«arxiv-2304.12680».ucb0Scheme`: Algorithm 1
  (`UCB0` with `CAS` encoding and zero side information).
* `Papers.«arxiv-2304.12680».ucb0_power_and_regret`: Theorem 4.1 (`\ref{t:UCB0}`), proving both
  conditional and unconditional power constraints and the regret bound
  $8\sqrt{B^2 / \mathrm{SNR} + 1}\sqrt{KT \ln T} + 6KB$.
-/

@[expose] public section

namespace Papers.arxiv_2304_12680

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

/-! ### Section 4.1: Centered Amplitude Scaling (`CAS`) -/

section CenteredAmplitudeScaling

/-- Centered Amplitude Scaling (`CAS`) encoder
$C_{\mathrm{CAS}}(x, s; \theta) := \theta (x - s)$. -/
def casEncode (θ x s : ℝ) : ℝ := θ * (x - s)

theorem casEncode_def (θ x s : ℝ) : casEncode θ x s = θ * (x - s) := rfl

/-- Centered Amplitude Scaling (`CAS`) decoder
$D_{\mathrm{CAS}}(y, s; \theta) := y / \theta + s$. -/
noncomputable def casDecode (θ y s : ℝ) : ℝ := y / θ + s

theorem casDecode_def (θ y s : ℝ) : casDecode θ y s = y / θ + s := rfl

/-- Transmission through `casEncode`, additive noise `z`, and `casDecode` recovers `x + z / θ`
for any nonzero scaling factor `θ ≠ 0`. -/
theorem casDecode_casEncode_add_noise {θ x s z : ℝ} (hθ : θ ≠ 0) :
    casDecode θ (casEncode θ x s + z) s = x + z / θ := by
  dsimp [casDecode, casEncode]
  field_simp [hθ]
  ring

/-- Second-moment power bound for `casEncode`: if $\mathbb{E}[(X - s)^2] \le M^2$ with `0 < M`,
`0 ≤ P`, and $\theta = \sqrt{P} / M$, then $\mathbb{E}[C_{\mathrm{CAS}}(X, s; \theta)^2] \le P$. -/
theorem casEncode_second_moment_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X : Ω → ℝ} {s M P θ : ℝ} (hM : 0 < M) (hP : 0 ≤ P) (hθ : θ = Real.sqrt P / M)
    (hX2 : ∫ ω, (X ω - s) ^ 2 ∂μ ≤ M ^ 2) :
    ∫ ω, casEncode θ (X ω) s ^ 2 ∂μ ≤ P := by
  have hfun : (fun ω ↦ casEncode θ (X ω) s ^ 2) = fun ω ↦ θ ^ 2 * (X ω - s) ^ 2 := by
    ext ω
    dsimp [casEncode]
    ring
  rw [hfun, integral_const_mul]
  have hθ_sq : θ ^ 2 = P / M ^ 2 := by
    rw [hθ, div_pow, Real.sq_sqrt hP]
  calc θ ^ 2 * ∫ ω, (X ω - s) ^ 2 ∂μ
      ≤ θ ^ 2 * M ^ 2 := mul_le_mul_of_nonneg_left hX2 (sq_nonneg θ)
    _ = (P / M ^ 2) * M ^ 2 := by rw [hθ_sq]
    _ = P := div_mul_cancel₀ P (sq_pos_of_pos hM).ne'

/-- Sub-Gaussian concentration of `casDecode` after AWGN corruption: if `X - m` has a sub-Gaussian
MGF with variance factor `c`, `Z ~ gaussianReal 0 vNoise` is independent of `X`, and `θ ≠ 0`,
then `casDecode θ (casEncode θ (X ω) s + Z ω) s - m` has a sub-Gaussian MGF with variance factor
`c + vNoise / θ ^ 2`. -/
theorem casDecode_subgaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Z : Ω → ℝ} {m c : ℝ} {vNoise : ℝ≥0} {θ s : ℝ}
    (hc : 0 ≤ c) (hθ : θ ≠ 0)
    (hX : HasSubgaussianMGF (fun ω ↦ X ω - m) (NNReal.mk c hc) μ)
    (hZ : HasLaw Z (gaussianReal 0 vNoise) μ)
    (hindep : IndepFun X Z μ) :
    HasSubgaussianMGF (fun ω ↦ casDecode θ (casEncode θ (X ω) s + Z ω) s - m)
      (NNReal.mk (c + (vNoise : ℝ) / θ ^ 2) (by positivity)) μ := by
  have hind' : IndepFun (fun ω ↦ X ω - m) Z μ :=
    hindep.comp (measurable_id.sub measurable_const) measurable_id
  have hadd := HasSubgaussianMGF.add_const_mul_gaussian (a := θ⁻¹) hX hZ hind'
  have hparam : NNReal.mk c hc + NNReal.mk (θ⁻¹ ^ 2) (sq_nonneg _) * vNoise =
      NNReal.mk (c + (vNoise : ℝ) / θ ^ 2) (by positivity) := by
    ext
    simp only [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mk]
    field_simp [hθ]
  have hfun : (fun ω ↦ (X ω - m) + θ⁻¹ * Z ω) =
      fun ω ↦ casDecode θ (casEncode θ (X ω) s + Z ω) s - m := by
    ext ω
    rw [casDecode_casEncode_add_noise hθ]
    ring
  rwa [hparam, hfun] at hadd

end CenteredAmplitudeScaling

/-! ### Section 4.2: Algorithm 1 (`UCB0`) and Theorem 4.1 -/

section UCB0Algorithm

/-- Scaling parameter $\theta = \sqrt{P} / B$ used by `UCB0`. -/
noncomputable def ucb0Theta (P B : ℝ) : ℝ := Real.sqrt P / B

/-- Exploration parameter $\eta = B^2 / \mathrm{SNR} + 1$ used by `UCB0`. -/
noncomputable def ucb0Eta (P : ℝ) (vNoise : ℝ≥0) (B : ℝ) : ℝ := B ^ 2 / snr P vNoise + 1

/-- Algorithm 1 (`UCB0`): zero-side-information (`S_t = 0`) UCB bandit algorithm with exploration
parameter $\eta = B^2 / \mathrm{SNR} + 1$ and `CAS` decoder $D_{\mathrm{CAS}}(Y_t, 0; \theta)$. -/
noncomputable def ucb0Algorithm {K T : ℕ} [NeZero K] (P : ℝ) (vNoise : ℝ≥0) (B : ℝ) :
    BanditAlgorithm Unit K ℝ T where
  arm t _ h := ucbSelectArmDecoded 0 (ucb0Eta P vNoise B) t
    (fun _ y ↦ casDecode (ucb0Theta P B) y 0) h
  sideInfo _ _ _ := 0
  decode _ _ _ y s := casDecode (ucb0Theta P B) y s

/-- Joint communication scheme (`UCB0` learner + `CAS` encoder $C_{\mathrm{CAS}}(X, 0; \theta)$
with $\theta = \sqrt{P} / B$). -/
noncomputable def ucb0Scheme {K T : ℕ} [NeZero K] (P : ℝ) (vNoise : ℝ≥0) (B : ℝ) :
    ChannelScheme Unit K ℝ T where
  μalg := Measure.dirac ()
  isProb_alg := inferInstance
  alg := ucb0Algorithm P vNoise B
  enc _ x _ := casEncode (ucb0Theta P B) x 0
  measurable_arm t := (measurable_ucbSelectArmDecoded 0 (ucb0Eta P vNoise B) t
    (fun _ y ↦ casDecode (ucb0Theta P B) y 0)
    (fun _ ↦ (measurable_id.div_const _).add measurable_const)).comp measurable_snd
  measurable_sideInfo _ := measurable_const
  measurable_decode _ := ((measurable_fst.comp measurable_snd).div_const _).add
    (measurable_snd.comp measurable_snd)
  measurable_enc _ := measurable_const.mul (measurable_fst.sub measurable_const)

/-- `ucb0Scheme` satisfies the per-round conditional power constraint at all rounds `t : Fin T`
for any `0 < B` and `0 ≤ P`. -/
theorem ucb0_condPowerConstraint {K T : ℕ} [NeZero K] {B P : ℝ} (vNoise : ℝ≥0)
    (hB : 0 < B) (hP : 0 ≤ P) :
    SatisfiesCondPowerConstraint K B P (ucb0Scheme (K := K) (T := T) P vNoise B).enc := by
  intro ν _ k _
  dsimp [ucb0Scheme]
  refine ⟨?_, ?_⟩
  · dsimp [casEncode]
    have hfun : (fun x : ℝ ↦ (ucb0Theta P B * (x - 0)) ^ 2) =
        fun x : ℝ ↦ ucb0Theta P B ^ 2 * x ^ 2 := by
      ext x; ring
    rw [hfun]
    exact ((ν.arm_valid k).integrable_sq).const_mul _
  · refine casEncode_second_moment_le hB hP rfl ?_
    have hdiff : (fun x : ℝ ↦ (x - (0 : ℝ)) ^ 2) = fun x : ℝ ↦ x ^ 2 := by
      ext x; ring
    rw [hdiff]
    exact (ν.arm_valid k).second_moment_le

/-- `ucb0Scheme` satisfies the unconditional power constraint (`\eqref{eq:Power_Constraint}`) at
all rounds `t : Fin T` for any `0 < B` and `0 ≤ P`. -/
theorem ucb0_powerConstraint {K T : ℕ} [NeZero K] {B P : ℝ} (vNoise : ℝ≥0)
    (hB : 0 < B) (hP : 0 ≤ P) :
    SatisfiesPowerConstraint B P vNoise (ucb0Scheme (K := K) (T := T) P vNoise B) :=
  (ucb0_condPowerConstraint vNoise hB hP).to_satisfiesPowerConstraint vNoise _

/-- Regret upper bound of `UCB0` with `CAS` encoding (Theorem 4.1, `\ref{t:UCB0}`):
$R_T(\nu, \mathrm{UCB0}, \mathrm{CAS}) \le 8\sqrt{B^2 / \mathrm{SNR} + 1}\sqrt{KT \ln T} + 6KB$. -/
theorem ucb0_regret_bound {K T : ℕ} [NeZero K] {B P : ℝ} {vNoise : ℝ≥0}
    (hB : 0 < B) (hP : 0 < P) (hv : 0 < vNoise) (ν : BanditInstance K B) :
    expectedRegret (ucb0Scheme (K := K) (T := T) P vNoise B) ν vNoise ≤
      8 * Real.sqrt (B ^ 2 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) + 6 * K * B := by
  let sch := ucb0Scheme (K := K) (T := T) P vNoise B
  have : IsProbabilityMeasure sch.μalg := sch.isProb_alg
  have hθ_ne : ucb0Theta P B ≠ 0 := by
    dsimp [ucb0Theta]
    exact div_ne_zero (Real.sqrt_pos.mpr hP).ne' hB.ne'
  have hsnr_pos : 0 < snr P vNoise := snr_pos hP hv
  have hη_pos : 0 < ucb0Eta P vNoise B := by
    dsimp [ucb0Eta]
    positivity
  have hucb : IsUCBFrom sch 0 (ucb0Eta P vNoise B) := by
    refine isUCBFrom_of_ucbSelectArmDecoded sch 0 (ucb0Eta P vNoise B)
      (fun _ _ _ y ↦ casDecode (ucb0Theta P B) y 0)
      (fun _ _ _ _ ↦ rfl)
      (fun t _ ω s hs ↦ ?_)
    have hsim := simulatePrefix_eq_of_le sch.alg sch.enc ω t.isLt.le le_rfl ⟨s.val, hs⟩
    have hrun : (simulatePrefix sch.alg sch.enc ω t.val t.isLt.le ⟨s.val, hs⟩).2 =
        channelOutput sch.alg sch.enc s ω := by
      rw [← hsim, ← runTranscript_def, runTranscript_eq_channelOutput]
    rw [hrun]
    rfl
  let W : Fin T → Fin K → GameSampleSpace Unit K T → ℝ :=
    fun t k ω ↦ casDecode (ucb0Theta P B) (casEncode (ucb0Theta P B) (ω.2.1 (t, k)) 0 + ω.2.2 t) 0
  have hW_indep : ∀ t : Fin T, ∀ k : Fin K,
      IndepFun (fun ω ↦ (ω.1, simulatePrefix sch.alg sch.enc ω t.val t.isLt.le)) (W t k)
        (@protocolMeasure Unit _ K T 1 B sch.μalg sch.isProb_alg ν vNoise) := by
    intro t k
    let φ : (Fin K → ℝ) × ℝ → ℝ := fun q ↦
      casDecode (ucb0Theta P B) (casEncode (ucb0Theta P B) (q.1 k) 0 + q.2) 0
    have hφ : Measurable φ := by
      dsimp [φ, casDecode, casEncode]
      have hk : Measurable (fun q : (Fin K → ℝ) × ℝ ↦ q.1 k) :=
        (measurable_pi_apply k).comp measurable_fst
      exact (((measurable_const.mul (hk.sub measurable_const)).add measurable_snd).div_const _).add
        measurable_const
    exact (indepFun_simulatePrefix_round sch ν vNoise t).comp measurable_id hφ
  have hW_subg : ∀ t : Fin T, ∀ k : Fin K,
      HasSubgaussianMGF (fun ω ↦ W t k ω - ν.mean k)
        (NNReal.mk (ucb0Eta P vNoise B) hη_pos.le)
        (@protocolMeasure Unit _ K T 1 B sch.μalg sch.isProb_alg ν vNoise) := by
    intro t k
    have hlawX := hasLaw_reward_protocolMeasure sch.μalg ν vNoise t k
    have hlawZ := hasLaw_noise_protocolMeasure sch.μalg ν vNoise t
    have h1 : HasSubgaussianMGF (fun x : ℝ ↦ x - ν.mean k) 1 (ν.armDist k) :=
      (ν.arm_valid k).subgaussian_centered
    have hX : HasSubgaussianMGF (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (t, k) - ν.mean k)
        (NNReal.mk 1 zero_le_one)
        (@protocolMeasure Unit _ K T 1 B sch.μalg sch.isProb_alg ν vNoise) := by
      refine ⟨fun lam ↦ ?_, fun lam ↦ ?_⟩
      · have hi := h1.integrable_exp_mul lam
        rw [← hlawX.map_eq] at hi
        exact (integrable_map_measure hi.aestronglyMeasurable hlawX.aemeasurable).mp hi
      · have hmgf : mgf (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (t, k) - ν.mean k)
            (@protocolMeasure Unit _ K T 1 B sch.μalg sch.isProb_alg ν vNoise) lam =
            mgf (fun x : ℝ ↦ x - ν.mean k) (ν.armDist k) lam := by
          rw [mgf, mgf, ← hlawX.map_eq, integral_map hlawX.aemeasurable (by fun_prop)]
        rw [hmgf]
        exact h1.mgf_le lam
    have hindXZ : IndepFun
        (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (t, k))
        (fun ω : GameSampleSpace Unit K T ↦ ω.2.2 t)
        (@protocolMeasure Unit _ K T 1 B sch.μalg sch.isProb_alg ν vNoise) :=
      indepFun_reward_noise_protocolMeasure sch.μalg ν vNoise t k
    have hdec := casDecode_subgaussian (s := 0) zero_le_one hθ_ne hX hlawZ hindXZ
    have hparam : NNReal.mk (1 + (vNoise : ℝ) / ucb0Theta P B ^ 2) (by positivity) =
        NNReal.mk (ucb0Eta P vNoise B) hη_pos.le := by
      ext
      simp only [NNReal.coe_mk, ucb0Eta, ucb0Theta, snr_def]
      rw [div_pow, Real.sq_sqrt hP.le]
      have hvR : (vNoise : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hv).ne'
      field_simp [hP.ne', hB.ne', hvR]
      ring
    rwa [hparam] at hdec
  have hW_eq : ∀ t : Fin T, ∀ k : Fin K, ∀ ω,
      chosenArm sch.alg sch.enc t ω = k → decodedReward sch.alg sch.enc t ω = W t k ω := by
    intro t k ω harm
    simp only [decodedReward_def, channelOutput_def, encodedSymbol_def, chosenSideInfo_def, W]
    rw [harm]
    simp only [sch, ucb0Scheme, ucb0Algorithm]
  have hreg := ucb_phase_regret_bound hB.le hη_pos sch hucb ν vNoise W
    hW_indep hW_subg hW_eq
  have hsqrt_split : Real.sqrt (ucb0Eta P vNoise B * K * T * Real.log T) =
      Real.sqrt (B ^ 2 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) := by
    have hassoc : ucb0Eta P vNoise B * K * T * Real.log T =
        (B ^ 2 / snr P vNoise + 1) * (K * T * Real.log T) := by
      dsimp [ucb0Eta]; ring
    rw [hassoc, Real.sqrt_mul (by positivity)]
  calc expectedRegret sch ν vNoise
      ≤ 8 * Real.sqrt (ucb0Eta P vNoise B * K * T * Real.log T) + 6 * K * B := hreg
    _ = 8 * Real.sqrt (B ^ 2 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) + 6 * K * B := by
        rw [hsqrt_split]; ring

/-- Combined Theorem 4.1 (`\ref{t:UCB0}`): `UCB0` with `CAS` encoding satisfies both the
conditional and unconditional power constraints at all rounds and achieves regret at most
$8\sqrt{B^2 / \mathrm{SNR} + 1}\sqrt{KT \ln T} + 6KB$. -/
theorem ucb0_power_and_regret {K T : ℕ} [NeZero K] {B P : ℝ} {vNoise : ℝ≥0}
    (hB : 0 < B) (hP : 0 < P) (hv : 0 < vNoise) :
    SatisfiesCondPowerConstraint K B P (ucb0Scheme (K := K) (T := T) P vNoise B).enc ∧
    SatisfiesPowerConstraint B P vNoise (ucb0Scheme (K := K) (T := T) P vNoise B) ∧
    ∀ ν : BanditInstance K B,
      expectedRegret (ucb0Scheme (K := K) (T := T) P vNoise B) ν vNoise ≤
        8 * Real.sqrt (B ^ 2 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) + 6 * K * B :=
  ⟨ucb0_condPowerConstraint vNoise hB hP.le,
   ucb0_powerConstraint vNoise hB hP.le,
   ucb0_regret_bound hB hP hv⟩

/-- Minimax regret upper bound induced by `UCB0` with `CAS` encoding (`\ref{t:UCB0}`):
for `1 ≤ B`, `0 < P`, and `0 < vNoise`,
`minimaxRegret K T B P vNoise ≤ 8 * √(B^2 / SNR + 1) * √(K * T * ln T) + 6 * K * B`. -/
theorem ucb0_minimax_upper {K T : ℕ} [NeZero K] {B P : ℝ} {vNoise : ℝ≥0}
    (hB : 1 ≤ B) (hP : 0 < P) (hv : 0 < vNoise) :
    minimaxRegret K T B P vNoise ≤
      8 * Real.sqrt (B ^ 2 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) + 6 * K * B := by
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  exact minimaxRegret_le_of_powerConstraint hB
    (ucb0Scheme (K := K) (T := T) P vNoise B)
    (ucb0_powerConstraint vNoise hB_pos hP.le)
    (ucb0_regret_bound hB_pos hP hv)

/-- Non-vacuity witness for Theorem 4.1 (`ucb0_power_and_regret`): for `K = 2`, `B = 2`,
`P = 1`, `vNoise = 1`, and `T = 10`, `ucb0Scheme` satisfies both power constraints and achieves
the Theorem 4.1 regret bound on a non-degenerate `2`-arm Gaussian bandit instance with distinct
arm means `0` and `1`. -/
theorem ucb0_nonvacuous :
    ∃ ν : BanditInstance 2 2,
      ν.mean 0 < ν.mean 1 ∧
      SatisfiesCondPowerConstraint 2 2 1
        (ucb0Scheme (K := 2) (T := 10) 1 1 2).enc ∧
      SatisfiesPowerConstraint 2 1 1
        (ucb0Scheme (K := 2) (T := 10) 1 1 2) ∧
      expectedRegret (ucb0Scheme (K := 2) (T := 10) 1 1 2) ν 1 ≤
        8 * Real.sqrt ((2 : ℝ) ^ 2 / snr 1 1 + 1) *
          Real.sqrt ((2 : ℕ) * (10 : ℕ) * Real.log (10 : ℕ)) + 6 * (2 : ℕ) * 2 := by
  let ν : BanditInstance 2 2 := {
    armDist := ![gaussianReal 0 1, gaussianReal 1 1]
    arm_valid := fun k ↦ by
      fin_cases k
      · exact IsArmRewardDist.of_gaussianReal (by norm_num)
      · exact IsArmRewardDist.of_gaussianReal (by norm_num)
  }
  have hmean0 : ν.mean 0 = 0 := by
    rw [SubgaussianBanditInstance.mean_def, armMean_def]
    simp [ν, integral_id_gaussianReal]
  have hmean1 : ν.mean 1 = 1 := by
    rw [SubgaussianBanditInstance.mean_def, armMean_def]
    simp [ν, integral_id_gaussianReal]
  obtain ⟨hcond, hpow, hreg⟩ :=
    ucb0_power_and_regret (K := 2) (T := 10) (B := 2) (P := 1) (vNoise := 1)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨ν, by linarith, hcond, hpow, hreg ν⟩

end UCB0Algorithm

end Papers.arxiv_2304_12680
