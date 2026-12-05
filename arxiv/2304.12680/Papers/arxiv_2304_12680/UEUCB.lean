module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prathamesh Mayekar, Jonathan Scarlett,
   Vincent Y. F. Tan, "Communication-Constrained Bandits under Additive Gaussian Noise",
   arXiv:2304.12680 (v1), https://arxiv.org/abs/2304.12680. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12680.TwoPhaseHelpers

/-!
# Uniform Exploration–Upper Confidence Bound (`UEUCB`)

This module formalizes Section 4.3 (Algorithm 2 `\ref{a:UEUCB}` and Theorem 4.2 `\ref{t:UEUCB}`)
of Mayekar, Scarlett, and Tan (`arXiv:2304.12680v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2304.12680».ueucbTau`, `Papers.«arxiv-2304.12680».ueucbTheta1`,
  `Papers.«arxiv-2304.12680».ueucbTheta2`, `Papers.«arxiv-2304.12680».ueucbEta2`:
  algorithm parameters $\tau = \max(1, \lceil B^2/\mathrm{SNR} + 1 \rceil)$,
  $\theta_1 = \sqrt{P}/B$, $\theta_2 = \sqrt{P/2}$, and $\eta_2 = 2/\mathrm{SNR} + 1$.
* `Papers.«arxiv-2304.12680».ueucbPhase1Est`: end-of-Phase-1 empirical mean estimator
  $\hat{\mu}_k$ computed from the $K \tau$ uniform-exploration rounds.
* `Papers.«arxiv-2304.12680».ueucbAlgorithm`, `Papers.«arxiv-2304.12680».ueucbScheme`: Algorithm 2
  (`UEUCB` with two-phase `CAS` encoding).
* `Papers.«arxiv-2304.12680».ueucb_power_and_regret`,
  `Papers.«arxiv-2304.12680».ueucb_regret_bound_exact`,
  `Papers.«arxiv-2304.12680».ueucb_minimax_upper`,
  `Papers.«arxiv-2304.12680».ueucb_nonvacuous`: Theorem 4.2 (`\ref{t:UEUCB}`), proving the
  per-round power constraint at all rounds, the two-phase and exact regret upper bounds,
  the induced minimax regret upper bound, and a concrete non-vacuity witness.
-/

@[expose] public section

namespace Papers.arxiv_2304_12680

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

/-! ### Section 4.3: Algorithm 2 (`UEUCB`) and Theorem 4.2 -/

section UEUCBAlgorithm

/-- Per-arm uniform exploration length $\tau = \max(1, \lceil B^2 / \mathrm{SNR} + 1 \rceil)$ in
Phase 1 of `UEUCB` (equal to $\lceil B^2 / \mathrm{SNR} + 1 \rceil$ whenever `0 ≤ P` and
`0 < vNoise`). -/
noncomputable def ueucbTau (P : ℝ) (vNoise : ℝ≥0) (B : ℝ) : ℕ :=
  max 1 (Nat.ceil (B ^ 2 / snr P vNoise + 1))

/-- Phase-1 `CAS` scaling factor $\theta_1 = \sqrt{P} / B$ in `UEUCB`. -/
noncomputable def ueucbTheta1 (P B : ℝ) : ℝ := Real.sqrt P / B

/-- Phase-2 `CAS` scaling factor $\theta_2 = \sqrt{P / 2}$ in `UEUCB`. -/
noncomputable def ueucbTheta2 (P : ℝ) : ℝ := Real.sqrt (P / 2)

/-- Phase-2 UCB exploration parameter $\eta_2 = 2 / \mathrm{SNR} + 1$ in `UEUCB`. -/
noncomputable def ueucbEta2 (P : ℝ) (vNoise : ℝ≥0) : ℝ := 2 / snr P vNoise + 1

/-- End-of-Phase-1 empirical mean estimate $\hat{\mu}_k$ formed by `UEUCB` from the first
$K \tau$ rounds of history. -/
noncomputable def ueucbPhase1Est {K : ℕ} (P : ℝ) (vNoise : ℝ≥0) (B : ℝ)
    (h : History K (K * ueucbTau P vNoise B)) (k : Fin K) : ℝ :=
  let τ := ueucbTau P vNoise B
  (1 / (τ : ℝ)) * ∑ r : Fin τ,
    let idx : Fin (K * τ) := ⟨k.val * τ + r.val, by
      have hk1 : (k.val + 1) * τ ≤ K * τ := Nat.mul_le_mul_right τ k.isLt
      have hk2 : k.val * τ + τ ≤ K * τ := by linarith
      omega⟩
    casDecode (ueucbTheta1 P B) (h idx).2 0

theorem measurable_ueucbPhase1Est {K : ℕ} (P : ℝ) (vNoise : ℝ≥0) (B : ℝ) (k : Fin K) :
    Measurable (fun h : History K (K * ueucbTau P vNoise B) ↦
      ueucbPhase1Est P vNoise B h k) := by
  dsimp [ueucbPhase1Est]
  simp_rw [casDecode_def]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦ ?_)
  exact ((measurable_snd.comp (measurable_pi_apply _)).div_const _).add measurable_const

/-- Algorithm 2 (`UEUCB`): two-phase bandit algorithm performing uniform exploration with zero
side information and scaling $\theta_1 = \sqrt{P} / B$ for $K \tau$ rounds, followed by UCB with
exploration parameter $\eta_2 = 2 / \mathrm{SNR} + 1$, side information $S_t = \hat{\mu}_{A_t}$,
and `CAS` decoder with scaling $\theta_2 = \sqrt{P / 2}$. -/
noncomputable def ueucbAlgorithm {K T : ℕ} [NeZero K] (P : ℝ) (vNoise : ℝ≥0) (B : ℝ) :
    BanditAlgorithm Unit K ℝ T where
  arm t _ h :=
    let τ := ueucbTau P vNoise B
    if ht : t.val < K * τ then
      ⟨t.val / τ,
        (Nat.div_lt_iff_lt_mul (lt_of_lt_of_le zero_lt_one (le_max_left 1 _))).mpr ht⟩
    else
      ucbSelectArmDecoded (K * τ) (ueucbEta2 P vNoise) t
        (fun s y ↦ if K * τ ≤ s.val then
          casDecode (ueucbTheta2 P) y
            (ueucbPhase1Est P vNoise B (prefixHistory h (not_lt.mp ht)) (h s).1) else 0) h
  sideInfo t _ h :=
    let τ := ueucbTau P vNoise B
    if ht : t.val < K * τ then 0
    else
      let a := ucbSelectArmDecoded (K * τ) (ueucbEta2 P vNoise) t
        (fun s y ↦ if K * τ ≤ s.val then
          casDecode (ueucbTheta2 P) y
            (ueucbPhase1Est P vNoise B (prefixHistory h (not_lt.mp ht)) (h s).1) else 0) h
      ueucbPhase1Est P vNoise B (prefixHistory h (not_lt.mp ht)) a
  decode t _ _ y s :=
    if t.val < K * ueucbTau P vNoise B then casDecode (ueucbTheta1 P B) y s
    else casDecode (ueucbTheta2 P) y s

/-- Joint communication scheme (`UEUCB` learner + two-phase `CAS` encoder). -/
noncomputable def ueucbScheme {K T : ℕ} [NeZero K] (P : ℝ) (vNoise : ℝ≥0) (B : ℝ) :
    ChannelScheme Unit K ℝ T where
  μalg := Measure.dirac ()
  isProb_alg := inferInstance
  alg := ueucbAlgorithm P vNoise B
  enc t x s :=
    if t.val < K * ueucbTau P vNoise B then casEncode (ueucbTheta1 P B) x s
    else casEncode (ueucbTheta2 P) x s
  measurable_arm t := by
    dsimp [ueucbAlgorithm]
    split_ifs with ht
    · exact measurable_const
    · have hdec_meas : ∀ s : Fin t.val,
          Measurable (fun p : History K t.val × ℝ ↦
            if hs : K * ueucbTau P vNoise B ≤ s.val then
              casDecode (ueucbTheta2 P) p.2
                (ueucbPhase1Est P vNoise B (prefixHistory p.1 (not_lt.mp ht)) (p.1 s).1)
            else 0) := by
        intro s
        split_ifs with hs
        · classical
          have heval : Measurable (fun p : History K t.val × ℝ ↦
              ueucbPhase1Est P vNoise B (prefixHistory p.1 (not_lt.mp ht)) (p.1 s).1) := by
            have heq : (fun p : History K t.val × ℝ ↦
                ueucbPhase1Est P vNoise B (prefixHistory p.1 (not_lt.mp ht)) (p.1 s).1) =
                fun p ↦ ∑ k : Fin K, if (p.1 s).1 = k then
                  ueucbPhase1Est P vNoise B (prefixHistory p.1 (not_lt.mp ht)) k else 0 := by
              ext p; simp
            rw [heq]
            refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
            exact Measurable.ite
              (measurableSet_eq_fun
                (measurable_fst.comp ((measurable_pi_apply s).comp measurable_fst))
                measurable_const)
              ((measurable_ueucbPhase1Est P vNoise B k).comp
                ((measurable_prefixHistory (not_lt.mp ht)).comp measurable_fst))
              measurable_const
          simp_rw [casDecode_def]
          exact (measurable_snd.div_const _).add heval
        · exact measurable_const
      exact (measurable_ucbSelectArmDecoded_param (K * ueucbTau P vNoise B)
        (ueucbEta2 P vNoise) t
        (fun h s y ↦ if hs : K * ueucbTau P vNoise B ≤ s.val then
          casDecode (ueucbTheta2 P) y
            (ueucbPhase1Est P vNoise B (prefixHistory h (not_lt.mp ht)) (h s).1) else 0)
        hdec_meas).comp measurable_snd
  measurable_sideInfo t := by
    dsimp [ueucbAlgorithm]
    split_ifs with ht
    · exact measurable_const
    · classical
      have hdec_meas : ∀ s : Fin t.val,
          Measurable (fun p : History K t.val × ℝ ↦
            if hs : K * ueucbTau P vNoise B ≤ s.val then
              casDecode (ueucbTheta2 P) p.2
                (ueucbPhase1Est P vNoise B (prefixHistory p.1 (not_lt.mp ht)) (p.1 s).1)
            else 0) := by
        intro s
        split_ifs with hs
        · have heval : Measurable (fun p : History K t.val × ℝ ↦
              ueucbPhase1Est P vNoise B (prefixHistory p.1 (not_lt.mp ht)) (p.1 s).1) := by
            have heq : (fun p : History K t.val × ℝ ↦
                ueucbPhase1Est P vNoise B (prefixHistory p.1 (not_lt.mp ht)) (p.1 s).1) =
                fun p ↦ ∑ k : Fin K, if (p.1 s).1 = k then
                  ueucbPhase1Est P vNoise B (prefixHistory p.1 (not_lt.mp ht)) k else 0 := by
              ext p; simp
            rw [heq]
            refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
            exact Measurable.ite
              (measurableSet_eq_fun
                (measurable_fst.comp ((measurable_pi_apply s).comp measurable_fst))
                measurable_const)
              ((measurable_ueucbPhase1Est P vNoise B k).comp
                ((measurable_prefixHistory (not_lt.mp ht)).comp measurable_fst))
              measurable_const
          simp_rw [casDecode_def]
          exact (measurable_snd.div_const _).add heval
        · exact measurable_const
      have harm_m : Measurable (fun h : History K t.val ↦
          ucbSelectArmDecoded (K * ueucbTau P vNoise B) (ueucbEta2 P vNoise) t
            (fun s y ↦ if hs : K * ueucbTau P vNoise B ≤ s.val then
              casDecode (ueucbTheta2 P) y
                (ueucbPhase1Est P vNoise B (prefixHistory h (not_lt.mp ht)) (h s).1) else 0) h) :=
        measurable_ucbSelectArmDecoded_param (K * ueucbTau P vNoise B)
          (ueucbEta2 P vNoise) t
          (fun h s y ↦ if hs : K * ueucbTau P vNoise B ≤ s.val then
            casDecode (ueucbTheta2 P) y
              (ueucbPhase1Est P vNoise B (prefixHistory h (not_lt.mp ht)) (h s).1) else 0)
          hdec_meas
      have hest_m : Measurable (fun h : History K t.val ↦
          ueucbPhase1Est P vNoise B (prefixHistory h (not_lt.mp ht))
            (ucbSelectArmDecoded (K * ueucbTau P vNoise B) (ueucbEta2 P vNoise) t
              (fun s y ↦ if hs : K * ueucbTau P vNoise B ≤ s.val then
                casDecode (ueucbTheta2 P) y
                  (ueucbPhase1Est P vNoise B (prefixHistory h (not_lt.mp ht)) (h s).1) else 0)
              h)) := by
        have heq : (fun h : History K t.val ↦
            ueucbPhase1Est P vNoise B (prefixHistory h (not_lt.mp ht))
              (ucbSelectArmDecoded (K * ueucbTau P vNoise B) (ueucbEta2 P vNoise) t
                (fun s y ↦ if hs : K * ueucbTau P vNoise B ≤ s.val then
                  casDecode (ueucbTheta2 P) y
                    (ueucbPhase1Est P vNoise B (prefixHistory h (not_lt.mp ht)) (h s).1) else 0)
                h)) =
            fun h ↦ ∑ k : Fin K,
              if ucbSelectArmDecoded (K * ueucbTau P vNoise B) (ueucbEta2 P vNoise) t
                (fun s y ↦ if hs : K * ueucbTau P vNoise B ≤ s.val then
                  casDecode (ueucbTheta2 P) y
                    (ueucbPhase1Est P vNoise B (prefixHistory h (not_lt.mp ht)) (h s).1) else 0)
                h = k then
                ueucbPhase1Est P vNoise B (prefixHistory h (not_lt.mp ht)) k else 0 := by
          ext h; simp
        rw [heq]
        refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
        exact Measurable.ite (measurableSet_eq_fun harm_m measurable_const)
          ((measurable_ueucbPhase1Est P vNoise B k).comp
            (measurable_prefixHistory (not_lt.mp ht)))
          measurable_const
      exact hest_m.comp measurable_snd
  measurable_decode t := by
    dsimp [ueucbAlgorithm]
    simp_rw [casDecode_def]
    split_ifs <;> exact ((measurable_fst.comp measurable_snd).div_const _).add
      (measurable_snd.comp measurable_snd)
  measurable_enc t := by
    simp_rw [casEncode_def]
    split_ifs <;> exact measurable_const.mul (measurable_fst.sub measurable_snd)

/-- Combined Theorem 4.2 (`\ref{t:UEUCB}`): for `0 < B`, `0 < P`, and `0 < vNoise`, `ueucbScheme`
satisfies the per-round power constraint `\eqref{eq:Power_Constraint}` at all rounds `t : Fin T`
and satisfies the two-phase regret bound
$R_T(\nu, \mathrm{UEUCB}, \mathrm{CAS}) \le 2 K B \lceil B^2/\mathrm{SNR} + 1 \rceil + 6KB +
8\sqrt{2/\mathrm{SNR} + 1}\sqrt{KT \ln T}$ (reducing to $\frac{2KB^3}{\mathrm{SNR}} + 8KB +
8\sqrt{2/\mathrm{SNR} + 1}\sqrt{KT \ln T}$ whenever $B^2/\mathrm{SNR} + 1 \in \mathbb{N}$). -/
theorem ueucb_power_and_regret {K T : ℕ} [NeZero K] {B P : ℝ} {vNoise : ℝ≥0}
    (hB : 0 < B) (hP : 0 < P) (hv : 0 < vNoise) :
    SatisfiesPowerConstraint B P vNoise (ueucbScheme (K := K) (T := T) P vNoise B) ∧
    ∀ ν : BanditInstance K B,
      expectedRegret (ueucbScheme (K := K) (T := T) P vNoise B) ν vNoise ≤
        2 * K * B * (ueucbTau P vNoise B : ℝ) + 6 * K * B +
          8 * Real.sqrt (2 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) := by
  let sch := ueucbScheme (K := K) (T := T) P vNoise B
  let τ := ueucbTau P vNoise B
  have hsnr_pos : 0 < snr P vNoise := snr_pos hP hv
  have hτ_ge : B ^ 2 / snr P vNoise + 1 ≤ (τ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hτ_pos_nat : 1 ≤ τ := le_max_left 1 _
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ_pos_nat
  have hθ1_ne : ueucbTheta1 P B ≠ 0 := by
    dsimp [ueucbTheta1]
    exact div_ne_zero (Real.sqrt_pos.mpr hP).ne' hB.ne'
  have hθ2_ne : ueucbTheta2 P ≠ 0 := by
    dsimp [ueucbTheta2]
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hη2_pos : 0 < ueucbEta2 P vNoise := by
    dsimp [ueucbEta2]; positivity
  have hphase1_pow : ∀ (ν : BanditInstance K B) (t : Fin T), t.val < K * τ →
      Integrable (fun ω ↦ encodedSymbol sch.alg sch.enc t ω ^ 2)
        (protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) ∧
      ∫ ω, encodedSymbol sch.alg sch.enc t ω ^ 2
        ∂(protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) ≤ P := by
    intro ν t ht1
    let μ := protocolMeasure (T := T) (Measure.dirac ()) ν vNoise
    let k : Fin K := ⟨t.val / τ, (Nat.div_lt_iff_lt_mul hτ_pos_nat).mpr ht1⟩
    have harm_t : ∀ ω, chosenArm sch.alg sch.enc t ω = k := by
      intro ω
      rw [chosenArm_def]
      dsimp only [sch, ueucbScheme, ueucbAlgorithm]
      rw [dite_eq_left ht1]
    have hside_t : ∀ ω, chosenSideInfo sch.alg sch.enc t ω = 0 := by
      intro ω
      rw [chosenSideInfo_def]
      dsimp only [sch, ueucbScheme, ueucbAlgorithm]
      rw [dite_eq_left ht1]
    have hfun : (fun ω : GameSampleSpace Unit K T ↦ encodedSymbol sch.alg sch.enc t ω ^ 2) =
        fun ω ↦ (P / B ^ 2) * ω.2.1 (t, k) ^ 2 := by
      ext ω
      rw [encodedSymbol_def, harm_t ω, hside_t ω]
      dsimp only [sch, ueucbScheme]
      rw [ite_eq_left ht1, casEncode_def]
      dsimp only [ueucbTheta1]
      rw [sub_zero, mul_pow, div_pow, Real.sq_sqrt hP.le]
    have hlawX := hasLaw_reward_protocolMeasure (Measure.dirac ()) ν vNoise t k
    have hintX2 : Integrable (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (t, k) ^ 2) μ := by
      have hi := (ν.arm_valid k).integrable_sq
      rw [← hlawX.map_eq] at hi
      exact (integrable_map_measure (by fun_prop) hlawX.aemeasurable).mp hi
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact hintX2.const_mul (P / B ^ 2)
    · rw [hfun, integral_const_mul]
      have hmap : ∫ ω : GameSampleSpace Unit K T, ω.2.1 (t, k) ^ 2 ∂μ =
          ∫ x : ℝ, x ^ 2 ∂(ν.armDist k) := by
        rw [← hlawX.map_eq, integral_map hlawX.aemeasurable (by fun_prop)]
      rw [hmap]
      calc (P / B ^ 2) * ∫ x : ℝ, x ^ 2 ∂(ν.armDist k)
          ≤ (P / B ^ 2) * B ^ 2 :=
            mul_le_mul_of_nonneg_left (ν.arm_valid k).second_moment_le (by positivity)
        _ = P := div_mul_cancel₀ P (sq_pos_of_pos hB).ne'
  -- Case split on whether Phase 1 fills all `T` rounds (`T < K * τ`) or not (`K * τ ≤ T`)
  by_cases hT_full : K * τ ≤ T
  · -- Phase 1 MSE and Phase 2 bridge apply for every `ν : BanditInstance K B`
    have hbridge : ∀ ν : BanditInstance K B,
        (∀ (t : Fin T) (_ht : K * τ ≤ t.val),
          Integrable (fun ω ↦ (ω.2.1 (t, chosenArm sch.alg sch.enc t ω) -
            chosenSideInfo sch.alg sch.enc t ω) ^ 2)
            (protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) ∧
          ∫ ω, (ω.2.1 (t, chosenArm sch.alg sch.enc t ω) -
            chosenSideInfo sch.alg sch.enc t ω) ^ 2
            ∂(protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) ≤ 2) ∧
        expectedRegret sch ν vNoise ≤
          2 * K * B * (τ : ℝ) + 6 * K * B +
            8 * Real.sqrt (2 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) := by
      intro ν
      let estω : Fin K → GameSampleSpace Unit K T → ℝ :=
        fun k ω ↦ ueucbPhase1Est P vNoise B (simulatePrefix sch.alg sch.enc ω (K * τ) hT_full) k
      have hestω_eq : ∀ (k : Fin K) (ω : GameSampleSpace Unit K T),
          estω k ω = (1 / (τ : ℝ)) * ∑ r : Fin τ,
            let tr : Fin T := ⟨0 + k.val * τ + r.val, by
              have hk1 : (k.val + 1) * τ ≤ K * τ := Nat.mul_le_mul_right τ k.isLt
              have hk2 : k.val * τ + τ ≤ K * τ := by linarith
              omega⟩
            (ω.2.1 (tr, k) + ω.2.2 tr / ueucbTheta1 P B) := by
        intro k ω
        dsimp [estω, ueucbPhase1Est]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hk1 : (k.val + 1) * τ ≤ K * τ := Nat.mul_le_mul_right τ k.isLt
        have hk2 : k.val * τ + τ ≤ K * τ := by linarith
        have hlt_Kτ : k.val * τ + r.val < K * τ := by omega
        have hlt_T : 0 + k.val * τ + r.val < T := by omega
        let tr : Fin T := ⟨0 + k.val * τ + r.val, hlt_T⟩
        have hsim := simulatePrefix_eq_of_le sch.alg sch.enc ω hT_full le_rfl
          ⟨k.val * τ + r.val, hlt_Kτ⟩
        have hrun : (simulatePrefix sch.alg sch.enc ω (K * τ) hT_full
            ⟨k.val * τ + r.val, hlt_Kτ⟩).2 = channelOutput sch.alg sch.enc tr ω := by
          have htr_eq : (⟨k.val * τ + r.val, Nat.lt_of_lt_of_le hlt_Kτ hT_full⟩ : Fin T) = tr := by
            ext; simp [tr]
          rw [← hsim, ← runTranscript_def, runTranscript_eq_channelOutput, htr_eq]
        have htr_lt : tr.val < K * ueucbTau P vNoise B := by
          change 0 + k.val * τ + r.val < K * τ
          omega
        have harm_tr : chosenArm sch.alg sch.enc tr ω = k := by
          rw [chosenArm_def]
          dsimp only [sch, ueucbScheme, ueucbAlgorithm]
          rw [dite_eq_left htr_lt]
          ext
          simp only [tr, zero_add]
          change (k.val * τ + r.val) / τ = k.val
          rw [Nat.mul_comm k.val τ, Nat.mul_add_div hτ_pos_nat,
            Nat.div_eq_of_lt r.isLt, add_zero]
        have hside_tr : chosenSideInfo sch.alg sch.enc tr ω = 0 := by
          rw [chosenSideInfo_def]
          dsimp only [sch, ueucbScheme, ueucbAlgorithm]
          rw [dite_eq_left htr_lt]
        have henc_tr : encodedSymbol sch.alg sch.enc tr ω =
            casEncode (ueucbTheta1 P B) (ω.2.1 (tr, k)) 0 := by
          rw [encodedSymbol_def]
          dsimp only [sch, ueucbScheme]
          rw [ite_eq_left htr_lt]
          exact congrArg₂ (casEncode (ueucbTheta1 P B))
            (congrArg (fun a ↦ ω.2.1 (tr, a)) harm_tr) hside_tr
        rw [hrun, channelOutput_def, henc_tr, casDecode_casEncode_add_noise hθ1_ne]
      have hsub := fun k : Fin K ↦
        subphase_mean_est_mse_le ν vNoise (t₀ := 0) (τ := τ) hτ_pos_nat (by omega) hθ1_ne
          estω hestω_eq k
      have hmse_le_one : ∀ k : Fin K,
          ∫ ω, (estω k ω - ν.mean k) ^ 2
            ∂(protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) ≤ 1 := by
        intro k
        have h1 := (hsub k).2
        have hnum : 1 + (vNoise : ℝ) / ueucbTheta1 P B ^ 2 = B ^ 2 / snr P vNoise + 1 := by
          dsimp [ueucbTheta1]
          rw [snr_def, div_pow, Real.sq_sqrt hP.le]
          have hvR : (vNoise : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hv).ne'
          field_simp [hP.ne', hB.ne', hvR]
          ring
        rw [hnum] at h1
        exact h1.trans ((div_le_one hτ_pos).mpr hτ_ge)
      have h2 := phase2_ucb_mse_and_regret (K := K) (T := T) (T₁ := K * τ)
        hT_full hB.le hθ2_ne hη2_pos sch rfl
        (ueucbPhase1Est P vNoise B) (measurable_ueucbPhase1Est P vNoise B)
        (fun t ht h ↦ by
          dsimp only [sch, ueucbScheme, ueucbAlgorithm]
          split_ifs with hlt
          · exact absurd hlt (not_lt.mpr ht)
          · rfl)
        (fun t ht x s ↦ by
          dsimp only [sch, ueucbScheme]
          split_ifs with hlt
          · exact absurd hlt (not_lt.mpr ht)
          · rfl)
        (fun t ht h y s ↦ by
          dsimp only [sch, ueucbScheme, ueucbAlgorithm]
          split_ifs with hlt
          · exact absurd hlt (not_lt.mpr ht)
          · rfl)
        (fun t ht h ↦ by
          dsimp only [sch, ueucbScheme, ueucbAlgorithm]
          split_ifs with hlt
          · exact absurd hlt (not_lt.mpr ht)
          · rfl)
        ν vNoise (fun k ↦ (hsub k).1) hmse_le_one
      have hvar2 : 1 + (vNoise : ℝ) / ueucbTheta2 P ^ 2 ≤ ueucbEta2 P vNoise := by
        dsimp [ueucbTheta2, ueucbEta2]
        rw [snr_def, Real.sq_sqrt (by positivity)]
        have hvR : (vNoise : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hv).ne'
        field_simp [hP.ne', hvR]
        linarith
      refine ⟨fun t ht ↦ ⟨(h2.1 t ht).1, by linarith [(h2.1 t ht).2]⟩, ?_⟩
      have hreg := h2.2 hvar2
      have hsqrt_split : Real.sqrt (ueucbEta2 P vNoise * K * T * Real.log T) =
          Real.sqrt (2 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) := by
        have hassoc : ueucbEta2 P vNoise * K * T * Real.log T =
            (2 / snr P vNoise + 1) * (K * T * Real.log T) := by
          dsimp [ueucbEta2]; ring
        rw [hassoc, Real.sqrt_mul (by positivity)]
      rw [hsqrt_split] at hreg
      push_cast at hreg
      linarith
    refine ⟨fun ν t ↦ ?_, fun ν ↦ (hbridge ν).2⟩
    by_cases ht1 : t.val < K * τ
    · exact hphase1_pow ν t ht1
    · -- Phase 2 round: `E[(X_{t, A_t} - S_t)^2] ≤ 2` and `θ₂^2 * 2 = P`
      have ht : K * τ ≤ t.val := not_lt.mp ht1
      have hfun : (fun ω : GameSampleSpace Unit K T ↦ encodedSymbol sch.alg sch.enc t ω ^ 2) =
          fun ω ↦ (P / 2) *
            (ω.2.1 (t, chosenArm sch.alg sch.enc t ω) -
              chosenSideInfo sch.alg sch.enc t ω) ^ 2 := by
        ext ω
        rw [encodedSymbol_def]
        dsimp only [sch, ueucbScheme]
        rw [ite_eq_right ht1, casEncode_def]
        dsimp only [ueucbTheta2]
        rw [mul_pow, Real.sq_sqrt (by positivity)]
      refine ⟨?_, ?_⟩
      · rw [hfun]
        exact ((hbridge ν).1 t ht).1.const_mul (P / 2)
      · rw [hfun, integral_const_mul]
        calc (P / 2) * ∫ ω,
              (ω.2.1 (t, chosenArm sch.alg sch.enc t ω) -
                chosenSideInfo sch.alg sch.enc t ω) ^ 2
              ∂(protocolMeasure (T := T) (Measure.dirac ()) ν vNoise)
            ≤ (P / 2) * 2 :=
              mul_le_mul_of_nonneg_left ((hbridge ν).1 t ht).2 (by positivity)
          _ = P := by ring
  · -- `T < K * τ`: every round `t : Fin T` is in Phase 1 (`t.val < K * τ`)
    refine ⟨fun ν t ↦ hphase1_pow ν t (lt_trans t.isLt (not_le.mp hT_full)), fun ν ↦ ?_⟩
    rw [expectedRegret_eq_sum_gap]
    let μs := @protocolMeasure Unit _ K T 1 B sch.μalg sch.isProb_alg ν vNoise
    have hround_le : ∀ t : Fin T,
        (∑ k : Fin K, μs.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k) ≤ 2 * B := by
      intro t
      have hpart : ∑ k : Fin K, μs.real {ω | chosenArm sch.alg sch.enc t ω = k} = 1 := by
        have hdisj : Pairwise fun i j : Fin K ↦
            Disjoint {ω | chosenArm sch.alg sch.enc t ω = i}
              {ω | chosenArm sch.alg sch.enc t ω = j} := by
          intro i j hij
          rw [Set.disjoint_left]
          intro ω hi hj
          exact hij (hi.symm.trans hj)
        have hunion : (⋃ k : Fin K, {ω | chosenArm sch.alg sch.enc t ω = k}) = Set.univ := by
          ext ω; simp
        rw [← measureReal_iUnion_fintype hdisj (fun k ↦
          measurableSet_eq_fun (measurable_chosenArm sch t) measurable_const), hunion,
          Measure.real_def, measure_univ]
        simp
      calc ∑ k : Fin K, μs.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k
          ≤ ∑ k : Fin K, μs.real {ω | chosenArm sch.alg sch.enc t ω = k} * (2 * B) :=
            Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (ν.gap_le_two_mul hB.le k) measureReal_nonneg
        _ = (∑ k : Fin K, μs.real {ω | chosenArm sch.alg sch.enc t ω = k}) * (2 * B) := by
            rw [Finset.sum_mul]
        _ = 2 * B := by rw [hpart, one_mul]
    have hT_le : (T : ℝ) ≤ (K : ℝ) * (τ : ℝ) := by
      have h1 : T ≤ K * τ := (not_le.mp hT_full).le
      exact_mod_cast h1
    have htail_nn : 0 ≤ 6 * (K : ℝ) * B +
        8 * Real.sqrt (2 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) := by
      positivity
    calc (∑ t : Fin T, ∑ k : Fin K,
          μs.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k)
        ≤ ∑ _t : Fin T, 2 * B := Finset.sum_le_sum fun t _ ↦ hround_le t
      _ = (T : ℝ) * (2 * B) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((K : ℝ) * (τ : ℝ)) * (2 * B) := mul_le_mul_of_nonneg_right hT_le (by positivity)
      _ = 2 * K * B * (τ : ℝ) := by ring
      _ ≤ 2 * K * B * (τ : ℝ) + 6 * K * B +
            8 * Real.sqrt (2 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) := by
          linarith

/-- Exact integer-block-length specialization of Theorem 4.2 (`\ref{t:UEUCB}`): when
$B^2 / \mathrm{SNR} + 1 \in \mathbb{N}$ (so $\tau = B^2 / \mathrm{SNR} + 1$), `UEUCB` achieves
$R_T(\nu, \mathrm{UEUCB}, \mathrm{CAS}) \le \frac{2KB^3}{\mathrm{SNR}} + 8KB +
8\sqrt{2/\mathrm{SNR} + 1}\sqrt{KT \ln T}$. -/
theorem ueucb_regret_bound_exact {K T : ℕ} [NeZero K] {B P : ℝ} {vNoise : ℝ≥0}
    (hB : 0 < B) (hP : 0 < P) (hv : 0 < vNoise)
    (hint : ∃ m : ℕ, B ^ 2 / snr P vNoise + 1 = m) (ν : BanditInstance K B) :
    expectedRegret (ueucbScheme (K := K) (T := T) P vNoise B) ν vNoise ≤
      2 * K * B ^ 3 / snr P vNoise + 8 * K * B +
        8 * Real.sqrt (2 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) := by
  obtain ⟨m, hm⟩ := hint
  have hsnr : 0 < snr P vNoise := snr_pos hP hv
  have hm1 : 1 ≤ m := by
    have hpos : (0 : ℝ) < B ^ 2 / snr P vNoise + 1 := by positivity
    rw [hm] at hpos
    exact_mod_cast hpos
  have hτ : (ueucbTau P vNoise B : ℝ) = B ^ 2 / snr P vNoise + 1 := by
    dsimp [ueucbTau]
    rw [hm, Nat.ceil_natCast, Nat.max_eq_right hm1]
  have h := (ueucb_power_and_regret (K := K) (T := T) hB hP hv).2 ν
  rw [hτ] at h
  exact h.trans_eq (by ring)

/-- Minimax regret upper bound induced by `UEUCB` with `CAS` encoding (`\ref{t:UEUCB}`):
for `1 ≤ B`, `0 < P`, and `0 < vNoise`,
`minimaxRegret K T B P vNoise ≤ 2 * K * B * (ueucbTau P vNoise B : ℝ) + 6 * K * B +
8 * √(2 / SNR + 1) * √(K * T * ln T)`. -/
theorem ueucb_minimax_upper {K T : ℕ} [NeZero K] {B P : ℝ} {vNoise : ℝ≥0}
    (hB : 1 ≤ B) (hP : 0 < P) (hv : 0 < vNoise) :
    minimaxRegret K T B P vNoise ≤
      2 * K * B * (ueucbTau P vNoise B : ℝ) + 6 * K * B +
        8 * Real.sqrt (2 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) := by
  have h := ueucb_power_and_regret (K := K) (T := T) (zero_lt_one.trans_le hB) hP hv
  exact minimaxRegret_le_of_powerConstraint hB (ueucbScheme (K := K) (T := T) P vNoise B) h.1 h.2

/-- Non-vacuity witness for Theorem 4.2 (`ueucb_power_and_regret` and `ueucb_regret_bound_exact`):
for `K = 2`, `B = 2`, `P = 1`, `vNoise = 1`, and `T = 20` (where $B^2 / \mathrm{SNR} + 1 = 5 \in
\mathbb{N}$), `ueucbScheme` satisfies `SatisfiesPowerConstraint` and achieves the exact
Theorem 4.2 regret bound on a non-degenerate `2`-arm Gaussian bandit instance with distinct arm
means `0` and `1`. -/
theorem ueucb_nonvacuous :
    ∃ ν : BanditInstance 2 2,
      ν.mean 0 < ν.mean 1 ∧
      SatisfiesPowerConstraint 2 1 1
        (ueucbScheme (K := 2) (T := 20) 1 1 2) ∧
      expectedRegret (ueucbScheme (K := 2) (T := 20) 1 1 2) ν 1 ≤
        2 * (2 : ℕ) * (2 : ℝ) ^ 3 / snr 1 1 + 8 * (2 : ℕ) * 2 +
          8 * Real.sqrt (2 / snr 1 1 + 1) *
            Real.sqrt ((2 : ℕ) * (20 : ℕ) * Real.log (20 : ℕ)) := by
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
  have hpow : SatisfiesPowerConstraint 2 1 1 (ueucbScheme (K := 2) (T := 20) 1 1 2) :=
    (ueucb_power_and_regret (K := 2) (T := 20) (B := 2) (P := 1) (vNoise := 1)
      (by norm_num) (by norm_num) (by norm_num)).1
  have hint : ∃ m : ℕ, (2 : ℝ) ^ 2 / snr 1 1 + 1 = m :=
    ⟨5, by rw [snr_def]; norm_num⟩
  have hreg := ueucb_regret_bound_exact (K := 2) (T := 20) (B := 2) (P := 1) (vNoise := 1)
    (by norm_num) (by norm_num) (by norm_num) hint ν
  exact ⟨ν, by linarith, hpow, hreg⟩

end UEUCBAlgorithm

end Papers.arxiv_2304_12680
