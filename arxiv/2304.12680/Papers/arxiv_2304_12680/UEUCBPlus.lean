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

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Independence.Integration
public import Papers.arxiv_2304_12680.TwoPhaseHelpers

/-!
# Multi-Phase Uniform Exploration–Upper Confidence Bound (`UEUCBPlus`)

This module formalizes Section 4.4 and Appendix A (Algorithm 3 `\ref{a:UEUCBP}` and Theorem 4.3
`\ref{t:UEUCBP}`) of Mayekar, Scarlett, and Tan (`arXiv:2304.12680v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2304.12680».ueucbPlusL`, `Papers.«arxiv-2304.12680».ueucbPlusTau`: number of
  Phase-1 refinement sub-phases $L = \lceil 2 \log_2 B \rceil$ and per-arm sub-phase length
  $\tau = \lceil \max(2 / \mathrm{SNR}, 2) \rceil$.
* `Papers.«arxiv-2304.12680».ueucbPlusBSq`, `Papers.«arxiv-2304.12680».ueucbPlusBSq_L_le_four`:
  geometric decay recursion $B_{\ell+1}^2 = (B_\ell^2 / \mathrm{SNR} + 1) / \tau + 1$ with
  $B_0^2 = B^2$ and proof that $B_L^2 \le 4$.
* `Papers.«arxiv-2304.12680».ueucbPlusAlgorithm`, `Papers.«arxiv-2304.12680».ueucbPlusScheme`:
  Algorithm 3 (`UEUCBPlus` with multi-phase `CAS` side-information refinement).
* `Papers.«arxiv-2304.12680».ueucbPlus_power_and_regret`,
  `Papers.«arxiv-2304.12680».ueucbPlus_regret_bound_exact`,
  `Papers.«arxiv-2304.12680».ueucbPlus_minimax_upper`,
  `Papers.«arxiv-2304.12680».ueucbPlus_nonvacuous`: Theorem 4.3 (`\ref{t:UEUCBP}`),
  proving the per-round power constraint at all rounds, the near-optimal regret upper bound and
  exact integer-parameter specialization, the induced minimax regret upper bound, and a concrete
  non-vacuity witness.
-/

@[expose] public section

namespace Papers.arxiv_2304_12680

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal BigOperators

/-! ### Section 4.4 & Appendix A: Parameters, variance recursion, and Algorithm 3 (`UEUCBPlus`) -/

section UEUCBPlusAlgorithm

/-- Number of uniform-exploration refinement sub-phases $L = \lceil 2 \log_2 B \rceil$ in
`UEUCBPlus`. -/
noncomputable def ueucbPlusL (B : ℝ) : ℕ :=
  Nat.ceil (2 * Real.logb 2 B)

/-- Per-arm uniform-exploration length $\tau = \lceil \max(2 / \mathrm{SNR}, 2) \rceil$ in each
sub-phase of `UEUCBPlus` (`\eqref{eq:tau}`). -/
noncomputable def ueucbPlusTau (P : ℝ) (vNoise : ℝ≥0) : ℕ :=
  Nat.ceil (max (2 / snr P vNoise) 2)

/-- Recursive second-moment upper bound $B_\ell^2$ (`\eqref{e:imp_rec}`, 0-indexed so `ℓ = 0`
corresponds to $B_1^2 = B^2$):
$B_0^2 = B^2$ and $B_{\ell+1}^2 = (B_\ell^2 / \mathrm{SNR} + 1) / \tau + 1$. -/
noncomputable def ueucbPlusBSq (P : ℝ) (vNoise : ℝ≥0) (B : ℝ) : ℕ → ℝ
  | 0 => B ^ 2
  | ℓ + 1 => (ueucbPlusBSq P vNoise B ℓ / snr P vNoise + 1) / (ueucbPlusTau P vNoise : ℝ) + 1

/-- Sub-phase `CAS` scaling factor $\theta_\ell = \sqrt{P / B_\ell^2}$. -/
noncomputable def ueucbPlusTheta (P : ℝ) (vNoise : ℝ≥0) (B : ℝ) (ℓ : ℕ) : ℝ :=
  Real.sqrt (P / ueucbPlusBSq P vNoise B ℓ)

/-- Final Phase-2 UCB exploration parameter $\eta_{L+1} = B_L^2 / \mathrm{SNR} + 1$. -/
noncomputable def ueucbPlusEtaFinal (P : ℝ) (vNoise : ℝ≥0) (B : ℝ) : ℝ :=
  ueucbPlusBSq P vNoise B (ueucbPlusL B) / snr P vNoise + 1

theorem ueucbPlusTau_ge_two {P : ℝ} {vNoise : ℝ≥0} : 2 ≤ ueucbPlusTau P vNoise := by
  have h : (2 : ℝ) ≤ max (2 / snr P vNoise) 2 := le_max_right _ _
  exact_mod_cast (h.trans (Nat.le_ceil _))

theorem ueucbPlusBSq_ge_one {P : ℝ} {vNoise : ℝ≥0} {B : ℝ} (hB : 1 ≤ B) (hP : 0 < P)
    (hv : 0 < vNoise) : ∀ ℓ : ℕ, 1 ≤ ueucbPlusBSq P vNoise B ℓ
  | 0 => by
    dsimp [ueucbPlusBSq]
    nlinarith
  | ℓ + 1 => by
    have ih := ueucbPlusBSq_ge_one hB hP hv ℓ
    have hsnr : 0 < snr P vNoise := snr_pos hP hv
    have hτ : (0 : ℝ) < ueucbPlusTau P vNoise := by
      have h2 : 2 ≤ ueucbPlusTau P vNoise := ueucbPlusTau_ge_two
      exact_mod_cast (by omega : 0 < ueucbPlusTau P vNoise)
    dsimp [ueucbPlusBSq]
    have hnonneg : 0 ≤ (ueucbPlusBSq P vNoise B ℓ / snr P vNoise + 1) /
        (ueucbPlusTau P vNoise : ℝ) := by positivity
    linarith

/-- Geometric contraction step (`\eqref{e:imp_rec}`): for all `ℓ : ℕ`,
$B_{\ell+1}^2 - 3 \le (B_\ell^2 - 3) / 2$. -/
theorem ueucbPlusBSq_step {P : ℝ} {vNoise : ℝ≥0} {B : ℝ} (hB : 1 ≤ B) (hP : 0 < P)
    (hv : 0 < vNoise) (ℓ : ℕ) :
    ueucbPlusBSq P vNoise B (ℓ + 1) - 3 ≤ (ueucbPlusBSq P vNoise B ℓ - 3) / 2 := by
  have hsnr : 0 < snr P vNoise := snr_pos hP hv
  have hBℓ : 0 < ueucbPlusBSq P vNoise B ℓ :=
    lt_of_lt_of_le zero_lt_one (ueucbPlusBSq_ge_one hB hP hv ℓ)
  have hτ_ge_snr : 2 / snr P vNoise ≤ (ueucbPlusTau P vNoise : ℝ) :=
    (le_max_left _ _).trans (Nat.le_ceil _)
  have hτ_ge_two : (2 : ℝ) ≤ (ueucbPlusTau P vNoise : ℝ) :=
    (le_max_right _ _).trans (Nat.le_ceil _)
  have hτ_pos : (0 : ℝ) < ueucbPlusTau P vNoise := by linarith
  have hterm1 : (ueucbPlusBSq P vNoise B ℓ / snr P vNoise) / (ueucbPlusTau P vNoise : ℝ) ≤
      ueucbPlusBSq P vNoise B ℓ / 2 := by
    have h1 : (ueucbPlusBSq P vNoise B ℓ / snr P vNoise) / (ueucbPlusTau P vNoise : ℝ) ≤
        (ueucbPlusBSq P vNoise B ℓ / snr P vNoise) / (2 / snr P vNoise) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hτ_ge_snr
    have h2 : (ueucbPlusBSq P vNoise B ℓ / snr P vNoise) / (2 / snr P vNoise) =
        ueucbPlusBSq P vNoise B ℓ / 2 := by
      field_simp [hsnr.ne']
    linarith
  have hterm2 : 1 / (ueucbPlusTau P vNoise : ℝ) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left zero_le_one zero_lt_two hτ_ge_two
  dsimp [ueucbPlusBSq]
  rw [add_div]
  linarith

/-- After $L = \lceil 2 \log_2 B \rceil$ sub-phases, $B_L^2 \le 4$ (Appendix A). -/
theorem ueucbPlusBSq_L_le_four {P : ℝ} {vNoise : ℝ≥0} {B : ℝ} (hB : 1 ≤ B) (hP : 0 < P)
    (hv : 0 < vNoise) :
    ueucbPlusBSq P vNoise B (ueucbPlusL B) ≤ 4 := by
  have hgeom : ∀ ℓ : ℕ, ueucbPlusBSq P vNoise B ℓ - 3 ≤ (B ^ 2 - 3) / (2 : ℝ) ^ ℓ := by
    intro ℓ
    induction ℓ with
    | zero => simp [ueucbPlusBSq]
    | succ m ih =>
      have hstep := ueucbPlusBSq_step hB hP hv m
      have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      calc ueucbPlusBSq P vNoise B (m + 1) - 3
          ≤ (ueucbPlusBSq P vNoise B m - 3) / 2 := hstep
        _ ≤ ((B ^ 2 - 3) / (2 : ℝ) ^ m) / 2 := div_le_div_of_nonneg_right ih zero_le_two
        _ = (B ^ 2 - 3) / (2 : ℝ) ^ (m + 1) := by
            rw [pow_succ]
            ring
  let L := ueucbPlusL B
  have hL_ge : 2 * Real.logb 2 B ≤ (L : ℝ) := Nat.le_ceil _
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hpow_ge : B ^ 2 ≤ (2 : ℝ) ^ L := by
    have h1 : Real.rpow 2 (2 * Real.logb 2 B) ≤ Real.rpow 2 (L : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two hL_ge
    have h2 : Real.rpow 2 (2 * Real.logb 2 B) = B ^ 2 := by
      have hmul : Real.rpow 2 (Real.logb 2 B * 2) = Real.rpow (Real.rpow 2 (Real.logb 2 B)) 2 :=
        Real.rpow_mul (by norm_num) _ _
      have hlog : Real.rpow 2 (Real.logb 2 B) = B := Real.rpow_logb zero_lt_two (by norm_num) hB_pos
      rw [mul_comm, hmul, hlog]
      exact Real.rpow_two B
    have h3 : Real.rpow 2 (L : ℝ) = (2 : ℝ) ^ L := Real.rpow_natCast 2 L
    linarith
  have h2L_pos : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
  have hdiv : (B ^ 2 - 3) / (2 : ℝ) ^ L ≤ 1 := by
    rw [div_le_one h2L_pos]
    linarith
  linarith [hgeom L]

/-- Recursive sub-phase empirical mean estimate $\hat{\mu}_{\ell, k}$ formed by `UEUCBPlus` after
`ℓ` uniform-exploration sub-phases (`ℓ * K * τ` rounds of history). -/
noncomputable def ueucbPlusSubphaseEst {K : ℕ} [NeZero K] (P : ℝ) (vNoise : ℝ≥0) (B : ℝ) :
    (ℓ : ℕ) → History K (ℓ * K * ueucbPlusTau P vNoise) → Fin K → ℝ
  | 0, _, _ => 0
  | ℓ + 1, h, k =>
    let τ := ueucbPlusTau P vNoise
    have hprev_le : ℓ * K * τ ≤ (ℓ + 1) * K * τ :=
      Nat.mul_le_mul_right τ (Nat.mul_le_mul_right K (Nat.le_succ ℓ))
    let prev := ueucbPlusSubphaseEst P vNoise B ℓ (prefixHistory h hprev_le) k
    (1 / (τ : ℝ)) * ∑ r : Fin τ,
      let idx : Fin ((ℓ + 1) * K * τ) := ⟨ℓ * K * τ + k.val * τ + r.val, by
        have hk1 : (k.val + 1) * τ ≤ K * τ := Nat.mul_le_mul_right τ k.isLt
        have hk2 : k.val * τ + τ ≤ K * τ := by linarith
        have hstep : (ℓ + 1) * K * τ = ℓ * K * τ + K * τ := by ring
        omega⟩
      casDecode (ueucbPlusTheta P vNoise B ℓ) (h idx).2 prev

theorem measurable_ueucbPlusSubphaseEst {K : ℕ} [NeZero K] (P : ℝ) (vNoise : ℝ≥0) (B : ℝ) :
    ∀ (ℓ : ℕ) (k : Fin K),
      Measurable (fun h : History K (ℓ * K * ueucbPlusTau P vNoise) ↦
        ueucbPlusSubphaseEst P vNoise B ℓ h k)
  | 0, _ => measurable_const
  | ℓ + 1, k => by
    dsimp [ueucbPlusSubphaseEst, casDecode]
    have hprev_le : ℓ * K * ueucbPlusTau P vNoise ≤ (ℓ + 1) * K * ueucbPlusTau P vNoise :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right K (Nat.le_succ ℓ))
    have hprev_m := (measurable_ueucbPlusSubphaseEst P vNoise B ℓ k).comp
      (measurable_prefixHistory hprev_le)
    refine measurable_const.mul (Finset.measurable_sum Finset.univ fun r _ ↦ ?_)
    exact ((measurable_snd.comp (measurable_pi_apply _)).div_const _).add hprev_m

lemma subphase_start_le_of_div_eq {K τ t ℓ : ℕ} (h : t / (K * τ) = ℓ) :
    ℓ * K * τ ≤ t := by
  have h1 : (t / (K * τ)) * (K * τ) ≤ t := Nat.div_mul_le_self t (K * τ)
  rw [h] at h1
  linarith [show ℓ * (K * τ) = ℓ * K * τ by ring]

lemma subphase_arm_lt_K {K τ t : ℕ} [NeZero K] (hτ : 0 < τ) : (t % (K * τ)) / τ < K := by
  rw [Nat.div_lt_iff_lt_mul hτ, mul_comm]
  exact Nat.mod_lt t (Nat.mul_pos hτ (NeZero.pos K))

/-- Algorithm 3 (`UEUCBPlus`): multi-phase bandit algorithm performing $L = \lceil 2\log_2 B \rceil$
uniform-exploration sub-phases of $K \tau$ rounds with progressively refined `CAS` side
information $S_t = \hat{\mu}_{\ell-1, A_t}$ and scaling $\theta_\ell = \sqrt{P / B_\ell^2}$,
followed by UCB with exploration parameter $\eta_{L+1} = B_L^2 / \mathrm{SNR} + 1$. -/
noncomputable def ueucbPlusAlgorithm {K T : ℕ} [NeZero K] (P : ℝ) (vNoise : ℝ≥0) (B : ℝ) :
    BanditAlgorithm Unit K ℝ T where
  arm t _ h :=
    let L := ueucbPlusL B
    let τ := ueucbPlusTau P vNoise
    have hτ : 0 < τ := lt_of_lt_of_le zero_lt_two ueucbPlusTau_ge_two
    if ht : t.val < L * K * τ then
      ⟨(t.val % (K * τ)) / τ, subphase_arm_lt_K hτ⟩
    else
      ucbSelectArmDecoded (L * K * τ) (ueucbPlusEtaFinal P vNoise B) t
        (fun s y ↦ if L * K * τ ≤ s.val then
          casDecode (ueucbPlusTheta P vNoise B L) y
            (ueucbPlusSubphaseEst P vNoise B L (prefixHistory h (not_lt.mp ht)) (h s).1) else 0) h
  sideInfo t _ h :=
    let L := ueucbPlusL B
    let τ := ueucbPlusTau P vNoise
    have hτ : 0 < τ := lt_of_lt_of_le zero_lt_two ueucbPlusTau_ge_two
    if ht : t.val < L * K * τ then
      let ℓ := t.val / (K * τ)
      let k : Fin K := ⟨(t.val % (K * τ)) / τ, subphase_arm_lt_K hτ⟩
      ueucbPlusSubphaseEst P vNoise B ℓ (prefixHistory h (subphase_start_le_of_div_eq rfl)) k
    else
      let a := ucbSelectArmDecoded (L * K * τ) (ueucbPlusEtaFinal P vNoise B) t
        (fun s y ↦ if L * K * τ ≤ s.val then
          casDecode (ueucbPlusTheta P vNoise B L) y
            (ueucbPlusSubphaseEst P vNoise B L (prefixHistory h (not_lt.mp ht)) (h s).1) else 0) h
      ueucbPlusSubphaseEst P vNoise B L (prefixHistory h (not_lt.mp ht)) a
  decode t _ _ y s :=
    let L := ueucbPlusL B
    let τ := ueucbPlusTau P vNoise
    if t.val < L * K * τ then
      casDecode (ueucbPlusTheta P vNoise B (t.val / (K * τ))) y s
    else
      casDecode (ueucbPlusTheta P vNoise B L) y s

/-- Joint communication scheme (`UEUCBPlus` learner + multi-phase `CAS` encoder). -/
noncomputable def ueucbPlusScheme {K T : ℕ} [NeZero K] (P : ℝ) (vNoise : ℝ≥0) (B : ℝ) :
    ChannelScheme Unit K ℝ T where
  μalg := Measure.dirac ()
  isProb_alg := inferInstance
  alg := ueucbPlusAlgorithm P vNoise B
  enc t x s :=
    let L := ueucbPlusL B
    let τ := ueucbPlusTau P vNoise
    if t.val < L * K * τ then
      casEncode (ueucbPlusTheta P vNoise B (t.val / (K * τ))) x s
    else
      casEncode (ueucbPlusTheta P vNoise B L) x s
  measurable_arm t := by
    dsimp [ueucbPlusAlgorithm]
    split_ifs with ht
    · exact measurable_const
    · have hdec_meas : ∀ s : Fin t.val,
          Measurable (fun p : History K t.val × ℝ ↦
            if hs : ueucbPlusL B * K * ueucbPlusTau P vNoise ≤ s.val then
              casDecode (ueucbPlusTheta P vNoise B (ueucbPlusL B)) p.2
                (ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B)
                  (prefixHistory p.1 (not_lt.mp ht)) (p.1 s).1)
            else 0) := by
        intro s
        split_ifs with hs
        · classical
          have heval : Measurable (fun p : History K t.val × ℝ ↦
              ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B)
                (prefixHistory p.1 (not_lt.mp ht)) (p.1 s).1) := by
            have heq : (fun p : History K t.val × ℝ ↦
                ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B)
                  (prefixHistory p.1 (not_lt.mp ht)) (p.1 s).1) =
                fun p ↦ ∑ k : Fin K, if (p.1 s).1 = k then
                  ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B)
                    (prefixHistory p.1 (not_lt.mp ht)) k else 0 := by
              ext p; simp
            rw [heq]
            refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
            exact Measurable.ite
              (measurableSet_eq_fun
                (measurable_fst.comp ((measurable_pi_apply s).comp measurable_fst))
                measurable_const)
              ((measurable_ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B) k).comp
                ((measurable_prefixHistory (not_lt.mp ht)).comp measurable_fst))
              measurable_const
          simp_rw [casDecode_def]
          exact (measurable_snd.div_const _).add heval
        · exact measurable_const
      exact (measurable_ucbSelectArmDecoded_param
        (ueucbPlusL B * K * ueucbPlusTau P vNoise) (ueucbPlusEtaFinal P vNoise B) t
        (fun h s y ↦ if hs : ueucbPlusL B * K * ueucbPlusTau P vNoise ≤ s.val then
          casDecode (ueucbPlusTheta P vNoise B (ueucbPlusL B)) y
            (ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B)
              (prefixHistory h (not_lt.mp ht)) (h s).1) else 0)
        hdec_meas).comp measurable_snd
  measurable_sideInfo t := by
    dsimp [ueucbPlusAlgorithm]
    split_ifs with ht
    · exact (measurable_ueucbPlusSubphaseEst P vNoise B
        (t.val / (K * ueucbPlusTau P vNoise)) _).comp
        ((measurable_prefixHistory (subphase_start_le_of_div_eq rfl)).comp measurable_snd)
    · classical
      have hdec_meas : ∀ s : Fin t.val,
          Measurable (fun p : History K t.val × ℝ ↦
            if hs : ueucbPlusL B * K * ueucbPlusTau P vNoise ≤ s.val then
              casDecode (ueucbPlusTheta P vNoise B (ueucbPlusL B)) p.2
                (ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B)
                  (prefixHistory p.1 (not_lt.mp ht)) (p.1 s).1)
            else 0) := by
        intro s
        split_ifs with hs
        · have heval : Measurable (fun p : History K t.val × ℝ ↦
              ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B)
                (prefixHistory p.1 (not_lt.mp ht)) (p.1 s).1) := by
            have heq : (fun p : History K t.val × ℝ ↦
                ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B)
                  (prefixHistory p.1 (not_lt.mp ht)) (p.1 s).1) =
                fun p ↦ ∑ k : Fin K, if (p.1 s).1 = k then
                  ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B)
                    (prefixHistory p.1 (not_lt.mp ht)) k else 0 := by
              ext p; simp
            rw [heq]
            refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
            exact Measurable.ite
              (measurableSet_eq_fun
                (measurable_fst.comp ((measurable_pi_apply s).comp measurable_fst))
                measurable_const)
              ((measurable_ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B) k).comp
                ((measurable_prefixHistory (not_lt.mp ht)).comp measurable_fst))
              measurable_const
          simp_rw [casDecode_def]
          exact (measurable_snd.div_const _).add heval
        · exact measurable_const
      have harm_m : Measurable (fun h : History K t.val ↦
          ucbSelectArmDecoded (ueucbPlusL B * K * ueucbPlusTau P vNoise)
            (ueucbPlusEtaFinal P vNoise B) t
            (fun s y ↦ if hs : ueucbPlusL B * K * ueucbPlusTau P vNoise ≤ s.val then
              casDecode (ueucbPlusTheta P vNoise B (ueucbPlusL B)) y
                (ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B)
                  (prefixHistory h (not_lt.mp ht)) (h s).1) else 0)
            h) :=
        measurable_ucbSelectArmDecoded_param
          (ueucbPlusL B * K * ueucbPlusTau P vNoise) (ueucbPlusEtaFinal P vNoise B) t
          (fun h s y ↦ if hs : ueucbPlusL B * K * ueucbPlusTau P vNoise ≤ s.val then
            casDecode (ueucbPlusTheta P vNoise B (ueucbPlusL B)) y
              (ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B)
                (prefixHistory h (not_lt.mp ht)) (h s).1) else 0)
          hdec_meas
      have heq : (fun h : History K t.val ↦
          ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B) (prefixHistory h (not_lt.mp ht))
            (ucbSelectArmDecoded (ueucbPlusL B * K * ueucbPlusTau P vNoise)
              (ueucbPlusEtaFinal P vNoise B) t
              (fun s y ↦ if hs : ueucbPlusL B * K * ueucbPlusTau P vNoise ≤ s.val then
                casDecode (ueucbPlusTheta P vNoise B (ueucbPlusL B)) y
                  (ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B)
                    (prefixHistory h (not_lt.mp ht)) (h s).1) else 0)
              h)) =
          fun h ↦ ∑ k : Fin K,
            if ucbSelectArmDecoded (ueucbPlusL B * K * ueucbPlusTau P vNoise)
              (ueucbPlusEtaFinal P vNoise B) t
              (fun s y ↦ if hs : ueucbPlusL B * K * ueucbPlusTau P vNoise ≤ s.val then
                casDecode (ueucbPlusTheta P vNoise B (ueucbPlusL B)) y
                  (ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B)
                    (prefixHistory h (not_lt.mp ht)) (h s).1) else 0)
              h = k then
              ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B)
                (prefixHistory h (not_lt.mp ht)) k else 0 := by
        ext h; simp
      have hest_m : Measurable (fun h : History K t.val ↦
          ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B) (prefixHistory h (not_lt.mp ht))
            (ucbSelectArmDecoded (ueucbPlusL B * K * ueucbPlusTau P vNoise)
              (ueucbPlusEtaFinal P vNoise B) t
              (fun s y ↦ if hs : ueucbPlusL B * K * ueucbPlusTau P vNoise ≤ s.val then
                casDecode (ueucbPlusTheta P vNoise B (ueucbPlusL B)) y
                  (ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B)
                    (prefixHistory h (not_lt.mp ht)) (h s).1) else 0)
              h)) := by
        rw [heq]
        refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
        exact Measurable.ite (measurableSet_eq_fun harm_m measurable_const)
          ((measurable_ueucbPlusSubphaseEst P vNoise B (ueucbPlusL B) k).comp
            (measurable_prefixHistory (not_lt.mp ht)))
          measurable_const
      exact hest_m.comp measurable_snd
  measurable_decode t := by
    dsimp [ueucbPlusAlgorithm]
    simp_rw [casDecode_def]
    split_ifs <;> exact ((measurable_fst.comp measurable_snd).div_const _).add
      (measurable_snd.comp measurable_snd)
  measurable_enc t := by
    simp_rw [casEncode_def]
    split_ifs <;> exact measurable_const.mul (measurable_fst.sub measurable_snd)

private lemma round_regret_le_two_mul_B {K T : ℕ} [NeZero K] {B : ℝ} (hB : 0 ≤ B)
    (sch : ChannelScheme Unit K ℝ T) (ν : BanditInstance K B) (vNoise : ℝ≥0) (t : Fin T) :
    let μs := @protocolMeasure Unit _ K T 1 B sch.μalg sch.isProb_alg ν vNoise
    (∑ k : Fin K, μs.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k) ≤ 2 * B := by
  intro μs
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
          mul_le_mul_of_nonneg_left (ν.gap_le_two_mul hB k) measureReal_nonneg
    _ = (∑ k : Fin K, μs.real {ω | chosenArm sch.alg sch.enc t ω = k}) * (2 * B) := by
        rw [Finset.sum_mul]
    _ = 2 * B := by rw [hpart, one_mul]

/-- Combined Theorem 4.3 (`\ref{t:UEUCBP}`): for `1 ≤ B`, `0 < P`, and `0 < vNoise`,
`ueucbPlusScheme` satisfies the per-round power constraint `\eqref{eq:Power_Constraint}` at all
rounds `t : Fin T` and achieves the regret guarantee
$R_T(\nu, \mathrm{UEUCB}^+, \mathrm{CAS}) \le 2 K B L \tau + 6 K B +
8\sqrt{4 / \mathrm{SNR} + 1}\sqrt{K T \ln T}$, where $L = \lceil 2\log_2 B \rceil$ and
$\tau = \lceil \max(2 / \mathrm{SNR}, 2) \rceil$ (reducing to
$\frac{8 K B \log_2 B}{\mathrm{SNR} \wedge 1} + 6 K B +
8\sqrt{4 / \mathrm{SNR} + 1}\sqrt{K T \ln T}$
whenever $2\log_2 B \in \mathbb{N}$ and $2 / (\mathrm{SNR} \wedge 1) \in \mathbb{N}$). -/
theorem ueucbPlus_power_and_regret {K T : ℕ} [NeZero K] {B P : ℝ} {vNoise : ℝ≥0}
    (hB : 1 ≤ B) (hP : 0 < P) (hv : 0 < vNoise) :
    SatisfiesPowerConstraint B P vNoise (ueucbPlusScheme (K := K) (T := T) P vNoise B) ∧
    ∀ ν : BanditInstance K B,
      expectedRegret (ueucbPlusScheme (K := K) (T := T) P vNoise B) ν vNoise ≤
        2 * K * B * (ueucbPlusL B : ℝ) * (ueucbPlusTau P vNoise : ℝ) + 6 * K * B +
          8 * Real.sqrt (4 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) := by
  let sch := ueucbPlusScheme (K := K) (T := T) P vNoise B
  let L := ueucbPlusL B
  let τ := ueucbPlusTau P vNoise
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  have hsnr_pos : 0 < snr P vNoise := snr_pos hP hv
  have hτ_ge2 : 2 ≤ τ := ueucbPlusTau_ge_two
  have hτ_pos_nat : 1 ≤ τ := by omega
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ_pos_nat
  have hK_pos : 0 < K := NeZero.pos K
  have hBSq_pos : ∀ ℓ : ℕ, 0 < ueucbPlusBSq P vNoise B ℓ := fun ℓ ↦
    lt_of_lt_of_le zero_lt_one (ueucbPlusBSq_ge_one hB hP hv ℓ)
  have hθ_pos : ∀ ℓ : ℕ, 0 < ueucbPlusTheta P vNoise B ℓ := fun ℓ ↦
    Real.sqrt_pos.mpr (div_pos hP (hBSq_pos ℓ))
  have hθ_ne : ∀ ℓ : ℕ, ueucbPlusTheta P vNoise B ℓ ≠ 0 := fun ℓ ↦ (hθ_pos ℓ).ne'
  let estMseBound : ℕ → ℝ := fun ℓ ↦ if ℓ = 0 then B ^ 2 else ueucbPlusBSq P vNoise B ℓ - 1
  -- Inductive MSE bound on sub-phase estimates for all `ℓ ≤ L` with `ℓ * K * τ ≤ T`
  have hsubphase_ind : ∀ (ν : BanditInstance K B) (ℓ : ℕ) (hℓL : ℓ ≤ L) (hℓT : ℓ * K * τ ≤ T),
      ∀ k : Fin K,
        Integrable (fun ω ↦
          (ueucbPlusSubphaseEst P vNoise B ℓ
            (simulatePrefix sch.alg sch.enc ω (ℓ * K * τ) hℓT) k - ν.mean k) ^ 2)
          (protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) ∧
        ∫ ω, (ueucbPlusSubphaseEst P vNoise B ℓ
            (simulatePrefix sch.alg sch.enc ω (ℓ * K * τ) hℓT) k - ν.mean k) ^ 2
          ∂(protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) ≤
            estMseBound ℓ := by
    intro ν ℓ
    induction ℓ with
    | zero =>
      intro _ _ k
      simp only [ueucbPlusSubphaseEst, zero_sub, neg_sq, estMseBound, ↓reduceIte]
      refine ⟨integrable_const _, ?_⟩
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      exact IsArmRewardDist.armMean_sq_le (ν.arm_valid k)
    | succ m ih =>
      intro hm1L hm1T
      have hmT : m * K * τ ≤ T := le_trans
        (Nat.mul_le_mul_right τ (Nat.mul_le_mul_right K (Nat.le_succ m))) hm1T
      let estω : Fin K → GameSampleSpace Unit K T → ℝ := fun k ω ↦
        ueucbPlusSubphaseEst P vNoise B (m + 1)
          (simulatePrefix sch.alg sch.enc ω ((m + 1) * K * τ) hm1T) k
      have hestω_eq : ∀ (k : Fin K) (ω : GameSampleSpace Unit K T),
          estω k ω = (1 / (τ : ℝ)) * ∑ r : Fin τ,
            let tr : Fin T := ⟨m * K * τ + k.val * τ + r.val, by
              have hk1 : (k.val + 1) * τ ≤ K * τ := Nat.mul_le_mul_right τ k.isLt
              have hk2 : k.val * τ + τ ≤ K * τ := by linarith
              have hstep : (m + 1) * K * τ = m * K * τ + K * τ := by ring
              omega⟩
            (ω.2.1 (tr, k) + ω.2.2 tr / ueucbPlusTheta P vNoise B m) := by
        intro k ω
        dsimp [estω, ueucbPlusSubphaseEst]
        congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hk1 : (k.val + 1) * τ ≤ K * τ := Nat.mul_le_mul_right τ k.isLt
        have hk2 : k.val * τ + τ ≤ K * τ := by linarith
        have hstep : (m + 1) * K * τ = m * K * τ + K * τ := by ring
        have hlt_m1 : m * K * τ + k.val * τ + r.val < (m + 1) * K * τ := by omega
        have hlt_T : m * K * τ + k.val * τ + r.val < T := by omega
        have hlt_L : m * K * τ + k.val * τ + r.val < L * K * τ := by
          have hm1_le : (m + 1) * K * τ ≤ L * K * τ :=
            Nat.mul_le_mul_right τ (Nat.mul_le_mul_right K hm1L)
          omega
        let tr : Fin T := ⟨m * K * τ + k.val * τ + r.val, hlt_T⟩
        have hsim := simulatePrefix_eq_of_le sch.alg sch.enc ω hm1T le_rfl
          ⟨m * K * τ + k.val * τ + r.val, hlt_m1⟩
        have hrun : (simulatePrefix sch.alg sch.enc ω ((m + 1) * K * τ) hm1T
            ⟨m * K * τ + k.val * τ + r.val, hlt_m1⟩).2 =
            channelOutput sch.alg sch.enc tr ω := by
          have htr_eq : (⟨m * K * τ + k.val * τ + r.val,
              Nat.lt_of_lt_of_le hlt_m1 hm1T⟩ : Fin T) = tr := by
            ext; simp [tr]
          rw [← hsim, ← runTranscript_def, runTranscript_eq_channelOutput, htr_eq]
        have hdiv_eq : tr.val / (K * τ) = m := by
          have h1 : tr.val = (k.val * τ + r.val) + (K * τ) * m := by
            dsimp [tr]; ring
          rw [h1, Nat.add_mul_div_left _ _ (Nat.mul_pos hK_pos (by omega)),
            Nat.div_eq_of_lt (by omega : k.val * τ + r.val < K * τ), zero_add]
        have hmod_eq : tr.val % (K * τ) = k.val * τ + r.val := by
          have h1 : tr.val = (k.val * τ + r.val) + (K * τ) * m := by
            dsimp [tr]; ring
          rw [h1, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (by omega : k.val * τ + r.val < K * τ)]
        have harm_tr : chosenArm sch.alg sch.enc tr ω = k := by
          rw [chosenArm_def]
          dsimp only [sch, ueucbPlusScheme, ueucbPlusAlgorithm]
          rw [dite_eq_left hlt_L]
          ext
          change (tr.val % (K * τ)) / τ = k.val
          rw [hmod_eq, Nat.mul_comm k.val τ, Nat.mul_add_div hτ_pos_nat,
            Nat.div_eq_of_lt r.isLt, add_zero]
        have henc_tr : encodedSymbol sch.alg sch.enc tr ω =
            casEncode (ueucbPlusTheta P vNoise B m) (ω.2.1 (tr, k))
              (chosenSideInfo sch.alg sch.enc tr ω) := by
          rw [encodedSymbol_def]
          dsimp only [sch, ueucbPlusScheme]
          rw [ite_eq_left (hlt_L : tr.val < ueucbPlusL B * K * ueucbPlusTau P vNoise), hdiv_eq]
          exact congrArg (fun a ↦ casEncode (ueucbPlusTheta P vNoise B m) (ω.2.1 (tr, a)) _) harm_tr
        have hside_tr : chosenSideInfo sch.alg sch.enc tr ω =
            ueucbPlusSubphaseEst P vNoise B m
              (prefixHistory (simulatePrefix sch.alg sch.enc ω ((m + 1) * K * τ) hm1T)
                (Nat.mul_le_mul_right τ (Nat.mul_le_mul_right K (Nat.le_succ m)))) k := by
          rw [chosenSideInfo_def]
          dsimp only [sch, ueucbPlusScheme, ueucbPlusAlgorithm]
          rw [dite_eq_left hlt_L]
          have hk_eq : (⟨(tr.val % (K * τ)) / τ, subphase_arm_lt_K (by omega)⟩ : Fin K) = k := by
            ext
            change (tr.val % (K * τ)) / τ = k.val
            rw [hmod_eq, Nat.mul_comm k.val τ, Nat.mul_add_div hτ_pos_nat,
              Nat.div_eq_of_lt r.isLt, add_zero]
          rw [hk_eq]
          have hsub_tr : ∀ (q : ℕ) (hq : q = m)
              (h : History K (q * K * ueucbPlusTau P vNoise))
              (h' : History K (m * K * ueucbPlusTau P vNoise)),
              (∀ i : Fin (q * K * ueucbPlusTau P vNoise),
                h i = h' ⟨i.val, hq ▸ i.isLt⟩) →
              ueucbPlusSubphaseEst P vNoise B q h k =
                ueucbPlusSubphaseEst P vNoise B m h' k := by
            rintro _ rfl h h' hfg
            congr 1; funext i; exact hfg i
          have hsim_tr : ∀ (q : ℕ) (hq : q = m)
              (hqT : q * K * ueucbPlusTau P vNoise ≤ T)
              (hmT : m * K * ueucbPlusTau P vNoise ≤ T)
              (i : Fin (q * K * ueucbPlusTau P vNoise)),
              simulatePrefix (ueucbPlusAlgorithm P vNoise B)
                (fun t x s ↦
                  if ↑t < ueucbPlusL B * K * ueucbPlusTau P vNoise then
                    casEncode (ueucbPlusTheta P vNoise B (↑t / (K * ueucbPlusTau P vNoise))) x s
                  else casEncode (ueucbPlusTheta P vNoise B (ueucbPlusL B)) x s)
                ω (q * K * ueucbPlusTau P vNoise) hqT i =
              simulatePrefix (ueucbPlusAlgorithm P vNoise B)
                (fun t x s ↦
                  if ↑t < ueucbPlusL B * K * ueucbPlusTau P vNoise then
                    casEncode (ueucbPlusTheta P vNoise B (↑t / (K * ueucbPlusTau P vNoise))) x s
                  else casEncode (ueucbPlusTheta P vNoise B (ueucbPlusL B)) x s)
                ω (m * K * ueucbPlusTau P vNoise) hmT ⟨i.val, hq ▸ i.isLt⟩ := by
            rintro _ rfl _ _ _; rfl
          exact hsub_tr _ hdiv_eq _ _ fun i ↦ by
            rw [prefixHistory_simulatePrefix, prefixHistory_simulatePrefix]
            exact hsim_tr _ hdiv_eq _ _ i
        rw [hrun, channelOutput_def, henc_tr, hside_tr, casDecode_casEncode_add_noise (hθ_ne m)]
      have hsub := fun k : Fin K ↦
        subphase_mean_est_mse_le ν vNoise (t₀ := m * K * τ) (τ := τ) hτ_pos_nat
          (by
            have hstep : (m + 1) * K * τ = m * K * τ + K * τ := by ring
            omega)
          (hθ_ne m) estω hestω_eq k
      intro k
      refine ⟨(hsub k).1, ?_⟩
      have h1 := (hsub k).2
      have hnum : 1 + (vNoise : ℝ) / ueucbPlusTheta P vNoise B m ^ 2 =
          ueucbPlusBSq P vNoise B m / snr P vNoise + 1 := by
        dsimp [ueucbPlusTheta]
        rw [snr_def, Real.sq_sqrt (div_nonneg hP.le (hBSq_pos m).le)]
        have hvR : (vNoise : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hv).ne'
        have hBm : ueucbPlusBSq P vNoise B m ≠ 0 := (hBSq_pos m).ne'
        field_simp [hP.ne', hvR, hBm]
        ring
      rw [hnum] at h1
      dsimp [estMseBound, ueucbPlusBSq]
      linarith
  -- Phase 1 round conditional second-moment bound for any `t : Fin T` with `t.val < L * K * τ`
  have hphase1_pow : ∀ (ν : BanditInstance K B) (t : Fin T) (ht : t.val < L * K * τ),
      Integrable (fun ω ↦ encodedSymbol sch.alg sch.enc t ω ^ 2)
        (protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) ∧
      ∫ ω, encodedSymbol sch.alg sch.enc t ω ^ 2
        ∂(protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) ≤ P := by
    intro ν t ht
    let μ := protocolMeasure (T := T) (Measure.dirac ()) ν vNoise
    let ℓ := t.val / (K * τ)
    have hℓL : ℓ ≤ L := by
      have h1 : ℓ < L := (Nat.div_lt_iff_lt_mul (Nat.mul_pos hK_pos (by omega))).mpr
        (by linarith [show L * K * τ = L * (K * τ) by ring])
      omega
    let k : Fin K := ⟨(t.val % (K * τ)) / τ, subphase_arm_lt_K (by omega)⟩
    have harm_t : ∀ ω, chosenArm sch.alg sch.enc t ω = k := by
      intro ω
      rw [chosenArm_def]
      dsimp only [sch, ueucbPlusScheme, ueucbPlusAlgorithm]
      rw [dite_eq_left ht]
    have hfun : (fun ω : GameSampleSpace Unit K T ↦ encodedSymbol sch.alg sch.enc t ω ^ 2) =
        fun ω ↦ (P / ueucbPlusBSq P vNoise B ℓ) *
          (ω.2.1 (t, k) - chosenSideInfo sch.alg sch.enc t ω) ^ 2 := by
      ext ω
      rw [encodedSymbol_def, harm_t ω]
      dsimp only [sch, ueucbPlusScheme]
      rw [ite_eq_left (ht : t.val < ueucbPlusL B * K * ueucbPlusTau P vNoise), casEncode_def]
      dsimp only [ueucbPlusTheta]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hP.le (hBSq_pos ℓ).le)]
    have hdiff_int_and_le :
        Integrable (fun ω : GameSampleSpace Unit K T ↦
          (ω.2.1 (t, k) - chosenSideInfo sch.alg sch.enc t ω) ^ 2) μ ∧
        ∫ ω, (ω.2.1 (t, k) - chosenSideInfo sch.alg sch.enc t ω) ^ 2 ∂μ ≤
          ueucbPlusBSq P vNoise B ℓ := by
      cases hℓ_eq : ℓ with
      | zero =>
        have hside0 : ∀ ω, chosenSideInfo sch.alg sch.enc t ω = 0 := by
          intro ω
          rw [chosenSideInfo_def]
          dsimp only [sch, ueucbPlusScheme, ueucbPlusAlgorithm]
          rw [dite_eq_left ht]
          have hdiv0 : t.val / (K * ueucbPlusTau P vNoise) = 0 := hℓ_eq
          have hside_sub : ∀ (n : ℕ) (_hn : n = 0)
              (h : History K (n * K * ueucbPlusTau P vNoise)) (k' : Fin K),
              ueucbPlusSubphaseEst P vNoise B n h k' = 0 := by
            rintro _ rfl _ _; rfl
          exact hside_sub _ hdiv0 _ _
        have hsq0 : (fun ω : GameSampleSpace Unit K T ↦
            (ω.2.1 (t, k) - chosenSideInfo sch.alg sch.enc t ω) ^ 2) =
            fun ω ↦ ω.2.1 (t, k) ^ 2 := by
          ext ω; rw [hside0 ω]; ring
        rw [hsq0, ueucbPlusBSq]
        have hlawX := hasLaw_reward_protocolMeasure (Measure.dirac ()) ν vNoise t k
        have hintX2 : Integrable (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (t, k) ^ 2) μ := by
          have hi : Integrable (fun x : ℝ ↦ x ^ 2) (ν.armDist k) := (ν.arm_valid k).integrable_sq
          rw [← hlawX.map_eq] at hi
          exact (integrable_map_measure (by fun_prop) hlawX.aemeasurable).mp hi
        refine ⟨hintX2, ?_⟩
        have hmap : ∫ ω : GameSampleSpace Unit K T, ω.2.1 (t, k) ^ 2 ∂μ =
            ∫ x : ℝ, x ^ 2 ∂(ν.armDist k) := by
          rw [← hlawX.map_eq, integral_map hlawX.aemeasurable (by fun_prop)]
        rw [hmap]
        exact (ν.arm_valid k).second_moment_le
      | succ m =>
        have hstart_le : ℓ * K * τ ≤ t.val := subphase_start_le_of_div_eq rfl
        have hstart_T : ℓ * K * τ ≤ T := le_trans hstart_le t.isLt.le
        have hside_eq : ∀ ω, chosenSideInfo sch.alg sch.enc t ω =
            ueucbPlusSubphaseEst P vNoise B ℓ
              (simulatePrefix sch.alg sch.enc ω (ℓ * K * τ) hstart_T) k := by
          intro ω
          rw [chosenSideInfo_def]
          dsimp only [sch, ueucbPlusScheme, ueucbPlusAlgorithm]
          rw [dite_eq_left ht]
          change ueucbPlusSubphaseEst P vNoise B ℓ (prefixHistory _ _) _ = _
          rw [prefixHistory_simulatePrefix]
        have hsub_ℓ := hsubphase_ind ν ℓ hℓL hstart_T k
        let D_k : GameSampleSpace Unit K T → ℝ := fun ω ↦ ω.2.1 (t, k) - ν.mean k
        let E_k : GameSampleSpace Unit K T → ℝ :=
          fun ω ↦ ν.mean k - ueucbPlusSubphaseEst P vNoise B ℓ
            (simulatePrefix sch.alg sch.enc ω (ℓ * K * τ) hstart_T) k
        have hlawX := hasLaw_reward_protocolMeasure (Measure.dirac ()) ν vNoise t k
        have h1_subg := (ν.arm_valid k).subgaussian_centered
        change HasSubgaussianMGF (fun x : ℝ ↦ x - ν.mean k) 1 (ν.armDist k) at h1_subg
        have hD_subg : HasSubgaussianMGF D_k (1 : ℝ≥0) μ := by
          refine ⟨fun lam ↦ ?_, fun lam ↦ ?_⟩
          · have hi := h1_subg.integrable_exp_mul lam
            rw [← hlawX.map_eq] at hi
            exact (integrable_map_measure hi.aestronglyMeasurable hlawX.aemeasurable).mp hi
          · have hmgf : mgf D_k μ lam = mgf (fun x : ℝ ↦ x - ν.mean k) (ν.armDist k) lam := by
              rw [mgf, mgf, ← hlawX.map_eq, integral_map hlawX.aemeasurable (by fun_prop)]
            rw [hmgf]
            exact h1_subg.mgf_le lam
        have hD_int : Integrable D_k μ := (hD_subg.memLp 2).integrable one_le_two
        have hD_sq_int : Integrable (fun ω ↦ D_k ω ^ 2) μ :=
          (hD_subg.memLp 2).integrable_sq
        have hE_meas : Measurable E_k := measurable_const.sub
          ((measurable_ueucbPlusSubphaseEst P vNoise B ℓ k).comp
            (measurable_simulatePrefix sch (ℓ * K * τ) hstart_T))
        have hE_sq_int : Integrable (fun ω ↦ E_k ω ^ 2) μ := by
          refine hsub_ℓ.1.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
          dsimp [E_k]; ring
        have hE_int : Integrable E_k μ :=
          ((memLp_two_iff_integrable_sq hE_meas.aestronglyMeasurable).mpr hE_sq_int).integrable
            one_le_two
        have hind_ED : IndepFun E_k D_k μ := by
          have hind := indepFun_simulatePrefix_round sch ν vNoise t
          let φ : Unit × History K t.val → ℝ := fun p ↦
            ν.mean k - ueucbPlusSubphaseEst P vNoise B ℓ (prefixHistory p.2 hstart_le) k
          have hφ : Measurable φ := measurable_const.sub
            ((measurable_ueucbPlusSubphaseEst P vNoise B ℓ k).comp
              ((measurable_prefixHistory hstart_le).comp measurable_snd))
          have hcomp : φ ∘ (fun ω : GameSampleSpace Unit K T ↦
              (ω.1, simulatePrefix sch.alg sch.enc ω t.val t.isLt.le)) = E_k := by
            funext ω
            dsimp [φ, E_k]
            rw [prefixHistory_simulatePrefix]
          rw [← hcomp]
          exact hind.comp hφ (((measurable_pi_apply k).comp measurable_fst).sub measurable_const)
        have hED_int : Integrable (fun ω ↦ 2 * E_k ω * D_k ω) μ := by
          simpa [mul_assoc] using (hind_ED.integrable_mul hE_int hD_int).const_mul 2
        have hexp : ∀ ω : GameSampleSpace Unit K T,
            (ω.2.1 (t, k) - chosenSideInfo sch.alg sch.enc t ω) ^ 2 =
            (D_k ω ^ 2 + 2 * E_k ω * D_k ω) + E_k ω ^ 2 := by
          intro ω
          rw [hside_eq ω]
          dsimp [D_k, E_k]
          ring
        have hexp_fn : (fun ω : GameSampleSpace Unit K T ↦
            (ω.2.1 (t, k) - chosenSideInfo sch.alg sch.enc t ω) ^ 2) =
            fun ω ↦ (D_k ω ^ 2 + 2 * E_k ω * D_k ω) + E_k ω ^ 2 := funext hexp
        refine ⟨?_, ?_⟩
        · rw [hexp_fn]
          exact (hD_sq_int.add hED_int).add hE_sq_int
        · have hint_split : ∫ ω, (ω.2.1 (t, k) - chosenSideInfo sch.alg sch.enc t ω) ^ 2 ∂μ =
              (∫ ω, D_k ω ^ 2 ∂μ + ∫ ω, 2 * E_k ω * D_k ω ∂μ) + ∫ ω, E_k ω ^ 2 ∂μ := by
            rw [hexp_fn]
            exact (integral_add (hD_sq_int.add hED_int) hE_sq_int).trans
              (congrArg (· + ∫ ω, E_k ω ^ 2 ∂μ) (integral_add hD_sq_int hED_int))
          rw [hint_split]
          have hED_zero : ∫ ω, 2 * E_k ω * D_k ω ∂μ = 0 := by
            have h1 : (fun ω ↦ 2 * E_k ω * D_k ω) = fun ω ↦ 2 * (E_k * D_k) ω := by
              ext ω; dsimp; ring
            rw [h1, integral_const_mul,
              hind_ED.integral_mul_eq_mul_integral hE_meas.aestronglyMeasurable
                (((measurable_pi_apply (t, k)).comp (measurable_fst.comp measurable_snd)).sub
                  measurable_const).aestronglyMeasurable,
              hD_subg.integral_eq_zero, mul_zero, mul_zero]
          have hE_le : ∫ ω, E_k ω ^ 2 ∂μ ≤ ueucbPlusBSq P vNoise B ℓ - 1 := by
            have heqE : (fun ω ↦ E_k ω ^ 2) =
                fun ω ↦ (ueucbPlusSubphaseEst P vNoise B ℓ
                  (simulatePrefix sch.alg sch.enc ω (ℓ * K * τ) hstart_T) k - ν.mean k) ^ 2 := by
              ext ω; dsimp [E_k]; ring
            rw [heqE]
            have h2 := hsub_ℓ.2
            dsimp [estMseBound] at h2
            rw [ite_eq_right (by omega)] at h2
            exact h2
          have hD_sq : ∫ ω, D_k ω ^ 2 ∂μ ≤ 1 := by
            simpa using HasSubgaussianMGF.integral_sq_le hD_subg
          rw [hℓ_eq] at hE_le
          linarith [hD_sq, hED_zero, hE_le]
    refine ⟨?_, ?_⟩
    · rw [hfun]
      exact hdiff_int_and_le.1.const_mul (P / ueucbPlusBSq P vNoise B ℓ)
    · rw [hfun, integral_const_mul]
      calc (P / ueucbPlusBSq P vNoise B ℓ) *
            ∫ ω, (ω.2.1 (t, k) - chosenSideInfo sch.alg sch.enc t ω) ^ 2 ∂μ
          ≤ (P / ueucbPlusBSq P vNoise B ℓ) * ueucbPlusBSq P vNoise B ℓ :=
            mul_le_mul_of_nonneg_left hdiff_int_and_le.2 (div_nonneg hP.le (hBSq_pos ℓ).le)
        _ = P := div_mul_cancel₀ P (hBSq_pos ℓ).ne'
  -- Case split on whether Phase 1 fills all `T` rounds (`T < L * K * τ`) or not (`L * K * τ ≤ T`)
  by_cases hT_full : L * K * τ ≤ T
  · have hBL_le4 : ueucbPlusBSq P vNoise B L ≤ 4 := ueucbPlusBSq_L_le_four hB hP hv
    have hη_pos : 0 < ueucbPlusEtaFinal P vNoise B := by
      dsimp [ueucbPlusEtaFinal]
      have h1 : 0 ≤ ueucbPlusBSq P vNoise B L / snr P vNoise :=
        div_nonneg (hBSq_pos L).le hsnr_pos.le
      linarith
    have hbridge : ∀ ν : BanditInstance K B,
        (∀ (t : Fin T) (_ht : L * K * τ ≤ t.val),
          Integrable (fun ω ↦ (ω.2.1 (t, chosenArm sch.alg sch.enc t ω) -
            chosenSideInfo sch.alg sch.enc t ω) ^ 2)
            (protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) ∧
          ∫ ω, (ω.2.1 (t, chosenArm sch.alg sch.enc t ω) - chosenSideInfo sch.alg sch.enc t ω) ^ 2
            ∂(protocolMeasure (T := T) (Measure.dirac ()) ν vNoise) ≤
              ueucbPlusBSq P vNoise B L) ∧
        expectedRegret sch ν vNoise ≤
          2 * K * B * (L : ℝ) * (τ : ℝ) + 6 * K * B +
            8 * Real.sqrt (4 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) := by
      intro ν
      have h2 := phase2_ucb_mse_and_regret (K := K) (T := T) (T₁ := L * K * τ)
        hT_full hB_pos.le (hθ_ne L) hη_pos sch rfl
        (ueucbPlusSubphaseEst P vNoise B L) (measurable_ueucbPlusSubphaseEst P vNoise B L)
        (fun t ht h ↦ by
          dsimp [sch, ueucbPlusScheme, ueucbPlusAlgorithm]
          rw [dite_eq_right (not_lt.mpr ht), dite_eq_right (not_lt.mpr ht)])
        (fun t ht x s ↦ by
          dsimp [sch, ueucbPlusScheme]
          rw [ite_eq_right (not_lt.mpr ht)])
        (fun t ht h y s ↦ by
          dsimp [sch, ueucbPlusScheme, ueucbPlusAlgorithm]
          rw [ite_eq_right (not_lt.mpr ht)])
        (fun t ht h ↦ by
          dsimp [sch, ueucbPlusScheme, ueucbPlusAlgorithm]
          rw [dite_eq_right (not_lt.mpr ht)])
        ν vNoise (fun k ↦ (hsubphase_ind ν L le_rfl hT_full k).1)
        (fun k ↦ (hsubphase_ind ν L le_rfl hT_full k).2)
      have hvarL : 1 + (vNoise : ℝ) / ueucbPlusTheta P vNoise B L ^ 2 ≤
          ueucbPlusEtaFinal P vNoise B := by
        dsimp [ueucbPlusTheta, ueucbPlusEtaFinal]
        rw [snr_def, Real.sq_sqrt (div_nonneg hP.le (hBSq_pos L).le)]
        have hvR : (vNoise : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hv).ne'
        have hBL : ueucbPlusBSq P vNoise B L ≠ 0 := (hBSq_pos L).ne'
        field_simp [hP.ne', hvR, hBL]
        linarith
      refine ⟨fun t ht ↦ ⟨(h2.1 t ht).1, ?_⟩, ?_⟩
      · have hmse_t := (h2.1 t ht).2
        dsimp [estMseBound] at hmse_t
        split_ifs at hmse_t with hL0
        · have hB0 : ueucbPlusBSq P vNoise B L = B ^ 2 := by
            change ueucbPlusBSq P vNoise B (ueucbPlusL B) = B ^ 2
            rw [show ueucbPlusL B = 0 from hL0]
            rfl
          rw [hB0]
          let μ := protocolMeasure (T := T) (Measure.dirac ()) ν vNoise
          have hside0 : ∀ ω, chosenSideInfo sch.alg sch.enc t ω = 0 := by
            intro ω
            rw [chosenSideInfo_def]
            dsimp only [sch, ueucbPlusScheme, ueucbPlusAlgorithm]
            rw [dite_eq_right (not_lt.mpr ht)]
            have hside_sub0 : ∀ (n : ℕ) (_hn : n = 0)
                (h : History K (n * K * ueucbPlusTau P vNoise)) (k' : Fin K),
                ueucbPlusSubphaseEst P vNoise B n h k' = 0 := by
              rintro _ rfl _ _; rfl
            exact hside_sub0 _ hL0 _ _
          have hsq0 : (fun ω : GameSampleSpace Unit K T ↦
              (ω.2.1 (t, chosenArm sch.alg sch.enc t ω) -
                chosenSideInfo sch.alg sch.enc t ω) ^ 2) =
              fun ω ↦ ∑ k : Fin K,
                Set.indicator {ω' | chosenArm sch.alg sch.enc t ω' = k} (fun _ ↦ (1 : ℝ)) ω *
                  ω.2.1 (t, k) ^ 2 := by
            ext ω
            rw [hside0 ω, sub_zero, Finset.sum_eq_single (chosenArm sch.alg sch.enc t ω)]
            · simp
            · intro k _ hk
              simp only [Set.mem_ofPred_eq, Set.indicator_apply, mul_eq_zero, one_ne_zero,
                ite_eq_right_iff]
              exact Or.inl (Ne.symm hk)
            · intro hmem
              exact False.elim (hmem (Finset.mem_univ _))
          have hind_t := indepFun_chosenArm_sideInfo_round sch ν vNoise t
          have harm_meas : Measurable (chosenArm sch.alg sch.enc t) :=
            measurable_chosenArm sch t
          have hI_meas : ∀ k : Fin K, Measurable
              (Set.indicator {ω' : GameSampleSpace Unit K T | chosenArm sch.alg sch.enc t ω' = k}
                (fun _ ↦ (1 : ℝ))) := fun k ↦
            measurable_const.indicator (harm_meas (measurableSet_singleton k))
          have hI_int : ∀ k : Fin K, Integrable
              (Set.indicator {ω' : GameSampleSpace Unit K T | chosenArm sch.alg sch.enc t ω' = k}
                (fun _ ↦ (1 : ℝ))) μ := fun k ↦
            (integrable_const (1 : ℝ)).indicator (harm_meas (measurableSet_singleton k))
          have hY_int : ∀ k : Fin K,
              Integrable (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (t, k) ^ 2) μ := by
            intro k
            have hlawX := hasLaw_reward_protocolMeasure (Measure.dirac ()) ν vNoise t k
            have hi := (ν.arm_valid k).integrable_sq
            rw [← hlawX.map_eq] at hi
            exact (integrable_map_measure hi.aestronglyMeasurable hlawX.aemeasurable).mp hi
          have hterm_int : ∀ k : Fin K, Integrable (fun ω : GameSampleSpace Unit K T ↦
              Set.indicator {ω' | chosenArm sch.alg sch.enc t ω' = k} (fun _ ↦ (1 : ℝ)) ω *
                ω.2.1 (t, k) ^ 2) μ := by
            intro k
            have hind_k : IndepFun
                (Set.indicator {ω' : GameSampleSpace Unit K T | chosenArm sch.alg sch.enc t ω' = k}
                  (fun _ ↦ (1 : ℝ)))
                (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (t, k) ^ 2) μ := by
              have hcomp1 : (Set.indicator {k} (fun _ ↦ (1 : ℝ)) ∘ Prod.fst) ∘
                  (fun ω : GameSampleSpace Unit K T ↦
                    (chosenArm sch.alg sch.enc t ω, chosenSideInfo sch.alg sch.enc t ω)) =
                  Set.indicator {ω' | chosenArm sch.alg sch.enc t ω' = k} (fun _ ↦ (1 : ℝ)) := by
                funext ω; by_cases h : chosenArm sch.alg sch.enc t ω = k <;> simp [h]
              have hcomp2 : ((fun x : ℝ ↦ x ^ 2) ∘ (fun f : Fin K → ℝ ↦ f k) ∘ Prod.fst) ∘
                  (fun ω : GameSampleSpace Unit K T ↦
                    (fun k' : Fin K ↦ ω.2.1 (t, k'), ω.2.2 t)) =
                  fun ω ↦ ω.2.1 (t, k) ^ 2 := rfl
              rw [← hcomp1, ← hcomp2]
              exact hind_t.comp
                ((measurable_const.indicator (measurableSet_singleton k)).comp measurable_fst)
                ((measurable_id.pow_const 2).comp ((measurable_pi_apply k).comp measurable_fst))
            exact hind_k.integrable_mul (hI_int k) (hY_int k)
          have hterm_le : ∀ k : Fin K, ∫ ω,
              Set.indicator {ω' : GameSampleSpace Unit K T | chosenArm sch.alg sch.enc t ω' = k}
                (fun _ ↦ (1 : ℝ)) ω * ω.2.1 (t, k) ^ 2 ∂μ ≤
              (∫ ω, Set.indicator {ω' | chosenArm sch.alg sch.enc t ω' = k}
                (fun _ ↦ (1 : ℝ)) ω ∂μ) * B ^ 2 := by
            intro k
            have hind_k : IndepFun
                (Set.indicator {ω' : GameSampleSpace Unit K T | chosenArm sch.alg sch.enc t ω' = k}
                  (fun _ ↦ (1 : ℝ)))
                (fun ω : GameSampleSpace Unit K T ↦ ω.2.1 (t, k) ^ 2) μ := by
              have hcomp1 : (Set.indicator {k} (fun _ ↦ (1 : ℝ)) ∘ Prod.fst) ∘
                  (fun ω : GameSampleSpace Unit K T ↦
                    (chosenArm sch.alg sch.enc t ω, chosenSideInfo sch.alg sch.enc t ω)) =
                  Set.indicator {ω' | chosenArm sch.alg sch.enc t ω' = k} (fun _ ↦ (1 : ℝ)) := by
                funext ω; by_cases h : chosenArm sch.alg sch.enc t ω = k <;> simp [h]
              have hcomp2 : ((fun x : ℝ ↦ x ^ 2) ∘ (fun f : Fin K → ℝ ↦ f k) ∘ Prod.fst) ∘
                  (fun ω : GameSampleSpace Unit K T ↦
                    (fun k' : Fin K ↦ ω.2.1 (t, k'), ω.2.2 t)) =
                  fun ω ↦ ω.2.1 (t, k) ^ 2 := rfl
              rw [← hcomp1, ← hcomp2]
              exact hind_t.comp
                ((measurable_const.indicator (measurableSet_singleton k)).comp measurable_fst)
                ((measurable_id.pow_const 2).comp ((measurable_pi_apply k).comp measurable_fst))
            have hmul_eq : ∫ ω,
                Set.indicator {ω' : GameSampleSpace Unit K T | chosenArm sch.alg sch.enc t ω' = k}
                  (fun _ ↦ (1 : ℝ)) ω * ω.2.1 (t, k) ^ 2 ∂μ =
                (∫ ω, Set.indicator {ω' | chosenArm sch.alg sch.enc t ω' = k}
                  (fun _ ↦ (1 : ℝ)) ω ∂μ) *
                (∫ ω, ω.2.1 (t, k) ^ 2 ∂μ) :=
              hind_k.integral_mul_eq_mul_integral (hI_meas k).aestronglyMeasurable
                (((measurable_pi_apply (t, k)).comp (measurable_fst.comp measurable_snd)).pow_const
                  2).aestronglyMeasurable
            have hY_le : ∫ ω, ω.2.1 (t, k) ^ 2 ∂μ ≤ B ^ 2 := by
              have hlawX := hasLaw_reward_protocolMeasure (Measure.dirac ()) ν vNoise t k
              have hmap : ∫ ω : GameSampleSpace Unit K T, ω.2.1 (t, k) ^ 2 ∂μ =
                  ∫ x : ℝ, x ^ 2 ∂(ν.armDist k) := by
                rw [← hlawX.map_eq, integral_map hlawX.aemeasurable (by fun_prop)]
              rw [hmap]
              exact (ν.arm_valid k).second_moment_le
            rw [hmul_eq]
            exact mul_le_mul_of_nonneg_left hY_le
              (integral_nonneg fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ω)
          have hsum_int : ∀ (S : Finset (Fin K)) (f : Fin K → GameSampleSpace Unit K T → ℝ),
              (∀ k ∈ S, Integrable (f k) μ) →
              Integrable (fun ω ↦ ∑ k ∈ S, f k ω) μ ∧
                ∫ ω, (∑ k ∈ S, f k ω) ∂μ = ∑ k ∈ S, ∫ ω, f k ω ∂μ := by
            intro S
            induction S using Finset.induction_on with
            | empty =>
              intro f _
              simp
            | @insert a S ha ih =>
              intro f hf
              have hfa := hf a (Finset.mem_insert_self a S)
              obtain ⟨hSi, hSs⟩ := ih f fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
              have heq : (fun ω ↦ ∑ k ∈ insert a S, f k ω) = fun ω ↦ f a ω + ∑ k ∈ S, f k ω := by
                ext ω; exact Finset.sum_insert ha
              rw [heq]
              refine ⟨hfa.add hSi, ?_⟩
              rw [integral_add hfa hSi, hSs, Finset.sum_insert ha]
          rw [hsq0, (hsum_int Finset.univ _ fun k _ ↦ hterm_int k).2]
          calc ∑ k : Fin K, ∫ ω,
                Set.indicator {ω' : GameSampleSpace Unit K T | chosenArm sch.alg sch.enc t ω' = k}
                  (fun _ ↦ (1 : ℝ)) ω * ω.2.1 (t, k) ^ 2 ∂μ
              ≤ ∑ k : Fin K, (∫ ω, Set.indicator {ω' | chosenArm sch.alg sch.enc t ω' = k}
                  (fun _ ↦ (1 : ℝ)) ω ∂μ) * B ^ 2 :=
                Finset.sum_le_sum fun k _ ↦ hterm_le k
            _ = (∑ k : Fin K, ∫ ω, Set.indicator {ω' | chosenArm sch.alg sch.enc t ω' = k}
                  (fun _ ↦ (1 : ℝ)) ω ∂μ) * B ^ 2 := (Finset.sum_mul _ _ _).symm
            _ = (∫ ω, ∑ k : Fin K, Set.indicator {ω' | chosenArm sch.alg sch.enc t ω' = k}
                  (fun _ ↦ (1 : ℝ)) ω ∂μ) * B ^ 2 := by
                rw [← (hsum_int Finset.univ _ fun k _ ↦ hI_int k).2]
            _ = (∫ _ω : GameSampleSpace Unit K T, (1 : ℝ) ∂μ) * B ^ 2 := by
                congr 2
                ext ω
                rw [Finset.sum_eq_single (chosenArm sch.alg sch.enc t ω)]
                · simp
                · intro k _ hk
                  simp only [Set.mem_ofPred_eq, Set.indicator_apply, ite_eq_right_iff, one_ne_zero]
                  exact Ne.symm hk
                · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
            _ = B ^ 2 := by simp
        · linarith
      · have hreg := h2.2 hvarL
        have hη_le4 : ueucbPlusEtaFinal P vNoise B ≤ 4 / snr P vNoise + 1 := by
          dsimp [ueucbPlusEtaFinal]
          have hdiv : ueucbPlusBSq P vNoise B L / snr P vNoise ≤ 4 / snr P vNoise :=
            div_le_div_of_nonneg_right hBL_le4 hsnr_pos.le
          linarith
        have hsqrt_le : Real.sqrt (ueucbPlusEtaFinal P vNoise B * K * T * Real.log T) ≤
            Real.sqrt (4 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) := by
          have h1 : ueucbPlusEtaFinal P vNoise B * K * T * Real.log T ≤
              (4 / snr P vNoise + 1) * (K * T * Real.log T) := by
            have hKTlog : 0 ≤ (K : ℝ) * (T : ℝ) * Real.log T := by
              have hlog_nn : 0 ≤ Real.log T := by
                cases T with
                | zero => simp
                | succ n =>
                  exact Real.log_nonneg (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
              positivity
            nlinarith
          calc Real.sqrt (ueucbPlusEtaFinal P vNoise B * K * T * Real.log T)
              ≤ Real.sqrt ((4 / snr P vNoise + 1) * (K * T * Real.log T)) := Real.sqrt_le_sqrt h1
            _ = Real.sqrt (4 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) :=
                Real.sqrt_mul (by positivity) _
        have hcast : ((L * K * τ : ℕ) : ℝ) = (L : ℝ) * (K : ℝ) * (τ : ℝ) := by push_cast; ring
        rw [hcast] at hreg
        nlinarith
    refine ⟨fun ν t ↦ ?_, fun ν ↦ (hbridge ν).2⟩
    by_cases ht1 : t.val < L * K * τ
    · exact hphase1_pow ν t ht1
    · have ht : L * K * τ ≤ t.val := not_lt.mp ht1
      have hfun : (fun ω : GameSampleSpace Unit K T ↦ encodedSymbol sch.alg sch.enc t ω ^ 2) =
          fun ω ↦ (P / ueucbPlusBSq P vNoise B L) *
            (ω.2.1 (t, chosenArm sch.alg sch.enc t ω) -
              chosenSideInfo sch.alg sch.enc t ω) ^ 2 := by
        ext ω
        rw [encodedSymbol_def]
        dsimp only [sch, ueucbPlusScheme]
        rw [ite_eq_right ht1, casEncode_def]
        dsimp only [ueucbPlusTheta]
        rw [mul_pow, Real.sq_sqrt (div_nonneg hP.le (hBSq_pos L).le)]
      refine ⟨?_, ?_⟩
      · rw [hfun]
        exact ((hbridge ν).1 t ht).1.const_mul (P / ueucbPlusBSq P vNoise B L)
      · rw [hfun, integral_const_mul]
        calc (P / ueucbPlusBSq P vNoise B L) * ∫ ω,
              (ω.2.1 (t, chosenArm sch.alg sch.enc t ω) -
                chosenSideInfo sch.alg sch.enc t ω) ^ 2
              ∂(protocolMeasure (T := T) (Measure.dirac ()) ν vNoise)
            ≤ (P / ueucbPlusBSq P vNoise B L) * ueucbPlusBSq P vNoise B L :=
              mul_le_mul_of_nonneg_left ((hbridge ν).1 t ht).2
                (div_nonneg hP.le (hBSq_pos L).le)
          _ = P := div_mul_cancel₀ P (hBSq_pos L).ne'
  · refine ⟨fun ν t ↦ hphase1_pow ν t (lt_trans t.isLt (not_le.mp hT_full)), fun ν ↦ ?_⟩
    rw [expectedRegret_eq_sum_gap]
    let μs := @protocolMeasure Unit _ K T 1 B sch.μalg sch.isProb_alg ν vNoise
    have hT_le : (T : ℝ) ≤ (L : ℝ) * (K : ℝ) * (τ : ℝ) := by
      have h1 : T ≤ L * K * τ := (not_le.mp hT_full).le
      have h2 : (T : ℝ) ≤ ((L * K * τ : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2
      exact h2
    have htail_nn : 0 ≤ 6 * (K : ℝ) * B +
        8 * Real.sqrt (4 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) := by
      positivity
    calc (∑ t : Fin T, ∑ k : Fin K,
          μs.real {ω | chosenArm sch.alg sch.enc t ω = k} * ν.gap k)
        ≤ ∑ _t : Fin T, 2 * B := Finset.sum_le_sum fun t _ ↦
          round_regret_le_two_mul_B hB_pos.le sch ν vNoise t
      _ = (T : ℝ) * (2 * B) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ((L : ℝ) * (K : ℝ) * (τ : ℝ)) * (2 * B) :=
          mul_le_mul_of_nonneg_right hT_le (by positivity)
      _ = 2 * K * B * (L : ℝ) * (τ : ℝ) := by ring
      _ ≤ 2 * K * B * (L : ℝ) * (τ : ℝ) + 6 * K * B +
            8 * Real.sqrt (4 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) := by
          linarith

/-- Exact integer-parameter specialization of Theorem 4.3 (`\ref{t:UEUCBP}`): when
$2 \log_2 B \in \mathbb{N}$ and $\frac{2}{\mathrm{SNR} \wedge 1} \in \mathbb{N}$, `UEUCBPlus`
achieves
$R_T(\nu, \mathrm{UEUCB}^+, \mathrm{CAS}) \le \frac{8 K B \log_2 B}{\mathrm{SNR} \wedge 1} +
6 K B + 8\sqrt{4 / \mathrm{SNR} + 1}\sqrt{K T \ln T}$. -/
theorem ueucbPlus_regret_bound_exact {K T : ℕ} [NeZero K] {B P : ℝ} {vNoise : ℝ≥0}
    (hB : 1 ≤ B) (hP : 0 < P) (hv : 0 < vNoise)
    (hL_int : ∃ l : ℕ, 2 * Real.logb 2 B = l)
    (hτ_int : ∃ m : ℕ, 2 / min (snr P vNoise) 1 = m)
    (ν : BanditInstance K B) :
    expectedRegret (ueucbPlusScheme (K := K) (T := T) P vNoise B) ν vNoise ≤
      8 * K * B * Real.logb 2 B / min (snr P vNoise) 1 + 6 * K * B +
        8 * Real.sqrt (4 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) := by
  obtain ⟨l, hl⟩ := hL_int
  obtain ⟨m, hm⟩ := hτ_int
  have hsnr : 0 < snr P vNoise := snr_pos hP hv
  have hL_eq : (ueucbPlusL B : ℝ) = 2 * Real.logb 2 B := by
    dsimp [ueucbPlusL]
    rw [hl, Nat.ceil_natCast]
  have hmax_eq : max (2 / snr P vNoise) 2 = 2 / min (snr P vNoise) 1 := by
    rcases le_total (snr P vNoise) 1 with hle | hge
    · rw [min_eq_left hle, max_eq_left]
      exact (le_div_iff₀ hsnr).mpr (by linarith)
    · rw [min_eq_right hge, div_one, max_eq_right]
      exact (div_le_iff₀ hsnr).mpr (by linarith)
  have hτ_eq : (ueucbPlusTau P vNoise : ℝ) = 2 / min (snr P vNoise) 1 := by
    dsimp [ueucbPlusTau]
    rw [hmax_eq, hm, Nat.ceil_natCast]
  have h := (ueucbPlus_power_and_regret (K := K) (T := T) hB hP hv).2 ν
  rw [hL_eq, hτ_eq] at h
  have hprod : 2 * (K : ℝ) * B * (2 * Real.logb 2 B) * (2 / min (snr P vNoise) 1) =
      8 * K * B * Real.logb 2 B / min (snr P vNoise) 1 := by ring
  linarith

/-- Minimax regret upper bound induced by `UEUCBPlus` with multi-phase `CAS` encoding
(`\ref{t:UEUCBP}`): for `1 ≤ B`, `0 < P`, and `0 < vNoise`,
`minimaxRegret K T B P vNoise ≤ 2 * K * B * (ueucbPlusL B : ℝ) * (ueucbPlusTau P vNoise : ℝ) +
6 * K * B + 8 * √(4 / SNR + 1) * √(K * T * ln T)`. -/
theorem ueucbPlus_minimax_upper {K T : ℕ} [NeZero K] {B P : ℝ} {vNoise : ℝ≥0}
    (hB : 1 ≤ B) (hP : 0 < P) (hv : 0 < vNoise) :
    minimaxRegret K T B P vNoise ≤
      2 * K * B * (ueucbPlusL B : ℝ) * (ueucbPlusTau P vNoise : ℝ) + 6 * K * B +
        8 * Real.sqrt (4 / snr P vNoise + 1) * Real.sqrt (K * T * Real.log T) := by
  have h := ueucbPlus_power_and_regret (K := K) (T := T) hB hP hv
  exact minimaxRegret_le_of_powerConstraint hB
    (ueucbPlusScheme (K := K) (T := T) P vNoise B) h.1 h.2

/-- Non-vacuity witness for Theorem 4.3 (`ueucbPlus_power_and_regret` and
`ueucbPlus_regret_bound_exact`): for `K = 2`, `B = 2`, `P = 1`, `vNoise = 1`, and `T = 20`
(where $2\log_2 B = 2 \in \mathbb{N}$ and $2 / (\mathrm{SNR} \wedge 1) = 2 \in \mathbb{N}$),
`ueucbPlusScheme` satisfies `SatisfiesPowerConstraint` and achieves the exact Theorem 4.3 regret
bound on a non-degenerate `2`-arm Gaussian bandit instance with distinct arm means `0` and `1`. -/
theorem ueucbPlus_nonvacuous :
    ∃ ν : BanditInstance 2 2,
      ν.mean 0 < ν.mean 1 ∧
      SatisfiesPowerConstraint 2 1 1
        (ueucbPlusScheme (K := 2) (T := 20) 1 1 2) ∧
      expectedRegret (ueucbPlusScheme (K := 2) (T := 20) 1 1 2) ν 1 ≤
        8 * (2 : ℕ) * 2 * Real.logb 2 2 / min (snr 1 1) 1 + 6 * (2 : ℕ) * 2 +
          8 * Real.sqrt (4 / snr 1 1 + 1) *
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
  have hpow : SatisfiesPowerConstraint 2 1 1 (ueucbPlusScheme (K := 2) (T := 20) 1 1 2) :=
    (ueucbPlus_power_and_regret (K := 2) (T := 20) (B := 2) (P := 1) (vNoise := 1)
      (by norm_num) (by norm_num) (by norm_num)).1
  have hL_int : ∃ l : ℕ, 2 * Real.logb 2 2 = l := ⟨2, by simp⟩
  have hτ_int : ∃ m : ℕ, 2 / min (snr 1 1) 1 = m := ⟨2, by simp [snr_def]⟩
  have hreg := ueucbPlus_regret_bound_exact (K := 2) (T := 20) (B := 2) (P := 1) (vNoise := 1)
    (by norm_num) (by norm_num) (by norm_num) hL_int hτ_int ν
  exact ⟨ν, by linarith, hpow, hreg⟩

end UEUCBPlusAlgorithm

end Papers.arxiv_2304_12680
