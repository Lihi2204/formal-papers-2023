module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying
   Li, Guanghui Song, Chongwen Huang, "Asynchronous Grant-Free Random Access: Receiver Design
   with Partially Uni-Directional Message Passing and Interference Suppression Analysis",
   arXiv:2305.09954 (v1), https://arxiv.org/abs/2305.09954. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2305_09954/README.md.
-/

public import Papers.arxiv_2305_09954.MessageRules

/-!
# PUDMP-SBL-aUADCE Algorithm, Positivity Invariants, Complexity, and Metrics (`arXiv:2305.09954`)

Formalizes Algorithm 1 (`PUDMP-SBL-aUADCE`), multi-iteration positivity invariants, the synchronous
`MP-BSBL` specialization (Section III-E), per-step and distributed $\mathcal{O}(N_{\mathrm{it}} K^2
L_p M)$ computational complexity bounds (Section III-D), and Section IV evaluation metrics (AER
and CE-MSE) from Zhaoji Zhang, Yuhao Chi, Qinghua Guo, Ying Li, Guanghui Song, and Chongwen Huang,
*"Asynchronous Grant-Free Random Access: Receiver Design with Partially Uni-Directional Message
Passing and Interference Suppression Analysis"*, `arXiv:2305.09954v1`
(`WCL.tex`, CC0 1.0).

## Main declarations

* `Papers.arxiv_2305_09954.PudmpState`, `pudmpInit`, `pudmpStepWithExcl`, `pudmpStep`, `pudmpRun`,
  `uadDecision`, `ceEstimate`: iterative state (including Step 2 channel belief moments
  $(\mu^t_{h^m_k}, v^t_{h^m_k})$), initialization, single-step update, $N_{\mathrm{it}}$-iteration
  execution, UAD decision, and CE rule (Algorithm 1).
* `Papers.arxiv_2305_09954.pudmpStep_pos`, `pudmpRun_pos`: strict positivity invariants across
  iterations.
* `Papers.arxiv_2305_09954.syncMpStep`, `syncMpStep_eq_pudmpStep_of_excl`, `syncMpStep_pos`,
  `syncMpStep_lambdaHat_const`: synchronous `MP-BSBL` specialization and factor-graph collapse.
* `Papers.arxiv_2305_09954.pudmpStep1MulDivOps`, `pudmpStep3MulDivOps`, `pudmpStep4LogOps`,
  `pudmpStep4SqrtOps`, `pudmpStepMulDivOps`, `pudmpStepMulDivOps_decomp`, `pudmpPerUserMulDivOps`,
  `pudmpStepMulDivOps_eq_mul_perUser`, `pudmpPerUserMulDivOps_le`, `pudmpStepMulDivOps_le`,
  `pudmpStepMulDivOps_le_of_two_le`, `pudmpRunMulDivOps_le`: per-step, total, and distributed
  operation counts and scaling bounds.
* `Papers.arxiv_2305_09954.activityErrorRate`, `channelEstMSE`, `pudmp_concrete_witness`:
  Section IV AER and CE-MSE metrics and concrete instantiation (`K = 3, M = 2, L_p = 4`).
-/

@[expose] public section

namespace Papers.arxiv_2305_09954

/-! ### 1. Algorithm 1 State and Iterative Updates -/

/-- Iterative state of the `PUDMP-SBL-aUADCE` message passing algorithm for `K` users, `M`
antennas, and `L_p` pilot symbols, including Step 2 marginal channel belief moments
$(\mu^t_{h^m_k}, v^t_{h^m_k})$ used for final channel estimation at iteration $N_{\mathrm{it}}$. -/
@[ext]
structure PudmpState (K M L_p : ℕ) where
  /-- Current empirical Gamma shape hyperparameter estimate $\hat{\epsilon}$. -/
  epsHat : ℝ
  /-- Current per-matched-filter noise precision estimates $\hat{\lambda}_k$. -/
  lambdaHat : Fin K → ℝ
  /-- Current per-user channel precision hyperparameters $\hat{\gamma}_k$. -/
  gammaHat : Fin K → ℝ
  /-- Marginal channel belief means $\mu^t_{h^m_k}$ from Step 2. -/
  muH : Fin M → Fin K → ℂ
  /-- Marginal channel belief variances $v^t_{h^m_k}$ from Step 2. -/
  vH : Fin M → Fin K → ℝ
  /-- Backward message means $\mu^t_{h^m_k \to f^{m,k'}_{\delta(l)}}$. -/
  muBwd : Fin M → Fin K → Fin K → Fin L_p → ℂ
  /-- Backward message variances $v^t_{h^m_k \to f^{m,k'}_{\delta(l)}}$. -/
  vBwd : Fin M → Fin K → Fin K → Fin L_p → ℝ

/-- Initial state (`t = 0`) of Algorithm 1 (`PUDMP-SBL-aUADCE`). -/
noncomputable def pudmpInit (K M L_p : ℕ) : PudmpState K M L_p where
  epsHat := (10 : ℝ)⁻¹ ^ 3
  lambdaHat := fun _ ↦ 1
  gammaHat := fun _ ↦ 1
  muH := fun _ _ ↦ 0
  vH := fun _ _ ↦ 1
  muBwd := fun _ _ _ _ ↦ 0
  vBwd := fun _ _ _ _ ↦ 1

/-- Definitional unfolding of `pudmpInit`. -/
theorem pudmpInit_def (K M L_p : ℕ) :
    pudmpInit K M L_p =
      { epsHat := (10 : ℝ)⁻¹ ^ 3
        lambdaHat := fun _ ↦ 1
        gammaHat := fun _ ↦ 1
        muH := fun _ _ ↦ 0
        vH := fun _ _ ↦ 1
        muBwd := fun _ _ _ _ ↦ 0
        vBwd := fun _ _ _ _ ↦ 1 } :=
  rfl

/-- Parameterized single iteration (Steps 1–8) of message passing with a given backward cavity
exclusion window `excl : Fin L_p → Finset (Fin L_p)`. -/
noncomputable def pudmpStepWithExcl {K M L_p : ℕ}
    (excl : Fin L_p → Finset (Fin L_p))
    (Y : Fin M → Fin K → Fin L_p → ℂ)
    (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (eta : ℝ) (st : PudmpState K M L_p) : PudmpState K M L_p :=
  let vFwd : Fin M → Fin K → Fin L_p → ℝ := fun m k l ↦
    fwdDeltaToHVar (st.lambdaHat k) (Pbar k l) (fun k' ↦ st.vBwd m k' k l) k
  let muFwd : Fin M → Fin K → Fin L_p → ℂ := fun m k l ↦
    fwdDeltaToHMean (Y m k l) (Pbar k l) (fun k' ↦ st.muBwd m k' k l) k
  let vH : Fin M → Fin K → ℝ := fun m k ↦
    beliefHVar (vFwd m k) (st.gammaHat k)
  let muH : Fin M → Fin K → ℂ := fun m k ↦
    beliefHMean (vH m k) (muFwd m k) (vFwd m k)
  let gammaHatNew : Fin K → ℝ := fun k ↦
    gammaHatUpdate st.epsHat eta (fun m ↦ muH m k) (fun m ↦ vH m k)
  let epsHatNew : ℝ := epsHatUpdate gammaHatNew
  let vBwdNew : Fin M → Fin K → Fin K → Fin L_p → ℝ := fun m k _ l ↦
    ((vH m k)⁻¹ - ∑ ζ ∈ excl l, (vFwd m k ζ)⁻¹)⁻¹
  let muBwdNew : Fin M → Fin K → Fin K → Fin L_p → ℂ := fun m k k' l ↦
    (vBwdNew m k k' l : ℂ) *
      (muH m k / (vH m k : ℂ) - ∑ ζ ∈ excl l, muFwd m k ζ / (vFwd m k ζ : ℂ))
  let vDeltaToZ : Fin M → Fin K → Fin L_p → ℝ := fun m k l ↦
    bwdDeltaToZVar (Pbar k l) (fun k' ↦ vBwdNew m k' k l)
  let muDeltaToZ : Fin M → Fin K → Fin L_p → ℂ := fun m k l ↦
    bwdDeltaToZMean (Pbar k l) (fun k' ↦ muBwdNew m k' k l)
  let vZ : Fin M → Fin K → Fin L_p → ℝ := fun m k l ↦
    beliefZVar (vDeltaToZ m k l) (st.lambdaHat k)
  let muZ : Fin M → Fin K → Fin L_p → ℂ := fun m k l ↦
    beliefZMean (vZ m k l) (Y m k l) (st.lambdaHat k) (muDeltaToZ m k l, vDeltaToZ m k l)
  let lambdaHatNew : Fin K → ℝ := fun k ↦
    lambdaHatUpdate (fun m l ↦ Y m k l) (fun m l ↦ muZ m k l) (fun m l ↦ vZ m k l)
  { epsHat := epsHatNew
    lambdaHat := lambdaHatNew
    gammaHat := gammaHatNew
    muH := muH
    vH := vH
    muBwd := muBwdNew
    vBwd := vBwdNew }

/-- Definitional unfolding of `pudmpStepWithExcl`. -/
theorem pudmpStepWithExcl_def {K M L_p : ℕ}
    (excl : Fin L_p → Finset (Fin L_p))
    (Y : Fin M → Fin K → Fin L_p → ℂ)
    (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (eta : ℝ) (st : PudmpState K M L_p) :
    pudmpStepWithExcl excl Y Pbar eta st =
      let vFwd : Fin M → Fin K → Fin L_p → ℝ := fun m k l ↦
        fwdDeltaToHVar (st.lambdaHat k) (Pbar k l) (fun k' ↦ st.vBwd m k' k l) k
      let muFwd : Fin M → Fin K → Fin L_p → ℂ := fun m k l ↦
        fwdDeltaToHMean (Y m k l) (Pbar k l) (fun k' ↦ st.muBwd m k' k l) k
      let vH : Fin M → Fin K → ℝ := fun m k ↦
        beliefHVar (vFwd m k) (st.gammaHat k)
      let muH : Fin M → Fin K → ℂ := fun m k ↦
        beliefHMean (vH m k) (muFwd m k) (vFwd m k)
      let gammaHatNew : Fin K → ℝ := fun k ↦
        gammaHatUpdate st.epsHat eta (fun m ↦ muH m k) (fun m ↦ vH m k)
      let epsHatNew : ℝ := epsHatUpdate gammaHatNew
      let vBwdNew : Fin M → Fin K → Fin K → Fin L_p → ℝ := fun m k _ l ↦
        ((vH m k)⁻¹ - ∑ ζ ∈ excl l, (vFwd m k ζ)⁻¹)⁻¹
      let muBwdNew : Fin M → Fin K → Fin K → Fin L_p → ℂ := fun m k k' l ↦
        (vBwdNew m k k' l : ℂ) *
          (muH m k / (vH m k : ℂ) - ∑ ζ ∈ excl l, muFwd m k ζ / (vFwd m k ζ : ℂ))
      let vDeltaToZ : Fin M → Fin K → Fin L_p → ℝ := fun m k l ↦
        bwdDeltaToZVar (Pbar k l) (fun k' ↦ vBwdNew m k' k l)
      let muDeltaToZ : Fin M → Fin K → Fin L_p → ℂ := fun m k l ↦
        bwdDeltaToZMean (Pbar k l) (fun k' ↦ muBwdNew m k' k l)
      let vZ : Fin M → Fin K → Fin L_p → ℝ := fun m k l ↦
        beliefZVar (vDeltaToZ m k l) (st.lambdaHat k)
      let muZ : Fin M → Fin K → Fin L_p → ℂ := fun m k l ↦
        beliefZMean (vZ m k l) (Y m k l) (st.lambdaHat k) (muDeltaToZ m k l, vDeltaToZ m k l)
      let lambdaHatNew : Fin K → ℝ := fun k ↦
        lambdaHatUpdate (fun m l ↦ Y m k l) (fun m l ↦ muZ m k l) (fun m l ↦ vZ m k l)
      { epsHat := epsHatNew
        lambdaHat := lambdaHatNew
        gammaHat := gammaHatNew
        muH := muH
        vH := vH
        muBwd := muBwdNew
        vBwd := vBwdNew } :=
  rfl

/-- Single iteration (Steps 1–8) of Algorithm 1 (`PUDMP-SBL-aUADCE`), using the three-symbol
exclusion window `pudExclWindow L_p`. -/
noncomputable def pudmpStep {K M L_p : ℕ}
    (Y : Fin M → Fin K → Fin L_p → ℂ)
    (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (eta : ℝ) (st : PudmpState K M L_p) : PudmpState K M L_p :=
  pudmpStepWithExcl (pudExclWindow L_p) Y Pbar eta st

/-- Definitional unfolding of `pudmpStep` in terms of the Step 1–8 message update rules. -/
theorem pudmpStep_def {K M L_p : ℕ}
    (Y : Fin M → Fin K → Fin L_p → ℂ)
    (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (eta : ℝ) (st : PudmpState K M L_p) :
    pudmpStep Y Pbar eta st =
      let vFwd : Fin M → Fin K → Fin L_p → ℝ := fun m k l ↦
        fwdDeltaToHVar (st.lambdaHat k) (Pbar k l) (fun k' ↦ st.vBwd m k' k l) k
      let muFwd : Fin M → Fin K → Fin L_p → ℂ := fun m k l ↦
        fwdDeltaToHMean (Y m k l) (Pbar k l) (fun k' ↦ st.muBwd m k' k l) k
      let vH : Fin M → Fin K → ℝ := fun m k ↦
        beliefHVar (vFwd m k) (st.gammaHat k)
      let muH : Fin M → Fin K → ℂ := fun m k ↦
        beliefHMean (vH m k) (muFwd m k) (vFwd m k)
      let gammaHatNew : Fin K → ℝ := fun k ↦
        gammaHatUpdate st.epsHat eta (fun m ↦ muH m k) (fun m ↦ vH m k)
      let epsHatNew : ℝ := epsHatUpdate gammaHatNew
      let vBwdNew : Fin M → Fin K → Fin K → Fin L_p → ℝ := fun m k _ l ↦
        bwdHToDeltaVar (vH m k) (vFwd m k) l
      let muBwdNew : Fin M → Fin K → Fin K → Fin L_p → ℂ := fun m k k' l ↦
        bwdHToDeltaMean (vBwdNew m k k' l) (vH m k) (muH m k) (muFwd m k) (vFwd m k) l
      let vDeltaToZ : Fin M → Fin K → Fin L_p → ℝ := fun m k l ↦
        bwdDeltaToZVar (Pbar k l) (fun k' ↦ vBwdNew m k' k l)
      let muDeltaToZ : Fin M → Fin K → Fin L_p → ℂ := fun m k l ↦
        bwdDeltaToZMean (Pbar k l) (fun k' ↦ muBwdNew m k' k l)
      let vZ : Fin M → Fin K → Fin L_p → ℝ := fun m k l ↦
        beliefZVar (vDeltaToZ m k l) (st.lambdaHat k)
      let muZ : Fin M → Fin K → Fin L_p → ℂ := fun m k l ↦
        beliefZMean (vZ m k l) (Y m k l) (st.lambdaHat k) (muDeltaToZ m k l, vDeltaToZ m k l)
      let lambdaHatNew : Fin K → ℝ := fun k ↦
        lambdaHatUpdate (fun m l ↦ Y m k l) (fun m l ↦ muZ m k l) (fun m l ↦ vZ m k l)
      { epsHat := epsHatNew
        lambdaHat := lambdaHatNew
        gammaHat := gammaHatNew
        muH := muH
        vH := vH
        muBwd := muBwdNew
        vBwd := vBwdNew } :=
  rfl

/-- Execution of `N_it` iterations of Algorithm 1 (`PUDMP-SBL-aUADCE`) from `pudmpInit`. -/
noncomputable def pudmpRun {K M L_p : ℕ} (N_it : ℕ)
    (Y : Fin M → Fin K → Fin L_p → ℂ)
    (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (eta : ℝ) : PudmpState K M L_p :=
  (pudmpStep Y Pbar eta)^[N_it] (pudmpInit K M L_p)

/-- Definitional unfolding of `pudmpRun`. -/
theorem pudmpRun_def {K M L_p : ℕ} (N_it : ℕ)
    (Y : Fin M → Fin K → Fin L_p → ℂ)
    (Pbar : Fin K → Fin L_p → Fin K → ℂ)
    (eta : ℝ) :
    pudmpRun N_it Y Pbar eta = (pudmpStep Y Pbar eta)^[N_it] (pudmpInit K M L_p) :=
  rfl

/-- Zero iterations of `pudmpRun` return `pudmpInit`. -/
@[simp]
theorem pudmpRun_zero {K M L_p : ℕ}
    (Y : Fin M → Fin K → Fin L_p → ℂ)
    (Pbar : Fin K → Fin L_p → Fin K → ℂ) (eta : ℝ) :
    pudmpRun 0 Y Pbar eta = pudmpInit K M L_p :=
  rfl

/-- Successor step of `pudmpRun`. -/
@[simp]
theorem pudmpRun_succ {K M L_p : ℕ} (n : ℕ)
    (Y : Fin M → Fin K → Fin L_p → ℂ)
    (Pbar : Fin K → Fin L_p → Fin K → ℂ) (eta : ℝ) :
    pudmpRun (n + 1) Y Pbar eta = pudmpStep Y Pbar eta (pudmpRun n Y Pbar eta) :=
  Function.iterate_succ_apply' _ n _

/-- User activity detection (UAD) binary decision $\hat{\alpha}_k = \mathbb{I}(\hat{\gamma}_k <
\gamma_{\mathrm{th}})$. -/
noncomputable def uadDecision {K M L_p : ℕ} (γ_th : ℝ)
    (st : PudmpState K M L_p) (k : Fin K) : Bool :=
  decide (st.gammaHat k < γ_th)

/-- Definitional unfolding of `uadDecision`. -/
theorem uadDecision_def {K M L_p : ℕ} (γ_th : ℝ) (st : PudmpState K M L_p) (k : Fin K) :
    uadDecision γ_th st k = decide (st.gammaHat k < γ_th) :=
  rfl

/-- Active decision characterization for `uadDecision`. -/
@[simp]
theorem uadDecision_eq_true {K M L_p : ℕ} (γ_th : ℝ) (st : PudmpState K M L_p) (k : Fin K) :
    uadDecision γ_th st k = true ↔ st.gammaHat k < γ_th := by
  rw [uadDecision_def, decide_eq_true_iff]

/-- Channel estimation (CE) output $\hat{h}^m_k$: equals the stored Step 2 marginal belief mean
$\mu^{N_{\mathrm{it}}}_{h^m_k}$ if UE $k$ is detected active ($\hat{\gamma}_k <
\gamma_{\mathrm{th}}$), and `0` otherwise (`WCL.tex`, line 474). -/
noncomputable def ceEstimate {K M L_p : ℕ} (γ_th : ℝ)
    (st : PudmpState K M L_p) (k : Fin K) (m : Fin M) : ℂ :=
  if uadDecision γ_th st k then st.muH m k else 0

/-- Definitional unfolding of `ceEstimate`. -/
theorem ceEstimate_def {K M L_p : ℕ} (γ_th : ℝ)
    (st : PudmpState K M L_p) (k : Fin K) (m : Fin M) :
    ceEstimate γ_th st k m = if uadDecision γ_th st k then st.muH m k else 0 :=
  rfl

/-- Channel estimate for a user detected active ($\hat{\gamma}_k < \gamma_{\mathrm{th}}$). -/
theorem ceEstimate_of_lt {K M L_p : ℕ} {γ_th : ℝ} {st : PudmpState K M L_p} {k : Fin K}
    (hk : st.gammaHat k < γ_th) (m : Fin M) :
    ceEstimate γ_th st k m = st.muH m k := by
  rw [ceEstimate_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd ((uadDecision_eq_true γ_th st k).mpr hk) h

/-- Channel estimate when inactive ($\neg(\hat{\gamma}_k < \gamma_{\mathrm{th}})$). -/
theorem ceEstimate_of_not_lt {K M L_p : ℕ} {γ_th : ℝ} {st : PudmpState K M L_p} {k : Fin K}
    (hk : ¬ st.gammaHat k < γ_th) (m : Fin M) :
    ceEstimate γ_th st k m = 0 := by
  rw [ceEstimate_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd ((uadDecision_eq_true γ_th st k).mp h) hk

/-! ### 2. Multi-Iteration Positivity Invariants -/

private lemma pudmpStepWithExcl_pos {K M L_p : ℕ} (hM : 0 < M) (hL : 0 < L_p)
    (excl : Fin L_p → Finset (Fin L_p))
    (Y : Fin M → Fin K → Fin L_p → ℂ)
    {Pbar : Fin K → Fin L_p → Fin K → ℂ} (hP : ∀ k l, Pbar k l k ≠ 0)
    {eta : ℝ} (heta : 0 ≤ eta) {st : PudmpState K M L_p}
    (hlam : ∀ k, 0 < st.lambdaHat k) (hgam : ∀ k, 0 < st.gammaHat k)
    (heps : 0 ≤ st.epsHat) (hv : ∀ m k k' l, 0 < st.vBwd m k k' l) :
    let st' := pudmpStepWithExcl excl Y Pbar eta st
    (∀ k, 0 < st'.lambdaHat k) ∧ (∀ k, 0 < st'.gammaHat k) ∧
      0 ≤ st'.epsHat ∧ (∀ m k, 0 < st'.vH m k) ∧ (∀ m k k' l, 0 < st'.vBwd m k k' l) := by
  intro st'
  let vFwd : Fin M → Fin K → Fin L_p → ℝ := fun m k l ↦
    fwdDeltaToHVar (st.lambdaHat k) (Pbar k l) (fun k' ↦ st.vBwd m k' k l) k
  have hvFwd : ∀ m k l, 0 < vFwd m k l := by
    intro m k l
    dsimp only [vFwd]
    rw [fwdDeltaToHVar_def]
    have hnum : 0 < (st.lambdaHat k)⁻¹ +
        ∑ k' ∈ Finset.univ.erase k, Complex.normSq (Pbar k l k') * st.vBwd m k' k l := by
      have h1 : 0 < (st.lambdaHat k)⁻¹ := inv_pos.mpr (hlam k)
      have h2 : 0 ≤ ∑ k' ∈ Finset.univ.erase k,
          Complex.normSq (Pbar k l k') * st.vBwd m k' k l :=
        Finset.sum_nonneg fun k' _ ↦ mul_nonneg (Complex.normSq_nonneg _) (hv m k' k l).le
      linarith
    exact div_pos hnum (Complex.normSq_pos.mpr (hP k l))
  let vH : Fin M → Fin K → ℝ := fun m k ↦ beliefHVar (vFwd m k) (st.gammaHat k)
  have hvH : ∀ m k, 0 < vH m k := fun m k ↦ beliefHVar_pos (hgam k) (hvFwd m k)
  let muFwd : Fin M → Fin K → Fin L_p → ℂ := fun m k l ↦
    fwdDeltaToHMean (Y m k l) (Pbar k l) (fun k' ↦ st.muBwd m k' k l) k
  let muH : Fin M → Fin K → ℂ := fun m k ↦ beliefHMean (vH m k) (muFwd m k) (vFwd m k)
  have hgam' : ∀ k, 0 < st'.gammaHat k := by
    intro k
    change 0 < gammaHatUpdate st.epsHat eta (fun m ↦ muH m k) (fun m ↦ vH m k)
    rw [gammaHatUpdate_def]
    have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
    have hsum : 0 < ∑ m : Fin M, (Complex.normSq (muH m k) + vH m k) :=
      Finset.sum_pos' (fun m _ ↦ add_nonneg (Complex.normSq_nonneg _) (hvH m k).le)
        ⟨⟨0, hM⟩, Finset.mem_univ _,
          add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (hvH ⟨0, hM⟩ k)⟩
    exact div_pos (by linarith) (by linarith)
  have hvBwd' : ∀ m k k' l, 0 < st'.vBwd m k k' l := by
    intro m k k' l
    change 0 < ((vH m k)⁻¹ - ∑ ζ ∈ excl l, (vFwd m k ζ)⁻¹)⁻¹
    dsimp only [vH]
    rw [beliefHVar_def, inv_inv]
    have hle : ∑ ζ ∈ excl l, (vFwd m k ζ)⁻¹ ≤ ∑ ζ : Fin L_p, (vFwd m k ζ)⁻¹ :=
      Finset.sum_le_univ_sum_of_nonneg fun ζ ↦ inv_nonneg.mpr (hvFwd m k ζ).le
    exact inv_pos.mpr (by linarith [hgam k])
  have hlam' : ∀ k, 0 < st'.lambdaHat k := by
    intro k
    let vDeltaToZ : Fin M → Fin L_p → ℝ := fun m l ↦
      bwdDeltaToZVar (Pbar k l) (fun k' ↦ st'.vBwd m k' k l)
    let muDeltaToZ : Fin M → Fin L_p → ℂ := fun m l ↦
      bwdDeltaToZMean (Pbar k l) (fun k' ↦ st'.muBwd m k' k l)
    have hvDeltaToZ : ∀ m l, 0 < vDeltaToZ m l := by
      intro m l
      dsimp only [vDeltaToZ]
      rw [bwdDeltaToZVar_def]
      exact Finset.sum_pos' (fun k' _ ↦ mul_nonneg (Complex.normSq_nonneg _) (hvBwd' m k' k l).le)
        ⟨k, Finset.mem_univ _, mul_pos (Complex.normSq_pos.mpr (hP k l)) (hvBwd' m k k l)⟩
    let vZ : Fin M → Fin L_p → ℝ := fun m l ↦ beliefZVar (vDeltaToZ m l) (st.lambdaHat k)
    let muZ : Fin M → Fin L_p → ℂ := fun m l ↦
      beliefZMean (vZ m l) (Y m k l) (st.lambdaHat k) (muDeltaToZ m l, vDeltaToZ m l)
    have hvZ : ∀ m l, 0 < vZ m l := by
      intro m l
      dsimp only [vZ]
      rw [beliefZVar_def]
      exact inv_pos.mpr (add_pos (inv_pos.mpr (hvDeltaToZ m l)) (hlam k))
    change 0 < lambdaHatUpdate (fun m l ↦ Y m k l) muZ vZ
    rw [lambdaHatUpdate_def]
    have hML : (0 : ℝ) < ((M * L_p : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos hM hL)
    have hden : 0 < ∑ m : Fin M, ∑ l : Fin L_p,
        (Complex.normSq (Y m k l - muZ m l) + vZ m l) :=
      Finset.sum_pos'
        (fun m _ ↦ Finset.sum_nonneg fun l _ ↦ add_nonneg (Complex.normSq_nonneg _) (hvZ m l).le)
        ⟨⟨0, hM⟩, Finset.mem_univ _, Finset.sum_pos'
          (fun l _ ↦ add_nonneg (Complex.normSq_nonneg _) (hvZ ⟨0, hM⟩ l).le)
          ⟨⟨0, hL⟩, Finset.mem_univ _,
            add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (hvZ ⟨0, hM⟩ ⟨0, hL⟩)⟩⟩
    exact div_pos hML hden
  exact ⟨hlam', hgam', epsHatUpdate_nonneg _, hvH, hvBwd'⟩

/-- Single-step positivity preservation for Algorithm 1 (`PUDMP-SBL-aUADCE`). -/
theorem pudmpStep_pos {K M L_p : ℕ} (hM : 0 < M) (hL : 0 < L_p)
    (Y : Fin M → Fin K → Fin L_p → ℂ)
    {Pbar : Fin K → Fin L_p → Fin K → ℂ} (hP : ∀ k l, Pbar k l k ≠ 0)
    {eta : ℝ} (heta : 0 ≤ eta) {st : PudmpState K M L_p}
    (hlam : ∀ k, 0 < st.lambdaHat k) (hgam : ∀ k, 0 < st.gammaHat k)
    (heps : 0 ≤ st.epsHat) (hv : ∀ m k k' l, 0 < st.vBwd m k k' l) :
    let st' := pudmpStep Y Pbar eta st
    (∀ k, 0 < st'.lambdaHat k) ∧ (∀ k, 0 < st'.gammaHat k) ∧
      0 ≤ st'.epsHat ∧ (∀ m k, 0 < st'.vH m k) ∧ (∀ m k k' l, 0 < st'.vBwd m k k' l) :=
  pudmpStepWithExcl_pos hM hL (pudExclWindow L_p) Y hP heta hlam hgam heps hv

/-- Multi-iteration positivity preservation for `pudmpRun N_it Y Pbar eta` across any number
`N_it` of iterations from `pudmpInit`. -/
theorem pudmpRun_pos (N_it : ℕ) {K M L_p : ℕ} (hM : 0 < M) (hL : 0 < L_p)
    (Y : Fin M → Fin K → Fin L_p → ℂ)
    {Pbar : Fin K → Fin L_p → Fin K → ℂ} (hP : ∀ k l, Pbar k l k ≠ 0)
    {eta : ℝ} (heta : 0 ≤ eta) :
    let st := pudmpRun N_it Y Pbar eta
    (∀ k, 0 < st.lambdaHat k) ∧ (∀ k, 0 < st.gammaHat k) ∧
      0 ≤ st.epsHat ∧ (∀ m k, 0 < st.vH m k) ∧ (∀ m k k' l, 0 < st.vBwd m k k' l) := by
  induction N_it with
  | zero =>
    rw [pudmpRun_def, Function.iterate_zero_apply, pudmpInit_def]
    refine ⟨fun _ ↦ zero_lt_one, fun _ ↦ zero_lt_one, by positivity,
      fun _ _ ↦ zero_lt_one, fun _ _ _ _ ↦ zero_lt_one⟩
  | succ n ih =>
    rw [pudmpRun_def, Function.iterate_succ_apply']
    rw [pudmpRun_def] at ih
    exact pudmpStep_pos hM hL Y hP heta ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.2

/-! ### 3. Synchronous `MP-BSBL` Specialization -/

/-- Synchronous `MP-BSBL` specialization of a message passing iteration, where all users share a
single matched filter (`Y` and `P` independent of `k`) and the cavity excludes only `{l}`. -/
noncomputable def syncMpStep {K M L_p : ℕ}
    (Y : Fin M → Fin L_p → ℂ) (P : Fin L_p → Fin K → ℂ)
    (eta : ℝ) (st : PudmpState K M L_p) : PudmpState K M L_p :=
  pudmpStepWithExcl (fun l ↦ {l}) (fun m _ l ↦ Y m l) (fun _ l k' ↦ P l k') eta st

/-- Definitional unfolding of `syncMpStep`. -/
theorem syncMpStep_def {K M L_p : ℕ}
    (Y : Fin M → Fin L_p → ℂ) (P : Fin L_p → Fin K → ℂ)
    (eta : ℝ) (st : PudmpState K M L_p) :
    syncMpStep Y P eta st =
      pudmpStepWithExcl (fun l ↦ {l}) (fun m _ l ↦ Y m l) (fun _ l k' ↦ P l k') eta st :=
  rfl

/-- Equivalence between `syncMpStep` and `pudmpStep` on matched-filter-independent inputs whenever
the exclusion window `pudExclWindow L_p l` coincides with `{l}` for all `l`. -/
theorem syncMpStep_eq_pudmpStep_of_excl {K M L_p : ℕ}
    (Y : Fin M → Fin L_p → ℂ) (P : Fin L_p → Fin K → ℂ)
    (eta : ℝ) (st : PudmpState K M L_p)
    (hexcl : ∀ l : Fin L_p, pudExclWindow L_p l = {l}) :
    syncMpStep Y P eta st =
      pudmpStep (fun m _ l ↦ Y m l) (fun _ l k' ↦ P l k') eta st := by
  have hfn : (fun l : Fin L_p ↦ ({l} : Finset (Fin L_p))) = pudExclWindow L_p :=
    funext fun l ↦ (hexcl l).symm
  change pudmpStepWithExcl (fun l ↦ {l}) (fun m _ l ↦ Y m l) (fun _ l k' ↦ P l k') eta st =
    pudmpStepWithExcl (pudExclWindow L_p) (fun m _ l ↦ Y m l) (fun _ l k' ↦ P l k') eta st
  rw [hfn]

/-- Single-step positivity preservation for the synchronous specialization `syncMpStep`. -/
theorem syncMpStep_pos {K M L_p : ℕ} (hM : 0 < M) (hL : 0 < L_p)
    (Y : Fin M → Fin L_p → ℂ)
    {P : Fin L_p → Fin K → ℂ} (hP : ∀ l k, P l k ≠ 0)
    {eta : ℝ} (heta : 0 ≤ eta) {st : PudmpState K M L_p}
    (hlam : ∀ k, 0 < st.lambdaHat k) (hgam : ∀ k, 0 < st.gammaHat k)
    (heps : 0 ≤ st.epsHat) (hv : ∀ m k k' l, 0 < st.vBwd m k k' l) :
    let st' := syncMpStep Y P eta st
    (∀ k, 0 < st'.lambdaHat k) ∧ (∀ k, 0 < st'.gammaHat k) ∧
      0 ≤ st'.epsHat ∧ (∀ m k, 0 < st'.vH m k) ∧ (∀ m k k' l, 0 < st'.vBwd m k k' l) :=
  pudmpStepWithExcl_pos hM hL (fun l ↦ {l}) (fun m _ l ↦ Y m l)
    (fun k l ↦ hP l k) heta hlam hgam heps hv

/-- Synchronous `MP-BSBL` factor-graph collapse (`WCL.tex`, Section III-E, line 486): when
`st.lambdaHat k` is shared across users `k`, `syncMpStep` yields backward messages `vBwd` and
`muBwd` independent of the target factor-node index `k'` and preserves equality of the $K$ noise
precision estimates `lambdaHat k`. -/
theorem syncMpStep_lambdaHat_const {K M L_p : ℕ}
    (Y : Fin M → Fin L_p → ℂ) (P : Fin L_p → Fin K → ℂ)
    (eta : ℝ) {st : PudmpState K M L_p}
    (hlam : ∀ k₁ k₂, st.lambdaHat k₁ = st.lambdaHat k₂) :
    let st' := syncMpStep Y P eta st
    (∀ k₁ k₂, st'.lambdaHat k₁ = st'.lambdaHat k₂) ∧
      (∀ m k k₁' k₂' l, st'.vBwd m k k₁' l = st'.vBwd m k k₂' l) ∧
      (∀ m k k₁' k₂' l, st'.muBwd m k k₁' l = st'.muBwd m k k₂' l) := by
  intro st'
  have hvBwd : ∀ m k k₁' k₂' l, st'.vBwd m k k₁' l = st'.vBwd m k k₂' l := fun _ _ _ _ _ ↦ rfl
  have hmuBwd : ∀ m k k₁' k₂' l, st'.muBwd m k k₁' l = st'.muBwd m k k₂' l := fun _ _ _ _ _ ↦ rfl
  have hlam' : ∀ k₁ k₂, st'.lambdaHat k₁ = st'.lambdaHat k₂ := by
    intro k₁ k₂
    have hvZ : ∀ m l,
        bwdDeltaToZVar (P l) (fun k' ↦ st'.vBwd m k' k₁ l) =
          bwdDeltaToZVar (P l) (fun k' ↦ st'.vBwd m k' k₂ l) := fun m l ↦ by
      simp only [bwdDeltaToZVar_def]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [hvBwd m k' k₁ k₂ l]
    have hmuZ : ∀ m l,
        bwdDeltaToZMean (P l) (fun k' ↦ st'.muBwd m k' k₁ l) =
          bwdDeltaToZMean (P l) (fun k' ↦ st'.muBwd m k' k₂ l) := fun m l ↦ by
      simp only [bwdDeltaToZMean_def]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [hmuBwd m k' k₁ k₂ l]
    simp only [st', syncMpStep_def, pudmpStepWithExcl_def, lambdaHatUpdate_def]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    have hvZeq :
        beliefZVar (bwdDeltaToZVar (P l) (fun k' ↦ st'.vBwd m k' k₁ l)) (st.lambdaHat k₁) =
          beliefZVar (bwdDeltaToZVar (P l) (fun k' ↦ st'.vBwd m k' k₂ l)) (st.lambdaHat k₂) := by
      rw [hvZ m l, hlam k₁ k₂]
    dsimp only [st', syncMpStep_def, pudmpStepWithExcl_def] at hvZeq hvZ hmuZ
    rw [hvZeq, hmuZ m l, hvZ m l, hlam k₁ k₂]
  exact ⟨hlam', hvBwd, hmuBwd⟩

/-! ### 4. Per-Step, Total, and Distributed Complexity Analysis -/

/-- Logarithmic operation count in Step 4 ($\hat{\epsilon}$ update, `WCL.tex`, line 482). -/
def pudmpStep4LogOps (K : ℕ) : ℕ :=
  K + 1

/-- Square-root operation count in Step 4 ($\hat{\epsilon}$ update, `WCL.tex`, line 482). -/
def pudmpStep4SqrtOps : ℕ :=
  1

/-- Multiplication/division count in Step 3 ($\hat{\gamma}_k$ update, `WCL.tex`, line 482). -/
def pudmpStep3MulDivOps (K M : ℕ) : ℕ :=
  2 * K * (M + 1)

/-- Linear $\mathcal{O}(K M)$ complexity bound for Step 3 (`WCL.tex`, line 482). -/
theorem pudmpStep3MulDivOps_le {K M : ℕ} (hM : 1 ≤ M) :
    pudmpStep3MulDivOps K M ≤ 4 * K * M := by
  dsimp only [pudmpStep3MulDivOps]
  calc
    2 * K * (M + 1) = 2 * K * M + 2 * K * 1 := by ring
    _ ≤ 2 * K * M + 2 * K * M := by gcongr
    _ = 4 * K * M := by ring

/-- Combined multiplication/division count for the $\mathcal{O}(K^2 L_p M)$ factor-node updates
(`WCL.tex`, line 482). -/
def pudmpStep1MulDivOps (K M L_p : ℕ) : ℕ :=
  2 * (M * K * L_p * (2 * K + 1))

/-- Quadratic $\mathcal{O}(K^2 L_p M)$ bound for `pudmpStep1MulDivOps` (`WCL.tex`, line 482). -/
theorem pudmpStep1MulDivOps_le {K M L_p : ℕ} (hK : 1 ≤ K) :
    pudmpStep1MulDivOps K M L_p ≤ 6 * K ^ 2 * L_p * M := by
  dsimp only [pudmpStep1MulDivOps]
  calc
    2 * (M * K * L_p * (2 * K + 1)) =
      4 * (K ^ 2 * L_p * M) + 2 * (1 * (K * L_p * M)) := by ring
    _ ≤ 4 * (K ^ 2 * L_p * M) + 2 * (K * (K * L_p * M)) := by gcongr
    _ = 6 * K ^ 2 * L_p * M := by ring

/-- Total real multiplication/division operations per iteration of Algorithm 1
(`WCL.tex`, Section III-D, line 482). -/
def pudmpStepMulDivOps (K M L_p : ℕ) : ℕ :=
  2 * (M * K * L_p * (2 * K + 1)) + 4 * (M * K * L_p) +
    2 * K * (M + 1) + 2 * K + 2 * (M * K * L_p)

/-- Definitional unfolding of `pudmpStepMulDivOps`. -/
theorem pudmpStepMulDivOps_def (K M L_p : ℕ) :
    pudmpStepMulDivOps K M L_p =
      2 * (M * K * L_p * (2 * K + 1)) + 4 * (M * K * L_p) +
        2 * K * (M + 1) + 2 * K + 2 * (M * K * L_p) :=
  rfl

/-- Exact step-by-step decomposition of `pudmpStepMulDivOps` across Steps 1 through 8 of Algorithm 1
(`WCL.tex`, Section III-D, line 482), where Steps 1 and 6 sum to `pudmpStep1MulDivOps K M L_p`. -/
theorem pudmpStepMulDivOps_decomp (K M L_p : ℕ) :
    pudmpStepMulDivOps K M L_p =
      M * K * L_p * (2 * K + 1) + M * K * L_p + pudmpStep3MulDivOps K M +
        2 * K + 2 * (M * K * L_p) + M * K * L_p * (2 * K + 1) +
        M * K * L_p + 2 * (M * K * L_p) := by
  dsimp only [pudmpStepMulDivOps, pudmpStep3MulDivOps]
  ring

/-- Per-processor multiplication/division count across `K` distributed processors
(`WCL.tex`, Section III-D, line 484). -/
def pudmpPerUserMulDivOps (K M L_p : ℕ) : ℕ :=
  2 * (M * L_p * (2 * K + 1)) + 4 * (M * L_p) + 2 * (M + 1) + 2 + 2 * (M * L_p)

/-- Definitional unfolding of `pudmpPerUserMulDivOps`. -/
theorem pudmpPerUserMulDivOps_def (K M L_p : ℕ) :
    pudmpPerUserMulDivOps K M L_p =
      2 * (M * L_p * (2 * K + 1)) + 4 * (M * L_p) + 2 * (M + 1) + 2 + 2 * (M * L_p) :=
  rfl

/-- Exact partition of `pudmpStepMulDivOps` across `K` parallel user processors
(`WCL.tex`, Section III-D, line 484). -/
theorem pudmpStepMulDivOps_eq_mul_perUser (K M L_p : ℕ) :
    pudmpStepMulDivOps K M L_p = K * pudmpPerUserMulDivOps K M L_p := by
  rw [pudmpStepMulDivOps_def, pudmpPerUserMulDivOps_def]
  ring

/-- Linear $\mathcal{O}(K L_p M)$ complexity bound at each distributed local processor
(`WCL.tex`, Section III-D, line 484). -/
theorem pudmpPerUserMulDivOps_le {K M L_p : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hL : 1 ≤ L_p) :
    pudmpPerUserMulDivOps K M L_p ≤ 18 * K * L_p * M := by
  rw [pudmpPerUserMulDivOps_def]
  have hML : M * L_p ≤ K * L_p * M := by
    calc M * L_p = 1 * (L_p * M) := by ring
      _ ≤ K * (L_p * M) := Nat.mul_le_mul_right _ hK
      _ = K * L_p * M := by ring
  have hM1 : M ≤ K * L_p * M := by simpa using Nat.mul_le_mul_right M (Nat.mul_le_mul hK hL)
  have h1 : 1 ≤ K * L_p * M := le_trans hM hM1
  calc
    2 * (M * L_p * (2 * K + 1)) + 4 * (M * L_p) + 2 * (M + 1) + 2 + 2 * (M * L_p) =
      4 * (K * L_p * M) + 8 * (M * L_p) + 2 * M + 4 * 1 := by ring
    _ ≤ 4 * (K * L_p * M) + 8 * (K * L_p * M) + 2 * (K * L_p * M) + 4 * (K * L_p * M) := by gcongr
    _ = 18 * K * L_p * M := by ring

/-- Sharp quadratic complexity bound `pudmpStepMulDivOps K M L_p ≤ 18 * K ^ 2 * L_p * M` for all
positive `K`, `M`, and `L_p`. -/
theorem pudmpStepMulDivOps_le {K M L_p : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) (hL : 1 ≤ L_p) :
    pudmpStepMulDivOps K M L_p ≤ 18 * K ^ 2 * L_p * M := by
  rw [pudmpStepMulDivOps_eq_mul_perUser]
  calc
    K * pudmpPerUserMulDivOps K M L_p ≤ K * (18 * K * L_p * M) :=
      Nat.mul_le_mul_left K (pudmpPerUserMulDivOps_le hK hM hL)
    _ = 18 * K ^ 2 * L_p * M := by ring

/-- Multi-user quadratic complexity bound `pudmpStepMulDivOps K M L_p ≤ 12 * K ^ 2 * L_p * M` for
`2 ≤ K`, `1 ≤ M`, and `1 ≤ L_p`. -/
theorem pudmpStepMulDivOps_le_of_two_le {K M L_p : ℕ}
    (hK : 2 ≤ K) (hM : 1 ≤ M) (hL : 1 ≤ L_p) :
    pudmpStepMulDivOps K M L_p ≤ 12 * K ^ 2 * L_p * M := by
  rw [pudmpStepMulDivOps_def]
  have h2K : 2 * K ≤ K ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right K hK
  have h2KL : 2 * K ≤ K ^ 2 * L_p := by simpa using Nat.mul_le_mul h2K hL
  have hMKL : 2 * (M * K * L_p) ≤ K ^ 2 * L_p * M := by
    calc 2 * (M * K * L_p) = 2 * K * L_p * M := by ring
      _ ≤ K ^ 2 * L_p * M := Nat.mul_le_mul_right M (Nat.mul_le_mul_right L_p h2K)
  have hKM : 2 * (K * M) ≤ K ^ 2 * L_p * M := by
    calc 2 * (K * M) = 2 * K * M := by ring
      _ ≤ K ^ 2 * L_p * M := Nat.mul_le_mul_right M h2KL
  have hK1 : 2 * K ≤ K ^ 2 * L_p * M := by simpa using Nat.mul_le_mul h2KL hM
  calc
    2 * (M * K * L_p * (2 * K + 1)) + 4 * (M * K * L_p) +
        2 * K * (M + 1) + 2 * K + 2 * (M * K * L_p) =
      4 * (K ^ 2 * L_p * M) + 4 * (2 * (M * K * L_p)) + (2 * (K * M)) + 2 * (2 * K) := by ring
    _ ≤ 4 * (K ^ 2 * L_p * M) + 4 * (K ^ 2 * L_p * M) +
        (K ^ 2 * L_p * M) + 2 * (K ^ 2 * L_p * M) := by gcongr
    _ = 11 * (K ^ 2 * L_p * M) := by ring
    _ ≤ 12 * (K ^ 2 * L_p * M) := Nat.mul_le_mul_right _ (by decide)
    _ = 12 * K ^ 2 * L_p * M := by ring

/-- Multi-iteration $\mathcal{O}(N_{\mathrm{it}} K^2 L_p M)$ operation count bound across `N_it`
iterations of Algorithm 1 (`PUDMP-SBL-aUADCE`). -/
theorem pudmpRunMulDivOps_le (N_it : ℕ) {K M L_p : ℕ}
    (hK : 1 ≤ K) (hM : 1 ≤ M) (hL : 1 ≤ L_p) :
    N_it * pudmpStepMulDivOps K M L_p ≤ 18 * N_it * K ^ 2 * L_p * M := by
  calc
    N_it * pudmpStepMulDivOps K M L_p ≤ N_it * (18 * K ^ 2 * L_p * M) :=
      Nat.mul_le_mul_left N_it (pudmpStepMulDivOps_le hK hM hL)
    _ = 18 * N_it * K ^ 2 * L_p * M := by ring

/-! ### 5. Section IV Performance Metrics (AER and CE-MSE) -/

/-- Activity-detection error rate $\mathrm{AER} = \frac{1}{K} \sum_{k=1}^K |\alpha_k -
\hat{\alpha}_k|$ (`WCL.tex`, Section IV, line 569). -/
noncomputable def activityErrorRate {K : ℕ} (α αHat : Fin K → Bool) : ℝ :=
  ((Finset.univ.filter fun k ↦ α k ≠ αHat k).card : ℝ) / K

/-- Nonnegativity of `activityErrorRate`. -/
theorem activityErrorRate_nonneg {K : ℕ} (α αHat : Fin K → Bool) :
    0 ≤ activityErrorRate α αHat := by
  dsimp only [activityErrorRate]
  positivity

/-- Upper bound `activityErrorRate α αHat ≤ 1`. -/
theorem activityErrorRate_le_one {K : ℕ} (α αHat : Fin K → Bool) :
    activityErrorRate α αHat ≤ 1 := by
  dsimp only [activityErrorRate]
  have hcard : ((Finset.univ.filter fun k ↦ α k ≠ αHat k).card : ℝ) ≤ (K : ℝ) := by
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Finset.card_fin K)
  by_cases hK : (K : ℝ) = 0
  · simp [hK]
  · exact (div_le_one (lt_of_le_of_ne (Nat.cast_nonneg K) (Ne.symm hK))).mpr hcard

/-- Zero-error characterization `activityErrorRate α αHat = 0 ↔ α = αHat`. -/
theorem activityErrorRate_eq_zero_iff {K : ℕ} (α αHat : Fin K → Bool) :
    activityErrorRate α αHat = 0 ↔ α = αHat := by
  dsimp only [activityErrorRate]
  by_cases hK : K = 0
  · subst hK; simp [Subsingleton.elim α αHat]
  · have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hK)
    rw [div_eq_zero_iff, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    simp [hKpos.ne', funext_iff]

/-- Channel-estimation mean square error $\mathrm{CE\text{-}MSE} = \frac{1}{K M} \sum_{k=1}^K
\sum_{m=1}^M |h^m_k - \hat{h}^m_k|^2$ (`WCL.tex`, Section IV, line 569). -/
noncomputable def channelEstMSE {K M : ℕ} (h hHat : Fin K → Fin M → ℂ) : ℝ :=
  (∑ k : Fin K, ∑ m : Fin M, Complex.normSq (h k m - hHat k m)) / ((K * M : ℕ) : ℝ)

/-- Nonnegativity of `channelEstMSE`. -/
theorem channelEstMSE_nonneg {K M : ℕ} (h hHat : Fin K → Fin M → ℂ) :
    0 ≤ channelEstMSE h hHat := by
  dsimp only [channelEstMSE]
  have hsum : 0 ≤ ∑ k : Fin K, ∑ m : Fin M, Complex.normSq (h k m - hHat k m) :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun m _ ↦ Complex.normSq_nonneg _
  positivity

/-- Zero-MSE characterization `channelEstMSE h hHat = 0 ↔ h = hHat`. -/
theorem channelEstMSE_eq_zero_iff {K M : ℕ} (h hHat : Fin K → Fin M → ℂ) :
    channelEstMSE h hHat = 0 ↔ h = hHat := by
  dsimp only [channelEstMSE]
  by_cases hKM : K * M = 0
  · have hKM0 : ((K * M : ℕ) : ℝ) = 0 := by exact_mod_cast hKM
    rw [hKM0, div_zero]
    rcases Nat.mul_eq_zero.mp hKM with rfl | rfl <;> simp [Subsingleton.elim h hHat]
  · have hKMpos : (0 : ℝ) < ((K * M : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hKM)
    rw [div_eq_zero_iff, or_iff_left hKMpos.ne', Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      Finset.sum_nonneg fun m _ ↦ Complex.normSq_nonneg _]
    simp_rw [Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦ Complex.normSq_nonneg _,
      Finset.mem_univ, forall_true_left, Complex.normSq_eq_zero, sub_eq_zero, funext_iff]

/-! ### 6. Non-Degenerate Concrete Witness (`K = 3, M = 2, L_p = 4`) -/

/-- Concrete non-degenerate instantiation of `pudmpRun`, `pudmpRun_pos` (including `vH`),
`ceEstimate`, `syncMpStep_lambdaHat_const`, `activityErrorRate`, `channelEstMSE`, and the
complexity bounds for `K = 3` users, `M = 2` antennas, and `L_p = 4` pilot symbols. -/
theorem pudmp_concrete_witness :
    let Y : Fin 2 → Fin 3 → Fin 4 → ℂ := fun _ _ _ ↦ 1
    let Pbar : Fin 3 → Fin 4 → Fin 3 → ℂ := fun _ _ _ ↦ 1
    let Ysyn : Fin 2 → Fin 4 → ℂ := fun _ _ ↦ 1
    let Psyn : Fin 4 → Fin 3 → ℂ := fun _ _ ↦ 1
    let st := pudmpRun 2 Y Pbar 0
    let stSync := syncMpStep Ysyn Psyn 0 (pudmpInit 3 2 4)
    (∀ k : Fin 3, 0 < st.lambdaHat k) ∧ (∀ k : Fin 3, 0 < st.gammaHat k) ∧ 0 ≤ st.epsHat ∧
      (∀ m : Fin 2, ∀ k : Fin 3, 0 < st.vH m k) ∧
      (∀ m : Fin 2, ∀ k k' : Fin 3, ∀ l : Fin 4, 0 < st.vBwd m k k' l) ∧
      ceEstimate (st.gammaHat 0 + 1) st 0 0 = st.muH 0 0 ∧
      ceEstimate (st.gammaHat 0) st 0 0 = 0 ∧
      (∀ k₁ k₂ : Fin 3, stSync.lambdaHat k₁ = stSync.lambdaHat k₂) ∧
      activityErrorRate (fun k : Fin 3 ↦ decide (k = 0)) (fun k : Fin 3 ↦ decide (k = 0)) = 0 ∧
      0 ≤ activityErrorRate (fun k : Fin 3 ↦ decide (k = 0)) (fun _ : Fin 3 ↦ false) ∧
      channelEstMSE (fun (k : Fin 3) (m : Fin 2) ↦ st.muH m k)
        (fun (k : Fin 3) (m : Fin 2) ↦ st.muH m k) = 0 ∧
      0 ≤ channelEstMSE (fun (k : Fin 3) (m : Fin 2) ↦ st.muH m k)
        (fun k m ↦ ceEstimate (st.gammaHat 0) st k m) ∧
      pudmpStep4LogOps 3 = 4 ∧ pudmpStep3MulDivOps 3 2 = 18 ∧
      pudmpStep1MulDivOps 3 2 4 = 336 ∧ pudmpPerUserMulDivOps 3 2 4 = 168 ∧
      pudmpStepMulDivOps 3 2 4 = 504 ∧ pudmpStepMulDivOps 3 2 4 ≤ 12 * 3 ^ 2 * 4 * 2 := by
  intro Y Pbar Ysyn Psyn st stSync
  obtain ⟨h1, h2, h3, h4, h5⟩ := pudmpRun_pos 2 (K := 3) (M := 2) (L_p := 4)
    (by decide) (by decide) Y (Pbar := Pbar) (fun _ _ ↦ one_ne_zero) le_rfl
  obtain ⟨hsync, _, _⟩ :=
    syncMpStep_lambdaHat_const Ysyn Psyn 0 (st := pudmpInit 3 2 4) (fun _ _ ↦ rfl)
  refine ⟨h1, h2, h3, h4, h5, ceEstimate_of_lt (lt_add_one _) 0,
    ceEstimate_of_not_lt (lt_irrefl _) 0,
    hsync, (activityErrorRate_eq_zero_iff _ _).mpr rfl, activityErrorRate_nonneg _ _,
    (channelEstMSE_eq_zero_iff _ _).mpr rfl, channelEstMSE_nonneg _ _, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    decide

end Papers.arxiv_2305_09954
