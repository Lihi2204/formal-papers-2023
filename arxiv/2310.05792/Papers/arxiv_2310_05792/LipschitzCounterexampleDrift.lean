module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haitong Liu, Qiang Li, Hoi-To Wai,
   "Two-timescale Derivative Free Optimization for Performative Prediction with Markovian Data",
   arXiv:2310.05792, https://arxiv.org/abs/2310.05792. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05792.Setup
public import Papers.arxiv_2310_05792.AuxiliaryLemmas
public import Papers.arxiv_2310_05792.InnerEpoch
public import Papers.arxiv_2310_05792.Algorithm
public import Papers.arxiv_2310_05792.TermBounds
public import Papers.arxiv_2310_05792.LipschitzCounterexampleTree
public import PaperLib.Probability.Coupling.DoeblinMinorization

import Papers.arxiv_2310_05792.ProbTVBounds
import Papers.arxiv_2310_05792.RateBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Counterexample Model and One-Epoch Lyapunov Drift Helpers

This module constructs the counterexample Markovian performative prediction model
`(ceLipLoss, ceLipDist, ceLipKernel)` and proves the one-step Lyapunov drift and trajectory
alignment lemmas used in `Papers.arxiv_2310_05792.LipschitzCounterexamples` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Filter Finset Function InnerProductSpace MeasureTheory Metric Module NonsmoothOptimization
  Preorder ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2310_05792

/-! ### 3. Counterexample Model `(ceLipLoss, ceLipDist, ceLipKernel)` and Standing Assumptions -/

/-- Uniform binary stationary distribution `(1/2) δ_true + (1/2) δ_false` on `Bool`. -/
@[expose] def ceDistMeas : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance instIsProbabilityMeasureCeDistMeas : IsProbabilityMeasure ceDistMeas := by
  refine ⟨?_⟩
  rw [ceDistMeas, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
    smul_eq_mul, mul_one]
  simpa using ENNReal.add_halves 1

private lemma integral_ceDistMeas (f : Bool → ℝ) :
    ∫ z, f z ∂ceDistMeas = (1 / 2) * f true + (1 / 2) * f false := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [ceDistMeas, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  simp

/-- Constant stationary distribution map `θ ↦ ceDistMeas` on `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] def ceLipDist : EuclideanSpace ℝ (Fin 1) → Measure Bool :=
  fun _ ↦ ceDistMeas

instance instIsProbabilityMeasureCeLipDist (θ : EuclideanSpace ℝ (Fin 1)) :
    IsProbabilityMeasure (ceLipDist θ) :=
  instIsProbabilityMeasureCeDistMeas

/-- Constant `7 / 8`-mixing lazy reset Markov kernel `resetMixtureKernel (1 / 8) ceDistMeas`. -/
@[expose] def ceLipKernel : EuclideanSpace ℝ (Fin 1) → Kernel Bool Bool :=
  fun _ ↦ resetMixtureKernel (1 / 8) ceDistMeas

instance instIsMarkovKernelCeLipKernel (θ : EuclideanSpace ℝ (Fin 1)) :
    IsMarkovKernel (ceLipKernel θ) :=
  isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) ceDistMeas

lemma integral_ceLipKernel (θ : EuclideanSpace ℝ (Fin 1)) (z : Bool) (f : Bool → ℝ) :
    ∫ z', f z' ∂ceLipKernel θ z = (15 / 16) * f z + (1 / 16) * f (!z) := by
  have h1 : Integrable f (ENNReal.ofReal (1 - 1 / 8) • Measure.dirac z) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 / 8) • ceDistMeas) :=
    (Integrable.of_finite).smul_measure ENNReal.ofReal_ne_top
  rw [ceLipKernel, resetMixtureKernel_apply, integral_add_measure h1 h2,
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_ceDistMeas,
    smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (by norm_num),
    ENNReal.toReal_ofReal (by norm_num)]
  cases z <;> simp <;> ring

/-- Non-Lipschitz bounded counterexample loss
`ceEps * sin(θ₀) + zSign z * cePerturb(θ₀)` on `EuclideanSpace ℝ (Fin 1) × Bool`. -/
@[expose] def ceLipLoss (θ : EuclideanSpace ℝ (Fin 1)) (z : Bool) : ℝ :=
  ceEps * Real.sin (θ.ofLp 0) + zSign z * cePerturb (θ.ofLp 0)

private lemma perfRisk_ceLipLoss (θ : EuclideanSpace ℝ (Fin 1)) :
    perfRisk ceLipLoss ceLipDist θ = ceEps * Real.sin (1 * θ.ofLp 0) := by
  rw [perfRisk_def, ceLipDist, integral_ceDistMeas, ceLipLoss, ceLipLoss]
  simp [zSign_def]
  ring

lemma isSmoothPerfRisk_ceLipLoss : IsSmoothPerfRisk ceLipLoss ceLipDist ceEps :=
  isSmoothPerfRisk_of_perfRisk_sin ceEps_pos zero_le_one
    (by rw [abs_of_pos ceEps_pos, one_pow, mul_one]) perfRisk_ceLipLoss

lemma gradient_perfRisk_ceLipLoss (θ : EuclideanSpace ℝ (Fin 1)) :
    gradient (perfRisk ceLipLoss ceLipDist) θ =
      (ceEps * Real.cos (θ.ofLp 0)) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  simpa using (hasGradientAt_perfRisk_sin perfRisk_ceLipLoss θ).gradient

lemma hasBoundedLoss_ceLipLoss : HasBoundedLoss ceLipLoss ceG := by
  rw [hasBoundedLoss_iff]
  refine ⟨ceG_pos, ?_, fun θ z ↦ ?_⟩
  · have hproj : Measurable fun q : EuclideanSpace ℝ (Fin 1) × Bool ↦ q.1.ofLp 0 :=
      ((EuclideanSpace.proj (0 : Fin 1)).continuous.comp continuous_fst).measurable
    have hsin : Measurable fun q : EuclideanSpace ℝ (Fin 1) × Bool ↦
        ceEps * Real.sin (q.1.ofLp 0) :=
      measurable_const.mul (Real.continuous_sin.measurable.comp hproj)
    have hz : Measurable fun q : EuclideanSpace ℝ (Fin 1) × Bool ↦ zSign q.2 :=
      (measurable_of_countable zSign).comp measurable_snd
    have hb : Measurable fun q : EuclideanSpace ℝ (Fin 1) × Bool ↦ cePerturb (q.1.ofLp 0) :=
      measurable_cePerturb.comp hproj
    exact hsin.add (hz.mul hb)
  · dsimp [ceLipLoss]
    rw [ceG_def]
    have h1 : |ceEps * Real.sin (θ.ofLp 0)| ≤ ceEps := by
      rw [abs_mul, abs_of_pos ceEps_pos]
      exact mul_le_of_le_one_right ceEps_pos.le (Real.abs_sin_le_one _)
    have h2 : |zSign z * cePerturb (θ.ofLp 0)| ≤ ceB := by
      rw [abs_mul]
      rcases zSign_eq_one_or_neg_one z with h | h <;> rw [h] <;>
        simp [abs_cePerturb_le]
    exact (abs_add_le _ _).trans (by linarith)

lemma hasLipschitzDistMap_ceLipDist : HasLipschitzDistMap ceLipDist 1 :=
  hasLipschitzDistMap_const ceDistMeas zero_lt_one

lemma hasSmoothKernel_ceLipKernel : HasSmoothKernel ceLipKernel 0 :=
  hasSmoothKernel_const _ le_rfl

lemma hasGeometricMixing_ceLipKernel :
    HasGeometricMixing ceLipKernel ceLipDist ceRho 1 := by
  have : IsMarkovKernel (resetMixtureKernel (1 / 8) ceDistMeas) :=
    isMarkovKernel_resetMixtureKernel (by norm_num) (by norm_num) ceDistMeas
  rw [hasGeometricMixing_iff]
  refine ⟨ceRho_pos.le, ceRho_lt_one, zero_le_one, fun _ ↦ ?_, fun _ k z ↦ ?_⟩
  · exact invariant_resetMixtureKernel (ε := 1 / 8) (by norm_num) (by norm_num) ceDistMeas
  · have hinv : (resetMixtureKernel (1 / 8) ceDistMeas).Invariant ceDistMeas :=
      invariant_resetMixtureKernel (ε := 1 / 8) (by norm_num) (by norm_num) ceDistMeas
    have hdoeb : IsDoeblinMinorized (resetMixtureKernel (1 / 8) ceDistMeas) (1 / 8) ceDistMeas :=
      isDoeblinMinorized_resetMixtureKernel (ε := 1 / 8) (by norm_num) ceDistMeas
    have htv := hdoeb.tvDist_pow_comp_invariant_le (μ := Measure.dirac z) hinv k
    have hbind : ((resetMixtureKernel (1 / 8) ceDistMeas ^ k : Kernel Bool Bool) ∘ₘ
        Measure.dirac z) = (resetMixtureKernel (1 / 8) ceDistMeas ^ k) z :=
      Measure.dirac_bind (resetMixtureKernel (1 / 8) ceDistMeas ^ k).measurable z
    rw [hbind] at htv
    rw [ceLipKernel, ceLipDist, probTvDist_eq_div_two]
    have htv_le : tvDist (Measure.dirac z) ceDistMeas ≤ 2 := by
      have h1 : probTvDist (Measure.dirac z) ceDistMeas ≤ 1 := probTvDist_le_one _ _
      rw [probTvDist_eq_div_two] at h1
      linarith
    calc
      tvDist ((resetMixtureKernel (1 / 8) ceDistMeas ^ k) z) ceDistMeas / 2
          ≤ ((1 - 1 / 8) ^ k * tvDist (Measure.dirac z) ceDistMeas) / 2 := by gcongr
      _ ≤ ((1 - 1 / 8) ^ k * 2) / 2 := by gcongr
      _ = 1 * ceRho ^ k := by rw [ceRho_def]; norm_num

/-- Outer trajectory law of `DFO(ceLam)` for `(ceLipLoss, ceLipDist, ceLipKernel)` initialized at
`(0, false)`. -/
@[expose] def ceTrajMeasure : Measure (Π n, OuterX 1 Bool n) :=
  dfoTrajectoryMeasure hasSmoothKernel_ceLipKernel ceLipLoss
    hasBoundedLoss_ceLipLoss.measurable_uncurry ceDelta ceEta ceLam ceTau 0 false

theorem ceTrajMeasure_def :
    ceTrajMeasure = dfoTrajectoryMeasureOfLaw (Measure.dirac (0, false))
      hasSmoothKernel_ceLipKernel ceLipLoss hasBoundedLoss_ceLipLoss.measurable_uncurry
      ceDelta ceEta ceLam ceTau := by
  rw [ceTrajMeasure, dfoTrajectoryMeasure_def, dfoTrajectoryMeasureOfLaw_def]

instance instIsProbabilityMeasureCeTrajMeasure : IsProbabilityMeasure ceTrajMeasure := by
  rw [ceTrajMeasure_def]; infer_instance

/-! ### 4. Trajectory Alignment and One-Epoch Lyapunov Drift -/

private lemma epochIterate_ofLp_succ (δ η lam : ℝ) (τ : ℕ)
    (θ u : EuclideanSpace ℝ (Fin 1)) (z : ℕ → Bool) (m : ℕ) :
    (epochIterate ceLipLoss δ η lam τ θ u z (m + 1)).ofLp 0 =
      (epochIterate ceLipLoss δ η lam τ θ u z m).ofLp 0 -
        (η * lam ^ (τ - (m + 1)) / δ) *
          (ceEps * Real.sin ((epochIterate ceLipLoss δ η lam τ θ u z m + δ • u).ofLp 0) +
            zSign (z (m + 1)) *
              cePerturb ((epochIterate ceLipLoss δ η lam τ θ u z m + δ • u).ofLp 0)) *
          u.ofLp 0 := by
  rw [epochIterate_succ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onePointGradEst_def,
    PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
  dsimp [ceLipLoss]
  simp only [Nat.cast_one]
  ring

/-- Helper constructing a `StepChoice b` from the next inner sample `zNext` and new direction
`uNext`. -/
@[expose] def mkChoiceAux (zNext uNext : Bool) : (b : Bool) → StepChoice b
  | false => .stay zNext
  | true => .turn zNext uNext

private lemma choiceZ_mkChoiceAux (zNext uNext b : Bool) :
    choiceZ (mkChoiceAux zNext uNext b) = zNext := by
  cases b <;> rfl

private lemma choiceU_mkChoiceAux (uOld zNext uNext b : Bool) :
    choiceU uOld (mkChoiceAux zNext uNext b) = if b then uNext else uOld := by
  cases b <;> rfl

/-- Tree step choice realized along an outer realization `ω` at global inner index `N`. -/
@[expose] def mkChoice (ω : Π n, OuterX 1 Bool n) (N : ℕ) : StepChoice (isEpochEnd N) :=
  mkChoiceAux (dfoInnerZ (stepIdx N).1 ω ((stepIdx N).2 + 1))
    (dirToBool (dfoDir ((stepIdx N).1 + 1) ω)) (isEpochEnd N)

/-- Discrete history tree node `Hist N` induced by an outer realization `ω` up to step `N`. -/
@[expose] def histOf (ω : Π n, OuterX 1 Bool n) : (N : ℕ) → Hist N
  | 0 => dirToBool (dfoDir 0 ω)
  | N + 1 => (histOf ω N, mkChoice ω N)

private lemma histOf_state (ω : Π n, OuterX 1 Bool n) (hω0 : ω 0 = (0, false)) (N : ℕ) :
    let k := (stepIdx N).1
    let m := (stepIdx N).2
    let s := (buildLevelData N).state (histOf ω N)
    s.θEpoch = (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0 ∧
    s.θCurr = (dfoInnerTheta ceLipLoss ceDelta ceEta ceLam ceTau k m ω).ofLp 0 ∧
    s.zCurr = (if m = 0 then dfoState ceLipLoss ceDelta ceEta ceLam ceTau k ω
      else dfoInnerZ k ω m) ∧
    s.uCurr = dirToBool (dfoDir k ω) := by
  induction N with
  | zero =>
    dsimp only
    rw [buildLevelData_state_zero (histOf ω 0)]
    have hidx0 : stepIdx 0 = (0, 0) := rfl
    rw [hidx0]
    dsimp only
    rw [dfoInnerTheta_def, epochIterate_zero, dfoTheta_zero, dfoState_zero, hω0]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ N ih =>
    obtain ⟨ih_ep, ih_curr, _, ih_u⟩ := ih
    let k := (stepIdx N).1
    let m := (stepIdx N).2
    have hq' : ((buildLevelData N).state (histOf ω N)).θCurr +
        ceDelta k * uSign ((buildLevelData N).state (histOf ω N)).uCurr =
        (dfoInnerTheta ceLipLoss ceDelta ceEta ceLam ceTau k m ω +
          ceDelta k • (dfoDir k ω : EuclideanSpace ℝ (Fin 1))).ofLp 0 := by
      rw [ih_curr, ih_u, uSign_dirToBool, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hθ_next :
        ((buildLevelData N).state (histOf ω N)).θCurr -
          (ceEta k * ceLam ^ (ceTau k - (m + 1)) / ceDelta k) *
            (ceEps * Real.sin (((buildLevelData N).state (histOf ω N)).θCurr +
              ceDelta k * uSign ((buildLevelData N).state (histOf ω N)).uCurr) +
              zSign (dfoInnerZ k ω (m + 1)) * ((buildLevelData N).val (histOf ω N))) *
            uSign ((buildLevelData N).state (histOf ω N)).uCurr =
          (dfoInnerTheta ceLipLoss ceDelta ceEta ceLam ceTau k (m + 1) ω).ofLp 0 := by
      rw [dfoInnerTheta_def, epochIterate_ofLp_succ, ← dfoInnerTheta_def, ← ih_curr,
        ← uSign_dirToBool, ← ih_u, ← cePerturb_queryX N (histOf ω N)]
      exact hq' ▸ rfl
    dsimp [histOf]
    rw [buildLevelData_state_succ, stepNodeState_def, choiceIsTurn_eq, mkChoice,
      choiceZ_mkChoiceAux, choiceU_mkChoiceAux]
    by_cases hm : m + 1 < ceTau k
    · have hidx : stepIdx (N + 1) = (k, m + 1) := by rw [stepIdx_succ]; simp [k, m, hm]
      have hend : isEpochEnd N = false := by rw [isEpochEnd_def]; simp [k, m, hm]
      have hm_ne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      rw [hidx]
      dsimp only
      simp only [hend, Bool.false_eq_true, ↓reduceIte, hm_ne]
      exact ⟨ih_ep, hθ_next, rfl, ih_u⟩
    · have hm_lt : m < ceTau k := stepIdx_snd_lt N
      have hm_eq : m + 1 = ceTau k := by omega
      have hidx : stepIdx (N + 1) = (k + 1, 0) := by rw [stepIdx_succ]; simp [k, m, hm]
      have hend : isEpochEnd N = true := by rw [isEpochEnd_def]; simp [k, m, hm]
      have hθ_k1 :
          (dfoInnerTheta ceLipLoss ceDelta ceEta ceLam ceTau k (m + 1) ω).ofLp 0 =
            (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau (k + 1) ω).ofLp 0 := by
        rw [hm_eq, dfoTheta_succ, dfoEpochSum_def, ← epochIterate_tau_eq_sub_smul_epochGradSum,
          dfoInnerTheta_def, dfoDir_def, dfoInnerZ_def]
      rw [hidx]
      dsimp only
      simp only [hend, ↓reduceIte]
      refine ⟨hθ_next.trans hθ_k1, ?_, ?_, rfl⟩
      · rw [dfoInnerTheta_def, epochIterate_zero]
        exact hθ_next.trans hθ_k1
      · rw [dfoState_succ, dfoInnerZ_def, hm_eq]

/-- Updates the outer direction recorded at the epoch boundary leading into step `N`. -/
@[expose] def setDirAtEpochStart : (N : ℕ) → Hist N → Bool → Hist N
  | 0, _, uNew => uNew
  | _ + 1, (h, br), uNew => (h, setChoiceU uNew br)

private lemma choiceU_eq_of_eq_false (uOld : Bool) {b : Bool} (br : StepChoice b)
    (hb : b = false) : choiceU uOld br = uOld := by
  subst hb
  cases br
  rfl

private lemma buildLevelData_succ_setChoiceU (N : ℕ) (h' : Hist N)
    (br : StepChoice (isEpochEnd N)) (uNew : Bool) :
    let sOld := (buildLevelData (N + 1)).state (h', br)
    let sNew := (buildLevelData (N + 1)).state (setDirAtEpochStart (N + 1) (h', br) uNew)
    sNew.θEpoch = sOld.θEpoch ∧ sNew.θCurr = sOld.θCurr ∧
      sNew.zCurr = sOld.zCurr ∧
      sNew.uCurr = (if isEpochEnd N = true then uNew else sOld.uCurr) := by
  dsimp [setDirAtEpochStart]
  rw [buildLevelData_state_succ, buildLevelData_state_succ, stepNodeState_def, stepNodeState_def,
    choiceIsTurn_setChoiceU, choiceZ_setChoiceU, choiceU_setChoiceU, choiceIsTurn_eq br]
  refine ⟨rfl, rfl, rfl, ?_⟩
  by_cases hend : isEpochEnd N = true
  · simp [hend]
  · simp [hend, choiceU_eq_of_eq_false _ br (Bool.eq_false_iff.mpr hend)]

private lemma setDirAtEpochStart_state {k : ℕ} (hk : 1 ≤ k) (h : Hist (epochPrefixSum k))
    (uNew : Bool) :
    let sOld := (buildLevelData (epochPrefixSum k)).state h
    let sNew :=
      (buildLevelData (epochPrefixSum k)).state (setDirAtEpochStart (epochPrefixSum k) h uNew)
    sNew.θEpoch = sOld.θEpoch ∧ sNew.θCurr = sOld.θCurr ∧
      sNew.zCurr = sOld.zCurr ∧ sNew.uCurr = uNew := by
  let N_prev := epochPrefixSum (k - 1) + (ceTau (k - 1) - 1)
  have hSk : epochPrefixSum k = N_prev + 1 := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk_eq, epochPrefixSum_succ]
    have hτ := ceTau_ge_one (k - 1)
    dsimp [N_prev]
    omega
  have hend : isEpochEnd N_prev = true := by
    have hidx : stepIdx N_prev = (k - 1, ceTau (k - 1) - 1) :=
      stepIdx_epochPrefixSum_sub_one (k - 1)
    have hτ : 1 ≤ ceTau (k - 1) := ceTau_ge_one (k - 1)
    rw [isEpochEnd_def, hidx, decide_eq_true_eq]
    dsimp only
    omega
  revert h
  rw [hSk]
  intro ⟨h', br⟩
  have hlem := buildLevelData_succ_setChoiceU N_prev h' br uNew
  refine ⟨hlem.1, hlem.2.1, hlem.2.2.1, hlem.2.2.2.trans ?_⟩
  simp [hend]

/-- Inner-step tree branch preserving direction (`uNext := false`) with observation `zNext`. -/
@[expose] def mkInnerChoice (N : ℕ) (zNext : Bool) : StepChoice (isEpochEnd N) :=
  mkChoiceAux zNext false (isEpochEnd N)

/-- Discrete history inside epoch `k` initialized with direction `u` and sample path `zSeq`. -/
@[expose] def histOfInner (k : ℕ) (hStart : Hist (epochPrefixSum k))
    (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (zSeq : ℕ → Bool) :
    (m : ℕ) → Hist (epochPrefixSum k + m)
  | 0 => setDirAtEpochStart (epochPrefixSum k) hStart (dirToBool u)
  | m + 1 => (histOfInner k hStart u zSeq m, mkInnerChoice (epochPrefixSum k + m) (zSeq (m + 1)))

lemma histOfInner_state {k : ℕ} (hk : 1 ≤ k) (ω : Π n, OuterX 1 Bool n)
    (hω0 : ω 0 = (0, false)) (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (zSeq : ℕ → Bool) :
    ∀ m < ceTau k,
      let N := epochPrefixSum k + m
      let s := (buildLevelData N).state (histOfInner k (histOf ω (epochPrefixSum k)) u zSeq m)
      let θ := dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω
      s.θEpoch = θ.ofLp 0 ∧
      s.θCurr = (epochIterate ceLipLoss (ceDelta k) (ceEta k) ceLam (ceTau k) θ
        (u : EuclideanSpace ℝ (Fin 1)) zSeq m).ofLp 0 ∧
      (1 ≤ m → s.zCurr = zSeq m) ∧
      s.uCurr = dirToBool u := by
  intro m hm
  induction m with
  | zero =>
    have h0 := histOf_state ω hω0 (epochPrefixSum k)
    have hidx : stepIdx (epochPrefixSum k) = (k, 0) :=
      stepIdx_epochPrefixSum_add k 0 (ceTau_ge_one k)
    rw [hidx] at h0
    have hset := setDirAtEpochStart_state hk (histOf ω (epochPrefixSum k)) (dirToBool u)
    dsimp [histOfInner]
    refine ⟨hset.1.trans h0.1, ?_, fun h1 ↦ absurd h1 (by omega), hset.2.2.2⟩
    rw [epochIterate_zero]
    exact hset.2.1.trans (h0.2.1.trans (by rw [dfoInnerTheta_def, epochIterate_zero]))
  | succ m ih =>
    have hm_lt : m < ceTau k := Nat.lt_of_succ_lt hm
    obtain ⟨ih_ep, ih_curr, _, ih_u⟩ := ih hm_lt
    let N := epochPrefixSum k + m
    have hidx : stepIdx N = (k, m) := stepIdx_epochPrefixSum_add k m hm_lt
    have hend : isEpochEnd N = false := by rw [isEpochEnd_def, hidx]; simp [hm]
    let hPrev := histOfInner k (histOf ω (epochPrefixSum k)) u zSeq m
    have hq' : ((buildLevelData N).state hPrev).θCurr +
        ceDelta k * uSign ((buildLevelData N).state hPrev).uCurr =
        (epochIterate ceLipLoss (ceDelta k) (ceEta k) ceLam (ceTau k)
          (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω)
          (u : EuclideanSpace ℝ (Fin 1)) zSeq m +
          ceDelta k • (u : EuclideanSpace ℝ (Fin 1))).ofLp 0 := by
      rw [ih_curr, ih_u, uSign_dirToBool, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hθ_next :
        ((buildLevelData N).state hPrev).θCurr -
          (ceEta k * ceLam ^ (ceTau k - (m + 1)) / ceDelta k) *
            (ceEps * Real.sin (((buildLevelData N).state hPrev).θCurr +
              ceDelta k * uSign ((buildLevelData N).state hPrev).uCurr) +
              zSign (choiceZ (mkInnerChoice N (zSeq (m + 1)))) *
                ((buildLevelData N).val hPrev)) *
            uSign ((buildLevelData N).state hPrev).uCurr =
          (epochIterate ceLipLoss (ceDelta k) (ceEta k) ceLam (ceTau k)
            (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω)
            (u : EuclideanSpace ℝ (Fin 1)) zSeq (m + 1)).ofLp 0 := by
      rw [epochIterate_ofLp_succ, ← ih_curr, ← uSign_dirToBool, ← ih_u,
        mkInnerChoice, choiceZ_mkChoiceAux, ← cePerturb_queryX N hPrev]
      have hq_def : queryX N hPrev = ((buildLevelData N).state hPrev).θCurr +
          ceDelta k * uSign ((buildLevelData N).state hPrev).uCurr := by
        rw [queryX_def, queryXOfState_def, hidx]
      rw [hq_def, hq']
    have hadd_assoc : epochPrefixSum k + (m + 1) = N + 1 := (Nat.add_assoc _ _ _).symm
    have hres :
        let s := (buildLevelData (N + 1)).state (hPrev, mkInnerChoice N (zSeq (m + 1)))
        let θ := dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω
        s.θEpoch = θ.ofLp 0 ∧
        s.θCurr = (epochIterate ceLipLoss (ceDelta k) (ceEta k) ceLam (ceTau k) θ
          (u : EuclideanSpace ℝ (Fin 1)) zSeq (m + 1)).ofLp 0 ∧
        (1 ≤ m + 1 → s.zCurr = zSeq (m + 1)) ∧
        s.uCurr = dirToBool u := by
      rw [buildLevelData_state_succ, stepNodeState_def, choiceIsTurn_eq, mkInnerChoice,
        choiceZ_mkChoiceAux, choiceU_mkChoiceAux, hidx]
      simp only [hend, Bool.false_eq_true, ↓reduceIte]
      rw [mkInnerChoice, choiceZ_mkChoiceAux] at hθ_next
      exact ⟨ih_ep, hθ_next, fun _ ↦ trivial, ih_u⟩
    exact Eq.ndrec (motive := fun M ↦
      ∀ hM : epochPrefixSum k + (m + 1) = M,
        let s := (buildLevelData M).state
          (cast (congrArg Hist hM) (histOfInner k (histOf ω (epochPrefixSum k)) u zSeq (m + 1)))
        let θ := dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω
        s.θEpoch = θ.ofLp 0 ∧
        s.θCurr = (epochIterate ceLipLoss (ceDelta k) (ceEta k) ceLam (ceTau k) θ
          (u : EuclideanSpace ℝ (Fin 1)) zSeq (m + 1)).ofLp 0 ∧
        (1 ≤ m + 1 → s.zCurr = zSeq (m + 1)) ∧
        s.uCurr = dirToBool u)
      (fun _ ↦ hres) hadd_assoc rfl

/-- Exponential Lyapunov barrier `exp(32 * x) + exp(-32 * x)` used in the drift argument. -/
@[expose] def lyapV (x : ℝ) : ℝ :=
  Real.exp (32 * x) + Real.exp (-32 * x)

lemma lyapV_nonneg (x : ℝ) : 0 ≤ lyapV x :=
  add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le

private lemma lyapV_even (x : ℝ) : lyapV (-x) = lyapV x := by
  dsimp [lyapV]
  rw [show (32 : ℝ) * (-x) = -32 * x by ring, show (-32 : ℝ) * (-x) = 32 * x by ring, add_comm]

lemma lyapV_zero : lyapV 0 = 2 := by
  dsimp [lyapV]
  norm_num

/-- Clamped version `lyapV (max (-R) (min R x))` guaranteeing boundedness and integrability. -/
@[expose] def lyapVClamp (R x : ℝ) : ℝ :=
  lyapV (max (-R) (min R x))

lemma lyapVClamp_eq_of_abs_le {R x : ℝ} (hx : |x| ≤ R) :
    lyapVClamp R x = lyapV x := by
  rw [abs_le] at hx
  dsimp [lyapVClamp]
  rw [min_eq_right hx.2, max_eq_right hx.1]

lemma abs_lyapVClamp_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |lyapVClamp R x| ≤ 2 * Real.exp (32 * R) := by
  have h1 : max (-R) (min R x) ≤ R := max_le (by linarith) (min_le_left R x)
  have h2 : -R ≤ max (-R) (min R x) := le_max_left (-R) (min R x)
  dsimp [lyapVClamp]
  rw [abs_of_nonneg (lyapV_nonneg _)]
  dsimp [lyapV]
  have he1 : Real.exp (32 * max (-R) (min R x)) ≤ Real.exp (32 * R) :=
    Real.exp_le_exp.mpr (by linarith)
  have he2 : Real.exp (-32 * max (-R) (min R x)) ≤ Real.exp (32 * R) :=
    Real.exp_le_exp.mpr (by linarith)
  linarith

lemma measurable_lyapVClamp (R : ℝ) : Measurable (lyapVClamp R) := by
  have hc : Continuous (fun x : ℝ ↦
      Real.exp (32 * max (-R) (min R x)) + Real.exp (-32 * max (-R) (min R x))) := by
    fun_prop
  exact hc.measurable

lemma exp_le_one_add_add_two_sq {t : ℝ} (ht : t ≤ 1 / 2) :
    Real.exp t ≤ 1 + t + 2 * t ^ 2 := by
  have h1 : 0 < 1 - t := by linarith
  have hexp : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hinv : Real.exp t ≤ 1 / (1 - t) := by
    rw [le_div_iff₀ h1]
    calc
      Real.exp t * (1 - t) ≤ Real.exp t * Real.exp (-t) :=
        mul_le_mul_of_nonneg_left hexp (Real.exp_pos t).le
      _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  refine hinv.trans ?_
  rw [div_le_iff₀ h1]
  nlinarith [sq_nonneg t]

private lemma exp_thirtytwo_le {d r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hd : |d| ≤ (4 / 3 * ceG) * r) :
    Real.exp (32 * d) ≤ 1 + 32 * d + 2 * (32 * (4 / 3 * ceG)) ^ 2 * r := by
  let maxY : ℝ := 4 / 3 * ceG
  have hd' : |d| ≤ maxY * r := hd
  have hmaxY_pos : 0 < maxY := by dsimp [maxY]; rw [ceG_def, ceB_def, ceEps_def]; norm_num
  have h32_ub : 32 * maxY ≤ 1 / 2 := by dsimp [maxY]; rw [ceG_def, ceB_def, ceEps_def]; norm_num
  have hr_sq : r ^ 2 ≤ r := by nlinarith
  have hd_le : 32 * d ≤ 1 / 2 := by
    have := (abs_le.mp hd').2
    nlinarith
  refine (exp_le_one_add_add_two_sq hd_le).trans ?_
  have hsq : (32 * d) ^ 2 ≤ (32 * maxY) ^ 2 * r := by
    have ha := abs_le.mp hd'
    calc
      (32 * d) ^ 2 ≤ (32 * maxY * r) ^ 2 := by nlinarith
      _ = (32 * maxY) ^ 2 * r ^ 2 := by ring
      _ ≤ (32 * maxY) ^ 2 * r := mul_le_mul_of_nonneg_left hr_sq (sq_nonneg _)
  have hmax_eq : 32 * (4 / 3 * ceG) = 32 * maxY := rfl
  rw [hmax_eq]
  linarith

private lemma lyapV_one_step_drift_nonneg {x r Δg Δb : ℝ} (hx : 0 ≤ x)
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hg_abs : |Δg| ≤ (4 / 3 * ceG) * r) (hb_abs : |Δb| ≤ (4 / 3 * ceG) * r)
    (hg_drift : Δg ≤ -(3 / 4 * ceB - 1 / 3 * ceG - ceEps) * r) :
    (15 / 16) * lyapV (x + Δg) + (1 / 16) * lyapV (x + Δb) ≤
      (1 - (3 / 1000) * r) * lyapV x + (6 / 100) * r := by
  let maxY : ℝ := 4 / 3 * ceG
  let cGood : ℝ := 3 / 4 * ceB - 1 / 3 * ceG - ceEps
  have hg_drift' : Δg ≤ -cGood * r := hg_drift
  have hexp_g : Real.exp (32 * Δg) ≤ 1 - (32 * cGood) * r + 2 * (32 * maxY) ^ 2 * r := by
    have h1 : Real.exp (32 * Δg) ≤ 1 + 32 * Δg + 2 * (32 * maxY) ^ 2 * r :=
      exp_thirtytwo_le hr0.le hr1 hg_abs
    linarith
  have hexp_b : Real.exp (32 * Δb) ≤ 1 + (32 * maxY) * r + 2 * (32 * maxY) ^ 2 * r := by
    have hb_ub : Δb ≤ maxY * r := (abs_le.mp hb_abs).2
    have h1 : Real.exp (32 * Δb) ≤ 1 + 32 * Δb + 2 * (32 * maxY) ^ 2 * r :=
      exp_thirtytwo_le hr0.le hr1 hb_abs
    linarith
  have hcoef_num :
      (3 / 1000 : ℝ) ≤ (15 / 16) * (32 * cGood) - (1 / 16) * (32 * maxY) - 2 * (32 * maxY) ^ 2 := by
    dsimp [cGood, maxY]; rw [ceG_def, ceB_def, ceEps_def]; norm_num
  have hpos_avg :
      (15 / 16) * Real.exp (32 * (x + Δg)) + (1 / 16) * Real.exp (32 * (x + Δb)) ≤
        (1 - (3 / 1000) * r) * Real.exp (32 * x) := by
    rw [mul_add, Real.exp_add, mul_add, Real.exp_add]
    have hlin : (15 / 16) * Real.exp (32 * Δg) + (1 / 16) * Real.exp (32 * Δb) ≤
        1 - (3 / 1000) * r := by nlinarith
    calc
      (15 / 16) * (Real.exp (32 * x) * Real.exp (32 * Δg)) +
          (1 / 16) * (Real.exp (32 * x) * Real.exp (32 * Δb))
          = Real.exp (32 * x) * ((15 / 16) * Real.exp (32 * Δg) +
            (1 / 16) * Real.exp (32 * Δb)) := by
            ring
      _ ≤ Real.exp (32 * x) * (1 - (3 / 1000) * r) :=
            mul_le_mul_of_nonneg_left hlin (Real.exp_pos _).le
      _ = (1 - (3 / 1000) * r) * Real.exp (32 * x) := mul_comm _ _
  have hneg_step (Δ : ℝ) (hΔ : |Δ| ≤ maxY * r) :
      Real.exp (-32 * (x + Δ)) ≤ (1 - (3 / 1000) * r) * Real.exp (-32 * x) + (6 / 100) * r := by
    have hexp_neg : Real.exp (-32 * Δ) ≤ 1 + (64 * maxY) * r := by
      have h1 : Real.exp (32 * (-Δ)) ≤ 1 + 32 * (-Δ) + 2 * (32 * maxY) ^ 2 * r :=
        exp_thirtytwo_le hr0.le hr1 (by rwa [abs_neg] : |-Δ| ≤ maxY * r)
      have ha : -Δ ≤ maxY * r := neg_le.mpr (abs_le.mp hΔ).1
      have hquad : 2 * (32 * maxY) ^ 2 ≤ 32 * maxY := by
        dsimp [maxY]; rw [ceG_def, ceB_def, ceEps_def]; norm_num
      have hmul : 2 * (32 * maxY) ^ 2 * r ≤ (32 * maxY) * r :=
        mul_le_mul_of_nonneg_right hquad hr0.le
      have h32 : 32 * -Δ = -32 * Δ := by ring
      rw [h32] at h1
      linarith
    have hexp_le1 : Real.exp (-32 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hmaxY_nn : 0 ≤ maxY := by dsimp [maxY]; rw [ceG_def, ceB_def, ceEps_def]; norm_num
    have h6 : 3 / 1000 + 64 * maxY ≤ (6 / 100 : ℝ) := by
      dsimp [maxY]; rw [ceG_def, ceB_def, ceEps_def]; norm_num
    rw [show -32 * (x + Δ) = -32 * x + (-32 * Δ) by ring, Real.exp_add]
    calc
      Real.exp (-32 * x) * Real.exp (-32 * Δ)
          ≤ Real.exp (-32 * x) * (1 + (64 * maxY) * r) :=
            mul_le_mul_of_nonneg_left hexp_neg (Real.exp_pos _).le
      _ = Real.exp (-32 * x) + (64 * maxY * r) * Real.exp (-32 * x) := by ring
      _ ≤ Real.exp (-32 * x) + (64 * maxY * r) * 1 := by gcongr
      _ ≤ (1 - (3 / 1000) * r) * Real.exp (-32 * x) + (6 / 100) * r := by nlinarith
  have h1 := hneg_step Δg hg_abs
  have h2 := hneg_step Δb hb_abs
  dsimp [lyapV]
  linarith

lemma lyapV_one_step_drift {x r Δg Δb : ℝ}
    (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hg_abs : |Δg| ≤ (4 / 3 * ceG) * r) (hb_abs : |Δb| ≤ (4 / 3 * ceG) * r)
    (hg_drift : (if 0 ≤ x then (1 : ℝ) else -1) * Δg ≤ -(3 / 4 * ceB - 1 / 3 * ceG - ceEps) * r) :
    (15 / 16) * lyapV (x + Δg) + (1 / 16) * lyapV (x + Δb) ≤
      (1 - (3 / 1000) * r) * lyapV x + (6 / 100) * r := by
  by_cases hx : 0 ≤ x
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx h), one_mul] at hg_drift
    exact lyapV_one_step_drift_nonneg hx hr0 hr1 hg_abs hb_abs hg_drift
  · push Not at hx
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_le.mpr hx))] at hg_drift
    have h1 : lyapV (x + Δg) = lyapV ((-x) + (-Δg)) := by
      rw [← lyapV_even (x + Δg)]; congr 1; ring
    have h2 : lyapV (x + Δb) = lyapV ((-x) + (-Δb)) := by
      rw [← lyapV_even (x + Δb)]; congr 1; ring
    rw [h1, h2, ← lyapV_even x]
    exact lyapV_one_step_drift_nonneg (by linarith) hr0 hr1
      (by rwa [abs_neg]) (by rwa [abs_neg]) (by linarith)

lemma abs_dfoTheta_ofLp_le (ω : Π n, OuterX 1 Bool n) (hω0 : ω 0 = (0, false)) (n : ℕ) :
    |(dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau n ω).ofLp 0| ≤ (n : ℝ) := by
  induction n with
  | zero => simp [dfoTheta_zero, hω0]
  | succ n ih =>
    have hstep : ‖dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau (n + 1) ω -
        dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau n ω‖ ≤ 1 := by
      rw [dfoTheta_succ, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (ceEta_pos n).le]
      have hsum := norm_dfoEpochSum_le hasBoundedLoss_ceLipLoss (ceDelta_pos n)
        ceLam_pos.le ceLam_lt_one (ℓ := ceLipLoss) (η := ceEta) (τ := ceTau) ω
      have hr := ceEta_div_ceDelta_le_one n
      have hG : ceG / (1 - ceLam) ≤ 1 := by
        rw [ceG_def, ceB_def, ceEps_def, ceLam_def]; norm_num
      have hG_nn : 0 ≤ ceG := ceG_pos.le
      have hlam_nn : 0 ≤ 1 - ceLam := sub_nonneg.mpr ceLam_lt_one.le
      calc
        ceEta n * ‖dfoEpochSum ceLipLoss ceDelta ceEta ceLam ceTau n ω‖
            ≤ ceEta n * (((1 : ℝ) * ceG / ceDelta n) / (1 - ceLam)) :=
              mul_le_mul_of_nonneg_left (by simpa using hsum) (ceEta_pos n).le
        _ = (ceEta n / ceDelta n) * (ceG / (1 - ceLam)) := by ring
        _ ≤ 1 * 1 := mul_le_mul hr hG (by positivity) zero_le_one
        _ = 1 := mul_one 1
    have hcoord : |(dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau (n + 1) ω).ofLp 0 -
        (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau n ω).ofLp 0| ≤ 1 := by
      have hle : |(dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau (n + 1) ω -
          dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau n ω).ofLp 0| ≤
          ‖dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau (n + 1) ω -
            dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau n ω‖ := by rw [norm_fin1_eq_abs]
      rw [PiLp.sub_apply] at hle
      exact hle.trans hstep
    have htri := abs_add_le
      ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau (n + 1) ω).ofLp 0 -
        (dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau n ω).ofLp 0)
      ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau n ω).ofLp 0)
    rw [sub_add_cancel] at htri
    push_cast
    linarith

lemma epochIterate_sub_ofLp_le (k m : ℕ) (hm : m ≤ ceTau k)
    (θ : EuclideanSpace ℝ (Fin 1)) (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (z : ℕ → Bool) :
    |(epochIterate ceLipLoss (ceDelta k) (ceEta k) ceLam (ceTau k) θ
      (u : EuclideanSpace ℝ (Fin 1)) z m).ofLp 0 - θ.ofLp 0| ≤
      (4 / 3 * ceG) * (ceEta k / ceDelta k) := by
  have hnorm := norm_epochIterate_sub_le hasBoundedLoss_ceLipLoss (ceDelta_pos k)
    (ceEta_pos k).le ceLam_pos.le ceLam_lt_one (norm_eq_of_mem_sphere u) hm
    (ℓ := ceLipLoss) (θ := θ) (z := z)
  have hpow : ceLam ^ (ceTau k - m) ≤ 1 := pow_le_one₀ ceLam_pos.le ceLam_lt_one.le
  have h1m : 0 < 1 - ceLam := sub_pos.mpr ceLam_lt_one
  have hcoord : |(epochIterate ceLipLoss (ceDelta k) (ceEta k) ceLam (ceTau k) θ
      (u : EuclideanSpace ℝ (Fin 1)) z m).ofLp 0 - θ.ofLp 0| ≤
      ‖epochIterate ceLipLoss (ceDelta k) (ceEta k) ceLam (ceTau k) θ
        (u : EuclideanSpace ℝ (Fin 1)) z m - θ‖ := by rw [norm_fin1_eq_abs, PiLp.sub_apply]
  refine hcoord.trans (hnorm.trans ?_)
  have hdiv : ceLam ^ (ceTau k - m) / (1 - ceLam) ≤ 1 / (1 - ceLam) :=
    div_le_div_of_nonneg_right hpow h1m.le
  have hη : 0 ≤ ceEta k := (ceEta_pos k).le
  have hG : 0 ≤ ceG := ceG_pos.le
  have hδ : 0 ≤ ceDelta k := (ceDelta_pos k).le
  have hnn : 0 ≤ ceEta k * (((1 : ℕ) : ℝ) * ceG / ceDelta k) := by positivity
  have hmul_le :
      ceEta k * (((1 : ℕ) : ℝ) * ceG / ceDelta k) * (ceLam ^ (ceTau k - m) / (1 - ceLam)) ≤
        ceEta k * (((1 : ℕ) : ℝ) * ceG / ceDelta k) * (1 / (1 - ceLam)) :=
    mul_le_mul_of_nonneg_left hdiv hnn
  have heq : ceEta k * (((1 : ℕ) : ℝ) * ceG / ceDelta k) * (1 / (1 - ceLam)) =
      (4 / 3 * ceG) * (ceEta k / ceDelta k) := by rw [ceLam_def]; simp; ring
  exact hmul_le.trans_eq heq

lemma epochIterate_prefix_sub_ofLp_le (k m₀ : ℕ) (hm₀ : m₀ + 1 = ceTau k)
    (θ : EuclideanSpace ℝ (Fin 1)) (u : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (z : ℕ → Bool) :
    |(epochIterate ceLipLoss (ceDelta k) (ceEta k) ceLam (ceTau k) θ
      (u : EuclideanSpace ℝ (Fin 1)) z m₀).ofLp 0 - θ.ofLp 0| ≤
      (1 / 3 * ceG) * (ceEta k / ceDelta k) := by
  let g : ℕ → EuclideanSpace ℝ (Fin 1) := fun j ↦
    onePointGradEst ceLipLoss (ceDelta k)
      (epochIterate ceLipLoss (ceDelta k) (ceEta k) ceLam (ceTau k) θ
        (u : EuclideanSpace ℝ (Fin 1)) z (j - 1))
      (u : EuclideanSpace ℝ (Fin 1)) (z j)
  rw [epochIterate_eq_sub_smul_sum, PiLp.sub_apply, sub_sub_cancel_left, abs_neg]
  have hcoord : |(ceEta k • ∑ j ∈ Finset.Icc 1 m₀, ceLam ^ (ceTau k - j) • g j).ofLp 0| ≤
      ‖ceEta k • ∑ j ∈ Finset.Icc 1 m₀, ceLam ^ (ceTau k - j) • g j‖ := by
    rw [norm_fin1_eq_abs]
  refine hcoord.trans ?_
  rw [norm_smul, Real.norm_of_nonneg (ceEta_pos k).le]
  have hsum_norm : ‖∑ j ∈ Finset.Icc 1 m₀, ceLam ^ (ceTau k - j) • g j‖ ≤
      (∑ j ∈ Finset.Icc 1 m₀, ceLam ^ (ceTau k - j)) * (((1 : ℕ) : ℝ) * ceG / ceDelta k) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg ceLam_pos.le _)]
    have hgj : ‖g j‖ ≤ ((1 : ℕ) : ℝ) * ceG / ceDelta k :=
      norm_onePointGradEst_sphere_le (ceDelta_pos k) (hasBoundedLoss_ceLipLoss.abs_le _ _)
    exact mul_le_mul_of_nonneg_left hgj (pow_nonneg ceLam_pos.le _)
  have hgeom : ∑ j ∈ Finset.Icc 1 m₀, ceLam ^ (ceTau k - j) ≤ 1 / 3 := by
    have hfac : ∑ j ∈ Finset.Icc 1 m₀, ceLam ^ (ceTau k - j) =
        ceLam * ∑ j ∈ Finset.Icc 1 m₀, ceLam ^ (m₀ - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_Icc] at hj
      have hexp : ceTau k - j = (m₀ - j) + 1 := by omega
      rw [hexp, pow_succ']
    rw [hfac]
    have hle := sum_Icc_lam_pow_le ceLam_pos.le ceLam_lt_one m₀
    calc
      ceLam * ∑ j ∈ Finset.Icc 1 m₀, ceLam ^ (m₀ - j)
          ≤ ceLam * (1 / (1 - ceLam)) := mul_le_mul_of_nonneg_left hle ceLam_pos.le
      _ = 1 / 3 := by rw [ceLam_def]; norm_num
  have hmul1 : ceEta k * ‖∑ j ∈ Finset.Icc 1 m₀, ceLam ^ (ceTau k - j) • g j‖ ≤
      ceEta k *
        ((∑ j ∈ Finset.Icc 1 m₀, ceLam ^ (ceTau k - j)) * (((1 : ℕ) : ℝ) * ceG / ceDelta k)) :=
    mul_le_mul_of_nonneg_left hsum_norm (ceEta_pos k).le
  have hG : 0 ≤ ceG := ceG_pos.le
  have hδ : 0 ≤ ceDelta k := (ceDelta_pos k).le
  have hnn : 0 ≤ ((1 : ℕ) : ℝ) * ceG / ceDelta k := by positivity
  have hmul2 :
      ceEta k *
        ((∑ j ∈ Finset.Icc 1 m₀, ceLam ^ (ceTau k - j)) * (((1 : ℕ) : ℝ) * ceG / ceDelta k)) ≤
        ceEta k * ((1 / 3) * (((1 : ℕ) : ℝ) * ceG / ceDelta k)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgeom hnn) (ceEta_pos k).le
  have heq : ceEta k * ((1 / 3) * (((1 : ℕ) : ℝ) * ceG / ceDelta k)) =
      (1 / 3 * ceG) * (ceEta k / ceDelta k) := by simp; ring
  exact hmul1.trans (hmul2.trans_eq heq)

lemma ae_eval_zero_ceTrajMeasure : ∀ᵐ ω ∂ceTrajMeasure, ω 0 = (0, false) :=
  ae_eval_zero_dfoTrajectoryMeasure hasSmoothKernel_ceLipKernel ceLipLoss
    hasBoundedLoss_ceLipLoss.measurable_uncurry ceDelta ceEta ceLam ceTau 0 false

lemma integrable_lyapV_dfoTheta (k : ℕ) :
    Integrable (fun ω ↦ lyapV ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0))
      ceTrajMeasure := by
  let R : ℝ := (k : ℝ) + 1
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  have hc : Integrable (fun ω ↦
      lyapVClamp R ((dfoTheta ceLipLoss ceDelta ceEta ceLam ceTau k ω).ofLp 0)) ceTrajMeasure :=
    Integrable.of_bound
      ((measurable_lyapVClamp R).comp ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.comp
        (dfoTheta_measurable hasBoundedLoss_ceLipLoss.measurable_uncurry
          ceDelta ceEta ceLam ceTau k))).aestronglyMeasurable
      (2 * Real.exp (32 * R)) (Filter.Eventually.of_forall fun ω ↦ abs_lyapVClamp_le hR_nn _)
  refine hc.congr ?_
  filter_upwards [ae_eval_zero_ceTrajMeasure] with ω hω0
  exact lyapVClamp_eq_of_abs_le ((abs_dfoTheta_ofLp_le ω hω0 k).trans (by dsimp [R]; linarith))

theorem ceLipLoss_def (θ : EuclideanSpace ℝ (Fin 1)) (z : Bool) :
    ceLipLoss θ z = ceEps * Real.sin (θ.ofLp 0) + zSign z * cePerturb (θ.ofLp 0) := rfl

theorem lyapV_def (x : ℝ) : lyapV x = Real.exp (32 * x) + Real.exp (-32 * x) := rfl

end Papers.arxiv_2310_05792
