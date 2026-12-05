module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zishun Liu, Yongxin Chen, "Data-Driven
   Adversarial Online Control for Unknown Linear Systems", arXiv:2308.08138 (v1),
   https://arxiv.org/abs/2308.08138. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08138.RegretHelpers

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Stage 2 Regret Decomposition and Fictitious-System Bounds

This module formalizes the Stage 2 regret decomposition (`\label{subsec: regret decom}`) and
Lemmas 7 and 8 (`\label{lemma: r1}` and `\label{lemma: r2}`) of Liu and Chen (`arXiv:2308.08138v1`):

1. **Effective OGD gradient and regret constants**: `stage2OGDGradBound`, `stage2RegretR1Constant`,
   and `stage2RegretR2Constant`.
2. **Lemma 7 (`paper.tex:519-525`, `\label{lemma: r1}`)**: `stage2_regret_R1_bound`, bounding the
   closed-loop vs. fictitious-system comparator gap $R_1$ via OGD regret and $(L - 1)$-step
   unrolled perturbation bounds.
3. **Lemma 8 (`paper.tex:527-533`, `\label{lemma: r2}`)**: `stage2_regret_R2_bound`, bounding the
   fictitious-system vs. true-system comparator gap $R_2 \le C_7 \delta_d T_2$.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2308_08138

open Filter Matrix Optimization Real
open scoped Matrix.Norms.L2Operator InnerProductSpace Topology

/-! ### 1. Stage 2 OGD Gradient Bound & Regret Constants -/

section Stage2RegretConstants

/-- Effective OGD gradient bound $G_{\mathrm{ogd}}$ for the Stage 2 surrogate losses
$\tilde{f}_t(\mathbf{M}) = c_t(u_t(\mathbf{M} \mid \{\hat{\mathbf{w}}\}),\,
\tilde{x}_t(\mathbf{M} \mid \{\hat{\mathbf{w}}\}))$. -/
noncomputable def stage2OGDGradBound (G Bw BH1 BH0 r : ℝ) (L : ℕ) : ℝ :=
  G * ((L : ℝ) * Bw + (BH1 + BH0) * (L : ℝ) ^ 2 * Bw / (1 - r))

/-- Definitional formula for `stage2OGDGradBound`. -/
theorem stage2OGDGradBound_def (G Bw BH1 BH0 r : ℝ) (L : ℕ) :
    stage2OGDGradBound G Bw BH1 BH0 r L =
      G * ((L : ℝ) * Bw + (BH1 + BH0) * (L : ℝ) ^ 2 * Bw / (1 - r)) := rfl

/-- Stage 2 first-term regret bound constant $C_6$ (`paper.tex:520-525`, `proof.tex:412-415`)
bounding the closed-loop vs. fictitious-system comparator gap $R_1$ up to the $\hat{H}_0$
simulator discrepancy. -/
noncomputable def stage2RegretR1Constant (G D Bw BH1 Gogd r ratioSqrt : ℝ) (L m n : ℕ) : ℝ :=
  2 * (L : ℝ) ^ 4 * D * BH1 * Bw * Gogd / (1 - r) ^ 2 +
    G * (m : ℝ) * (n : ℝ) * D * ratioSqrt +
    (L : ℝ) * D * Gogd ^ 2 / G

/-- Definitional formula for `stage2RegretR1Constant`. -/
theorem stage2RegretR1Constant_def (G D Bw BH1 Gogd r ratioSqrt : ℝ) (L m n : ℕ) :
    stage2RegretR1Constant G D Bw BH1 Gogd r ratioSqrt L m n =
      2 * (L : ℝ) ^ 4 * D * BH1 * Bw * Gogd / (1 - r) ^ 2 +
        G * (m : ℝ) * (n : ℝ) * D * ratioSqrt +
        (L : ℝ) * D * Gogd ^ 2 / G := rfl

/-- Stage 2 second-term regret bound constant $C_7$ (`paper.tex:527-533`, `proof.tex:478-488`)
bounding the fictitious-system vs. true-system comparator gap $R_2 \le C_7 \delta_d T_2$. -/
noncomputable def stage2RegretR2Constant
    (G D Bw H1norm BH1 C4 CH r : ℝ) (L : ℕ) : ℝ :=
  G * (C4 + H1norm * (L : ℝ) ^ 2 * D * C4 / (1 - r) +
    (L : ℝ) ^ 2 * D * Bw * CH * (1 / (1 - r) + BH1 / (1 - r) ^ 2) +
    (L : ℝ) * D * C4)

/-- Definitional formula for `stage2RegretR2Constant`. -/
theorem stage2RegretR2Constant_def (G D Bw H1norm BH1 C4 CH r : ℝ) (L : ℕ) :
    stage2RegretR2Constant G D Bw H1norm BH1 C4 CH r L =
      G * (C4 + H1norm * (L : ℝ) ^ 2 * D * C4 / (1 - r) +
        (L : ℝ) ^ 2 * D * Bw * CH * (1 / (1 - r) + BH1 / (1 - r) ^ 2) +
        (L : ℝ) * D * C4) := rfl

end Stage2RegretConstants

/-! ### 2. Internal Step-Block and Stage-2 Policy Helpers -/

section Stage2RegretHelpers

private lemma uStepBlock_norm_le_of_forall {m L : ℕ} (hL : 0 < L)
    (u : ℕ → Fin m → ℝ) (τ : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hu : ∀ p : Fin (L - 1), euclideanVecNorm (histVec u (τ + 1) (L - 1 - p.1)) ≤ B) :
    ‖WithLp.toLp 2 (uStepBlock L u τ)‖ ≤ (L : ℝ) * B := by
  have hsq : ‖WithLp.toLp 2 (uStepBlock L u τ)‖ ^ 2 ≤ ((L : ℝ) * B) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Real.norm_eq_abs, sq_abs]
    calc ∑ p : Fin (L - 1), ∑ j : Fin m, (uStepBlock L u τ (p, j)) ^ 2
        = ∑ p : Fin (L - 1), euclideanVecNorm (histVec u (τ + 1) (L - 1 - p.1)) ^ 2 := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      _ ≤ ∑ _p : Fin (L - 1), B ^ 2 :=
          Finset.sum_le_sum fun p _ ↦ pow_le_pow_left₀ (euclideanVecNorm_nonneg _) (hu p) 2
      _ = ((L - 1 : ℕ) : ℝ) * B ^ 2 := by simp
      _ ≤ (L : ℝ) ^ 2 * B ^ 2 := by
          have h1 : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          have h2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
          exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)
      _ = ((L : ℝ) * B) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma stage2_uSeq_eq_adacPolicyControl {n m L N T : ℕ}
    (lti : LTIMatrices n m) (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (w : ℕ → Fin n → ℝ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (xHatData : ℕ → Fin n → ℝ) (t : ℕ) :
    let hist := cleanTrajADACHistory lti c w T L N hL hM G uData xHatData
    let uSeq : ℕ → Fin m → ℝ := fun s ↦ (hist (s + 1)).2.1 s
    let wHatSeq : ℕ → Fin n → ℝ := fun s ↦ (hist (s + 1)).2.2.1 s
    let MSeq : ℕ → Fin L → Matrix (Fin m) (Fin n) ℝ := fun s ↦ (hist s).2.2.2
    uSeq t = adacPolicyControl (MSeq t) wHatSeq t := by
  intro hist uSeq wHatSeq MSeq
  obtain ⟨_, _, hwPref⟩ := cleanTrajADACHistory_prefix lti c w T L N hL hM G uData xHatData
  change (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData (t + 1)).2.1 t = _
  rw [cleanTrajADACHistory_succ, cleanTrajADACStep_def]
  dsimp only
  rw [Function.update_self]
  simp only [adacPolicyControl_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  by_cases hle : i.1 + 1 ≤ t
  · rw [histVec_of_le _ hle, histVec_of_le _ hle]
    exact hwPref t _ (by omega)
  · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]

private lemma stage2_MSeq_norm_le {n m L N T : ℕ}
    (lti : LTIMatrices n m) (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (w : ℕ → Fin n → ℝ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (xHatData : ℕ → Fin n → ℝ) (t : ℕ) (i : Fin L) :
    ‖(cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).2.2.2 i‖ ≤ D := by
  cases t with
  | zero =>
    simp [cleanTrajADACHistory_zero, hM.2.2.2.1.le]
  | succ t =>
    simp only [cleanTrajADACHistory_succ, cleanTrajADACStep_def]
    let e := controllerVecEquiv L m n
    let hproj := convexControllerImage_props hM
    rw [← metricProj_eq_hilbertProjection hproj.1 hproj.2.1 hproj.2.2]
    obtain ⟨M', hM'in, hM'eq⟩ := metricProj_mem hproj.1 hproj.2.1 hproj.2.2
      (e (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).2.2.2 -
        (2 * (L : ℝ) * D / (G * Real.sqrt T)) • _)
    rw [← hM'eq, LinearEquiv.symm_apply_apply]
    exact hM.2.2.2.2 M' hM'in i

end Stage2RegretHelpers

/-! ### 3. Lemmas 7 and 8 (`\label{lemma: r1}` and `\label{lemma: r2}`) -/

section Stage2RegretBounds

/-- Core Stage 2 $R_1$ regret bound given a disturbance-estimation bound
$\|\hat{\mathbf{w}}_s - \mathbf{w}_s\|_2 \le C_4 \delta_d$. -/
theorem stage2_regret_R1_bound_of_wHat {n m L N T T₂ : ℕ}
    {lti : LTIMatrices n m} {c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {w : ℕ → Fin n → ℝ} {ρ ε D G C₄ : ℝ}
    (hA : ExpStable lti.A 1 ρ) (hw : IsBoundedDisturbance w ε)
    (hc : IsAdversarialConvexCost c G)
    (hL2 : 2 ≤ L) (hT₂pos : 0 < T₂) (hT₂le : T₂ ≤ T)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)}
    (hM : IsConvexControllerSet L Mset D)
    {uData : ℕ → Fin m → ℝ} {xHatData : ℕ → Fin n → ℝ}
    {C_H δ_d : ℝ} (hδnn : 0 ≤ δ_d) (hC4nn : 0 ≤ C₄)
    (hH2Norm : ‖predictorH2 L N (by omega) uData xHatData‖ ≤ (1 + ρ ^ (L - 1)) / 2)
    (hH0Norm : ‖predictorH0 L N (by omega) uData xHatData‖ ≤ C_H * δ_d)
    (hwHatDiff : ∀ s : ℕ,
      euclideanVecNorm
        ((cleanTrajADACHistory lti c w T L N (by omega) hM G uData xHatData (s + 1)).2.2.1 s -
          accDisturbance lti.A w s) ≤ C₄ * δ_d)
    {MStar : Fin L → Matrix (Fin m) (Fin n) ℝ} (hMStar : MStar ∈ Mset) :
    let hL : 0 < L := by omega
    let Bw : ℝ := ε / (1 - ρ) + C₄ * δ_d
    let BH1 : ℝ := ‖predictorH1 L N hL uData xHatData‖
    let BH0 : ℝ := ‖predictorH0 L N hL uData xHatData‖
    let r : ℝ := (1 + ρ ^ (L - 1)) / 2
    let Gogd : ℝ := stage2OGDGradBound G Bw BH1 BH0 r L
    let C₆ : ℝ := stage2RegretR1Constant G D Bw BH1 Gogd r (Real.sqrt T / Real.sqrt T₂) L m n
    let hist := cleanTrajADACHistory lti c w T L N hL hM G uData xHatData
    let uSeq : ℕ → Fin m → ℝ := fun t ↦ (hist (t + 1)).2.1 t
    let xSeq : ℕ → Fin n → ℝ := fun t ↦ (hist t).1 t
    let wHatSeq : ℕ → Fin n → ℝ := fun t ↦ (hist (t + 1)).2.2.1 t
    ∑ t ∈ Finset.range T₂,
      (c t (uSeq t) (xSeq t) -
        c t (adacPolicyControl MStar wHatSeq t)
          (lStepPolicyState (predictorH1 L N hL uData xHatData)
            (predictorH2 L N hL uData xHatData)
            (adacPolicyControl MStar wHatSeq) wHatSeq t)) ≤
      C₆ * Real.sqrt T₂ + (2 * G * C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d * (T₂ : ℝ) := by
  intro hL Bw BH1 BH0 r Gogd C₆ hist uSeq xSeq wHatSeq
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hA.rho_lt_one
  have hDpos : 0 < D := hM.2.2.2.1
  have hGpos : 0 < G := hc.1
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hT₂r : (0 : ℝ) < T₂ := Nat.cast_pos.mpr hT₂pos
  have hTr : (0 : ℝ) < T := Nat.cast_pos.mpr (lt_of_lt_of_le hT₂pos hT₂le)
  have hSqrtT2 : 0 < Real.sqrt T₂ := Real.sqrt_pos.mpr hT₂r
  have hSqrtT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTr
  have hBwnn : 0 ≤ Bw := by have hε := hw.1; dsimp [Bw]; positivity
  have hPowLtOne : ρ ^ (L - 1) < 1 := pow_lt_one₀ hA.rho_pos.le hA.rho_lt_one (by omega)
  have hr0 : 0 ≤ r := by dsimp [r]; have := pow_nonneg hA.rho_pos.le (L - 1); linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1rSq : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1r
  have hwHatBound : ∀ s : ℕ, euclideanVecNorm (wHatSeq s) ≤ Bw := by
    intro s
    have h6 := hwHatDiff s
    have hwAcc := euclideanVecNorm_accDisturbance_le (n := n) hA hw s
    calc euclideanVecNorm (wHatSeq s)
        = euclideanVecNorm (accDisturbance lti.A w s +
            (wHatSeq s - accDisturbance lti.A w s)) := by simp
      _ ≤ euclideanVecNorm (accDisturbance lti.A w s) +
            euclideanVecNorm (wHatSeq s - accDisturbance lti.A w s) := euclideanVecNorm_add_le _ _
      _ ≤ ε / (1 - ρ) + C₄ * δ_d := add_le_add hwAcc h6
      _ = Bw := rfl
  let MSeq : ℕ → Fin L → Matrix (Fin m) (Fin n) ℝ := fun t ↦ (hist t).2.2.2
  let e := controllerVecEquiv L m n
  let hproj := convexControllerImage_props hM
  let stepSize : ℝ := 2 * (L : ℝ) * D / (G * Real.sqrt T)
  have hStepPos : 0 < stepSize := by dsimp [stepSize]; positivity
  let fSurr : ℕ → EuclideanSpace ℝ (Fin L × Fin m × Fin n) → ℝ := fun t v ↦
    c t (adacPolicyControl (e.symm v) wHatSeq t)
      (piTrajAlg L N hL uData xHatData wHatSeq (e.symm v) t)
  let gSeq : ℕ → EuclideanSpace ℝ (Fin L × Fin m × Fin n) →
      EuclideanSpace ℝ (Fin L × Fin m × Fin n) := fun t v ↦
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin L × Fin m × Fin n))).symm
      (fderiv ℝ (fSurr t) v)
  have hSurrProps : ∀ t : ℕ,
      ConvexOn ℝ Set.univ (fSurr t) ∧ Differentiable ℝ (fSurr t) ∧
        ∀ v, ‖gSeq t v‖ ≤ Gogd := by
    intro t
    obtain ⟨hcv, hdf, hfd⟩ :=
      surrogateCost_convex_and_fderiv_le hL2 hc uData xHatData hBwnn hr0 hr1 hwHatBound hH2Norm t
    refine ⟨hcv, hdf, fun v ↦ ?_⟩
    dsimp [gSeq]
    rw [LinearIsometryEquiv.norm_map]
    exact hfd v
  have hGogdNN : 0 ≤ Gogd := by dsimp [Gogd, stage2OGDGradBound]; positivity
  let gVec : ℕ → EuclideanSpace ℝ (Fin L × Fin m × Fin n) := fun s ↦ gSeq s (e (MSeq s))
  have hMSeqOGD : ∀ t : ℕ, e (MSeq t) = ogdTraj (e '' Mset) stepSize 0 gVec t :=
    fun t ↦ stage2_MSeq_eq_ogdIterate lti c w hL2 hM G uData xHatData t
  have hmem1 : e (MSeq 1) ∈ e '' Mset := by
    rw [hMSeqOGD 1, ogdTraj_succ, ogdTraj_zero]
    exact metricProj_mem hproj.1 hproj.2.1 hproj.2.2 _
  have hMSeqShift : ∀ k : ℕ,
      e (MSeq (k + 1)) =
        ogdTraj (e '' Mset) stepSize (e (MSeq 1)) (fun τ ↦ gVec (τ + 1)) k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hMSeqOGD (k + 2), ogdTraj_succ, ← hMSeqOGD (k + 1), ih, ogdTraj_succ]
  have hMSeqDiff : ∀ {s t : ℕ}, 1 ≤ s → s ≤ t →
      ‖e (MSeq s) - e (MSeq t)‖ ≤ ((t - s : ℕ) : ℝ) * (stepSize * Gogd) := by
    intro s t hs1 hst
    have hsEq : s = (s - 1) + 1 := by omega
    have htEq : t = ((s - 1) + (t - s)) + 1 := by omega
    rw [hsEq, htEq, hMSeqShift (s - 1), hMSeqShift ((s - 1) + (t - s)), norm_sub_rev]
    have h1 := norm_ogdTraj_add_sub_le hproj.2.1 hproj.2.2 stepSize hmem1
      (g := fun τ ↦ gVec (τ + 1)) (s - 1) (t - s)
      (fun τ _ ↦ (hSurrProps (τ + 1)).2.2 (e (MSeq (τ + 1))))
    rw [abs_of_pos hStepPos] at h1
    have htsEq : ((s - 1) + (t - s)) + 1 - ((s - 1) + 1) = t - s := by omega
    rw [htsEq]
    linarith [show ((t - s : ℕ) : ℝ) * stepSize * Gogd =
      ((t - s : ℕ) : ℝ) * (stepSize * Gogd) by ring]
  have hStateGap : ∀ t ∈ Finset.range T₂,
      euclideanVecNorm (xSeq t -
        lStepPolicyState (predictorH1 L N hL uData xHatData)
          (predictorH2 L N hL uData xHatData)
          (adacPolicyControl (MSeq t) wHatSeq) wHatSeq t) ≤
      2 * (L : ℝ) ^ 4 * D * BH1 * Bw * Gogd / (G * (1 - r) ^ 2 * Real.sqrt T) := by
    intro t _
    cases t with
    | zero =>
      have hx0 : xSeq 0 = 0 := rfl
      rw [hx0, lStepPolicyState_zero, sub_self, euclideanVecNorm_zero]
      positivity
    | succ s =>
      have hxEq : xSeq (s + 1) =
          lStepPolicyState (predictorH1 L N hL uData xHatData)
            (predictorH2 L N hL uData xHatData) uSeq wHatSeq (s + 1) :=
        cleanTrajADACHistory_state_eq_lStepPolicyState lti c w hL2 hM G uData xHatData (s + 1)
      rw [hxEq, ← sub_sub_sub_cancel_right _ _ (wHatSeq s),
        lStepPolicyState_unroll hL2 _ _ uSeq wHatSeq s,
        lStepPolicyState_unroll hL2 _ _ (adacPolicyControl (MSeq (s + 1)) wHatSeq) wHatSeq s,
        ← Finset.sum_sub_distrib]
      let du : ℕ → Fin m → ℝ := fun j ↦ uSeq j - adacPolicyControl (MSeq (s + 1)) wHatSeq j
      have hduLe : ∀ j ≤ s + 1,
          euclideanVecNorm (du j) ≤
            (L : ℝ) * Bw * (((s + 1 - j : ℕ) : ℝ) * (stepSize * Gogd)) := by
        intro j hj
        cases j with
        | zero =>
          have hu0 : uSeq 0 = 0 := by
            have h0 := stage2_uSeq_eq_adacPolicyControl (N := N) (T := T)
              lti c w hL hM G uData xHatData 0
            exact h0.trans (by rw [adacPolicyControl_def]; simp)
          have hp0 : adacPolicyControl (MSeq (s + 1)) wHatSeq 0 = 0 := by
            rw [adacPolicyControl_def]; simp
          change euclideanVecNorm (uSeq 0 - adacPolicyControl (MSeq (s + 1)) wHatSeq 0) ≤ _
          rw [hu0, hp0, sub_self, euclideanVecNorm_zero]
          positivity
        | succ j' =>
          have huJ : uSeq (j' + 1) = adacPolicyControl (MSeq (j' + 1)) wHatSeq (j' + 1) :=
            stage2_uSeq_eq_adacPolicyControl lti c w hL hM G uData xHatData (j' + 1)
          change euclideanVecNorm
            (uSeq (j' + 1) - adacPolicyControl (MSeq (s + 1)) wHatSeq (j' + 1)) ≤ _
          rw [huJ]
          exact (adacPolicyControl_sub_norm_le hBwnn hwHatBound
            (MSeq (j' + 1)) (MSeq (s + 1)) (j' + 1)).trans
            (mul_le_mul_of_nonneg_left (hMSeqDiff (by omega) hj) (by positivity))
      calc euclideanVecNorm
            (∑ k ∈ Finset.range ((s + 1) / (L - 1) + 1),
              ((predictorH2 L N hL uData xHatData ^ k) *ᵥ
                  (predictorH1 L N hL uData xHatData *ᵥ
                    histBlock (uStepBlock L uSeq) s (k * (L - 1))) -
                (predictorH2 L N hL uData xHatData ^ k) *ᵥ
                  (predictorH1 L N hL uData xHatData *ᵥ
                    histBlock (uStepBlock L (adacPolicyControl (MSeq (s + 1)) wHatSeq)) s
                      (k * (L - 1)))))
          ≤ ∑ k ∈ Finset.range ((s + 1) / (L - 1) + 1),
              euclideanVecNorm
                ((predictorH2 L N hL uData xHatData ^ k) *ᵥ
                    (predictorH1 L N hL uData xHatData *ᵥ
                      histBlock (uStepBlock L uSeq) s (k * (L - 1))) -
                  (predictorH2 L N hL uData xHatData ^ k) *ᵥ
                    (predictorH1 L N hL uData xHatData *ᵥ
                      histBlock (uStepBlock L (adacPolicyControl (MSeq (s + 1)) wHatSeq)) s
                        (k * (L - 1)))) := euclideanVecNorm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range ((s + 1) / (L - 1) + 1),
              ((k : ℝ) + 1) * r ^ k * (BH1 * ((L : ℝ) ^ 3 * Bw * (stepSize * Gogd))) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [← mulVec_sub, ← mulVec_sub]
            have hH2k : ‖predictorH2 L N hL uData xHatData ^ k‖ ≤ r ^ k := by
              cases k with
              | zero => simp [Matrix.l2_opNorm_one_le]
              | succ k =>
                exact (norm_pow_le' _ (Nat.succ_pos k)).trans
                  (pow_le_pow_left₀ (norm_nonneg _) hH2Norm (k + 1))
            have hBlkLe : ‖WithLp.toLp 2
                (histBlock (uStepBlock L uSeq) s (k * (L - 1)) -
                  histBlock (uStepBlock L (adacPolicyControl (MSeq (s + 1)) wHatSeq)) s
                    (k * (L - 1)))‖ ≤
                ((k : ℝ) + 1) * ((L : ℝ) ^ 3 * Bw * (stepSize * Gogd)) := by
              by_cases hk : k * (L - 1) ≤ s
              · rw [histBlock_of_le _ hk, histBlock_of_le _ hk]
                have hdiffBlk : uStepBlock L uSeq (s - k * (L - 1)) -
                    uStepBlock L (adacPolicyControl (MSeq (s + 1)) wHatSeq) (s - k * (L - 1)) =
                    uStepBlock L du (s - k * (L - 1)) := by
                  ext p
                  simp only [Pi.sub_apply, uStepBlock_apply]
                  by_cases hp : L - 1 - p.1.1 ≤ s - k * (L - 1) + 1
                  · simp [histVec_of_le _ hp, du]
                  · simp [histVec_of_lt _ (Nat.not_le.mp hp)]
                rw [hdiffBlk]
                have hInner : ∀ p : Fin (L - 1),
                    euclideanVecNorm (histVec du (s - k * (L - 1) + 1) (L - 1 - p.1)) ≤
                      ((k : ℝ) + 1) * ((L : ℝ) ^ 2 * Bw * (stepSize * Gogd)) := by
                  intro p
                  by_cases hp : L - 1 - p.1 ≤ s - k * (L - 1) + 1
                  · rw [histVec_of_le _ hp]
                    have hjLe : s - k * (L - 1) + 1 - (L - 1 - p.1) ≤ s + 1 := by omega
                    have hlag : ((s + 1 - (s - k * (L - 1) + 1 - (L - 1 - p.1)) : ℕ) : ℝ) ≤
                        ((k : ℝ) + 1) * (L : ℝ) := by
                      have hnat : s + 1 - (s - k * (L - 1) + 1 - (L - 1 - p.1)) ≤ (k + 1) * L := by
                        have h1 : k * (L - 1) ≤ k * L := Nat.mul_le_mul_left k (Nat.sub_le L 1)
                        have h2 : k * L + L = (k + 1) * L := by ring
                        omega
                      exact_mod_cast hnat
                    calc euclideanVecNorm (du (s - k * (L - 1) + 1 - (L - 1 - p.1)))
                        ≤ (L : ℝ) * Bw *
                            (((s + 1 - (s - k * (L - 1) + 1 - (L - 1 - p.1)) : ℕ) : ℝ) *
                              (stepSize * Gogd)) := hduLe _ hjLe
                      _ ≤ (L : ℝ) * Bw * (((k : ℝ) + 1) * (L : ℝ) * (stepSize * Gogd)) :=
                          mul_le_mul_of_nonneg_left
                            (mul_le_mul_of_nonneg_right hlag (by positivity)) (by positivity)
                      _ = ((k : ℝ) + 1) * ((L : ℝ) ^ 2 * Bw * (stepSize * Gogd)) := by ring
                  · rw [histVec_of_lt _ (Nat.not_le.mp hp), euclideanVecNorm_zero]; positivity
                calc ‖WithLp.toLp 2 (uStepBlock L du (s - k * (L - 1)))‖
                    ≤ (L : ℝ) * (((k : ℝ) + 1) * ((L : ℝ) ^ 2 * Bw * (stepSize * Gogd))) :=
                      uStepBlock_norm_le_of_forall hL du (s - k * (L - 1)) (by positivity) hInner
                  _ = ((k : ℝ) + 1) * ((L : ℝ) ^ 3 * Bw * (stepSize * Gogd)) := by ring
              · rw [histBlock_of_lt _ (Nat.not_le.mp hk), histBlock_of_lt _ (Nat.not_le.mp hk),
                  sub_self]
                have hzero : (WithLp.toLp 2 (0 : Fin (L - 1) × Fin m → ℝ) :
                    EuclideanSpace ℝ (Fin (L - 1) × Fin m)) = 0 := rfl
                rw [hzero, norm_zero]
                positivity
            calc euclideanVecNorm ((predictorH2 L N hL uData xHatData ^ k) *ᵥ
                  (predictorH1 L N hL uData xHatData *ᵥ _))
                ≤ ‖predictorH2 L N hL uData xHatData ^ k‖ *
                    (BH1 * ‖WithLp.toLp 2 _‖) :=
                  (euclideanVecNorm_mulVec_le _ _).trans
                    (mul_le_mul_of_nonneg_left
                      ((predictorH1 L N hL uData xHatData).l2_opNorm_mulVec (WithLp.toLp 2 _))
                      (norm_nonneg _))
              _ ≤ r ^ k * (BH1 * (((k : ℝ) + 1) * ((L : ℝ) ^ 3 * Bw * (stepSize * Gogd)))) :=
                  mul_le_mul hH2k
                    (mul_le_mul_of_nonneg_left hBlkLe (norm_nonneg _))
                    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg hr0 k)
              _ = ((k : ℝ) + 1) * r ^ k * (BH1 * ((L : ℝ) ^ 3 * Bw * (stepSize * Gogd))) := by ring
        _ = (∑ k ∈ Finset.range ((s + 1) / (L - 1) + 1), ((k : ℝ) + 1) * r ^ k) *
              (BH1 * ((L : ℝ) ^ 3 * Bw * (stepSize * Gogd))) := (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / (1 - r) ^ 2) * (BH1 * ((L : ℝ) ^ 3 * Bw * (stepSize * Gogd))) :=
            mul_le_mul_of_nonneg_right (geom_succ_linear_sum_range_le hr0 hr1 _) (by positivity)
        _ = 2 * (L : ℝ) ^ 4 * D * BH1 * Bw * Gogd / (G * (1 - r) ^ 2 * Real.sqrt T) := by
            dsimp [stepSize]; field_simp [h1r.ne', hGpos.ne', hSqrtT.ne']
  have hSimGap : ∀ t ∈ Finset.range T₂,
      c t (uSeq t) (xSeq t) - fSurr t (e (MSeq t)) ≤
        2 * (L : ℝ) ^ 4 * D * BH1 * Bw * Gogd / ((1 - r) ^ 2 * Real.sqrt T) +
          (G * C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d := by
    intro t ht
    have huEq : uSeq t = adacPolicyControl (e.symm (e (MSeq t))) wHatSeq t := by
      rw [e.symm_apply_apply]
      exact stage2_uSeq_eq_adacPolicyControl lti c w hL hM G uData xHatData t
    have hMbound : ∀ i : Fin L, ‖MSeq t i‖ ≤ D :=
      stage2_MSeq_norm_le lti c w hL hM G uData xHatData t
    have hPiGap : euclideanVecNorm
        (piTrajAlg L N hL uData xHatData wHatSeq (MSeq t) t -
          lStepPolicyState (predictorH1 L N hL uData xHatData)
            (predictorH2 L N hL uData xHatData)
            (adacPolicyControl (MSeq t) wHatSeq) wHatSeq t) ≤
        (C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d := by
      by_cases hδ0 : δ_d = 0
      · have hH0Zero' : ‖predictorH0 L N hL uData xHatData‖ ≤ 0 * 0 := by
          simpa [hδ0] using hH0Norm
        have h0 := piTrajAlg_sub_lStepPolicyState_norm_le hL2 uData xHatData
          hBwnn hDpos.le le_rfl le_rfl hr0 hr1 hwHatBound hH2Norm hH0Zero' hMbound t
        simpa [hδ0] using h0
      · have hδpos : 0 < δ_d := lt_of_le_of_ne hδnn (Ne.symm hδ0)
        have hCHnn : 0 ≤ C_H := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hH0Norm) hδpos
        exact piTrajAlg_sub_lStepPolicyState_norm_le hL2 uData xHatData
          hBwnn hDpos.le hCHnn hδnn hr0 hr1 hwHatBound hH2Norm hH0Norm hMbound t
    have hTot : euclideanVecNorm (xSeq t -
        piTrajAlg L N hL uData xHatData wHatSeq (MSeq t) t) ≤
        2 * (L : ℝ) ^ 4 * D * BH1 * Bw * Gogd / (G * (1 - r) ^ 2 * Real.sqrt T) +
          (C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d := by
      calc euclideanVecNorm (xSeq t - piTrajAlg L N hL uData xHatData wHatSeq (MSeq t) t)
          = euclideanVecNorm
              ((xSeq t - lStepPolicyState (predictorH1 L N hL uData xHatData)
                  (predictorH2 L N hL uData xHatData)
                  (adacPolicyControl (MSeq t) wHatSeq) wHatSeq t) +
                (lStepPolicyState (predictorH1 L N hL uData xHatData)
                  (predictorH2 L N hL uData xHatData)
                  (adacPolicyControl (MSeq t) wHatSeq) wHatSeq t -
                piTrajAlg L N hL uData xHatData wHatSeq (MSeq t) t)) := by
              congr 1; abel
        _ ≤ euclideanVecNorm (xSeq t - _) + euclideanVecNorm (_ - _) := euclideanVecNorm_add_le _ _
        _ ≤ _ := by
            have hPiGap' : euclideanVecNorm
                (lStepPolicyState (predictorH1 L N hL uData xHatData)
                  (predictorH2 L N hL uData xHatData)
                  (adacPolicyControl (MSeq t) wHatSeq) wHatSeq t -
                piTrajAlg L N hL uData xHatData wHatSeq (MSeq t) t) ≤
                (C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d := by
              simpa [euclideanVecNorm_def, norm_sub_rev] using hPiGap
            exact add_le_add (hStateGap t ht) hPiGap'
    have hlip := hc.abs_sub_le t (uSeq t) (adacPolicyControl (e.symm (e (MSeq t))) wHatSeq t)
      (xSeq t) (piTrajAlg L N hL uData xHatData wHatSeq (e.symm (e (MSeq t))) t)
    have hsum : euclideanVecNorm (uSeq t - adacPolicyControl (e.symm (e (MSeq t))) wHatSeq t) +
        euclideanVecNorm (xSeq t -
          piTrajAlg L N hL uData xHatData wHatSeq (e.symm (e (MSeq t))) t) ≤
        2 * (L : ℝ) ^ 4 * D * BH1 * Bw * Gogd / (G * (1 - r) ^ 2 * Real.sqrt T) +
          (C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d := by
      rw [huEq, sub_self, euclideanVecNorm_zero, zero_add, e.symm_apply_apply]
      exact hTot
    calc c t (uSeq t) (xSeq t) - fSurr t (e (MSeq t))
        ≤ |c t (uSeq t) (xSeq t) - fSurr t (e (MSeq t))| := le_abs_self _
      _ ≤ G * (euclideanVecNorm (uSeq t - adacPolicyControl (e.symm (e (MSeq t))) wHatSeq t) +
            euclideanVecNorm (xSeq t -
              piTrajAlg L N hL uData xHatData wHatSeq (e.symm (e (MSeq t))) t)) := hlip
      _ ≤ G * (2 * (L : ℝ) ^ 4 * D * BH1 * Bw * Gogd / (G * (1 - r) ^ 2 * Real.sqrt T) +
            (C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d) :=
          mul_le_mul_of_nonneg_left hsum hGpos.le
      _ = 2 * (L : ℝ) ^ 4 * D * BH1 * Bw * Gogd / ((1 - r) ^ 2 * Real.sqrt T) +
            (G * C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d := by
          field_simp [hGpos.ne', h1r.ne', hSqrtT.ne']
  have hOGD : ∑ t ∈ Finset.range T₂, (fSurr t (e (MSeq t)) - fSurr t (e MStar)) ≤
      (G * (m : ℝ) * (n : ℝ) * D * (Real.sqrt T / Real.sqrt T₂) +
        (L : ℝ) * D * Gogd ^ 2 / G) * Real.sqrt T₂ := by
    have hmemStar : e MStar ∈ e '' Mset := ⟨MStar, hMStar, rfl⟩
    have hsub : ∀ t < T₂,
        fSurr t (ogdTraj (e '' Mset) stepSize 0 gVec t) - fSurr t (e MStar) ≤
          ⟪gVec t, ogdTraj (e '' Mset) stepSize 0 gVec t - e MStar⟫_ℝ := by
      intro t _
      have hconv :=
        convexOn_sub_le_fderiv (hSurrProps t).1 (hSurrProps t).2.1 (e (MSeq t)) (e MStar)
      have hdual : ⟪gVec t, e (MSeq t) - e MStar⟫_ℝ =
          -(fderiv ℝ (fSurr t) (e (MSeq t)) (e MStar - e (MSeq t))) := by
        dsimp [gVec, gSeq]
        rw [InnerProductSpace.toDual_symm_apply, ← neg_sub (e MStar) (e (MSeq t)), map_neg]
      rw [← hMSeqOGD t]
      linarith
    have hreg := Optimization.ogd_linear_regret_le hproj.2.1 hproj.2.2 hStepPos hmemStar
      (0 : EuclideanSpace ℝ (Fin L × Fin m × Fin n)) gVec T₂
    have hsumEq : ∑ t ∈ Finset.range T₂, (fSurr t (e (MSeq t)) - fSurr t (e MStar)) =
        ∑ t ∈ Finset.range T₂,
          (fSurr t (ogdTraj (e '' Mset) stepSize 0 gVec t) - fSurr t (e MStar)) :=
      Finset.sum_congr rfl fun t _ ↦ by rw [hMSeqOGD t]
    rw [hsumEq]
    have hNormStar : ‖(0 : EuclideanSpace ℝ (Fin L × Fin m × Fin n)) - e MStar‖ ^ 2 ≤
        (L : ℝ) * (m : ℝ) * (n : ℝ) * D ^ 2 := by
      rw [zero_sub, norm_neg]
      have h1 := norm_controllerVecEquiv_le_of_opNorm hDpos.le (hM.2.2.2.2 MStar hMStar)
      calc ‖e MStar‖ ^ 2 ≤ (Real.sqrt ((L : ℝ) * (m : ℝ) * (n : ℝ)) * D) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = (L : ℝ) * (m : ℝ) * (n : ℝ) * D ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hT₂leT : (T₂ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT₂le
    have hSqrtLe : Real.sqrt T₂ ≤ Real.sqrt T := Real.sqrt_le_sqrt hT₂leT
    have hTerm1 : ‖(0 : EuclideanSpace ℝ (Fin L × Fin m × Fin n)) - e MStar‖ ^ 2 / (2 * stepSize) ≤
        G * (m : ℝ) * (n : ℝ) * D * (Real.sqrt T / Real.sqrt T₂) * Real.sqrt T₂ := by
      calc ‖(0 : EuclideanSpace ℝ (Fin L × Fin m × Fin n)) - e MStar‖ ^ 2 / (2 * stepSize)
          ≤ ((L : ℝ) * (m : ℝ) * (n : ℝ) * D ^ 2) / (2 * stepSize) :=
            div_le_div_of_nonneg_right hNormStar (by positivity)
        _ = G * (m : ℝ) * (n : ℝ) * D * Real.sqrt T / 4 := by
            dsimp [stepSize]; field_simp [hLpos.ne', hDpos.ne', hGpos.ne', hSqrtT.ne']; ring
        _ ≤ G * (m : ℝ) * (n : ℝ) * D * Real.sqrt T := by
            have : 0 ≤ G * (m : ℝ) * (n : ℝ) * D * Real.sqrt T := by positivity
            linarith
        _ = G * (m : ℝ) * (n : ℝ) * D * (Real.sqrt T / Real.sqrt T₂) * Real.sqrt T₂ := by
            field_simp [hSqrtT2.ne']
    have hTerm2 : stepSize / 2 * (T₂ : ℝ) * Gogd ^ 2 ≤
        ((L : ℝ) * D * Gogd ^ 2 / G) * Real.sqrt T₂ := by
      have hFrac : (T₂ : ℝ) / Real.sqrt T ≤ Real.sqrt T₂ := by
        rw [div_le_iff₀ hSqrtT]
        calc (T₂ : ℝ) = Real.sqrt T₂ * Real.sqrt T₂ := (Real.mul_self_sqrt hT₂r.le).symm
          _ ≤ Real.sqrt T₂ * Real.sqrt T := mul_le_mul_of_nonneg_left hSqrtLe hSqrtT2.le
      calc stepSize / 2 * (T₂ : ℝ) * Gogd ^ 2
          = ((L : ℝ) * D * Gogd ^ 2 / G) * ((T₂ : ℝ) / Real.sqrt T) := by
            dsimp [stepSize]; field_simp [hGpos.ne', hSqrtT.ne']
        _ ≤ ((L : ℝ) * D * Gogd ^ 2 / G) * Real.sqrt T₂ :=
            mul_le_mul_of_nonneg_left hFrac (by positivity)
    have hGradSum : ∑ t ∈ Finset.range T₂, ‖gVec t‖ ^ 2 ≤ (T₂ : ℝ) * Gogd ^ 2 := by
      calc ∑ t ∈ Finset.range T₂, ‖gVec t‖ ^ 2
          ≤ ∑ _t ∈ Finset.range T₂, Gogd ^ 2 :=
            Finset.sum_le_sum fun t _ ↦
              pow_le_pow_left₀ (norm_nonneg _) ((hSurrProps t).2.2 _) 2
        _ = (T₂ : ℝ) * Gogd ^ 2 := by simp
    calc _ ≤ ∑ t ∈ Finset.range T₂,
              ⟪gVec t, ogdTraj (e '' Mset) stepSize 0 gVec t - e MStar⟫_ℝ :=
            Finset.sum_le_sum fun t ht ↦ hsub t (Finset.mem_range.mp ht)
      _ ≤ ‖(0 : EuclideanSpace ℝ (Fin L × Fin m × Fin n)) - e MStar‖ ^ 2 / (2 * stepSize) +
            stepSize / 2 * ∑ t ∈ Finset.range T₂, ‖gVec t‖ ^ 2 := hreg
      _ ≤ ‖(0 : EuclideanSpace ℝ (Fin L × Fin m × Fin n)) - e MStar‖ ^ 2 / (2 * stepSize) +
            stepSize / 2 * ((T₂ : ℝ) * Gogd ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hGradSum (by positivity))
      _ ≤ _ := by
          linarith [show stepSize / 2 * ((T₂ : ℝ) * Gogd ^ 2) =
            stepSize / 2 * (T₂ : ℝ) * Gogd ^ 2 by ring]
  have hStarGap : ∀ t ∈ Finset.range T₂,
      fSurr t (e MStar) -
        c t (adacPolicyControl MStar wHatSeq t)
          (lStepPolicyState (predictorH1 L N hL uData xHatData)
            (predictorH2 L N hL uData xHatData)
            (adacPolicyControl MStar wHatSeq) wHatSeq t) ≤
        (G * C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d := by
    intro t _
    dsimp [fSurr]
    rw [e.symm_apply_apply]
    have hPiStar : euclideanVecNorm
        (piTrajAlg L N hL uData xHatData wHatSeq MStar t -
          lStepPolicyState (predictorH1 L N hL uData xHatData)
            (predictorH2 L N hL uData xHatData)
            (adacPolicyControl MStar wHatSeq) wHatSeq t) ≤
        (C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d := by
      by_cases hδ0 : δ_d = 0
      · have hH0Zero' : ‖predictorH0 L N hL uData xHatData‖ ≤ 0 * 0 := by
          simpa [hδ0] using hH0Norm
        have h0 := piTrajAlg_sub_lStepPolicyState_norm_le hL2 uData xHatData
          hBwnn hDpos.le le_rfl le_rfl hr0 hr1 hwHatBound hH2Norm hH0Zero'
          (hM.2.2.2.2 MStar hMStar) t
        simpa [hδ0] using h0
      · have hδpos : 0 < δ_d := lt_of_le_of_ne hδnn (Ne.symm hδ0)
        have hCHnn : 0 ≤ C_H := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans hH0Norm) hδpos
        exact piTrajAlg_sub_lStepPolicyState_norm_le hL2 uData xHatData
          hBwnn hDpos.le hCHnn hδnn hr0 hr1 hwHatBound hH2Norm hH0Norm
          (hM.2.2.2.2 MStar hMStar) t
    have hlip := hc.abs_sub_le t (adacPolicyControl MStar wHatSeq t)
      (adacPolicyControl MStar wHatSeq t)
      (piTrajAlg L N hL uData xHatData wHatSeq MStar t)
      (lStepPolicyState (predictorH1 L N hL uData xHatData)
        (predictorH2 L N hL uData xHatData)
        (adacPolicyControl MStar wHatSeq) wHatSeq t)
    have hsum :
        euclideanVecNorm (adacPolicyControl MStar wHatSeq t -
          adacPolicyControl MStar wHatSeq t) +
        euclideanVecNorm (piTrajAlg L N hL uData xHatData wHatSeq MStar t -
          lStepPolicyState (predictorH1 L N hL uData xHatData)
            (predictorH2 L N hL uData xHatData)
            (adacPolicyControl MStar wHatSeq) wHatSeq t) ≤
        (C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d := by
      rw [sub_self, euclideanVecNorm_zero, zero_add]
      exact hPiStar
    calc c t (adacPolicyControl MStar wHatSeq t)
            (piTrajAlg L N hL uData xHatData wHatSeq MStar t) -
          c t (adacPolicyControl MStar wHatSeq t)
            (lStepPolicyState (predictorH1 L N hL uData xHatData)
              (predictorH2 L N hL uData xHatData)
              (adacPolicyControl MStar wHatSeq) wHatSeq t)
        ≤ |c t (adacPolicyControl MStar wHatSeq t)
              (piTrajAlg L N hL uData xHatData wHatSeq MStar t) -
            c t (adacPolicyControl MStar wHatSeq t)
              (lStepPolicyState (predictorH1 L N hL uData xHatData)
                (predictorH2 L N hL uData xHatData)
                (adacPolicyControl MStar wHatSeq) wHatSeq t)| := le_abs_self _
      _ ≤ G * (euclideanVecNorm _ + euclideanVecNorm _) := hlip
      _ ≤ G * ((C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d) :=
          mul_le_mul_of_nonneg_left hsum hGpos.le
      _ = (G * C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d := by ring
  have hT₂leT : (T₂ : ℝ) ≤ (T : ℝ) := Nat.cast_le.mpr hT₂le
  have hSqrtLe : Real.sqrt T₂ ≤ Real.sqrt T := Real.sqrt_le_sqrt hT₂leT
  have hFrac : (T₂ : ℝ) / Real.sqrt T ≤ Real.sqrt T₂ := by
    rw [div_le_iff₀ hSqrtT]
    calc (T₂ : ℝ) = Real.sqrt T₂ * Real.sqrt T₂ := (Real.mul_self_sqrt hT₂r.le).symm
      _ ≤ Real.sqrt T₂ * Real.sqrt T := mul_le_mul_of_nonneg_left hSqrtLe hSqrtT2.le
  have hDecomp : ∑ t ∈ Finset.range T₂,
      (c t (uSeq t) (xSeq t) -
        c t (adacPolicyControl MStar wHatSeq t)
          (lStepPolicyState (predictorH1 L N hL uData xHatData)
            (predictorH2 L N hL uData xHatData)
            (adacPolicyControl MStar wHatSeq) wHatSeq t)) =
      ∑ t ∈ Finset.range T₂, (c t (uSeq t) (xSeq t) - fSurr t (e (MSeq t))) +
        ∑ t ∈ Finset.range T₂, (fSurr t (e (MSeq t)) - fSurr t (e MStar)) +
        ∑ t ∈ Finset.range T₂,
          (fSurr t (e MStar) -
            c t (adacPolicyControl MStar wHatSeq t)
              (lStepPolicyState (predictorH1 L N hL uData xHatData)
                (predictorH2 L N hL uData xHatData)
                (adacPolicyControl MStar wHatSeq) wHatSeq t)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  have hSum1 : ∑ t ∈ Finset.range T₂, (c t (uSeq t) (xSeq t) - fSurr t (e (MSeq t))) ≤
      (2 * (L : ℝ) ^ 4 * D * BH1 * Bw * Gogd / (1 - r) ^ 2) * Real.sqrt T₂ +
        (G * C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d * (T₂ : ℝ) := by
    calc ∑ t ∈ Finset.range T₂, (c t (uSeq t) (xSeq t) - fSurr t (e (MSeq t)))
        ≤ ∑ _t ∈ Finset.range T₂,
            (2 * (L : ℝ) ^ 4 * D * BH1 * Bw * Gogd / ((1 - r) ^ 2 * Real.sqrt T) +
              (G * C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d) := Finset.sum_le_sum hSimGap
      _ = (2 * (L : ℝ) ^ 4 * D * BH1 * Bw * Gogd / (1 - r) ^ 2) * ((T₂ : ℝ) / Real.sqrt T) +
            (G * C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d * (T₂ : ℝ) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          field_simp [h1r.ne', hSqrtT.ne']
      _ ≤ (2 * (L : ℝ) ^ 4 * D * BH1 * Bw * Gogd / (1 - r) ^ 2) * Real.sqrt T₂ +
            (G * C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d * (T₂ : ℝ) := by
          gcongr
  have hSum3 : ∑ t ∈ Finset.range T₂,
      (fSurr t (e MStar) -
        c t (adacPolicyControl MStar wHatSeq t)
          (lStepPolicyState (predictorH1 L N hL uData xHatData)
            (predictorH2 L N hL uData xHatData)
            (adacPolicyControl MStar wHatSeq) wHatSeq t)) ≤
      (G * C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d * (T₂ : ℝ) := by
    calc _ ≤ ∑ _t ∈ Finset.range T₂, ((G * C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d) :=
          Finset.sum_le_sum hStarGap
      _ = (G * C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d * (T₂ : ℝ) := by
          simp [mul_comm, mul_left_comm]
  rw [hDecomp]
  dsimp [C₆, stage2RegretR1Constant]
  calc _ ≤ ((2 * (L : ℝ) ^ 4 * D * BH1 * Bw * Gogd / (1 - r) ^ 2) * Real.sqrt T₂ +
          (G * C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d * (T₂ : ℝ)) +
        (G * (m : ℝ) * (n : ℝ) * D * (Real.sqrt T / Real.sqrt T₂) +
          (L : ℝ) * D * Gogd ^ 2 / G) * Real.sqrt T₂ +
        (G * C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d * (T₂ : ℝ) :=
      add_le_add (add_le_add hSum1 hOGD) hSum3
    _ = _ := by ring

/-- Lemma 8 (`paper.tex:527-533`, `proof.tex:418-490`, `\label{lemma: r2}`): during Stage 2 of
horizon $T_2$, for every comparator $\mathbf{M}^* \in \mathbb{M}$, the second Stage 2 regret term
comparing $(u_t(\mathbf{M}^* \mid \{\hat{\mathbf{w}}\}),
x_t(\mathbf{M}^* \mid \hat{H}_1, \hat{H}_2, \{\hat{\mathbf{w}}\}))$ against
$(u_t(\mathbf{M}^* \mid \{\mathbf{w}\}), x_t(\mathbf{M}^* \mid H_1, H_2, \{\mathbf{w}\}))$
satisfies $R_2 \le C_7 \delta_d T_2$. -/
theorem stage2_regret_R2_bound {n m L N T T₂ : ℕ}
    {lti : LTIMatrices n m} {c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {w : ℕ → Fin n → ℝ} {ρ ε D G : ℝ}
    (hA : ExpStable lti.A 1 ρ) (hw : IsBoundedDisturbance w ε)
    (hc : IsAdversarialConvexCost c G)
    (hL2 : 2 ≤ L) (hLN : L ≤ N)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)}
    (hM : IsConvexControllerSet L Mset D)
    {uData : ℕ → Fin m → ℝ} {xData xHatData : ℕ → Fin n → ℝ}
    (huData : ∑ t : Fin N, euclideanVecNorm (uData t.1) ^ 2 ≤ 1)
    (hxData0 : xData 0 = 0)
    (hxDataClean : IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hP : IsUnit ((hankelStackedUI L N (by omega) uData xData) *
      (hankelStackedUI L N (by omega) uData xData)ᵀ))
    (hδHalf : euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) ≤ 1 / 2)
    (hSmall :
      (2 * ‖hankelStackedUI L N (by omega) uData xData‖ *
          euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) +
        euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) ^ 2) *
        ‖((hankelStackedUI L N (by omega) uData xData) *
          (hankelStackedUI L N (by omega) uData xData)ᵀ)⁻¹‖ ≤ 1 / 2)
    (hC3 : euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) ≤
      stage2ErrorConstantC3 ρ ‖lti.B‖ D
        ((N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ))
        ‖((hankelStackedUI L N (by omega) uData xData) *
          (hankelStackedUI L N (by omega) uData xData)ᵀ)⁻¹‖ L)
    {C_H δ_d : ℝ}
    (hδdEq : δ_d = euclideanVecNorm (stackTraj N xHatData - stackTraj N xData))
    (hHDiff : ‖hankelPredictor L N (by omega) uData xHatData -
      hankelPredictor L N (by omega) uData xData‖ ≤ C_H * δ_d)
    (hRadius : C_H * δ_d ≤ (1 - ρ ^ (L - 1)) / 2)
    {MStar : Fin L → Matrix (Fin m) (Fin n) ℝ} (hMStar : MStar ∈ Mset) :
    let hL : 0 < L := by omega
    let h : ℝ := (N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ)
    let σ_min_inv : ℝ := ‖((hankelStackedUI L N hL uData xData) *
      (hankelStackedUI L N hL uData xData)ᵀ)⁻¹‖
    let C₄ : ℝ := stage2ErrorConstantC4 ρ ε ‖lti.B‖ D h σ_min_inv L
    let Bw : ℝ := ε / (1 - ρ) + C₄ * δ_d
    let H1norm : ℝ := ‖predictorH1 L N hL uData xData‖
    let BH1 : ℝ := ‖predictorH1 L N hL uData xHatData‖
    let r : ℝ := (1 + ρ ^ (L - 1)) / 2
    let C₇ : ℝ := stage2RegretR2Constant G D Bw H1norm BH1 C₄ C_H r L
    let hist := cleanTrajADACHistory lti c w T L N hL hM G uData xHatData
    let wHatSeq : ℕ → Fin n → ℝ := fun t ↦ (hist (t + 1)).2.2.1 t
    let wAccSeq : ℕ → Fin n → ℝ := accDisturbance lti.A w
    ∑ t ∈ Finset.range T₂,
      (c t (adacPolicyControl MStar wHatSeq t)
          (lStepPolicyState (predictorH1 L N hL uData xHatData)
            (predictorH2 L N hL uData xHatData)
            (adacPolicyControl MStar wHatSeq) wHatSeq t) -
        c t (adacPolicyControl MStar wAccSeq t)
          (lStepPolicyState (predictorH1 L N hL uData xData)
            (predictorH2 L N hL uData xData)
            (adacPolicyControl MStar wAccSeq) wAccSeq t)) ≤
      C₇ * δ_d * (T₂ : ℝ) := by
  intro hL h σ_min_inv C₄ Bw H1norm BH1 r C₇ hist wHatSeq wAccSeq
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hA.rho_lt_one
  have hDpos : 0 < D := hM.2.2.2.1
  have hGpos : 0 < G := hc.1
  have hLpos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
  have hδnn : 0 ≤ δ_d := hδdEq ▸ euclideanVecNorm_nonneg _
  have hC4nn : 0 ≤ C₄ := by
    have hε := hw.1
    have hρ0 := hA.rho_pos.le
    dsimp [C₄]
    rw [stage2ErrorConstantC4_def, stage2PinvBound_def]
    positivity
  have hBwnn : 0 ≤ Bw := by have hε := hw.1; dsimp [Bw]; positivity
  have hPowLtOne : ρ ^ (L - 1) < 1 := pow_lt_one₀ hA.rho_pos.le hA.rho_lt_one (by omega)
  have hr0 : 0 ≤ r := by dsimp [r]; have := pow_nonneg hA.rho_pos.le (L - 1); linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1rSq : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1r
  have hCHδnn : 0 ≤ C_H * δ_d := (norm_nonneg _).trans hHDiff
  have hH2Diff : ‖hankelPredictorStateBlock L N hL uData xHatData -
      hankelPredictorStateBlock L N hL uData xData‖ ≤ C_H * δ_d :=
    (hankelPredictorStateBlock_sub_norm_le L N hL uData xHatData xData).trans hHDiff
  have hH1Diff : ‖hankelPredictorInputBlock L N hL uData xHatData -
      hankelPredictorInputBlock L N hL uData xData‖ ≤ C_H * δ_d :=
    (hankelPredictorInputBlock_sub_norm_le L N hL uData xHatData xData).trans hHDiff
  have hRad := closed_loop_stability_radius hA hL2 hLN hxDataClean hP hH2Diff hRadius
  dsimp only at hRad
  set ϱ := ((1 + ρ ^ (L - 1)) / 2) ^ (1 / (L - 1 : ℝ))
  have hLm1Pos : (0 : ℝ) < (L - 1 : ℝ) := by
    have : (1 : ℝ) ≤ (L - 1 : ℕ) := by exact_mod_cast (show 1 ≤ L - 1 by omega)
    have hcast : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  have hBasePos : 0 < (1 + ρ ^ (L - 1)) / 2 := by linarith [pow_pos hA.rho_pos (L - 1)]
  have hϱPow : ϱ ^ (L - 1) = r := by
    dsimp [ϱ, r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hBasePos.le, Nat.cast_sub (by omega), Nat.cast_one,
      one_div_mul_cancel hLm1Pos.ne', Real.rpow_one]
  have hH2HatNorm : ‖predictorH2 L N hL uData xHatData‖ ≤ r := by
    rw [← hϱPow]; exact hRad.2.2
  have hH2CleanNorm : ‖predictorH2 L N hL uData xData‖ ≤ r := by
    have heq : predictorH2 L N hL uData xData = lti.A ^ (L - 1) :=
      hankelPredictorStateBlock_eq_pow hL hLN hxDataClean hP
    rw [heq]
    calc ‖lti.A ^ (L - 1)‖ ≤ ρ ^ (L - 1) := hA.norm_pow_le_one (L - 1)
      _ ≤ r := by dsimp [r]; linarith
  have hwDiff : ∀ s : ℕ, euclideanVecNorm (wHatSeq s - wAccSeq s) ≤ C₄ * δ_d := by
    intro s
    have h6 := (accDisturbance_est_error_and_state_bound (c := c) (T := T) (G := G)
      hA hw hL2 hLN hM huData hxData0 hxDataClean hP hδHalf hSmall hC3 s).1
    rw [hδdEq]; exact h6
  have hwHatBound : ∀ s : ℕ, euclideanVecNorm (wHatSeq s) ≤ Bw := by
    intro s
    calc euclideanVecNorm (wHatSeq s)
        = euclideanVecNorm (wAccSeq s + (wHatSeq s - wAccSeq s)) := by simp
      _ ≤ euclideanVecNorm (wAccSeq s) + euclideanVecNorm (wHatSeq s - wAccSeq s) :=
          euclideanVecNorm_add_le _ _
      _ ≤ ε / (1 - ρ) + C₄ * δ_d :=
          add_le_add (euclideanVecNorm_accDisturbance_le (n := n) hA hw s) (hwDiff s)
      _ = Bw := rfl
  let uHat : ℕ → Fin m → ℝ := adacPolicyControl MStar wHatSeq
  let uClean : ℕ → Fin m → ℝ := adacPolicyControl MStar wAccSeq
  have huDiff : ∀ s : ℕ, euclideanVecNorm (uHat s - uClean s) ≤ (L : ℝ) * D * C₄ * δ_d := by
    intro s
    have hsum : uHat s - uClean s =
        ∑ i : Fin L, MStar i *ᵥ (histVec wHatSeq s (i.1 + 1) - histVec wAccSeq s (i.1 + 1)) := by
      dsimp [uHat, uClean]
      simp only [adacPolicyControl_def, ← Finset.sum_sub_distrib, Matrix.mulVec_sub]
    rw [hsum]
    calc euclideanVecNorm
          (∑ i : Fin L, MStar i *ᵥ (histVec wHatSeq s (i.1 + 1) - histVec wAccSeq s (i.1 + 1)))
        ≤ ∑ i : Fin L,
            euclideanVecNorm
              (MStar i *ᵥ (histVec wHatSeq s (i.1 + 1) - histVec wAccSeq s (i.1 + 1))) :=
          euclideanVecNorm_sum_le _ _
      _ ≤ ∑ _i : Fin L, D * (C₄ * δ_d) := by
          refine Finset.sum_le_sum fun i _ ↦ (euclideanVecNorm_mulVec_le _ _).trans ?_
          have hhi : euclideanVecNorm
              (histVec wHatSeq s (i.1 + 1) - histVec wAccSeq s (i.1 + 1)) ≤ C₄ * δ_d := by
            by_cases hle : i.1 + 1 ≤ s
            · rw [histVec_of_le _ hle, histVec_of_le _ hle]; exact hwDiff _
            · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle),
                sub_self, euclideanVecNorm_zero]
              positivity
          exact mul_le_mul (hM.2.2.2.2 MStar hMStar i) hhi (euclideanVecNorm_nonneg _) hDpos.le
      _ = (L : ℝ) * D * C₄ * δ_d := by simp [mul_assoc]
  have huHatNorm : ∀ s : ℕ, euclideanVecNorm (uHat s) ≤ (L : ℝ) * D * Bw := by
    intro s
    dsimp [uHat]
    rw [adacPolicyControl_def]
    calc euclideanVecNorm (∑ i : Fin L, MStar i *ᵥ histVec wHatSeq s (i.1 + 1))
        ≤ ∑ i : Fin L, euclideanVecNorm (MStar i *ᵥ histVec wHatSeq s (i.1 + 1)) :=
          euclideanVecNorm_sum_le _ _
      _ ≤ ∑ _i : Fin L, D * Bw := by
          refine Finset.sum_le_sum fun i _ ↦ (euclideanVecNorm_mulVec_le _ _).trans ?_
          have hhi : euclideanVecNorm (histVec wHatSeq s (i.1 + 1)) ≤ Bw := by
            by_cases hle : i.1 + 1 ≤ s
            · rw [histVec_of_le _ hle]; exact hwHatBound _
            · rw [histVec_of_lt _ (Nat.not_le.mp hle), euclideanVecNorm_zero]; exact hBwnn
          exact mul_le_mul (hM.2.2.2.2 MStar hMStar i) hhi (euclideanVecNorm_nonneg _) hDpos.le
      _ = (L : ℝ) * D * Bw := by simp [mul_assoc]
  have hxDiff : ∀ t : ℕ,
      euclideanVecNorm
        (lStepPolicyState (predictorH1 L N hL uData xHatData)
            (predictorH2 L N hL uData xHatData) uHat wHatSeq t -
          lStepPolicyState (predictorH1 L N hL uData xData)
            (predictorH2 L N hL uData xData) uClean wAccSeq t) ≤
        (C₄ + H1norm * (L : ℝ) ^ 2 * D * C₄ / (1 - r) +
          (L : ℝ) ^ 2 * D * Bw * C_H * (1 / (1 - r) + BH1 / (1 - r) ^ 2)) * δ_d := by
    intro t
    cases t with
    | zero =>
      rw [lStepPolicyState_zero, lStepPolicyState_zero, sub_self, euclideanVecNorm_zero]
      have h1 : 0 ≤ (C₄ + H1norm * (L : ℝ) ^ 2 * D * C₄ / (1 - r)) * δ_d := by positivity
      have h2 : 0 ≤ (L : ℝ) ^ 2 * D * Bw * (1 / (1 - r) + BH1 / (1 - r) ^ 2) *
          (C_H * δ_d) := by positivity
      have h3 : ((L : ℝ) ^ 2 * D * Bw * C_H * (1 / (1 - r) + BH1 / (1 - r) ^ 2)) * δ_d =
          (L : ℝ) ^ 2 * D * Bw * (1 / (1 - r) + BH1 / (1 - r) ^ 2) * (C_H * δ_d) := by ring
      linarith
    | succ s =>
      have hdecomp :
          lStepPolicyState (predictorH1 L N hL uData xHatData)
              (predictorH2 L N hL uData xHatData) uHat wHatSeq (s + 1) -
            lStepPolicyState (predictorH1 L N hL uData xData)
              (predictorH2 L N hL uData xData) uClean wAccSeq (s + 1) =
            (wHatSeq s - wAccSeq s) +
              ((lStepPolicyState (predictorH1 L N hL uData xHatData)
                  (predictorH2 L N hL uData xHatData) uHat wHatSeq (s + 1) - wHatSeq s) -
                (lStepPolicyState (predictorH1 L N hL uData xData)
                  (predictorH2 L N hL uData xData) uClean wAccSeq (s + 1) - wAccSeq s)) := by
        abel
      rw [hdecomp, lStepPolicyState_unroll hL2 _ _ uHat wHatSeq s,
        lStepPolicyState_unroll hL2 _ _ uClean wAccSeq s, ← Finset.sum_sub_distrib]
      let H₁ := predictorH1 L N hL uData xData
      let H₂ := predictorH2 L N hL uData xData
      let HHat1 := predictorH1 L N hL uData xHatData
      let HHat2 := predictorH2 L N hL uData xHatData
      have hTermK : ∀ k ∈ Finset.range ((s + 1) / (L - 1) + 1),
          euclideanVecNorm
            ((HHat2 ^ k) *ᵥ (HHat1 *ᵥ histBlock (uStepBlock L uHat) s (k * (L - 1))) -
              (H₂ ^ k) *ᵥ (H₁ *ᵥ histBlock (uStepBlock L uClean) s (k * (L - 1)))) ≤
            (r ^ k * H1norm * ((L : ℝ) ^ 2 * D * C₄) +
              r ^ k * C_H * ((L : ℝ) ^ 2 * D * Bw) +
              ((k : ℝ) * r ^ (k - 1) * C_H) * BH1 * ((L : ℝ) ^ 2 * D * Bw)) * δ_d := by
        intro k _
        let bHat := histBlock (uStepBlock L uHat) s (k * (L - 1))
        let bClean := histBlock (uStepBlock L uClean) s (k * (L - 1))
        have hbDiff : ‖WithLp.toLp 2 (bHat - bClean)‖ ≤ (L : ℝ) ^ 2 * D * C₄ * δ_d := by
          by_cases hk : k * (L - 1) ≤ s
          · dsimp [bHat, bClean]
            rw [histBlock_of_le _ hk, histBlock_of_le _ hk]
            have heqBlk :
                WithLp.toLp 2 (uStepBlock L uHat (s - k * (L - 1))) -
                  WithLp.toLp 2 (uStepBlock L uClean (s - k * (L - 1))) =
                WithLp.toLp 2 (uStepBlock L (fun j ↦ uHat j - uClean j) (s - k * (L - 1))) := by
              ext p
              simp only [WithLp.ofLp_sub, Pi.sub_apply, uStepBlock_apply]
              by_cases hp : L - 1 - p.1.1 ≤ s - k * (L - 1) + 1
              · simp [histVec_of_le _ hp]
              · simp [histVec_of_lt _ (Nat.not_le.mp hp)]
            rw [heqBlk]
            have hStepB := uStepBlock_norm_le_of_forall hL (fun j ↦ uHat j - uClean j)
              (s - k * (L - 1)) (B := (L : ℝ) * D * C₄ * δ_d) (by positivity) fun p ↦ by
                by_cases hp : L - 1 - p.1 ≤ s - k * (L - 1) + 1
                · rw [histVec_of_le _ hp]; exact huDiff _
                · rw [histVec_of_lt _ (Nat.not_le.mp hp), euclideanVecNorm_zero]; positivity
            calc ‖WithLp.toLp 2 (uStepBlock L (fun j ↦ uHat j - uClean j) (s - k * (L - 1)))‖
                ≤ (L : ℝ) * ((L : ℝ) * D * C₄ * δ_d) := hStepB
              _ = (L : ℝ) ^ 2 * D * C₄ * δ_d := by ring
          · dsimp [bHat, bClean]
            rw [histBlock_of_lt _ (Nat.not_le.mp hk), histBlock_of_lt _ (Nat.not_le.mp hk),
              sub_self, norm_zero]
            positivity
        have hbHatNorm : ‖WithLp.toLp 2 bHat‖ ≤ (L : ℝ) ^ 2 * D * Bw := by
          by_cases hk : k * (L - 1) ≤ s
          · dsimp [bHat]
            rw [histBlock_of_le _ hk]
            have hStepB := uStepBlock_norm_le_of_forall hL uHat (s - k * (L - 1))
              (B := (L : ℝ) * D * Bw) (by positivity) fun p ↦ by
                by_cases hp : L - 1 - p.1 ≤ s - k * (L - 1) + 1
                · rw [histVec_of_le _ hp]; exact huHatNorm _
                · rw [histVec_of_lt _ (Nat.not_le.mp hp), euclideanVecNorm_zero]; positivity
            calc ‖WithLp.toLp 2 (uStepBlock L uHat (s - k * (L - 1)))‖
                ≤ (L : ℝ) * ((L : ℝ) * D * Bw) := hStepB
              _ = (L : ℝ) ^ 2 * D * Bw := by ring
          · dsimp [bHat]
            rw [histBlock_of_lt _ (Nat.not_le.mp hk)]
            have hzero : (WithLp.toLp 2 (0 : Fin (L - 1) × Fin m → ℝ) :
                EuclideanSpace ℝ (Fin (L - 1) × Fin m)) = 0 := rfl
            rw [hzero, norm_zero]
            positivity
        have hH2k : ‖H₂ ^ k‖ ≤ r ^ k := by
          cases k with
          | zero => simp [Matrix.l2_opNorm_one_le]
          | succ k =>
            exact (norm_pow_le' _ (Nat.succ_pos k)).trans
              (pow_le_pow_left₀ (norm_nonneg _) hH2CleanNorm (k + 1))
        have hH2kDiff : ‖HHat2 ^ k - H₂ ^ k‖ ≤ (k : ℝ) * r ^ (k - 1) * (C_H * δ_d) :=
          (matrix_pow_sub_norm_le HHat2 H₂ hr0 hH2HatNorm hH2CleanNorm k).trans
            (mul_le_mul_of_nonneg_left hH2Diff (by positivity))
        have hSplit : (HHat2 ^ k) *ᵥ (HHat1 *ᵥ bHat) - (H₂ ^ k) *ᵥ (H₁ *ᵥ bClean) =
            (H₂ ^ k) *ᵥ (H₁ *ᵥ (bHat - bClean)) +
              ((H₂ ^ k) *ᵥ ((HHat1 - H₁) *ᵥ bHat) +
                (HHat2 ^ k - H₂ ^ k) *ᵥ (HHat1 *ᵥ bHat)) := by
          ext r
          simp only [Pi.sub_apply, Pi.add_apply, mulVec, dotProduct, Matrix.sub_apply]
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        have hA_b : euclideanVecNorm ((H₂ ^ k) *ᵥ (H₁ *ᵥ (bHat - bClean))) ≤
            r ^ k * H1norm * ((L : ℝ) ^ 2 * D * C₄ * δ_d) := by
          rw [mul_assoc (r ^ k)]
          exact ((euclideanVecNorm_mulVec_le _ _).trans
            (mul_le_mul_of_nonneg_left
              (H₁.l2_opNorm_mulVec (WithLp.toLp 2 (bHat - bClean))) (norm_nonneg _))).trans
            (mul_le_mul hH2k
              (mul_le_mul_of_nonneg_left hbDiff (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg hr0 k))
        have hH1Diff' : ‖HHat1 - H₁‖ ≤ C_H * δ_d := hH1Diff
        have hB_b : euclideanVecNorm ((H₂ ^ k) *ᵥ ((HHat1 - H₁) *ᵥ bHat)) ≤
            r ^ k * (C_H * δ_d) * ((L : ℝ) ^ 2 * D * Bw) := by
          rw [mul_assoc (r ^ k)]
          exact ((euclideanVecNorm_mulVec_le _ _).trans
            (mul_le_mul_of_nonneg_left
              ((HHat1 - H₁).l2_opNorm_mulVec (WithLp.toLp 2 bHat)) (norm_nonneg _))).trans
            (mul_le_mul hH2k
              (mul_le_mul hH1Diff' hbHatNorm (norm_nonneg _) hCHδnn)
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (pow_nonneg hr0 k))
        have hC_b : euclideanVecNorm ((HHat2 ^ k - H₂ ^ k) *ᵥ (HHat1 *ᵥ bHat)) ≤
            ((k : ℝ) * r ^ (k - 1) * (C_H * δ_d)) * (BH1 * ((L : ℝ) ^ 2 * D * Bw)) :=
          ((euclideanVecNorm_mulVec_le _ _).trans
            (mul_le_mul_of_nonneg_left
              (HHat1.l2_opNorm_mulVec (WithLp.toLp 2 bHat)) (norm_nonneg _))).trans
            (mul_le_mul hH2kDiff
              (mul_le_mul_of_nonneg_left hbHatNorm (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity))
        calc euclideanVecNorm ((HHat2 ^ k) *ᵥ (HHat1 *ᵥ bHat) - (H₂ ^ k) *ᵥ (H₁ *ᵥ bClean))
            ≤ euclideanVecNorm ((H₂ ^ k) *ᵥ (H₁ *ᵥ (bHat - bClean))) +
                (euclideanVecNorm ((H₂ ^ k) *ᵥ ((HHat1 - H₁) *ᵥ bHat)) +
                  euclideanVecNorm ((HHat2 ^ k - H₂ ^ k) *ᵥ (HHat1 *ᵥ bHat))) := by
              rw [hSplit]
              exact (euclideanVecNorm_add_le _ _).trans
                (add_le_add le_rfl (euclideanVecNorm_add_le _ _))
          _ ≤ r ^ k * H1norm * ((L : ℝ) ^ 2 * D * C₄ * δ_d) +
                (r ^ k * (C_H * δ_d) * ((L : ℝ) ^ 2 * D * Bw) +
                  ((k : ℝ) * r ^ (k - 1) * (C_H * δ_d)) * (BH1 * ((L : ℝ) ^ 2 * D * Bw))) :=
              add_le_add hA_b (add_le_add hB_b hC_b)
          _ = (r ^ k * H1norm * ((L : ℝ) ^ 2 * D * C₄) +
                r ^ k * C_H * ((L : ℝ) ^ 2 * D * Bw) +
                ((k : ℝ) * r ^ (k - 1) * C_H) * BH1 * ((L : ℝ) ^ 2 * D * Bw)) * δ_d := by ring
      let K := (s + 1) / (L - 1) + 1
      have hLinSum : ∑ k ∈ Finset.range K, (k : ℝ) * r ^ (k - 1) ≤ 1 / (1 - r) ^ 2 := by
        cases K with
        | zero => simp only [Finset.range_zero, Finset.sum_empty, one_div, inv_nonneg]; positivity
        | succ K' =>
          rw [Finset.sum_range_succ']
          simp only [Nat.cast_zero, zero_mul, add_zero, Nat.add_sub_cancel, Nat.cast_add,
            Nat.cast_one]
          exact geom_succ_linear_sum_range_le hr0 hr1 K'
      have hterm_eq : ∀ k : ℕ,
          (r ^ k * H1norm * ((L : ℝ) ^ 2 * D * C₄) +
            r ^ k * C_H * ((L : ℝ) ^ 2 * D * Bw) +
            ((k : ℝ) * r ^ (k - 1) * C_H) * BH1 * ((L : ℝ) ^ 2 * D * Bw)) * δ_d =
          r ^ k * (H1norm * ((L : ℝ) ^ 2 * D * C₄) * δ_d + (C_H * δ_d) * ((L : ℝ) ^ 2 * D * Bw)) +
            ((k : ℝ) * r ^ (k - 1)) * ((C_H * δ_d) * BH1 * ((L : ℝ) ^ 2 * D * Bw)) :=
        fun _ ↦ by ring
      have hSumK : euclideanVecNorm
          (∑ k ∈ Finset.range K,
            ((HHat2 ^ k) *ᵥ (HHat1 *ᵥ histBlock (uStepBlock L uHat) s (k * (L - 1))) -
              (H₂ ^ k) *ᵥ (H₁ *ᵥ histBlock (uStepBlock L uClean) s (k * (L - 1))))) ≤
          (H1norm * (L : ℝ) ^ 2 * D * C₄ / (1 - r) +
            (L : ℝ) ^ 2 * D * Bw * C_H * (1 / (1 - r) + BH1 / (1 - r) ^ 2)) * δ_d := by
        calc _ ≤ ∑ k ∈ Finset.range K,
                ((r ^ k * H1norm * ((L : ℝ) ^ 2 * D * C₄) +
                  r ^ k * C_H * ((L : ℝ) ^ 2 * D * Bw) +
                  ((k : ℝ) * r ^ (k - 1) * C_H) * BH1 * ((L : ℝ) ^ 2 * D * Bw)) * δ_d) :=
              (euclideanVecNorm_sum_le _ _).trans (Finset.sum_le_sum hTermK)
          _ = (∑ k ∈ Finset.range K, r ^ k) *
                (H1norm * ((L : ℝ) ^ 2 * D * C₄) * δ_d + (C_H * δ_d) * ((L : ℝ) ^ 2 * D * Bw)) +
              (∑ k ∈ Finset.range K, (k : ℝ) * r ^ (k - 1)) *
                ((C_H * δ_d) * BH1 * ((L : ℝ) ^ 2 * D * Bw)) := by
              simp_rw [hterm_eq]
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
          _ ≤ (1 / (1 - r)) *
                (H1norm * ((L : ℝ) ^ 2 * D * C₄) * δ_d + (C_H * δ_d) * ((L : ℝ) ^ 2 * D * Bw)) +
              (1 / (1 - r) ^ 2) * ((C_H * δ_d) * BH1 * ((L : ℝ) ^ 2 * D * Bw)) := by
              refine add_le_add ?_ ?_
              · exact mul_le_mul_of_nonneg_right (geom_sum_range_le hr0 hr1 K) (by positivity)
              · exact mul_le_mul_of_nonneg_right hLinSum (by positivity)
          _ = (H1norm * (L : ℝ) ^ 2 * D * C₄ / (1 - r) +
                (L : ℝ) ^ 2 * D * Bw * C_H * (1 / (1 - r) + BH1 / (1 - r) ^ 2)) * δ_d := by
              ring
      calc euclideanVecNorm ((wHatSeq s - wAccSeq s) + _)
          ≤ euclideanVecNorm (wHatSeq s - wAccSeq s) + euclideanVecNorm _ :=
            euclideanVecNorm_add_le _ _
        _ ≤ C₄ * δ_d +
              (H1norm * (L : ℝ) ^ 2 * D * C₄ / (1 - r) +
                (L : ℝ) ^ 2 * D * Bw * C_H * (1 / (1 - r) + BH1 / (1 - r) ^ 2)) * δ_d :=
            add_le_add (hwDiff s) hSumK
        _ = (C₄ + H1norm * (L : ℝ) ^ 2 * D * C₄ / (1 - r) +
              (L : ℝ) ^ 2 * D * Bw * C_H * (1 / (1 - r) + BH1 / (1 - r) ^ 2)) * δ_d := by ring
  have hStepCost : ∀ t ∈ Finset.range T₂,
      c t (adacPolicyControl MStar wHatSeq t)
          (lStepPolicyState (predictorH1 L N hL uData xHatData)
            (predictorH2 L N hL uData xHatData)
            (adacPolicyControl MStar wHatSeq) wHatSeq t) -
        c t (adacPolicyControl MStar wAccSeq t)
          (lStepPolicyState (predictorH1 L N hL uData xData)
            (predictorH2 L N hL uData xData)
            (adacPolicyControl MStar wAccSeq) wAccSeq t) ≤
        C₇ * δ_d := by
    intro t _
    have hlip := hc.abs_sub_le t
      (adacPolicyControl MStar wHatSeq t) (adacPolicyControl MStar wAccSeq t)
      (lStepPolicyState (predictorH1 L N hL uData xHatData)
        (predictorH2 L N hL uData xHatData)
        (adacPolicyControl MStar wHatSeq) wHatSeq t)
      (lStepPolicyState (predictorH1 L N hL uData xData)
        (predictorH2 L N hL uData xData)
        (adacPolicyControl MStar wAccSeq) wAccSeq t)
    have hsum :
        euclideanVecNorm (adacPolicyControl MStar wHatSeq t -
          adacPolicyControl MStar wAccSeq t) +
        euclideanVecNorm (lStepPolicyState (predictorH1 L N hL uData xHatData)
            (predictorH2 L N hL uData xHatData)
            (adacPolicyControl MStar wHatSeq) wHatSeq t -
          lStepPolicyState (predictorH1 L N hL uData xData)
            (predictorH2 L N hL uData xData)
            (adacPolicyControl MStar wAccSeq) wAccSeq t) ≤
        (C₄ + H1norm * (L : ℝ) ^ 2 * D * C₄ / (1 - r) +
          (L : ℝ) ^ 2 * D * Bw * C_H * (1 / (1 - r) + BH1 / (1 - r) ^ 2) +
          (L : ℝ) * D * C₄) * δ_d := by
      have hadd := add_le_add (huDiff t) (hxDiff t)
      have h3 :
          ((L : ℝ) ^ 2 * D * Bw * C_H * (1 / (1 - r) + BH1 / (1 - r) ^ 2)) * δ_d =
          (L : ℝ) ^ 2 * D * Bw * (1 / (1 - r) + BH1 / (1 - r) ^ 2) * (C_H * δ_d) := by ring
      linarith [show (L : ℝ) * D * C₄ * δ_d = ((L : ℝ) * D * C₄) * δ_d by ring]
    calc _ ≤ |c t (adacPolicyControl MStar wHatSeq t) _ -
              c t (adacPolicyControl MStar wAccSeq t) _| := le_abs_self _
      _ ≤ G * (euclideanVecNorm (adacPolicyControl MStar wHatSeq t -
              adacPolicyControl MStar wAccSeq t) +
            euclideanVecNorm (lStepPolicyState (predictorH1 L N hL uData xHatData)
                (predictorH2 L N hL uData xHatData)
                (adacPolicyControl MStar wHatSeq) wHatSeq t -
              lStepPolicyState (predictorH1 L N hL uData xData)
                (predictorH2 L N hL uData xData)
                (adacPolicyControl MStar wAccSeq) wAccSeq t)) := hlip
      _ ≤ G * ((C₄ + H1norm * (L : ℝ) ^ 2 * D * C₄ / (1 - r) +
            (L : ℝ) ^ 2 * D * Bw * C_H * (1 / (1 - r) + BH1 / (1 - r) ^ 2) +
            (L : ℝ) * D * C₄) * δ_d) := mul_le_mul_of_nonneg_left hsum hGpos.le
      _ = C₇ * δ_d := by dsimp [C₇, stage2RegretR2Constant]; ring
  calc _ ≤ ∑ _t ∈ Finset.range T₂, (C₇ * δ_d) := Finset.sum_le_sum hStepCost
    _ = C₇ * δ_d * (T₂ : ℝ) := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- Monotonicity of the Stage 2 $R_1$ regret constant `stage2RegretR1Constant`. -/
lemma stage2RegretR1Constant_mono {G D Bw₁ Bw₂ BH₁ BH₂ BH0₁ BH0₂ r₁ r₂ rat₁ rat₂ : ℝ}
    {L m n : ℕ} (hG : 0 < G) (hD : 0 ≤ D)
    (hBw0 : 0 ≤ Bw₁) (hBw : Bw₁ ≤ Bw₂)
    (hBH10 : 0 ≤ BH₁) (hBH1 : BH₁ ≤ BH₂)
    (hBH00 : 0 ≤ BH0₁) (hBH0 : BH0₁ ≤ BH0₂)
    (hr : r₁ ≤ r₂) (hr2 : r₂ < 1)
    (hrat0 : 0 ≤ rat₁) (hrat : rat₁ ≤ rat₂) :
    stage2RegretR1Constant G D Bw₁ BH₁ (stage2OGDGradBound G Bw₁ BH₁ BH0₁ r₁ L) r₁ rat₁ L m n ≤
      stage2RegretR1Constant G D Bw₂ BH₂
        (stage2OGDGradBound G Bw₂ BH₂ BH0₂ r₂ L) r₂ rat₂ L m n := by
  have h1r2 : 0 < 1 - r₂ := sub_pos.mpr hr2
  have h1r1 : 0 < 1 - r₁ := by linarith
  have hBw2 : 0 ≤ Bw₂ := hBw0.trans hBw
  have hBH2 : 0 ≤ BH₂ := hBH10.trans hBH1
  have hBH02 : 0 ≤ BH0₂ := hBH00.trans hBH0
  have hrat2 : 0 ≤ rat₂ := hrat0.trans hrat
  dsimp [stage2RegretR1Constant, stage2OGDGradBound]
  gcongr

/-- Monotonicity of the Stage 2 $R_2$ regret constant `stage2RegretR2Constant`. -/
lemma stage2RegretR2Constant_mono {G D Bw₁ Bw₂ H₁ H₂ BH₁ BH₂ C₄ C_H r₁ r₂ : ℝ}
    {L : ℕ} (hG : 0 ≤ G) (hD : 0 ≤ D)
    (hBw0 : 0 ≤ Bw₁) (hBw : Bw₁ ≤ Bw₂)
    (hH10 : 0 ≤ H₁) (hH1 : H₁ ≤ H₂)
    (hBH10 : 0 ≤ BH₁) (hBH1 : BH₁ ≤ BH₂)
    (hC4 : 0 ≤ C₄) (hCH : 0 ≤ C_H)
    (hr : r₁ ≤ r₂) (hr2 : r₂ < 1) :
    stage2RegretR2Constant G D Bw₁ H₁ BH₁ C₄ C_H r₁ L ≤
      stage2RegretR2Constant G D Bw₂ H₂ BH₂ C₄ C_H r₂ L := by
  have h1r2 : 0 < 1 - r₂ := sub_pos.mpr hr2
  have h1r1 : 0 < 1 - r₁ := by linarith
  have hBw2 : 0 ≤ Bw₂ := hBw0.trans hBw
  have hH2 : 0 ≤ H₂ := hH10.trans hH1
  have hBH2 : 0 ≤ BH₂ := hBH10.trans hBH1
  dsimp [stage2RegretR2Constant]
  gcongr

end Stage2RegretBounds

end Papers.arxiv_2308_08138
