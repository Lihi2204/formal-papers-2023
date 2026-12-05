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

public import Papers.arxiv_2308_08138.PredictorPerturbation

import Mathlib.Analysis.Normed.Ring.Units

/-!
# Stage 2 Accumulated Disturbance Estimation Error and State Bounds

This module formalizes the closed-loop Stage 2 stability and accumulated disturbance estimation
error analysis of Section 4.2 and Appendix C (`\label{lemma: w'-hatw'}`) of Liu and Chen
(`arXiv:2308.08138v1`):

1. **Stage 2 constants (`paper.tex:479-483`)**:
   `stage2PinvBound`, `stage2ErrorConstantC3`, `stage2ErrorConstantC4`, and
   `stage2StateBoundC5`.
2. **Stage 2 history invariants and prefix stabilization**:
   `cleanTrajADACHistory_invariants` and `cleanTrajADACHistory_prefix` showing that OGD iterates
   stay inside $\mathbb{M}$ and past states, controls, and estimated disturbances remain invariant
   under future updates.
3. **Accumulated disturbance estimation and state bounds (Lemma 6, `\label{lemma: w'-hatw'}`)**:
   `accDisturbance_est_error_and_state_bound` proving
   $\|\hat{\mathbf{w}}_t - \mathbf{w}_t\|_2 \le C_4 \delta_d$ and
   $\|x_t\|_2 \le \frac{\|B\| L D}{1 - \rho} C_4 \delta_d + C_5$ inductively over Stage 2 steps.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2308_08138

open Filter Matrix Optimization Real
open scoped Matrix.Norms.L2Operator InnerProductSpace

/-! ### 1. Stage 2 Error Constants and History Invariants -/

section Stage2Stability

/-- Operator norm bound for the perturbed Hankel pseudoinverse
$\hat{H}_{ux}^\top (\hat{H}_{ux} \hat{H}_{ux}^\top)^{-1}$ when $\delta_d \le 1 / 2$. -/
noncomputable def stage2PinvBound (h σ_min_inv : ℝ) : ℝ :=
  (h + 1 / 2) * σ_min_inv * (1 + (2 * h + 1) * σ_min_inv)

/-- Defining formula for `stage2PinvBound`. -/
lemma stage2PinvBound_def (h σ_min_inv : ℝ) :
    stage2PinvBound h σ_min_inv = (h + 1 / 2) * σ_min_inv * (1 + (2 * h + 1) * σ_min_inv) := rfl

/-- Threshold constant $C_3$ for $\delta_d \le C_3$ in Stage 2 (`paper.tex:480`). -/
noncomputable def stage2ErrorConstantC3 (ρ normB D h σ_min_inv : ℝ) (L : ℕ) : ℝ :=
  (1 - ρ) ^ 3 /
    (2 * stage2PinvBound h σ_min_inv * (1 + ρ) *
      ((1 - ρ) * ((L : ℝ) ^ 2 * D + 1) + normB * (L : ℝ) * D) + 1)

/-- Defining formula for `stage2ErrorConstantC3`. -/
lemma stage2ErrorConstantC3_def (ρ normB D h σ_min_inv : ℝ) (L : ℕ) :
    stage2ErrorConstantC3 ρ normB D h σ_min_inv L =
      (1 - ρ) ^ 3 /
        (2 * stage2PinvBound h σ_min_inv * (1 + ρ) *
          ((1 - ρ) * ((L : ℝ) ^ 2 * D + 1) + normB * (L : ℝ) * D) + 1) := rfl

/-- Linear error amplification constant $C_4$ in
$\|\hat{\mathbf{w}}_t - \mathbf{w}_t\|_2 \le C_4 \delta_d$ (`paper.tex:481`). -/
noncomputable def stage2ErrorConstantC4 (ρ ε normB D h σ_min_inv : ℝ) (L : ℕ) : ℝ :=
  2 * stage2PinvBound h σ_min_inv * (1 + ρ) *
    ((1 - ρ) * ((L : ℝ) ^ 2 * D + 2) + normB * (L : ℝ) * D) * ε / (1 - ρ) ^ 4

/-- Defining formula for `stage2ErrorConstantC4`. -/
lemma stage2ErrorConstantC4_def (ρ ε normB D h σ_min_inv : ℝ) (L : ℕ) :
    stage2ErrorConstantC4 ρ ε normB D h σ_min_inv L =
      2 * stage2PinvBound h σ_min_inv * (1 + ρ) *
        ((1 - ρ) * ((L : ℝ) ^ 2 * D + 2) + normB * (L : ℝ) * D) * ε / (1 - ρ) ^ 4 := rfl

/-- Steady-state disturbance state bound $C_5 = \frac{(\|B\| L D + 1 - \rho)\varepsilon}
{(1 - \rho)^2}$ (`paper.tex:482`). -/
noncomputable def stage2StateBoundC5 (ρ ε normB D : ℝ) (L : ℕ) : ℝ :=
  (normB * (L : ℝ) * D + 1 - ρ) * ε / (1 - ρ) ^ 2

/-- Defining formula for `stage2StateBoundC5`. -/
lemma stage2StateBoundC5_def (ρ ε normB D : ℝ) (L : ℕ) :
    stage2StateBoundC5 ρ ε normB D L =
      (normB * (L : ℝ) * D + 1 - ρ) * ε / (1 - ρ) ^ 2 := rfl

/-- Invariants of `cleanTrajADACHistory`: future entries vanish and every controller iterate
has slice operator norms bounded by $D$. -/
lemma cleanTrajADACHistory_invariants {n m : ℕ} (lti : LTIMatrices n m)
    (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (w : ℕ → Fin n → ℝ)
    (T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (xHatData : ℕ → Fin n → ℝ) :
    ∀ t : ℕ,
      let hist := cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t
      (∀ s > t, hist.1 s = 0) ∧
      (∀ s ≥ t, hist.2.1 s = 0) ∧
      (∀ s ≥ t, hist.2.2.1 s = 0) ∧
      (∀ i : Fin L, ‖hist.2.2.2 i‖ ≤ D) := by
  intro t
  induction t with
  | zero =>
    refine ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun i ↦ ?_⟩
    simp [cleanTrajADACHistory_zero, hM.2.2.2.1.le]
  | succ t ih =>
    obtain ⟨hx0, hu0, hw0, _⟩ := ih
    let hist := cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      have hne : s ≠ t + 1 := by omega
      simp only [cleanTrajADACHistory_succ, cleanTrajADACStep_def, Function.update_of_ne hne]
      exact hx0 s (by omega)
    · intro s hs
      have hne : s ≠ t := by omega
      simp only [cleanTrajADACHistory_succ, cleanTrajADACStep_def, Function.update_of_ne hne]
      exact hu0 s (by omega)
    · intro s hs
      have hne : s ≠ t := by omega
      simp only [cleanTrajADACHistory_succ, cleanTrajADACStep_def, Function.update_of_ne hne]
      exact hw0 s (by omega)
    · intro i
      simp only [cleanTrajADACHistory_succ, cleanTrajADACStep_def]
      let e := controllerVecEquiv L m n
      let hproj := convexControllerImage_props hM
      rw [← metricProj_eq_hilbertProjection hproj.1 hproj.2.1 hproj.2.2]
      obtain ⟨M', hM'in, hM'eq⟩ := metricProj_mem hproj.1 hproj.2.1 hproj.2.2
        (e hist.2.2.2 - (2 * (L : ℝ) * D / (G * Real.sqrt T)) • _)
      rw [← hM'eq, LinearEquiv.symm_apply_apply]
      exact hM.2.2.2.2 M' hM'in i

/-- Prefix stabilization of `cleanTrajADACHistory`: recorded states, controls, and estimated
accumulated disturbances do not change at later time steps. -/
lemma cleanTrajADACHistory_prefix {n m : ℕ} (lti : LTIMatrices n m)
    (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ) (w : ℕ → Fin n → ℝ)
    (T L N : ℕ) (hL : 0 < L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (xHatData : ℕ → Fin n → ℝ) :
    (∀ t s : ℕ, s ≤ t →
      (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).1 s =
        (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData s).1 s) ∧
    (∀ t s : ℕ, s < t →
      (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).2.1 s =
        (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData (s + 1)).2.1 s) ∧
    (∀ t s : ℕ, s < t →
      (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).2.2.1 s =
        (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData (s + 1)).2.2.1 s) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    induction t with
    | zero => intro s hs; obtain rfl := Nat.le_zero.mp hs; rfl
    | succ t ih =>
      intro s hs
      rcases Nat.of_le_succ hs with hst | rfl
      · simp only [cleanTrajADACHistory_succ, cleanTrajADACStep_def,
          Function.update_of_ne (by omega : s ≠ t + 1)]
        exact ih s hst
      · rfl
  · intro t
    induction t with
    | zero => intro s hs; omega
    | succ t ih =>
      intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hst | rfl
      · simp only [cleanTrajADACHistory_succ, cleanTrajADACStep_def,
          Function.update_of_ne (by omega : s ≠ t)]
        exact ih s hst
      · rfl
  · intro t
    induction t with
    | zero => intro s hs; omega
    | succ t ih =>
      intro s hs
      rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hst | rfl
      · simp only [cleanTrajADACHistory_succ, cleanTrajADACStep_def,
          Function.update_of_ne (by omega : s ≠ t)]
        exact ih s hst
      · rfl

private lemma stage2_one_step_disturbance_error {n m L N : ℕ}
    {lti : LTIMatrices n m} {w : ℕ → Fin n → ℝ} {ρ ε D h σ_min_inv δ_d β γ : ℝ}
    (hA : ExpStable lti.A 1 ρ) (hw : IsBoundedDisturbance w ε)
    (hL2 : 2 ≤ L) (hLN : L ≤ N) (hDpos : 0 < D) (hβnn : 0 ≤ β) (hγnn : 0 ≤ γ) (hδnn : 0 ≤ δ_d)
    {uData : ℕ → Fin m → ℝ} {xData xHatData : ℕ → Fin n → ℝ}
    (hxDataClean : IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hδEq : euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) ≤ δ_d)
    (hPHatUnit : IsUnit ((hankelStackedUI L N (by omega) uData xHatData) *
      (hankelStackedUI L N (by omega) uData xHatData)ᵀ))
    (hPinvNorm :
      ‖(hankelStackedUI L N (by omega) uData xHatData)ᵀ *
        ((hankelStackedUI L N (by omega) uData xHatData) *
          (hankelStackedUI L N (by omega) uData xHatData)ᵀ)⁻¹‖ ≤
        stage2PinvBound h σ_min_inv)
    {xSeq : ℕ → Fin n → ℝ} {uSeq : ℕ → Fin m → ℝ} {wHatSeq : ℕ → Fin n → ℝ}
    (hx0Seq : xSeq 0 = 0)
    (hxSuccEq : ∀ s : ℕ, xSeq (s + 1) = lti.A *ᵥ xSeq s + lti.B *ᵥ uSeq s + w s)
    (hwHatEq : ∀ t : ℕ,
      wHatSeq t = accNoiseAlg L N (by omega) uData xHatData (uStepWindow L uSeq t)
        (histVec xSeq (t + 1) (L - 1)) (xSeq (t + 1)) (histVec wHatSeq t (L - 1)))
    (t : ℕ)
    (ihW : ∀ τ < t, euclideanVecNorm (wHatSeq τ - accDisturbance lti.A w τ) ≤ β)
    (ihX : ∀ τ ≤ t + 1, euclideanVecNorm (xSeq τ) ≤ γ)
    (ihU : ∀ s ≤ t, euclideanVecNorm (uSeq s) ≤ (L : ℝ) * D * (β + ε / (1 - ρ))) :
    euclideanVecNorm (wHatSeq t - accDisturbance lti.A w t) ≤
      ρ ^ (L - 1) * β + ((1 + ρ) / (1 - ρ)) *
        (stage2PinvBound h σ_min_inv *
          (((L : ℝ) ^ 2 * D + 1) * (β + ε / (1 - ρ)) + γ)) * δ_d := by
  have hL : 0 < L := by omega
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hA.rho_lt_one
  have hKpinv_nn : 0 ≤ stage2PinvBound h σ_min_inv :=
    (norm_nonneg _).trans hPinvNorm
  have hwHistBound : ∀ (s k : ℕ), s ≤ t → 1 ≤ k →
      euclideanVecNorm (histVec wHatSeq s k - histVec (accDisturbance lti.A w) s k) ≤ β := by
    intro s k hs hk1
    by_cases hk : k ≤ s
    · rw [histVec_of_le _ hk, histVec_of_le _ hk]; exact ihW (s - k) (by omega)
    · rw [histVec_of_lt _ (Nat.not_le.mp hk), histVec_of_lt _ (Nat.not_le.mp hk), sub_self,
        euclideanVecNorm_zero]; exact hβnn
  have hwHatNormBound : ∀ (s k : ℕ), s ≤ t → 1 ≤ k →
      euclideanVecNorm (histVec wHatSeq s k) ≤ β + ε / (1 - ρ) := by
    intro s k hs hk1
    have htrue : euclideanVecNorm (histVec (accDisturbance lti.A w) s k) ≤ ε / (1 - ρ) := by
      by_cases hk : k ≤ s
      · rw [histVec_of_le _ hk]; exact euclideanVecNorm_accDisturbance_le hA hw (s - k)
      · rw [histVec_of_lt _ (Nat.not_le.mp hk), euclideanVecNorm_zero]
        exact div_nonneg hw.1 h1ρ.le
    have htri : histVec wHatSeq s k =
        (histVec wHatSeq s k - histVec (accDisturbance lti.A w) s k) +
          histVec (accDisturbance lti.A w) s k := by simp
    rw [htri]
    exact (euclideanVecNorm_add_le _ _).trans (add_le_add (hwHistBound s k hs hk1) htrue)
  let H_ux_hat := hankelStackedUI L N hL uData xHatData
  let PHat := H_ux_hat * H_ux_hatᵀ
  let rhs := stackedPredictorInput (uStepWindow L uSeq t)
    (histVec xSeq (t + 1) (L - 1)) (histVec wHatSeq t (L - 1))
  let α : Fin (N - L + 1) → ℝ := (H_ux_hatᵀ * PHat⁻¹) *ᵥ rhs
  have hHuxHatα : H_ux_hat *ᵥ α = rhs := by
    have hPinv : PHat * PHat⁻¹ = 1 :=
      Matrix.mul_nonsing_inv PHat ((Matrix.isUnit_iff_isUnit_det PHat).mp hPHatUnit)
    calc H_ux_hat *ᵥ α = (H_ux_hat * (H_ux_hatᵀ * PHat⁻¹)) *ᵥ rhs := by simp [α, mulVec_mulVec]
      _ = ((H_ux_hat * H_ux_hatᵀ) * PHat⁻¹) *ᵥ rhs := by rw [Matrix.mul_assoc]
      _ = (PHat * PHat⁻¹) *ᵥ rhs := rfl
      _ = rhs := by rw [hPinv, Matrix.one_mulVec]
  have huα : ∀ k : Fin L, (Matrix.blockHankelRow L N uData k) *ᵥ α = uStepWindow L uSeq t k := by
    intro k; ext j
    have h := congr_fun hHuxHatα (Sum.inl (k, j))
    simpa [H_ux_hat, rhs, stackedPredictorInput_def, hankelStackedUI_apply_inl, mulVec, dotProduct,
      blockHankelRow_apply] using h
  have hx0α : (Matrix.blockHankelRow L N xHatData ⟨0, hL⟩) *ᵥ α =
      histVec xSeq (t + 1) (L - 1) - histVec wHatSeq t (L - 1) := by
    ext r
    have h := congr_fun hHuxHatα (Sum.inr r)
    simpa [H_ux_hat, rhs, stackedPredictorInput_def, hankelStackedUI_apply_inr, mulVec, dotProduct,
      blockHankelRow_apply] using h
  let wTilde : Fin L → Fin n → ℝ := fun k ↦
    histVec xSeq (t + 1) (L - 1 - k.1) - (Matrix.blockHankelRow L N xHatData k) *ᵥ α
  have hwTilde0 : wTilde ⟨0, hL⟩ = histVec wHatSeq t (L - 1) := by
    dsimp [wTilde]; simp only [hx0α]; abel
  have hwTildeLast : wTilde ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = wHatSeq t := by
    dsimp [wTilde]
    rw [Nat.sub_self, histVec_of_le _ (Nat.zero_le _), Nat.sub_zero, hwHatEq t,
      accNoiseAlg_def, hankelPredictor_def, Matrix.mul_assoc]
    congr 1; ext r
    simp only [Matrix.mul_apply, mulVec, dotProduct, α, PHat, H_ux_hat, rhs, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
    refine Finset.sum_congr (M := ℝ) rfl fun idx _ ↦ ?_
    exact Finset.sum_congr (M := ℝ) rfl fun x _ ↦ by ring
  have hwTildeStep : ∀ (k : ℕ) (hk : k + 1 < L),
      euclideanVecNorm (wTilde ⟨k + 1, hk⟩ -
        histVec (accDisturbance lti.A w) t (L - 2 - k)) ≤
      (1 + ρ) * euclideanVecNorm α * δ_d +
        ρ * euclideanVecNorm (wTilde ⟨k, Nat.lt_of_succ_lt hk⟩ -
          histVec (accDisturbance lti.A w) t (L - 1 - k)) := by
    intro k hk
    have hk' : k < L := Nat.lt_of_succ_lt hk
    have hDynDiff :
        histVec xSeq (t + 1) (L - 1 - (k + 1)) -
          histVec (accDisturbance lti.A w) t (L - 2 - k) =
        lti.A *ᵥ (histVec xSeq (t + 1) (L - 1 - k) -
          histVec (accDisturbance lti.A w) t (L - 1 - k)) +
          lti.B *ᵥ uStepWindow L uSeq t ⟨k, hk'⟩ := by
      simp only [uStepWindow_def, hk, ↓reduceIte]
      by_cases hle2 : L - 2 - k ≤ t
      · rw [histVec_of_le _ (by omega : L - 1 - (k + 1) ≤ t + 1), histVec_of_le _ hle2,
          histVec_of_le _ (by omega : L - 1 - k ≤ t + 1),
          histVec_of_le _ (by omega : L - 1 - k ≤ t + 1)]
        rw [show t + 1 - (L - 1 - (k + 1)) = (t - (L - 2 - k)) + 1 by omega,
          show t + 1 - (L - 1 - k) = t - (L - 2 - k) by omega, hxSuccEq]
        by_cases hs0 : t - (L - 2 - k) = 0
        · rw [hs0, hx0Seq, accDisturbance_zero, histVec_of_lt _ (by omega),
            mulVec_zero, sub_zero, mulVec_zero, zero_add]; abel
        · rw [histVec_of_le _ (by omega : L - 1 - k ≤ t),
            show t - (L - 1 - k) = t - (L - 2 - k) - 1 by omega]
          have hacc := accDisturbance_succ lti.A w (t - (L - 2 - k) - 1)
          rw [show t - (L - 2 - k) - 1 + 1 = t - (L - 2 - k) by omega] at hacc
          rw [hacc, mulVec_sub]; abel
      · have hxZero : histVec xSeq (t + 1) (L - 1 - (k + 1)) = 0 := by
          by_cases hle1 : L - 1 - (k + 1) ≤ t + 1
          · rw [histVec_of_le _ hle1, show t + 1 - (L - 1 - (k + 1)) = 0 by omega, hx0Seq]
          · exact histVec_of_lt _ (Nat.not_le.mp hle1)
        rw [hxZero, histVec_of_lt _ (by omega : t < L - 2 - k),
          histVec_of_lt _ (by omega : t + 1 < L - 1 - k),
          histVec_of_lt _ (by omega : t + 1 < L - 1 - k),
          histVec_of_lt _ (by omega : t < L - 1 - k)]
        simp
    have hcleanRow :
        lti.A * Matrix.blockHankelRow L N xData ⟨k, hk'⟩ +
          lti.B * Matrix.blockHankelRow L N uData ⟨k, hk'⟩ -
          Matrix.blockHankelRow L N xData ⟨k + 1, hk⟩ = 0 := by
      ext r j
      have hj := j.2
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
        blockHankelRow_apply, Matrix.zero_apply]
      have hstep := congr_fun (hxDataClean (j.1 + k) (by omega)) r
      change (lti.A *ᵥ xData (j.1 + k)) r + (lti.B *ᵥ uData (j.1 + k)) r -
        xData (j.1 + (k + 1)) r = 0
      rw [show j.1 + (k + 1) = j.1 + k + 1 by omega, hstep, Pi.add_apply]; ring
    have hmatEq :
        lti.A * (Matrix.blockHankelRow L N xHatData ⟨k, hk'⟩ -
            Matrix.blockHankelRow L N xData ⟨k, hk'⟩) -
          (Matrix.blockHankelRow L N xHatData ⟨k + 1, hk⟩ -
            Matrix.blockHankelRow L N xData ⟨k + 1, hk⟩) =
        lti.A * Matrix.blockHankelRow L N xHatData ⟨k, hk'⟩ +
          lti.B * Matrix.blockHankelRow L N uData ⟨k, hk'⟩ -
          Matrix.blockHankelRow L N xHatData ⟨k + 1, hk⟩ := by
      ext r j
      have h0 := congr_fun (congr_fun hcleanRow r) j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
        Matrix.zero_apply] at h0 ⊢
      simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
    have hvecEq :
        wTilde ⟨k + 1, hk⟩ - histVec (accDisturbance lti.A w) t (L - 2 - k) =
        (lti.A * (Matrix.blockHankelRow L N xHatData ⟨k, hk'⟩ -
            Matrix.blockHankelRow L N xData ⟨k, hk'⟩) -
          (Matrix.blockHankelRow L N xHatData ⟨k + 1, hk⟩ -
            Matrix.blockHankelRow L N xData ⟨k + 1, hk⟩)) *ᵥ α +
        lti.A *ᵥ (wTilde ⟨k, hk'⟩ - histVec (accDisturbance lti.A w) t (L - 1 - k)) := by
      dsimp [wTilde]
      rw [sub_right_comm, hDynDiff, ← huα ⟨k, hk'⟩, hmatEq,
        sub_mulVec, Matrix.add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      simp only [mulVec_sub]
      abel_nf
    have hA1 : ‖lti.A‖ ≤ ρ := by simpa using hA.norm_pow_le_one 1
    have hΔk : ‖Matrix.blockHankelRow L N xHatData ⟨k, hk'⟩ -
        Matrix.blockHankelRow L N xData ⟨k, hk'⟩‖ ≤ δ_d :=
      (blockHankelRow_sub_opNorm_le hLN xHatData xData ⟨k, hk'⟩).trans hδEq
    have hΔk1 : ‖Matrix.blockHankelRow L N xHatData ⟨k + 1, hk⟩ -
        Matrix.blockHankelRow L N xData ⟨k + 1, hk⟩‖ ≤ δ_d :=
      (blockHankelRow_sub_opNorm_le hLN xHatData xData ⟨k + 1, hk⟩).trans hδEq
    have hMatNorm :
        ‖lti.A * (Matrix.blockHankelRow L N xHatData ⟨k, hk'⟩ -
            Matrix.blockHankelRow L N xData ⟨k, hk'⟩) -
          (Matrix.blockHankelRow L N xHatData ⟨k + 1, hk⟩ -
            Matrix.blockHankelRow L N xData ⟨k + 1, hk⟩)‖ ≤ (1 + ρ) * δ_d := by
      calc _ ≤ ‖lti.A * (Matrix.blockHankelRow L N xHatData ⟨k, hk'⟩ -
              Matrix.blockHankelRow L N xData ⟨k, hk'⟩)‖ +
            ‖Matrix.blockHankelRow L N xHatData ⟨k + 1, hk⟩ -
              Matrix.blockHankelRow L N xData ⟨k + 1, hk⟩‖ := norm_sub_le _ _
        _ ≤ ‖lti.A‖ * ‖Matrix.blockHankelRow L N xHatData ⟨k, hk'⟩ -
              Matrix.blockHankelRow L N xData ⟨k, hk'⟩‖ +
            ‖Matrix.blockHankelRow L N xHatData ⟨k + 1, hk⟩ -
              Matrix.blockHankelRow L N xData ⟨k + 1, hk⟩‖ :=
            add_le_add (Matrix.l2_opNorm_mul _ _) le_rfl
        _ ≤ ρ * δ_d + δ_d := add_le_add (mul_le_mul hA1 hΔk (norm_nonneg _) hA.rho_pos.le) hΔk1
        _ = (1 + ρ) * δ_d := by ring
    rw [hvecEq]
    calc _ ≤ euclideanVecNorm ((lti.A * (Matrix.blockHankelRow L N xHatData ⟨k, hk'⟩ -
              Matrix.blockHankelRow L N xData ⟨k, hk'⟩) -
            (Matrix.blockHankelRow L N xHatData ⟨k + 1, hk⟩ -
              Matrix.blockHankelRow L N xData ⟨k + 1, hk⟩)) *ᵥ α) +
          euclideanVecNorm (lti.A *ᵥ (wTilde ⟨k, hk'⟩ -
            histVec (accDisturbance lti.A w) t (L - 1 - k))) := euclideanVecNorm_add_le _ _
      _ ≤ ((1 + ρ) * δ_d) * euclideanVecNorm α +
            ρ * euclideanVecNorm (wTilde ⟨k, hk'⟩ -
              histVec (accDisturbance lti.A w) t (L - 1 - k)) :=
          add_le_add
            ((euclideanVecNorm_mulVec_le _ _).trans
              (mul_le_mul_of_nonneg_right hMatNorm (euclideanVecNorm_nonneg _)))
            ((euclideanVecNorm_mulVec_le _ _).trans
              (mul_le_mul_of_nonneg_right hA1 (euclideanVecNorm_nonneg _)))
      _ = (1 + ρ) * euclideanVecNorm α * δ_d +
            ρ * euclideanVecNorm (wTilde ⟨k, hk'⟩ -
              histVec (accDisturbance lti.A w) t (L - 1 - k)) := by ring
  have hwTildeUnroll : ∀ (k : ℕ) (hk : k < L),
      euclideanVecNorm (wTilde ⟨k, hk⟩ - histVec (accDisturbance lti.A w) t (L - 1 - k)) ≤
        ρ ^ k * β + ((1 + ρ) / (1 - ρ)) * euclideanVecNorm α * δ_d := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [pow_zero, one_mul, Nat.sub_zero, show (⟨0, hk⟩ : Fin L) = ⟨0, hL⟩ from rfl, hwTilde0]
      have h0 := hwHistBound t (L - 1) le_rfl (by omega)
      have hnonneg : 0 ≤ ((1 + ρ) / (1 - ρ)) * euclideanVecNorm α * δ_d :=
        mul_nonneg (mul_nonneg (div_nonneg (by linarith [hA.rho_pos]) h1ρ.le)
          (euclideanVecNorm_nonneg _)) hδnn
      linarith
    | succ k ih =>
      intro hk
      have hk' : k < L := Nat.lt_of_succ_lt hk
      have hstep := (hwTildeStep k hk).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (ih hk') hA.rho_pos.le))
      have hrel :
          (1 + ρ) * euclideanVecNorm α * δ_d +
            ρ * (ρ ^ k * β + ((1 + ρ) / (1 - ρ)) * euclideanVecNorm α * δ_d) =
          ρ ^ (k + 1) * β + ((1 + ρ) / (1 - ρ)) * euclideanVecNorm α * δ_d := by
        rw [pow_succ']; field_simp [h1ρ.ne']; ring
      rw [show L - 1 - (k + 1) = L - 2 - k by omega]
      linarith
  have hrhsBound : ‖WithLp.toLp 2 rhs‖ ≤
      ((L : ℝ) ^ 2 * D + 1) * (β + ε / (1 - ρ)) + γ := by
    have hε1ρ : 0 ≤ β + ε / (1 - ρ) := add_nonneg hβnn (div_nonneg hw.1 h1ρ.le)
    have hRhsPos : 0 ≤ ((L : ℝ) ^ 2 * D + 1) * (β + ε / (1 - ρ)) + γ :=
      add_nonneg (mul_nonneg (by positivity) hε1ρ) hγnn
    have hSq : ‖WithLp.toLp 2 rhs‖ ^ 2 ≤
        (((L : ℝ) ^ 2 * D + 1) * (β + ε / (1 - ρ)) + γ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, Fintype.sum_prod_type]
      simp only [Real.norm_eq_abs, sq_abs, rhs, stackedPredictorInput_def, Sum.elim_inl,
        Sum.elim_inr, Function.uncurry_apply_pair, Pi.sub_apply]
      have hUpart : ∑ k : Fin L, ∑ j : Fin m, (uStepWindow L uSeq t k j) ^ 2 ≤
          ((L : ℝ) ^ 2 * D * (β + ε / (1 - ρ))) ^ 2 := by
        calc ∑ k : Fin L, ∑ j : Fin m, (uStepWindow L uSeq t k j) ^ 2
            = ∑ k : Fin L, euclideanVecNorm (uStepWindow L uSeq t k) ^ 2 := by
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
          _ ≤ ∑ _k : Fin L, ((L : ℝ) * D * (β + ε / (1 - ρ))) ^ 2 := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              simp only [uStepWindow_def]
              split_ifs with hk
              · have hle : euclideanVecNorm (histVec uSeq (t + 1) (L - 1 - k.1)) ≤
                    (L : ℝ) * D * (β + ε / (1 - ρ)) := by
                  by_cases hle' : L - 1 - k.1 ≤ t + 1
                  · rw [histVec_of_le _ hle']; exact ihU _ (by omega)
                  · rw [histVec_of_lt _ (Nat.not_le.mp hle'), euclideanVecNorm_zero]
                    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg L) hDpos.le) hε1ρ
                exact pow_le_pow_left₀ (euclideanVecNorm_nonneg _) hle 2
              · rw [euclideanVecNorm_zero, zero_pow (by norm_num)]
                exact sq_nonneg _
          _ = (L : ℝ) * ((L : ℝ) * D * (β + ε / (1 - ρ))) ^ 2 := by simp
          _ ≤ (L : ℝ) ^ 2 * ((L : ℝ) * D * (β + ε / (1 - ρ))) ^ 2 := by
              have h1L : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
              have hLL2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
              exact mul_le_mul_of_nonneg_right hLL2 (sq_nonneg _)
          _ = ((L : ℝ) ^ 2 * D * (β + ε / (1 - ρ))) ^ 2 := by ring
      have hXpart : ∑ r : Fin n,
          (histVec xSeq (t + 1) (L - 1) r - histVec wHatSeq t (L - 1) r) ^ 2 ≤
          (γ + (β + ε / (1 - ρ))) ^ 2 := by
        have hvecEq : ∑ r : Fin n,
            (histVec xSeq (t + 1) (L - 1) r - histVec wHatSeq t (L - 1) r) ^ 2 =
            euclideanVecNorm (histVec xSeq (t + 1) (L - 1) - histVec wHatSeq t (L - 1)) ^ 2 := by
          rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        rw [hvecEq]
        have hxL : euclideanVecNorm (histVec xSeq (t + 1) (L - 1)) ≤ γ := by
          by_cases hle' : L - 1 ≤ t + 1
          · rw [histVec_of_le _ hle']; exact ihX _ (by omega)
          · rw [histVec_of_lt _ (Nat.not_le.mp hle'), euclideanVecNorm_zero]; exact hγnn
        have hsub := (euclideanVecNorm_sub_le _ _).trans
          (add_le_add hxL (hwHatNormBound t (L - 1) le_rfl (by omega)))
        exact pow_le_pow_left₀ (euclideanVecNorm_nonneg _) hsub 2
      have ha : 0 ≤ (L : ℝ) ^ 2 * D * (β + ε / (1 - ρ)) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) hDpos.le) hε1ρ
      have hb : 0 ≤ γ + (β + ε / (1 - ρ)) := add_nonneg hγnn hε1ρ
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 rhs)]
  have hαBound : euclideanVecNorm α ≤
      stage2PinvBound h σ_min_inv * (((L : ℝ) ^ 2 * D + 1) * (β + ε / (1 - ρ)) + γ) :=
    (euclideanVecNorm_mulVec_general_le _ _).trans
      (mul_le_mul hPinvNorm hrhsBound (norm_nonneg _) hKpinv_nn)
  have hlast := hwTildeUnroll (L - 1) (Nat.sub_lt hL Nat.one_pos)
  rw [hwTildeLast, show L - 1 - (L - 1) = 0 by omega,
    histVec_of_le _ (Nat.zero_le _), Nat.sub_zero] at hlast
  have h1ρPos : 0 ≤ (1 + ρ) / (1 - ρ) := div_nonneg (by linarith [hA.rho_pos]) h1ρ.le
  have hmul : ((1 + ρ) / (1 - ρ)) * euclideanVecNorm α * δ_d ≤
      ((1 + ρ) / (1 - ρ)) *
        (stage2PinvBound h σ_min_inv *
          (((L : ℝ) ^ 2 * D + 1) * (β + ε / (1 - ρ)) + γ)) * δ_d :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hαBound h1ρPos) hδnn
  linarith

private lemma stage2_algebra_step {L : ℕ} {ρ ε normB D h σ_min_inv δ_d err : ℝ}
    (hρPos : 0 < ρ) (hρLt : ρ < 1) (hεnn : 0 ≤ ε) (hBnn : 0 ≤ normB) (hDpos : 0 < D)
    (hL2 : 2 ≤ L) (hhnn : 0 ≤ h) (hσnn : 0 ≤ σ_min_inv) (hδnn : 0 ≤ δ_d)
    (hC3 : δ_d ≤ stage2ErrorConstantC3 ρ normB D h σ_min_inv L)
    (herr : err ≤ ρ ^ (L - 1) * (stage2ErrorConstantC4 ρ ε normB D h σ_min_inv L * δ_d) +
      ((1 + ρ) / (1 - ρ)) * (stage2PinvBound h σ_min_inv *
        (((L : ℝ) ^ 2 * D + 1) *
          (stage2ErrorConstantC4 ρ ε normB D h σ_min_inv L * δ_d + ε / (1 - ρ)) +
          ((normB * (L : ℝ) * D / (1 - ρ)) *
            (stage2ErrorConstantC4 ρ ε normB D h σ_min_inv L * δ_d) +
            stage2StateBoundC5 ρ ε normB D L))) * δ_d) :
    err ≤ stage2ErrorConstantC4 ρ ε normB D h σ_min_inv L * δ_d := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρLt
  have hKpinv_nn : 0 ≤ stage2PinvBound h σ_min_inv := by dsimp [stage2PinvBound]; positivity
  set C₄ : ℝ := stage2ErrorConstantC4 ρ ε normB D h σ_min_inv L
  set C₅ : ℝ := stage2StateBoundC5 ρ ε normB D L
  set β : ℝ := C₄ * δ_d
  set γ : ℝ := (normB * (L : ℝ) * D / (1 - ρ)) * β + C₅
  have hC4nn : 0 ≤ C₄ := by dsimp [C₄, stage2ErrorConstantC4]; positivity
  have hβnn : 0 ≤ β := mul_nonneg hC4nn hδnn
  have hρPow : ρ ^ (L - 1) ≤ ρ := pow_le_of_le_one hρPos.le hρLt.le (by omega)
  have hmul1 : ρ ^ (L - 1) * β ≤ ρ * β := mul_le_mul_of_nonneg_right hρPow hβnn
  let A_β : ℝ := (1 - ρ) * ((L : ℝ) ^ 2 * D + 1) + normB * (L : ℝ) * D
  let B_ε : ℝ := (1 - ρ) * ((L : ℝ) ^ 2 * D + 2) + normB * (L : ℝ) * D
  have hAβ_nn : 0 ≤ A_β := by dsimp [A_β]; positivity
  have hExpand :
      ((1 + ρ) / (1 - ρ)) *
        (stage2PinvBound h σ_min_inv * (((L : ℝ) ^ 2 * D + 1) * (β + ε / (1 - ρ)) + γ)) * δ_d =
      (stage2PinvBound h σ_min_inv * (1 + ρ) * A_β / (1 - ρ) ^ 2) * δ_d * β +
        (stage2PinvBound h σ_min_inv * (1 + ρ) * B_ε * ε / (1 - ρ) ^ 3) * δ_d := by
    dsimp [γ, C₅, stage2StateBoundC5, A_β, B_ε]
    field_simp [h1ρ.ne']; ring
  have hDenPos : 0 < 2 * stage2PinvBound h σ_min_inv * (1 + ρ) * A_β + 1 := by positivity
  have hC3Bound : (stage2PinvBound h σ_min_inv * (1 + ρ) * A_β / (1 - ρ) ^ 2) * δ_d ≤
      (1 - ρ) / 2 := by
    have h2' : (1 - ρ) ^ 3 / (2 * stage2PinvBound h σ_min_inv * (1 + ρ) * A_β + 1) *
        (2 * stage2PinvBound h σ_min_inv * (1 + ρ) * A_β + 1) = (1 - ρ) ^ 3 :=
      div_mul_cancel₀ _ hDenPos.ne'
    have h3' : δ_d * (2 * stage2PinvBound h σ_min_inv * (1 + ρ) * A_β) ≤ (1 - ρ) ^ 3 := by
      have hC3' : δ_d ≤ (1 - ρ) ^ 3 / (2 * stage2PinvBound h σ_min_inv * (1 + ρ) * A_β + 1) :=
        hC3
      nlinarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos h1ρ) (by norm_num)]
    nlinarith
  have hTerm1 : (stage2PinvBound h σ_min_inv * (1 + ρ) * A_β / (1 - ρ) ^ 2) * δ_d * β ≤
      ((1 - ρ) / 2) * β := mul_le_mul_of_nonneg_right hC3Bound hβnn
  have hTerm2 : (stage2PinvBound h σ_min_inv * (1 + ρ) * B_ε * ε / (1 - ρ) ^ 3) * δ_d =
      ((1 - ρ) / 2) * β := by
    dsimp [β, C₄, stage2ErrorConstantC4, B_ε]
    field_simp [h1ρ.ne']
  rw [hExpand] at herr
  linarith

/-- Lemma 6 (`paper.tex:472-484`, `\label{lemma: w'-hatw'}`): during Stage 2
(`cleanTrajADACHistory`), when $2 \le L \le N$, $\delta_d \le \min(1/2, C_3)$, and
$(2\|H_{ux}\|\delta_d + \delta_d^2)\|P^{-1}\| \le 1 / 2$, the accumulated disturbance estimation
error and closed-loop state norm satisfy $\|\hat{\mathbf{w}}_t - \mathbf{w}_t\|_2 \le C_4 \delta_d$
and $\|x_t\|_2 \le \frac{\|B\| L D}{1 - \rho} C_4 \delta_d + C_5$ for all $t \in \mathbb{N}$. -/
theorem accDisturbance_est_error_and_state_bound {n m L N T : ℕ}
    {lti : LTIMatrices n m} {c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ}
    {w : ℕ → Fin n → ℝ} {ρ ε D G : ℝ}
    (hA : ExpStable lti.A 1 ρ) (hw : IsBoundedDisturbance w ε)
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
          (hankelStackedUI L N (by omega) uData xData)ᵀ)⁻¹‖ L) :
    ∀ t : ℕ,
      euclideanVecNorm
        ((cleanTrajADACHistory lti c w T L N (by omega) hM G uData xHatData (t + 1)).2.2.1 t -
          accDisturbance lti.A w t) ≤
        stage2ErrorConstantC4 ρ ε ‖lti.B‖ D
          ((N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ))
          ‖((hankelStackedUI L N (by omega) uData xData) *
            (hankelStackedUI L N (by omega) uData xData)ᵀ)⁻¹‖ L *
          euclideanVecNorm (stackTraj N xHatData - stackTraj N xData) ∧
      euclideanVecNorm
        ((cleanTrajADACHistory lti c w T L N (by omega) hM G uData xHatData t).1 t) ≤
        (‖lti.B‖ * (L : ℝ) * D / (1 - ρ)) *
          (stage2ErrorConstantC4 ρ ε ‖lti.B‖ D
            ((N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ))
            ‖((hankelStackedUI L N (by omega) uData xData) *
              (hankelStackedUI L N (by omega) uData xData)ᵀ)⁻¹‖ L *
            euclideanVecNorm (stackTraj N xHatData - stackTraj N xData)) +
          stage2StateBoundC5 ρ ε ‖lti.B‖ D L := by
  have hL : 0 < L := by omega
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hA.rho_lt_one
  set h : ℝ := (N : ℝ) + (N : ℝ) * ‖lti.B‖ / (1 - ρ)
  set σ_min_inv : ℝ := ‖((hankelStackedUI L N hL uData xData) *
    (hankelStackedUI L N hL uData xData)ᵀ)⁻¹‖
  set δ_d : ℝ := euclideanVecNorm (stackTraj N xHatData - stackTraj N xData)
  set C₄ : ℝ := stage2ErrorConstantC4 ρ ε ‖lti.B‖ D h σ_min_inv L
  set C₅ : ℝ := stage2StateBoundC5 ρ ε ‖lti.B‖ D L
  have hhnn : 0 ≤ h := by dsimp [h]; positivity
  have hσnn : 0 ≤ σ_min_inv := norm_nonneg _
  have hδnn : 0 ≤ δ_d := euclideanVecNorm_nonneg _
  have hDpos : 0 < D := hM.2.2.2.1
  have hC4nn : 0 ≤ C₄ := by
    have hε := hw.1
    have hρ0 := hA.rho_pos
    dsimp [C₄, stage2ErrorConstantC4, stage2PinvBound]
    positivity
  have hC5nn : 0 ≤ C₅ := by
    have hε := hw.1; dsimp [C₅, stage2StateBoundC5]
    have hBLD : 0 ≤ ‖lti.B‖ * (L : ℝ) * D := by positivity
    exact div_nonneg (mul_nonneg (by linarith) hε) (sq_nonneg _)
  set β : ℝ := C₄ * δ_d
  set γ : ℝ := (‖lti.B‖ * (L : ℝ) * D / (1 - ρ)) * β + C₅
  have hβnn : 0 ≤ β := mul_nonneg hC4nn hδnn
  have hγnn : 0 ≤ γ := by dsimp [γ]; positivity
  obtain ⟨hPHatUnit, hPHatInvNorm, _⟩ :=
    hankelPredictor_sub_norm_le hA hL hLN huData hxData0 hxDataClean hP hδHalf hSmall
  obtain ⟨hHuxLe, _⟩ := hankelStackedUI_opNorm_le hA hL hLN huData hxData0 hxDataClean
  have hPinvNorm :
      ‖(hankelStackedUI L N hL uData xHatData)ᵀ *
        ((hankelStackedUI L N hL uData xHatData) *
          (hankelStackedUI L N hL uData xHatData)ᵀ)⁻¹‖ ≤
        stage2PinvBound h σ_min_inv := by
    have hHuxDiff :
        ‖(hankelStackedUI L N hL uData xHatData)ᵀ -
          (hankelStackedUI L N hL uData xData)ᵀ‖ ≤ δ_d := by
      have htrans :
          (hankelStackedUI L N hL uData xHatData)ᵀ - (hankelStackedUI L N hL uData xData)ᵀ =
          (hankelStackedUI L N hL uData xHatData - hankelStackedUI L N hL uData xData)ᵀ := by
        ext r c; rfl
      rw [htrans, l2_opNorm_transpose]
      exact hankelStackedUI_sub_opNorm_le hL hLN uData xHatData xData
    have hHuxT : ‖(hankelStackedUI L N hL uData xData)ᵀ‖ ≤ h := by
      rw [l2_opNorm_transpose]; exact hHuxLe
    have hHuxHatTNorm : ‖(hankelStackedUI L N hL uData xHatData)ᵀ‖ ≤ h + 1 / 2 := by
      calc ‖(hankelStackedUI L N hL uData xHatData)ᵀ‖
          = ‖(hankelStackedUI L N hL uData xData)ᵀ +
              ((hankelStackedUI L N hL uData xHatData)ᵀ -
                (hankelStackedUI L N hL uData xData)ᵀ)‖ := by simp
        _ ≤ ‖(hankelStackedUI L N hL uData xData)ᵀ‖ +
              ‖(hankelStackedUI L N hL uData xHatData)ᵀ -
                (hankelStackedUI L N hL uData xData)ᵀ‖ := norm_add_le _ _
        _ ≤ h + δ_d := add_le_add hHuxT hHuxDiff
        _ ≤ h + 1 / 2 := by linarith
    calc _ ≤ ‖(hankelStackedUI L N hL uData xHatData)ᵀ‖ *
            ‖((hankelStackedUI L N hL uData xHatData) *
              (hankelStackedUI L N hL uData xHatData)ᵀ)⁻¹‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (h + 1 / 2) * (σ_min_inv * (1 + (2 * h + 1) * σ_min_inv)) :=
          mul_le_mul hHuxHatTNorm hPHatInvNorm (norm_nonneg _) (by positivity)
      _ = stage2PinvBound h σ_min_inv := by dsimp [stage2PinvBound]; ring
  let xSeq : ℕ → Fin n → ℝ := fun t ↦
    (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).1 t
  let uSeq : ℕ → Fin m → ℝ := fun t ↦
    (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData (t + 1)).2.1 t
  let wHatSeq : ℕ → Fin n → ℝ := fun t ↦
    (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData (t + 1)).2.2.1 t
  let MSeq : ℕ → Fin L → Matrix (Fin m) (Fin n) ℝ := fun t ↦
    (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).2.2.2
  obtain ⟨hxPref, huPref, hwPref⟩ :=
    cleanTrajADACHistory_prefix lti c w T L N hL hM G uData xHatData
  have huStep : ∀ t : ℕ, uSeq t =
      adacPolicyControl (MSeq t)
        (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).2.2.1 t := by
    intro t
    change (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData (t + 1)).2.1 t = _
    rw [cleanTrajADACHistory_succ, cleanTrajADACStep_def]
    dsimp only
    rw [Function.update_self]
  have huEq : ∀ t : ℕ, uSeq t = adacPolicyControl (MSeq t) wHatSeq t := by
    intro t
    rw [huStep t]
    simp only [adacPolicyControl_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    by_cases hle : i.1 + 1 ≤ t
    · rw [histVec_of_le _ hle, histVec_of_le _ hle]
      exact hwPref t (t - (i.1 + 1)) (by omega)
    · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
  have hxSuccEq : ∀ t : ℕ, xSeq (t + 1) = lti.A *ᵥ xSeq t + lti.B *ᵥ uSeq t + w t := by
    intro t
    change (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData (t + 1)).1 (t + 1) = _
    rw [cleanTrajADACHistory_succ, cleanTrajADACStep_def]
    dsimp only
    rw [Function.update_self, ← huStep t]
  have hwHatEq : ∀ t : ℕ,
      wHatSeq t = accNoiseAlg L N hL uData xHatData (uStepWindow L uSeq t)
        (histVec xSeq (t + 1) (L - 1)) (xSeq (t + 1)) (histVec wHatSeq t (L - 1)) := by
    intro t
    change (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData (t + 1)).2.2.1 t = _
    rw [cleanTrajADACHistory_succ, cleanTrajADACStep_def]
    dsimp only
    rw [Function.update_self]
    have hxNextEq : xSeq (t + 1) =
        lti.A *ᵥ (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).1 t +
          lti.B *ᵥ adacPolicyControl (MSeq t)
            (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).2.2.1 t + w t := by
      rw [hxSuccEq t, huStep t]
    have hwinU : uStepWindow L
        (Function.update (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).2.1 t
          (adacPolicyControl (MSeq t)
            (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).2.2.1 t)) t =
        uStepWindow L uSeq t := by
      ext k r
      have hkL := k.2
      simp only [uStepWindow_def]
      split_ifs with hk
      · by_cases hle : L - 1 - k.1 ≤ t + 1
        · rw [histVec_of_le _ hle, histVec_of_le _ hle]
          have hst : t + 1 - (L - 1 - k.1) ≤ t := by omega
          rcases Nat.lt_or_eq_of_le hst with hlt | heq
          · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
            exact congr_fun (huPref t _ hlt) r
          · rw [heq, Function.update_self, ← huStep t]
        · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
      · rfl
    have hwinX : histVec
        (Function.update (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).1 (t + 1)
          (lti.A *ᵥ (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).1 t +
            lti.B *ᵥ adacPolicyControl (MSeq t)
              (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).2.2.1 t + w t))
        (t + 1) (L - 1) = histVec xSeq (t + 1) (L - 1) := by
      by_cases hle : L - 1 ≤ t + 1
      · rw [histVec_of_le _ hle, histVec_of_le _ hle]
        have hst : t + 1 - (L - 1) ≤ t + 1 := Nat.sub_le _ _
        rcases Nat.lt_or_eq_of_le hst with hlt | heq
        · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
          exact hxPref t _ (by omega)
        · rw [heq, Function.update_self, hxNextEq]
      · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
    have hwinW : histVec
        (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).2.2.1 t (L - 1) =
        histVec wHatSeq t (L - 1) := by
      by_cases hle : L - 1 ≤ t
      · rw [histVec_of_le _ hle, histVec_of_le _ hle]
        exact hwPref t _ (by omega)
      · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
    dsimp [MSeq] at hxNextEq hwinU hwinX
    rw [hwinU, hwinX, hwinW, ← hxNextEq]
  have hMainInd : ∀ t : ℕ,
      (∀ τ < t, euclideanVecNorm (wHatSeq τ - accDisturbance lti.A w τ) ≤ β) ∧
      (∀ τ ≤ t, euclideanVecNorm (xSeq τ) ≤ γ) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun τ hτ ↦ by omega, fun τ hτ ↦ ?_⟩
      obtain rfl := Nat.le_zero.mp hτ
      simpa [xSeq, cleanTrajADACHistory_zero] using hγnn
    | succ t ih =>
      obtain ⟨ihW, ihX⟩ := ih
      have huNormBound : ∀ s ≤ t, euclideanVecNorm (uSeq s) ≤ (L : ℝ) * D * (β + ε / (1 - ρ)) := by
        intro s hs
        rw [huEq s, adacPolicyControl_def]
        have hMbound :=
          (cleanTrajADACHistory_invariants lti c w T L N hL hM G uData xHatData s).2.2.2
        have hwNorm : ∀ (k : ℕ), 1 ≤ k →
            euclideanVecNorm (histVec wHatSeq s k) ≤ β + ε / (1 - ρ) := by
          intro k hk1
          have hdiff : euclideanVecNorm
              (histVec wHatSeq s k - histVec (accDisturbance lti.A w) s k) ≤ β := by
            by_cases hk : k ≤ s
            · rw [histVec_of_le _ hk, histVec_of_le _ hk]; exact ihW (s - k) (by omega)
            · rw [histVec_of_lt _ (Nat.not_le.mp hk), histVec_of_lt _ (Nat.not_le.mp hk),
                sub_self, euclideanVecNorm_zero]; exact hβnn
          have htrue : euclideanVecNorm (histVec (accDisturbance lti.A w) s k) ≤ ε / (1 - ρ) := by
            by_cases hk : k ≤ s
            · rw [histVec_of_le _ hk]; exact euclideanVecNorm_accDisturbance_le hA hw (s - k)
            · rw [histVec_of_lt _ (Nat.not_le.mp hk), euclideanVecNorm_zero]
              exact div_nonneg hw.1 h1ρ.le
          have htri : histVec wHatSeq s k =
              (histVec wHatSeq s k - histVec (accDisturbance lti.A w) s k) +
                histVec (accDisturbance lti.A w) s k := by simp
          rw [htri]
          exact (euclideanVecNorm_add_le _ _).trans (add_le_add hdiff htrue)
        calc euclideanVecNorm (∑ i : Fin L, MSeq s i *ᵥ histVec wHatSeq s (i.1 + 1))
            ≤ ∑ i : Fin L, euclideanVecNorm (MSeq s i *ᵥ histVec wHatSeq s (i.1 + 1)) :=
              euclideanVecNorm_sum_le _ _
          _ ≤ ∑ _i : Fin L, D * (β + ε / (1 - ρ)) :=
              Finset.sum_le_sum fun i _ ↦ (euclideanVecNorm_mulVec_le _ _).trans
                (mul_le_mul (hMbound i) (hwNorm (i.1 + 1) (by omega))
                  (euclideanVecNorm_nonneg _) hDpos.le)
          _ = (L : ℝ) * D * (β + ε / (1 - ρ)) := by simp [mul_assoc]
      have hxTp1Bound : euclideanVecNorm (xSeq (t + 1)) ≤ γ := by
        rw [hxSuccEq t]
        have hA1 : ‖lti.A‖ ≤ ρ := by simpa using hA.norm_pow_le_one 1
        have h1 : euclideanVecNorm (lti.A *ᵥ xSeq t + lti.B *ᵥ uSeq t + w t) ≤
            ρ * γ + ‖lti.B‖ * ((L : ℝ) * D * (β + ε / (1 - ρ))) + ε := by
          calc euclideanVecNorm (lti.A *ᵥ xSeq t + lti.B *ᵥ uSeq t + w t)
              ≤ euclideanVecNorm (lti.A *ᵥ xSeq t + lti.B *ᵥ uSeq t) +
                  euclideanVecNorm (w t) := euclideanVecNorm_add_le _ _
            _ ≤ (euclideanVecNorm (lti.A *ᵥ xSeq t) + euclideanVecNorm (lti.B *ᵥ uSeq t)) +
                  euclideanVecNorm (w t) :=
                add_le_add (euclideanVecNorm_add_le _ _) le_rfl
            _ ≤ (‖lti.A‖ * euclideanVecNorm (xSeq t) + ‖lti.B‖ * euclideanVecNorm (uSeq t)) +
                  euclideanVecNorm (w t) :=
                add_le_add (add_le_add (euclideanVecNorm_mulVec_le _ _)
                  (euclideanVecNorm_mulVec_le _ _)) le_rfl
            _ ≤ ρ * γ + ‖lti.B‖ * ((L : ℝ) * D * (β + ε / (1 - ρ))) + ε := by
                refine add_le_add (add_le_add ?_ ?_) (hw.2 t)
                · exact mul_le_mul hA1 (ihX t le_rfl) (euclideanVecNorm_nonneg _) hA.rho_pos.le
                · exact mul_le_mul_of_nonneg_left (huNormBound t le_rfl) (norm_nonneg _)
        have hγId : ρ * γ + ‖lti.B‖ * ((L : ℝ) * D * (β + ε / (1 - ρ))) + ε = γ := by
          dsimp [γ, C₅, stage2StateBoundC5]
          field_simp [h1ρ.ne']
          ring
        linarith
      have hxAllBound : ∀ s ≤ t + 1, euclideanVecNorm (xSeq s) ≤ γ := by
        intro s hs
        rcases Nat.of_le_succ hs with hst | rfl
        · exact ihX s hst
        · exact hxTp1Bound
      have herr := stage2_one_step_disturbance_error hA hw hL2 hLN hDpos hβnn hγnn hδnn
        hxDataClean le_rfl hPHatUnit hPinvNorm rfl hxSuccEq hwHatEq t ihW hxAllBound huNormBound
      have hwHatTp1 : euclideanVecNorm (wHatSeq t - accDisturbance lti.A w t) ≤ β :=
        stage2_algebra_step hA.rho_pos hA.rho_lt_one hw.1 (norm_nonneg _) hDpos
          hL2 hhnn hσnn hδnn hC3 herr
      refine ⟨?_, hxAllBound⟩
      intro τ hτ
      rcases Nat.lt_succ_iff_lt_or_eq.mp hτ with hlt | rfl
      · exact ihW τ hlt
      · exact hwHatTp1
  intro t
  exact ⟨(hMainInd (t + 1)).1 t (Nat.lt_succ_self t), (hMainInd t).2 t le_rfl⟩

end Stage2Stability

end Papers.arxiv_2308_08138
