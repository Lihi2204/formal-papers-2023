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

public import Papers.arxiv_2308_08138.LStepRepresentation
public import Papers.arxiv_2308_08138.Stage2Stability

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fictitious-System Trajectory Expansion and Stage 2 OGD Stability Helpers

This module provides the structural building blocks for the Stage 2 regret decomposition of Liu
and Chen (`arXiv:2308.08138v1`, Section 4.3 and Appendix D):

1. **Open-loop $(L - 1)$-step predictor trajectory**: `lStepPolicyState`, unrolled geometric
   expansion `lStepPolicyState_unroll`, exact equivalence with `noisyTrajectory` on clean
   persistently exciting trajectories (`lStepPolicyState_eq_noisyTrajectory`), and agreement with
   the closed-loop Stage 2 state sequence (`cleanTrajADACHistory_state_eq_lStepPolicyState`).
2. **Geometric series and matrix-power perturbation bounds**: `geom_sum_range_le`,
   `geom_linear_sum_range_le`, `geom_succ_linear_sum_range_le`, and `matrix_pow_sub_norm_le`.
3. **OGD trajectory equivalence and `piTrajAlg` stability**: `stage2_MSeq_eq_ogdIterate`,
   `adacPolicyControl_sub_norm_le`, `piTrajAlg_sub_norm_le`,
   `piTrajAlg_sub_lStepPolicyState_norm_le`, `surrogateCost_convex_and_fderiv_le`, and
   `convexOn_sub_le_inner_fderiv`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2308_08138

open Filter Matrix Optimization Real
open scoped Matrix.Norms.L2Operator InnerProductSpace Topology

/-! ### 1. Open-Loop $(L - 1)$-Step Predictor Trajectory -/

section LStepPolicyTrajectory

/-- Prefix state table for the open-loop $(L - 1)$-step predictor trajectory. -/
def lStepPolicyPrefix {m n L : ℕ}
    (H₁ : Matrix (Fin n) (Fin (L - 1) × Fin m) ℝ)
    (H₂ : Matrix (Fin n) (Fin n) ℝ)
    (uSeq : ℕ → Fin m → ℝ) (wSeq : ℕ → Fin n → ℝ) : ℕ → ℕ → Fin n → ℝ
  | 0 => 0
  | t + 1 =>
    let zPrev := lStepPolicyPrefix H₁ H₂ uSeq wSeq t
    Function.update zPrev (t + 1)
      (H₂ *ᵥ histVec zPrev (t + 1) (L - 1) +
        H₁ *ᵥ uStepBlock L uSeq t +
        (wSeq t - H₂ *ᵥ histVec wSeq t (L - 1)))

private lemma lStepPolicyPrefix_of_le {m n L : ℕ}
    (H₁ : Matrix (Fin n) (Fin (L - 1) × Fin m) ℝ)
    (H₂ : Matrix (Fin n) (Fin n) ℝ)
    (uSeq : ℕ → Fin m → ℝ) (wSeq : ℕ → Fin n → ℝ)
    {t s : ℕ} (hst : s ≤ t) :
    lStepPolicyPrefix H₁ H₂ uSeq wSeq t s = lStepPolicyPrefix H₁ H₂ uSeq wSeq s s := by
  induction t with
  | zero => obtain rfl := Nat.le_zero.mp hst; rfl
  | succ t ih =>
    rcases Nat.lt_or_eq_of_le hst with hlt | rfl
    · simp only [lStepPolicyPrefix, Function.update_of_ne (by omega : s ≠ t + 1)]
      exact ih (by omega)
    · rfl

/-- Open-loop $(L - 1)$-step predictor trajectory $x_t(\mathbf{M} \mid H_1, H_2, \{\mathbf{w}\})$
starting at $x_0 = 0$ and evolving by
$x_{t+1} = H_2 x_{t-L+2} + H_1 \mathbf{u}_{t, L-1} + (\mathbf{w}_t - H_2 \mathbf{w}_{t-L+1})$. -/
def lStepPolicyState {m n L : ℕ}
    (H₁ : Matrix (Fin n) (Fin (L - 1) × Fin m) ℝ)
    (H₂ : Matrix (Fin n) (Fin n) ℝ)
    (uSeq : ℕ → Fin m → ℝ) (wSeq : ℕ → Fin n → ℝ) (t : ℕ) : Fin n → ℝ :=
  lStepPolicyPrefix H₁ H₂ uSeq wSeq t t

@[simp]
lemma lStepPolicyState_zero {m n L : ℕ}
    (H₁ : Matrix (Fin n) (Fin (L - 1) × Fin m) ℝ)
    (H₂ : Matrix (Fin n) (Fin n) ℝ)
    (uSeq : ℕ → Fin m → ℝ) (wSeq : ℕ → Fin n → ℝ) :
    lStepPolicyState H₁ H₂ uSeq wSeq 0 = 0 := rfl

lemma lStepPolicyState_succ {m n L : ℕ} (hL2 : 2 ≤ L)
    (H₁ : Matrix (Fin n) (Fin (L - 1) × Fin m) ℝ)
    (H₂ : Matrix (Fin n) (Fin n) ℝ)
    (uSeq : ℕ → Fin m → ℝ) (wSeq : ℕ → Fin n → ℝ) (t : ℕ) :
    lStepPolicyState H₁ H₂ uSeq wSeq (t + 1) =
      H₂ *ᵥ histVec (lStepPolicyState H₁ H₂ uSeq wSeq) (t + 1) (L - 1) +
        H₁ *ᵥ uStepBlock L uSeq t +
        (wSeq t - H₂ *ᵥ histVec wSeq t (L - 1)) := by
  simp only [lStepPolicyState, lStepPolicyPrefix, Function.update_self]
  congr 3
  by_cases hle : L - 1 ≤ t + 1
  · rw [histVec_of_le _ hle, histVec_of_le _ hle]
    exact lStepPolicyPrefix_of_le H₁ H₂ uSeq wSeq (by omega)
  · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]

/-- Unrolled $(L - 1)$-step expansion of `lStepPolicyState`. -/
theorem lStepPolicyState_unroll {m n L : ℕ} (hL2 : 2 ≤ L)
    (H₁ : Matrix (Fin n) (Fin (L - 1) × Fin m) ℝ)
    (H₂ : Matrix (Fin n) (Fin n) ℝ)
    (uSeq : ℕ → Fin m → ℝ) (wSeq : ℕ → Fin n → ℝ) (t : ℕ) :
    lStepPolicyState H₁ H₂ uSeq wSeq (t + 1) - wSeq t =
      ∑ k ∈ Finset.range ((t + 1) / (L - 1) + 1),
        (H₂ ^ k) *ᵥ (H₁ *ᵥ histBlock (uStepBlock L uSeq) t (k * (L - 1))) :=
  lStep_unroll hL2 H₁ H₂ (uStepBlock L uSeq) (lStepPolicyState H₁ H₂ uSeq wSeq) wSeq rfl
    (lStepPolicyState_succ hL2 H₁ H₂ uSeq wSeq) t

/-- On clean persistently exciting trajectory data `(uData, xData)`, `lStepPolicyState` coincides
with the true noisy LTI trajectory `noisyTrajectory lti 0 uSeq w`. -/
theorem lStepPolicyState_eq_noisyTrajectory {n m L N : ℕ}
    {lti : LTIMatrices n m} {ρ : ℝ}
    (hab : IsControllableStable lti ρ) (hL : 0 < L) (hL2 : 2 ≤ L) (hN : L + 2 * n ≤ N)
    {uData : ℕ → Fin m → ℝ} {xData : ℕ → Fin n → ℝ}
    (hclean : IsCleanLTITrajectory lti.A lti.B N uData xData)
    (hpe : IsSeqPersistentlyExciting (L + 2 * n) N uData)
    (uSeq : ℕ → Fin m → ℝ) (w : ℕ → Fin n → ℝ) (t : ℕ) :
    lStepPolicyState (predictorH1 L N hL uData xData) (predictorH2 L N hL uData xData)
      uSeq (accDisturbance lti.A w) t = noisyTrajectory lti 0 uSeq w t := by
  have hrep := (lStep_representation hab hL hL2 hN hclean hpe uSeq
    (noisyTrajectory lti 0 uSeq w) w rfl).mp (fun s ↦ noisyTrajectory_succ lti 0 uSeq w s)
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => rfl
    | succ s =>
      rw [lStepPolicyState_succ hL2, hrep s]
      congr 3
      by_cases hle : L - 1 ≤ s + 1
      · rw [histVec_of_le _ hle, histVec_of_le _ hle]
        exact ih (s + 1 - (L - 1)) (by omega)
      · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]

/-- Closed-loop Stage 2 states in `cleanTrajADACHistory` coincide with `lStepPolicyState` on
the estimated predictor blocks $(\hat{H}_1, \hat{H}_2)$ and estimated disturbances
$\hat{\mathbf{w}}$. -/
theorem cleanTrajADACHistory_state_eq_lStepPolicyState {n m L N T : ℕ}
    (lti : LTIMatrices n m) (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (w : ℕ → Fin n → ℝ) (hL2 : 2 ≤ L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (xHatData : ℕ → Fin n → ℝ) (t : ℕ) :
    (cleanTrajADACHistory lti c w T L N (by omega) hM G uData xHatData t).1 t =
      lStepPolicyState (predictorH1 L N (by omega) uData xHatData)
        (predictorH2 L N (by omega) uData xHatData)
        (fun s ↦
          (cleanTrajADACHistory lti c w T L N (by omega) hM G uData xHatData (s + 1)).2.1 s)
        (fun s ↦
          (cleanTrajADACHistory lti c w T L N (by omega) hM G uData xHatData (s + 1)).2.2.1 s)
        t := by
  have hL : 0 < L := by omega
  let xSeq : ℕ → Fin n → ℝ := fun s ↦
    (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData s).1 s
  let uSeq : ℕ → Fin m → ℝ := fun s ↦
    (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData (s + 1)).2.1 s
  let wHatSeq : ℕ → Fin n → ℝ := fun s ↦
    (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData (s + 1)).2.2.1 s
  obtain ⟨hxPref, huPref, hwPref⟩ :=
    cleanTrajADACHistory_prefix lti c w T L N hL hM G uData xHatData
  have hwHatEq : ∀ s : ℕ,
      wHatSeq s = accNoiseAlg L N hL uData xHatData (uStepWindow L uSeq s)
        (histVec xSeq (s + 1) (L - 1)) (xSeq (s + 1)) (histVec wHatSeq s (L - 1)) := by
    intro s
    change (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData (s + 1)).2.2.1 s = _
    rw [cleanTrajADACHistory_succ, cleanTrajADACStep_def]
    dsimp only
    rw [Function.update_self]
    have hxNextEq : xSeq (s + 1) =
        lti.A *ᵥ (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData s).1 s +
          lti.B *ᵥ adacPolicyControl
            (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData s).2.2.2
            (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData s).2.2.1 s + w s := by
      change (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData (s + 1)).1 (s + 1) = _
      rw [cleanTrajADACHistory_succ, cleanTrajADACStep_def]
      dsimp only
      rw [Function.update_self]
    have hwinU : uStepWindow L
        (Function.update (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData s).2.1 s
          (adacPolicyControl
            (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData s).2.2.2
            (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData s).2.2.1 s)) s =
        uStepWindow L uSeq s := by
      ext k r
      have hkL := k.2
      simp only [uStepWindow_def]
      split_ifs with hk
      · by_cases hle : L - 1 - k.1 ≤ s + 1
        · rw [histVec_of_le _ hle, histVec_of_le _ hle]
          have hst : s + 1 - (L - 1 - k.1) ≤ s := by omega
          rcases Nat.lt_or_eq_of_le hst with hlt | heq
          · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
            exact congr_fun (huPref s _ hlt) r
          · rw [heq, Function.update_self]
            change adacPolicyControl
              (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData s).2.2.2
              (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData s).2.2.1 s r =
              (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData (s + 1)).2.1 s r
            rw [cleanTrajADACHistory_succ, cleanTrajADACStep_def]
            dsimp only
            rw [Function.update_self]
        · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
      · rfl
    have hwinX : histVec
        (Function.update (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData s).1 (s + 1)
          (lti.A *ᵥ (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData s).1 s +
            lti.B *ᵥ adacPolicyControl
              (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData s).2.2.2
              (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData s).2.2.1 s + w s))
        (s + 1) (L - 1) = histVec xSeq (s + 1) (L - 1) := by
      by_cases hle : L - 1 ≤ s + 1
      · rw [histVec_of_le _ hle, histVec_of_le _ hle]
        have hst : s + 1 - (L - 1) ≤ s + 1 := Nat.sub_le _ _
        rcases Nat.lt_or_eq_of_le hst with hlt | heq
        · rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
          exact hxPref s _ (by omega)
        · rw [heq, Function.update_self, hxNextEq]
      · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
    have hwinW : histVec
        (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData s).2.2.1 s (L - 1) =
        histVec wHatSeq s (L - 1) := by
      by_cases hle : L - 1 ≤ s
      · rw [histVec_of_le _ hle, histVec_of_le _ hle]
        exact hwPref s _ (by omega)
      · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
    rw [hwinU, hwinX, hwinW, ← hxNextEq]
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero => rfl
    | succ s =>
      change xSeq (s + 1) = _
      rw [fictitious_lStep_representation hL uData xHatData uSeq xSeq wHatSeq s (hwHatEq s),
        lStepPolicyState_succ hL2]
      congr 3
      by_cases hle : L - 1 ≤ s + 1
      · rw [histVec_of_le _ hle, histVec_of_le _ hle]
        exact ih (s + 1 - (L - 1)) (by omega)
      · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]

end LStepPolicyTrajectory

/-! ### 2. Geometric Series, Matrix-Power, and Frobenius Norm Bounds -/

section GeometricAndNormHelpers

lemma geom_sum_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, r ^ k ≤ 1 / (1 - r) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  rw [geom_sum_eq (ne_of_lt hr1)]
  have hpow : 0 ≤ r ^ K := pow_nonneg hr0 K
  rw [← neg_div_neg_eq, neg_sub, neg_sub]
  exact div_le_div_of_nonneg_right (by linarith) h1r.le

lemma geom_linear_sum_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, (k : ℝ) * r ^ k ≤ r / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have h1rSq : 0 < (1 - r) ^ 2 := sq_pos_of_pos h1r
  have hId : ∀ M : ℕ,
      (1 - r) ^ 2 * ∑ k ∈ Finset.range M, (k : ℝ) * r ^ k =
        r - (M : ℝ) * r ^ M + ((M : ℝ) - 1) * r ^ (M + 1) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ']
      ring
  have hRem : -((K : ℝ) * r ^ K) + ((K : ℝ) - 1) * r ^ (K + 1) ≤ 0 := by
    have hpow : 0 ≤ r ^ K := pow_nonneg hr0 K
    have hrewrite :
        -((K : ℝ) * r ^ K) + ((K : ℝ) - 1) * r ^ (K + 1) =
          -((K : ℝ) * (1 - r) + r) * r ^ K := by
      rw [pow_succ']
      ring
    rw [hrewrite]
    have hcoeff : 0 ≤ (K : ℝ) * (1 - r) + r := by positivity
    nlinarith
  rw [le_div_iff₀ h1rSq, mul_comm, hId K]
  linarith

lemma geom_succ_linear_sum_range_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * r ^ k ≤ 1 / (1 - r) ^ 2 := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hsplit : ∑ k ∈ Finset.range K, ((k : ℝ) + 1) * r ^ k =
      (∑ k ∈ Finset.range K, (k : ℝ) * r ^ k) + ∑ k ∈ Finset.range K, r ^ k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hsplit]
  have h1 := geom_linear_sum_range_le hr0 hr1 K
  have h2 := geom_sum_range_le hr0 hr1 K
  have heq : r / (1 - r) ^ 2 + 1 / (1 - r) = 1 / (1 - r) ^ 2 := by
    field_simp [h1r.ne']
    ring
  linarith

lemma matrix_pow_sub_norm_le {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ)
    {q : ℝ} (hq : 0 ≤ q) (hA : ‖A‖ ≤ q) (hB : ‖B‖ ≤ q) (k : ℕ) :
    ‖A ^ k - B ^ k‖ ≤ (k : ℝ) * q ^ (k - 1) * ‖A - B‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hdecomp : A ^ (k + 1) - B ^ (k + 1) =
        (A - B) * A ^ k + B * (A ^ k - B ^ k) := by
      rw [pow_succ', pow_succ', sub_mul, mul_sub]
      abel
    have hAk : ‖A ^ k‖ ≤ q ^ k := by
      cases k with
      | zero => simp [Matrix.l2_opNorm_one_le]
      | succ k =>
        exact (norm_pow_le' A (Nat.succ_pos k)).trans
          (pow_le_pow_left₀ (norm_nonneg _) hA (k + 1))
    have h1 : ‖(A - B) * A ^ k‖ ≤ ‖A - B‖ * q ^ k :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hAk (norm_nonneg _))
    have h2 : ‖B * (A ^ k - B ^ k)‖ ≤ q * ((k : ℝ) * q ^ (k - 1) * ‖A - B‖) :=
      (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul hB ih (norm_nonneg _) hq)
    have hqPow : q * q ^ (k - 1) * (k : ℝ) = (k : ℝ) * q ^ k := by
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        rw [← pow_succ']
        ring
    calc ‖A ^ (k + 1) - B ^ (k + 1)‖
        = ‖(A - B) * A ^ k + B * (A ^ k - B ^ k)‖ := by rw [hdecomp]
      _ ≤ ‖(A - B) * A ^ k‖ + ‖B * (A ^ k - B ^ k)‖ := norm_add_le _ _
      _ ≤ ‖A - B‖ * q ^ k + q * ((k : ℝ) * q ^ (k - 1) * ‖A - B‖) := add_le_add h1 h2
      _ = ‖A - B‖ * q ^ k + (q * q ^ (k - 1) * (k : ℝ)) * ‖A - B‖ := by ring
      _ = ((k + 1 : ℕ) : ℝ) * q ^ (k + 1 - 1) * ‖A - B‖ := by
          rw [hqPow]
          simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          ring

lemma opNorm_apply_le_norm_controllerVecEquiv {L m n : ℕ}
    (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (i : Fin L) :
    ‖M i‖ ≤ ‖controllerVecEquiv L m n M‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
      LinearMap.toContinuousLinearMap) (M i) x‖ ^ 2 ≤
      (‖controllerVecEquiv L m n M‖ * ‖x‖) ^ 2 := by
    have hnorm : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin m) (n := Fin n)).trans
        LinearMap.toContinuousLinearMap) (M i) x‖ ^ 2 =
        ∑ r : Fin m, (∑ c : Fin n, M i r c * x.ofLp c) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Matrix.toEuclideanLin, mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
    have hrow : ∀ r : Fin m, (∑ c : Fin n, M i r c * x.ofLp c) ^ 2 ≤
        (∑ c : Fin n, (M i r c) ^ 2) * ‖x‖ ^ 2 := by
      intro r
      have hcs := abs_real_inner_le_norm (WithLp.toLp 2 fun c : Fin n ↦ M i r c) x
      have hinner : inner ℝ (WithLp.toLp 2 fun c : Fin n ↦ M i r c) x =
          ∑ c : Fin n, M i r c * x.ofLp c := by
        simp [PiLp.inner_apply, mul_comm]
      have hnormRow : ‖(WithLp.toLp 2 fun c : Fin n ↦ M i r c)‖ ^ 2 =
          ∑ c : Fin n, (M i r c) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
      rw [hinner] at hcs
      calc (∑ c : Fin n, M i r c * x.ofLp c) ^ 2
          = |∑ c : Fin n, M i r c * x.ofLp c| ^ 2 := (sq_abs _).symm
        _ ≤ (‖(WithLp.toLp 2 fun c : Fin n ↦ M i r c)‖ * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (abs_nonneg _) hcs 2
        _ = (∑ c : Fin n, (M i r c) ^ 2) * ‖x‖ ^ 2 := by rw [mul_pow, hnormRow]
    have hsum : ∑ r : Fin m, ∑ c : Fin n, (M i r c) ^ 2 ≤ ‖controllerVecEquiv L m n M‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      simp only [controllerVecEquiv_apply, Real.norm_eq_abs, sq_abs]
      calc ∑ r : Fin m, ∑ c : Fin n, (M i r c) ^ 2
          ≤ ∑ j : Fin L, ∑ r : Fin m, ∑ c : Fin n, (M j r c) ^ 2 :=
            Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun _ _ ↦
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
        _ = ∑ j : Fin L, ∑ p : Fin m × Fin n, (M j p.1 p.2) ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦
              (Fintype.sum_prod_type (fun p : Fin m × Fin n ↦ M j p.1 p.2 ^ 2)).symm
    rw [hnorm, mul_pow]
    calc ∑ r : Fin m, (∑ c : Fin n, M i r c * x.ofLp c) ^ 2
        ≤ ∑ r : Fin m, (∑ c : Fin n, (M i r c) ^ 2) * ‖x‖ ^ 2 :=
          Finset.sum_le_sum fun r _ ↦ hrow r
      _ = (∑ r : Fin m, ∑ c : Fin n, (M i r c) ^ 2) * ‖x‖ ^ 2 := (Finset.sum_mul _ _ _).symm
      _ ≤ ‖controllerVecEquiv L m n M‖ ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsum (sq_nonneg _)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

lemma norm_controllerVecEquiv_le_of_opNorm {L m n : ℕ}
    {M : Fin L → Matrix (Fin m) (Fin n) ℝ} {D : ℝ} (hD : 0 ≤ D)
    (hM : ∀ i : Fin L, ‖M i‖ ≤ D) :
    ‖controllerVecEquiv L m n M‖ ≤ Real.sqrt ((L : ℝ) * (m : ℝ) * (n : ℝ)) * D := by
  have hsq : ‖controllerVecEquiv L m n M‖ ^ 2 ≤
      (Real.sqrt ((L : ℝ) * (m : ℝ) * (n : ℝ)) * D) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, mul_pow,
      Real.sq_sqrt (by positivity)]
    simp only [controllerVecEquiv_apply, Real.norm_eq_abs, sq_abs]
    calc ∑ i : Fin L, ∑ p : Fin m × Fin n, (M i p.1 p.2) ^ 2
        ≤ ∑ _i : Fin L, ∑ _p : Fin m × Fin n, D ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun p _ ↦ ?_
          have habs : |M i p.1 p.2| ≤ D :=
            (Matrix.norm_apply_le_l2_opNorm (M i) p.1 p.2).trans (hM i)
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = (L : ℝ) * (m : ℝ) * (n : ℝ) * D ^ 2 := by
          simp [Fintype.card_prod, mul_assoc]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

lemma predictorH0_sub_norm_le {m n L N : ℕ} (hL : 0 < L)
    (uData : ℕ → Fin m → ℝ) (xHatData xData : ℕ → Fin n → ℝ) :
    ‖predictorH0 L N hL uData xHatData - predictorH0 L N hL uData xData‖ ≤
      ‖hankelPredictor L N hL uData xHatData - hankelPredictor L N hL uData xData‖ := by
  classical
  let D := hankelPredictor L N hL uData xHatData - hankelPredictor L N hL uData xData
  let D₀ := predictorH0 L N hL uData xHatData - predictorH0 L N hL uData xData
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg D) fun v ↦ ?_
  let vExt : EuclideanSpace ℝ (Fin L × Fin m ⊕ Fin n) := WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl (k, j) => if k.1 = L - 1 then v.ofLp j else 0
    | Sum.inr _ => 0
  have hmul : ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin m)).trans
      LinearMap.toContinuousLinearMap) D₀ v =
      ((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin L × Fin m ⊕ Fin n)).trans
      LinearMap.toContinuousLinearMap) D vExt := by
    ext r
    change (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin m) D₀ v).ofLp r =
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin L × Fin m ⊕ Fin n) D vExt).ofLp r
    rw [toEuclideanLin_ofLp_eq_mulVec, toEuclideanLin_ofLp_eq_mulVec]
    simp only [mulVec, dotProduct, D₀, D, Matrix.sub_apply, predictorH0_apply,
      Fintype.sum_sum_type, Fintype.sum_prod_type, vExt, mul_ite, mul_zero,
      Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single (⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L)]
    · simp
    · intro k _ hk
      have hk' : k.1 ≠ L - 1 := fun h ↦ hk (Fin.ext h)
      exact Finset.sum_eq_zero fun j _ ↦ ite_eq_right fun h ↦ absurd h hk'
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hvNorm : ‖vExt‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    simp only [vExt, Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single (⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L)]
    · simp
    · intro k _ hk
      have hk' : k.1 ≠ L - 1 := fun h ↦ hk (Fin.ext h)
      exact Finset.sum_eq_zero fun j _ ↦ by simp [hk']
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hsq : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n) (n := Fin m)).trans
      LinearMap.toContinuousLinearMap) D₀ v‖ ^ 2 ≤ (‖D‖ * ‖v‖) ^ 2 := by
    rw [hmul]
    have h1 := D.l2_opNorm_mulVec vExt
    have h2 : ‖((Matrix.toEuclideanLin (𝕜 := ℝ) (m := Fin n)
        (n := Fin L × Fin m ⊕ Fin n)).trans LinearMap.toContinuousLinearMap) D vExt‖ ^ 2 ≤
        (‖D‖ * ‖vExt‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc _ ≤ (‖D‖ * ‖vExt‖) ^ 2 := h2
      _ = ‖D‖ ^ 2 * ‖vExt‖ ^ 2 := by ring
      _ = ‖D‖ ^ 2 * ‖v‖ ^ 2 := by rw [hvNorm]
      _ = (‖D‖ * ‖v‖) ^ 2 := by ring
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end GeometricAndNormHelpers

/-! ### 3. OGD Trajectory Equivalence and Simulator Lipschitz Stability -/

section OGDTrajectoryAndSimulator

lemma fderiv_norm_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hlip : ∀ x y : E, |f x - f y| ≤ K * ‖x - y‖) (x : E) :
    ‖fderiv ℝ f x‖ ≤ K := by
  by_cases hdiff : DifferentiableAt ℝ f x
  · refine ContinuousLinearMap.opNorm_le_bound _ hK fun v ↦ ?_
    by_cases hv : v = 0
    · simp [hv]
    · have hline : HasDerivAt (fun t : ℝ ↦ x + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      have hhas : HasDerivAt (fun t : ℝ ↦ f (x + t • v)) (fderiv ℝ f x v) 0 := by
        have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
          simpa using hdiff.hasFDerivAt
        exact hf0.comp_hasDerivAt 0 hline
      have htend : Tendsto (fun t : ℝ ↦ ‖slope (fun s ↦ f (x + s • v)) 0 t‖)
          (𝓝[≠] (0 : ℝ)) (𝓝 ‖fderiv ℝ f x v‖) :=
        (hasDerivAt_iff_tendsto_slope.mp hhas).norm
      have hev : ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
          ‖slope (fun s ↦ f (x + s • v)) 0 t‖ ≤ K * ‖v‖ := by
        refine Filter.Eventually.of_forall fun t ↦ ?_
        rw [slope_def_field, div_eq_inv_mul, sub_zero, zero_smul, add_zero, Real.norm_eq_abs,
          abs_mul, abs_inv]
        have h1 : |f (x + t • v) - f x| ≤ K * (|t| * ‖v‖) := by
          simpa [norm_smul, Real.norm_eq_abs] using hlip (x + t • v) x
        have hinv : |t|⁻¹ * |t| ≤ 1 := by
          by_cases ht : t = 0
          · simp [ht]
          · rw [inv_mul_cancel₀ (abs_ne_zero.mpr ht)]
        calc |t|⁻¹ * |f (x + t • v) - f x| ≤ |t|⁻¹ * (K * (|t| * ‖v‖)) :=
              mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (abs_nonneg _))
          _ = (|t|⁻¹ * |t|) * (K * ‖v‖) := by ring
          _ ≤ 1 * (K * ‖v‖) :=
              mul_le_mul_of_nonneg_right hinv (mul_nonneg hK (norm_nonneg _))
          _ = K * ‖v‖ := one_mul _
      exact le_of_tendsto htend hev
  · rw [fderiv_zero_of_not_differentiableAt hdiff, norm_zero]
    exact hK

lemma convexOn_sub_le_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) (x y : E) :
    f x - f y ≤ -(fderiv ℝ f x (y - x)) := by
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
  have hhas : HasDerivAt (fun t : ℝ ↦ f (x + t • (y - x))) (fderiv ℝ f x (y - x)) 0 := by
    have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • (y - x)) := by
      simpa using (hdiff x).hasFDerivAt
    exact hf0.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) - f x))
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ f x (y - x))) := by
    have h0 := hasDerivAt_iff_tendsto_slope.mp hhas
    have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) - f x))
        (𝓝[≠] (0 : ℝ)) (𝓝 (fderiv ℝ f x (y - x))) := by
      convert h0 using 1
      ext t
      rw [slope_def_field, div_eq_inv_mul, sub_zero, zero_smul, add_zero]
    exact h1.mono_left (nhdsWithin_mono 0 fun t (ht : 0 < t) ↦ ne_of_gt ht)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      t⁻¹ * (f (x + t • (y - x)) - f x) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    obtain ⟨ht0, ht1⟩ := ht
    have hpt : x + t • (y - x) = (1 - t) • x + t • y := by module
    have hcv := hconv.2 (Set.mem_univ x) (Set.mem_univ y)
      (sub_nonneg.mpr ht1.le) ht0.le (sub_add_cancel 1 t)
    rw [← hpt, smul_eq_mul, smul_eq_mul] at hcv
    rw [inv_mul_le_iff₀ ht0]
    nlinarith
  have hlim := le_of_tendsto htend hev
  linarith

private lemma piTrajPrefix_of_le {m n L N : ℕ} (hL : 0 < L)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ)
    (accW : ℕ → Fin n → ℝ) (M : Fin L → Matrix (Fin m) (Fin n) ℝ)
    {t s : ℕ} (hst : s ≤ t) :
    piTrajPrefix L N hL uData xData accW M t s =
      piTrajPrefix L N hL uData xData accW M s s := by
  induction t with
  | zero => obtain rfl := Nat.le_zero.mp hst; rfl
  | succ t ih =>
    rcases Nat.of_le_succ hst with hle | rfl
    · rw [piTrajPrefix_succ]
      dsimp only
      rw [Function.update_of_ne (by omega : s ≠ t + 1)]
      exact ih hle
    · rfl

lemma piTrajAlg_succ {m n L N : ℕ} (hL2 : 2 ≤ L)
    (uData : ℕ → Fin m → ℝ) (xData : ℕ → Fin n → ℝ)
    (accW : ℕ → Fin n → ℝ) (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (τ : ℕ) :
    piTrajAlg L N (by omega) uData xData accW M (τ + 1) =
      predictorH2 L N (by omega) uData xData *ᵥ
          histVec (piTrajAlg L N (by omega) uData xData accW M) (τ + 1) (L - 1) +
        predictorH1 L N (by omega) uData xData *ᵥ uStepBlock L (adacPolicyControl M accW) τ +
        predictorH0 L N (by omega) uData xData *ᵥ adacPolicyControl M accW (τ + 1) +
        (accW τ - predictorH2 L N (by omega) uData xData *ᵥ histVec accW τ (L - 1)) := by
  have hL : 0 < L := by omega
  rw [piTrajAlg_def, piTrajPrefix_succ]
  dsimp only
  rw [Function.update_self]
  let uTilde := adacPolicyControl M accW
  let uWin : Fin L → Fin m → ℝ := fun k ↦ histVec uTilde (τ + 1) (L - 1 - k.1)
  let uWinZero : Fin L → Fin m → ℝ := fun k ↦ if k.1 + 1 < L then uWin k else 0
  have huLast : uWinZero ⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ = 0 := by
    dsimp [uWinZero]
    exact ite_eq_right fun h ↦ absurd h (by omega)
  have huSlice :
      (fun p : Fin (L - 1) × Fin m ↦
        uWinZero ⟨p.1.1, Nat.lt_of_lt_of_le p.1.2 (Nat.sub_le L 1)⟩ p.2) =
        uStepBlock L uTilde τ := by
    ext p
    have hp := p.1.2
    simp [uWinZero, uWin, uStepBlock_apply, show p.1.1 + 1 < L by omega]
  have hdiffInp :
      hankelPredictor L N hL uData xData *ᵥ
        (stackedPredictorInput uWin
          (histVec (piTrajPrefix L N hL uData xData accW M τ) (τ + 1) (L - 1))
          (histVec accW τ (L - 1)) -
        stackedPredictorInput uWinZero
          (histVec (piTrajPrefix L N hL uData xData accW M τ) (τ + 1) (L - 1))
          (histVec accW τ (L - 1))) =
      predictorH0 L N hL uData xData *ᵥ uTilde (τ + 1) := by
    ext r
    simp only [mulVec, dotProduct, stackedPredictorInput_def, Fintype.sum_sum_type,
      Fintype.sum_prod_type, predictorH0_apply]
    rw [Finset.sum_eq_single (⟨L - 1, Nat.sub_lt hL Nat.one_pos⟩ : Fin L)]
    · simp [uWinZero, uWin, show ¬ (L - 1 + 1 < L) by omega]
    · intro k _ hk
      have hk' : k.1 ≠ L - 1 := fun h ↦ hk (Fin.ext h)
      have hkLt : k.1 + 1 < L := by have := k.2; omega
      exact Finset.sum_eq_zero fun j _ ↦ by simp [uWinZero, hkLt]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ _))
  have hsplit :
      hankelPredictor L N hL uData xData *ᵥ
        stackedPredictorInput uWin
          (histVec (piTrajPrefix L N hL uData xData accW M τ) (τ + 1) (L - 1))
          (histVec accW τ (L - 1)) =
      hankelPredictor L N hL uData xData *ᵥ
        stackedPredictorInput uWinZero
          (histVec (piTrajPrefix L N hL uData xData accW M τ) (τ + 1) (L - 1))
          (histVec accW τ (L - 1)) +
      predictorH0 L N hL uData xData *ᵥ uTilde (τ + 1) := by
    have hvecEq :
        stackedPredictorInput uWin
          (histVec (piTrajPrefix L N hL uData xData accW M τ) (τ + 1) (L - 1))
          (histVec accW τ (L - 1)) =
        stackedPredictorInput uWinZero
          (histVec (piTrajPrefix L N hL uData xData accW M τ) (τ + 1) (L - 1))
          (histVec accW τ (L - 1)) +
        (stackedPredictorInput uWin
          (histVec (piTrajPrefix L N hL uData xData accW M τ) (τ + 1) (L - 1))
          (histVec accW τ (L - 1)) -
        stackedPredictorInput uWinZero
          (histVec (piTrajPrefix L N hL uData xData accW M τ) (τ + 1) (L - 1))
          (histVec accW τ (L - 1))) := (add_sub_cancel _ _).symm
    conv_lhs => rw [hvecEq]
    rw [mulVec_add, hdiffInp]
  have hdecomp := hankelPredictor_mulVec_eq L N hL uData xData uWinZero huLast
    (histVec (piTrajPrefix L N hL uData xData accW M τ) (τ + 1) (L - 1))
    (histVec accW τ (L - 1))
  rw [huSlice] at hdecomp
  have hxHist : histVec (piTrajPrefix L N hL uData xData accW M τ) (τ + 1) (L - 1) =
      histVec (piTrajAlg L N hL uData xData accW M) (τ + 1) (L - 1) := by
    by_cases hle : L - 1 ≤ τ + 1
    · rw [histVec_of_le _ hle, histVec_of_le _ hle]
      exact piTrajPrefix_of_le hL uData xData accW M (by omega)
    · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
  rw [hsplit, hdecomp, hxHist, sub_eq_add_neg]
  simp only [mulVec_add, mulVec_neg]
  abel

/-- Control difference bound $\|u_s(M_1 \mid \{\hat{\mathbf{w}}\}) -
u_s(M_2 \mid \{\hat{\mathbf{w}}\})\|_2 \le L B_w \|e(M_1) - e(M_2)\|_2$. -/
lemma adacPolicyControl_sub_norm_le {m n L : ℕ}
    {wHatSeq : ℕ → Fin n → ℝ} {Bw : ℝ} (hBw : 0 ≤ Bw)
    (hwBound : ∀ s : ℕ, euclideanVecNorm (wHatSeq s) ≤ Bw)
    (M₁ M₂ : Fin L → Matrix (Fin m) (Fin n) ℝ) (s : ℕ) :
    euclideanVecNorm (adacPolicyControl M₁ wHatSeq s - adacPolicyControl M₂ wHatSeq s) ≤
      (L : ℝ) * Bw * ‖controllerVecEquiv L m n M₁ - controllerVecEquiv L m n M₂‖ := by
  have hdiff : adacPolicyControl M₁ wHatSeq s - adacPolicyControl M₂ wHatSeq s =
      ∑ i : Fin L, (M₁ i - M₂ i) *ᵥ histVec wHatSeq s (i.1 + 1) := by
    simp only [adacPolicyControl_def, ← Finset.sum_sub_distrib, Matrix.sub_mulVec]
  rw [hdiff]
  have hwHist : ∀ i : Fin L, euclideanVecNorm (histVec wHatSeq s (i.1 + 1)) ≤ Bw := by
    intro i
    by_cases hle : i.1 + 1 ≤ s
    · rw [histVec_of_le _ hle]; exact hwBound _
    · rw [histVec_of_lt _ (Nat.not_le.mp hle), euclideanVecNorm_zero]; exact hBw
  calc euclideanVecNorm (∑ i : Fin L, (M₁ i - M₂ i) *ᵥ histVec wHatSeq s (i.1 + 1))
      ≤ ∑ i : Fin L, euclideanVecNorm ((M₁ i - M₂ i) *ᵥ histVec wHatSeq s (i.1 + 1)) :=
        euclideanVecNorm_sum_le _ _
    _ ≤ ∑ _i : Fin L, ‖controllerVecEquiv L m n M₁ - controllerVecEquiv L m n M₂‖ * Bw := by
        refine Finset.sum_le_sum fun i _ ↦ (euclideanVecNorm_mulVec_le _ _).trans ?_
        have hMi : ‖M₁ i - M₂ i‖ ≤ ‖controllerVecEquiv L m n M₁ - controllerVecEquiv L m n M₂‖ := by
          have heq : (M₁ - M₂) i = M₁ i - M₂ i := rfl
          rw [← heq, ← map_sub]
          exact opNorm_apply_le_norm_controllerVecEquiv (M₁ - M₂) i
        exact mul_le_mul hMi (hwHist i) (euclideanVecNorm_nonneg _) (norm_nonneg _)
    _ = (L : ℝ) * Bw * ‖controllerVecEquiv L m n M₁ - controllerVecEquiv L m n M₂‖ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- Simulator Lipschitz bound for `piTrajAlg` with respect to controller parameters. -/
lemma piTrajAlg_sub_norm_le {m n L N : ℕ} (hL2 : 2 ≤ L)
    (uData : ℕ → Fin m → ℝ) (xHatData : ℕ → Fin n → ℝ)
    {wHatSeq : ℕ → Fin n → ℝ} {Bw r : ℝ} (hBw : 0 ≤ Bw) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hwBound : ∀ s : ℕ, euclideanVecNorm (wHatSeq s) ≤ Bw)
    (hH2 : ‖predictorH2 L N (by omega) uData xHatData‖ ≤ r)
    (M₁ M₂ : Fin L → Matrix (Fin m) (Fin n) ℝ) (t : ℕ) :
    euclideanVecNorm
        (piTrajAlg L N (by omega) uData xHatData wHatSeq M₁ t -
          piTrajAlg L N (by omega) uData xHatData wHatSeq M₂ t) ≤
      ((‖predictorH1 L N (by omega) uData xHatData‖ + ‖predictorH0 L N (by omega) uData xHatData‖) *
        (L : ℝ) ^ 2 * Bw / (1 - r)) *
        ‖controllerVecEquiv L m n M₁ - controllerVecEquiv L m n M₂‖ := by
  have hL : 0 < L := by omega
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  set Δv := ‖controllerVecEquiv L m n M₁ - controllerVecEquiv L m n M₂‖
  set BH1 := ‖predictorH1 L N hL uData xHatData‖
  set BH0 := ‖predictorH0 L N hL uData xHatData‖
  set K := (BH1 + BH0) * (L : ℝ) ^ 2 * Bw
  have hKnn : 0 ≤ K := by positivity
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      simp only [piTrajAlg_zero, sub_self, euclideanVecNorm_zero]
      positivity
    | succ τ =>
      rw [piTrajAlg_succ hL2, piTrajAlg_succ hL2]
      let d := fun s ↦ piTrajAlg L N hL uData xHatData wHatSeq M₁ s -
        piTrajAlg L N hL uData xHatData wHatSeq M₂ s
      let du := fun s ↦ adacPolicyControl M₁ wHatSeq s - adacPolicyControl M₂ wHatSeq s
      have hdecomp :
          (predictorH2 L N hL uData xHatData *ᵥ
              histVec (piTrajAlg L N hL uData xHatData wHatSeq M₁) (τ + 1) (L - 1) +
            predictorH1 L N hL uData xHatData *ᵥ uStepBlock L (adacPolicyControl M₁ wHatSeq) τ +
            predictorH0 L N hL uData xHatData *ᵥ adacPolicyControl M₁ wHatSeq (τ + 1) +
            (wHatSeq τ - predictorH2 L N hL uData xHatData *ᵥ histVec wHatSeq τ (L - 1))) -
          (predictorH2 L N hL uData xHatData *ᵥ
              histVec (piTrajAlg L N hL uData xHatData wHatSeq M₂) (τ + 1) (L - 1) +
            predictorH1 L N hL uData xHatData *ᵥ uStepBlock L (adacPolicyControl M₂ wHatSeq) τ +
            predictorH0 L N hL uData xHatData *ᵥ adacPolicyControl M₂ wHatSeq (τ + 1) +
            (wHatSeq τ - predictorH2 L N hL uData xHatData *ᵥ histVec wHatSeq τ (L - 1))) =
          predictorH2 L N hL uData xHatData *ᵥ histVec d (τ + 1) (L - 1) +
            predictorH1 L N hL uData xHatData *ᵥ uStepBlock L du τ +
            predictorH0 L N hL uData xHatData *ᵥ du (τ + 1) := by
        have hhist : histVec (piTrajAlg L N hL uData xHatData wHatSeq M₁) (τ + 1) (L - 1) -
            histVec (piTrajAlg L N hL uData xHatData wHatSeq M₂) (τ + 1) (L - 1) =
            histVec d (τ + 1) (L - 1) := by
          by_cases hle : L - 1 ≤ τ + 1
          · rw [histVec_of_le _ hle, histVec_of_le _ hle, histVec_of_le _ hle]
          · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle),
              histVec_of_lt _ (Nat.not_le.mp hle), sub_self]
        have hublk : uStepBlock L (adacPolicyControl M₁ wHatSeq) τ -
            uStepBlock L (adacPolicyControl M₂ wHatSeq) τ = uStepBlock L du τ := by
          ext p
          by_cases hle' : L - 1 - p.1.1 ≤ τ + 1
          · simp [uStepBlock_apply, du, hle']
          · simp [uStepBlock_apply, histVec_of_lt _ (Nat.not_le.mp hle')]
        rw [← hhist, ← hublk, mulVec_sub, mulVec_sub, mulVec_sub]
        abel
      rw [hdecomp]
      have hdHist : euclideanVecNorm (histVec d (τ + 1) (L - 1)) ≤ (K / (1 - r)) * Δv := by
        by_cases hle : L - 1 ≤ τ + 1
        · rw [histVec_of_le _ hle]
          exact ih (τ + 1 - (L - 1)) (by omega)
        · rw [histVec_of_lt _ (Nat.not_le.mp hle), euclideanVecNorm_zero]; positivity
      have hublkNorm : ‖WithLp.toLp 2 (uStepBlock L du τ)‖ ≤ (L : ℝ) ^ 2 * Bw * Δv := by
        have hsq : ‖WithLp.toLp 2 (uStepBlock L du τ)‖ ^ 2 ≤ ((L : ℝ) ^ 2 * Bw * Δv) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
          simp only [Real.norm_eq_abs, sq_abs]
          calc ∑ p : Fin (L - 1), ∑ j : Fin m, (uStepBlock L du τ (p, j)) ^ 2
              = ∑ p : Fin (L - 1), euclideanVecNorm (histVec du (τ + 1) (L - 1 - p.1)) ^ 2 := by
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                rw [euclideanVecNorm_def, EuclideanSpace.norm_sq_eq]
                simp [Real.norm_eq_abs, sq_abs]
            _ ≤ ∑ _p : Fin (L - 1), ((L : ℝ) * Bw * Δv) ^ 2 := by
                refine Finset.sum_le_sum fun p _ ↦ ?_
                have hle1 : euclideanVecNorm (histVec du (τ + 1) (L - 1 - p.1)) ≤
                    (L : ℝ) * Bw * Δv := by
                  by_cases hle' : L - 1 - p.1 ≤ τ + 1
                  · rw [histVec_of_le _ hle']
                    exact adacPolicyControl_sub_norm_le hBw hwBound M₁ M₂ _
                  · rw [histVec_of_lt _ (Nat.not_le.mp hle'), euclideanVecNorm_zero]; positivity
                exact pow_le_pow_left₀ (euclideanVecNorm_nonneg _) hle1 2
            _ = ((L - 1 : ℕ) : ℝ) * ((L : ℝ) * Bw * Δv) ^ 2 := by simp
            _ ≤ (L : ℝ) ^ 2 * ((L : ℝ) * Bw * Δv) ^ 2 := by
                have h1 : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
                have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
                have h2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
                exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg _)
            _ = ((L : ℝ) ^ 2 * Bw * Δv) ^ 2 := by ring
        exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
      have hduNorm : euclideanVecNorm (du (τ + 1)) ≤ (L : ℝ) ^ 2 * Bw * Δv := by
        have h1 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by
          have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
          nlinarith
        calc euclideanVecNorm (du (τ + 1)) ≤ (L : ℝ) * Bw * Δv :=
              adacPolicyControl_sub_norm_le hBw hwBound M₁ M₂ (τ + 1)
          _ ≤ (L : ℝ) ^ 2 * Bw * Δv :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h1 hBw) (norm_nonneg _)
      have hstep : euclideanVecNorm
          (predictorH2 L N hL uData xHatData *ᵥ histVec d (τ + 1) (L - 1) +
            predictorH1 L N hL uData xHatData *ᵥ uStepBlock L du τ +
            predictorH0 L N hL uData xHatData *ᵥ du (τ + 1)) ≤
          r * ((K / (1 - r)) * Δv) + K * Δv := by
        calc _ ≤ euclideanVecNorm (predictorH2 L N hL uData xHatData *ᵥ histVec d (τ + 1) (L - 1) +
                  predictorH1 L N hL uData xHatData *ᵥ uStepBlock L du τ) +
                euclideanVecNorm (predictorH0 L N hL uData xHatData *ᵥ du (τ + 1)) :=
              euclideanVecNorm_add_le _ _
          _ ≤ (euclideanVecNorm (predictorH2 L N hL uData xHatData *ᵥ histVec d (τ + 1) (L - 1)) +
                euclideanVecNorm (predictorH1 L N hL uData xHatData *ᵥ uStepBlock L du τ)) +
                euclideanVecNorm (predictorH0 L N hL uData xHatData *ᵥ du (τ + 1)) :=
              add_le_add (euclideanVecNorm_add_le _ _) le_rfl
          _ ≤ (‖predictorH2 L N hL uData xHatData‖ * euclideanVecNorm (histVec d (τ + 1) (L - 1)) +
                BH1 * ‖WithLp.toLp 2 (uStepBlock L du τ)‖) +
                BH0 * euclideanVecNorm (du (τ + 1)) :=
              add_le_add
                (add_le_add (euclideanVecNorm_mulVec_le _ _)
                  ((predictorH1 L N hL uData xHatData).l2_opNorm_mulVec
                    (WithLp.toLp 2 (uStepBlock L du τ))))
                (euclideanVecNorm_mulVec_le _ _)
          _ ≤ (r * ((K / (1 - r)) * Δv) + BH1 * ((L : ℝ) ^ 2 * Bw * Δv)) +
                BH0 * ((L : ℝ) ^ 2 * Bw * Δv) :=
              add_le_add (add_le_add
                (mul_le_mul hH2 hdHist (euclideanVecNorm_nonneg _) hr0)
                (mul_le_mul_of_nonneg_left hublkNorm (norm_nonneg _)))
                (mul_le_mul_of_nonneg_left hduNorm (norm_nonneg _))
          _ = r * ((K / (1 - r)) * Δv) + K * Δv := by dsimp [K]; ring
      have halg : r * ((K / (1 - r)) * Δv) + K * Δv = (K / (1 - r)) * Δv := by
        field_simp [h1r.ne']; ring
      linarith

/-- Simulator vs. `(Ĥ₁, Ĥ₂)` trajectory discrepancy induced by `Ĥ₀` (`‖Ĥ₀‖ ≤ C_H δ_d`). -/
lemma piTrajAlg_sub_lStepPolicyState_norm_le {m n L N : ℕ} (hL2 : 2 ≤ L)
    (uData : ℕ → Fin m → ℝ) (xHatData : ℕ → Fin n → ℝ)
    {wHatSeq : ℕ → Fin n → ℝ} {Bw D C_H δ_d r : ℝ}
    (hBw : 0 ≤ Bw) (hD : 0 ≤ D) (hCH : 0 ≤ C_H) (hδ : 0 ≤ δ_d) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hwBound : ∀ s : ℕ, euclideanVecNorm (wHatSeq s) ≤ Bw)
    (hH2 : ‖predictorH2 L N (by omega) uData xHatData‖ ≤ r)
    (hH0 : ‖predictorH0 L N (by omega) uData xHatData‖ ≤ C_H * δ_d)
    {M : Fin L → Matrix (Fin m) (Fin n) ℝ} (hM : ∀ i : Fin L, ‖M i‖ ≤ D) (t : ℕ) :
    euclideanVecNorm
        (piTrajAlg L N (by omega) uData xHatData wHatSeq M t -
          lStepPolicyState (predictorH1 L N (by omega) uData xHatData)
            (predictorH2 L N (by omega) uData xHatData)
            (adacPolicyControl M wHatSeq) wHatSeq t) ≤
      (C_H * (L : ℝ) * D * Bw / (1 - r)) * δ_d := by
  have hL : 0 < L := by omega
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  set K := C_H * (L : ℝ) * D * Bw
  have hKnn : 0 ≤ K := by positivity
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    cases t with
    | zero =>
      simp only [piTrajAlg_zero, lStepPolicyState_zero, sub_self, euclideanVecNorm_zero]
      positivity
    | succ τ =>
      rw [piTrajAlg_succ hL2, lStepPolicyState_succ hL2]
      let e := fun s ↦ piTrajAlg L N hL uData xHatData wHatSeq M s -
        lStepPolicyState (predictorH1 L N hL uData xHatData)
          (predictorH2 L N hL uData xHatData)
          (adacPolicyControl M wHatSeq) wHatSeq s
      have hdecomp :
          (predictorH2 L N hL uData xHatData *ᵥ
              histVec (piTrajAlg L N hL uData xHatData wHatSeq M) (τ + 1) (L - 1) +
            predictorH1 L N hL uData xHatData *ᵥ uStepBlock L (adacPolicyControl M wHatSeq) τ +
            predictorH0 L N hL uData xHatData *ᵥ adacPolicyControl M wHatSeq (τ + 1) +
            (wHatSeq τ - predictorH2 L N hL uData xHatData *ᵥ histVec wHatSeq τ (L - 1))) -
          (predictorH2 L N hL uData xHatData *ᵥ
              histVec (lStepPolicyState (predictorH1 L N hL uData xHatData)
                (predictorH2 L N hL uData xHatData)
                (adacPolicyControl M wHatSeq) wHatSeq) (τ + 1) (L - 1) +
            predictorH1 L N hL uData xHatData *ᵥ uStepBlock L (adacPolicyControl M wHatSeq) τ +
            (wHatSeq τ - predictorH2 L N hL uData xHatData *ᵥ histVec wHatSeq τ (L - 1))) =
          predictorH2 L N hL uData xHatData *ᵥ histVec e (τ + 1) (L - 1) +
            predictorH0 L N hL uData xHatData *ᵥ adacPolicyControl M wHatSeq (τ + 1) := by
        have hhist : histVec (piTrajAlg L N hL uData xHatData wHatSeq M) (τ + 1) (L - 1) -
            histVec (lStepPolicyState (predictorH1 L N hL uData xHatData)
              (predictorH2 L N hL uData xHatData)
              (adacPolicyControl M wHatSeq) wHatSeq) (τ + 1) (L - 1) =
            histVec e (τ + 1) (L - 1) := by
          by_cases hle : L - 1 ≤ τ + 1
          · rw [histVec_of_le _ hle, histVec_of_le _ hle, histVec_of_le _ hle]
          · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle),
              histVec_of_lt _ (Nat.not_le.mp hle), sub_self]
        rw [← hhist, mulVec_sub]
        abel
      rw [hdecomp]
      have heHist : euclideanVecNorm (histVec e (τ + 1) (L - 1)) ≤ (K / (1 - r)) * δ_d := by
        by_cases hle : L - 1 ≤ τ + 1
        · rw [histVec_of_le _ hle]
          exact ih (τ + 1 - (L - 1)) (by omega)
        · rw [histVec_of_lt _ (Nat.not_le.mp hle), euclideanVecNorm_zero]; positivity
      have huNorm : euclideanVecNorm (adacPolicyControl M wHatSeq (τ + 1)) ≤
          (L : ℝ) * D * Bw := by
        rw [adacPolicyControl_def]
        calc euclideanVecNorm (∑ i : Fin L, M i *ᵥ histVec wHatSeq (τ + 1) (i.1 + 1))
            ≤ ∑ i : Fin L, euclideanVecNorm (M i *ᵥ histVec wHatSeq (τ + 1) (i.1 + 1)) :=
              euclideanVecNorm_sum_le _ _
          _ ≤ ∑ _i : Fin L, D * Bw := by
              refine Finset.sum_le_sum fun i _ ↦ (euclideanVecNorm_mulVec_le _ _).trans ?_
              have hwi : euclideanVecNorm (histVec wHatSeq (τ + 1) (i.1 + 1)) ≤ Bw := by
                by_cases hle' : i.1 + 1 ≤ τ + 1
                · rw [histVec_of_le _ hle']; exact hwBound _
                · rw [histVec_of_lt _ (Nat.not_le.mp hle'), euclideanVecNorm_zero]; exact hBw
              exact mul_le_mul (hM i) hwi (euclideanVecNorm_nonneg _) hD
          _ = (L : ℝ) * D * Bw := by simp [mul_assoc]
      have hstep : euclideanVecNorm
          (predictorH2 L N hL uData xHatData *ᵥ histVec e (τ + 1) (L - 1) +
            predictorH0 L N hL uData xHatData *ᵥ adacPolicyControl M wHatSeq (τ + 1)) ≤
          r * ((K / (1 - r)) * δ_d) + K * δ_d := by
        calc _ ≤ euclideanVecNorm (predictorH2 L N hL uData xHatData *ᵥ histVec e (τ + 1) (L - 1)) +
                euclideanVecNorm
                  (predictorH0 L N hL uData xHatData *ᵥ adacPolicyControl M wHatSeq (τ + 1)) :=
              euclideanVecNorm_add_le _ _
          _ ≤ ‖predictorH2 L N hL uData xHatData‖ * euclideanVecNorm (histVec e (τ + 1) (L - 1)) +
                ‖predictorH0 L N hL uData xHatData‖ *
                  euclideanVecNorm (adacPolicyControl M wHatSeq (τ + 1)) :=
              add_le_add (euclideanVecNorm_mulVec_le _ _) (euclideanVecNorm_mulVec_le _ _)
          _ ≤ r * ((K / (1 - r)) * δ_d) + (C_H * δ_d) * ((L : ℝ) * D * Bw) :=
              add_le_add (mul_le_mul hH2 heHist (euclideanVecNorm_nonneg _) hr0)
                (mul_le_mul hH0 huNorm (euclideanVecNorm_nonneg _) (mul_nonneg hCH hδ))
          _ = r * ((K / (1 - r)) * δ_d) + K * δ_d := by dsimp [K]; ring
      have halg : r * ((K / (1 - r)) * δ_d) + K * δ_d = (K / (1 - r)) * δ_d := by
        field_simp [h1r.ne']; ring
      linarith

/-- Convexity, differentiability, and gradient norm bound for the Stage 2 surrogate OGD losses
$\tilde{f}_t(v) = c_t(u_t(e^{-1}(v) \mid \{\hat{\mathbf{w}}\}),\,
\tilde{x}_t(e^{-1}(v) \mid \{\hat{\mathbf{w}}\}))$. -/
lemma surrogateCost_convex_and_fderiv_le {m n L N : ℕ} (hL2 : 2 ≤ L)
    {c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ} {G : ℝ}
    (hc : IsAdversarialConvexCost c G)
    (uData : ℕ → Fin m → ℝ) (xHatData : ℕ → Fin n → ℝ)
    {wHatSeq : ℕ → Fin n → ℝ} {Bw r : ℝ} (hBw : 0 ≤ Bw) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hwBound : ∀ s : ℕ, euclideanVecNorm (wHatSeq s) ≤ Bw)
    (hH2 : ‖predictorH2 L N (by omega) uData xHatData‖ ≤ r) (t : ℕ) :
    let hL : 0 < L := by omega
    let e := controllerVecEquiv L m n
    let f : EuclideanSpace ℝ (Fin L × Fin m × Fin n) → ℝ := fun v ↦
      c t (adacPolicyControl (e.symm v) wHatSeq t)
        (piTrajAlg L N hL uData xHatData wHatSeq (e.symm v) t)
    ConvexOn ℝ Set.univ f ∧ Differentiable ℝ f ∧
      ∀ v : EuclideanSpace ℝ (Fin L × Fin m × Fin n),
        ‖fderiv ℝ f v‖ ≤
          G * ((L : ℝ) * Bw +
            (‖predictorH1 L N hL uData xHatData‖ + ‖predictorH0 L N hL uData xHatData‖) *
              (L : ℝ) ^ 2 * Bw / (1 - r)) := by
  intro hL e f
  let uMap : EuclideanSpace ℝ (Fin L × Fin m × Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    { toFun := fun v ↦ WithLp.toLp 2 (adacPolicyControl (e.symm v) wHatSeq t)
      map_add' := fun v₁ v₂ ↦ by
        ext j
        simp [adacPolicyControl_def, map_add, Matrix.add_mulVec, Finset.sum_add_distrib]
      map_smul' := fun a v ↦ by
        ext j
        simp [adacPolicyControl_def, map_smul, Matrix.smul_mulVec, Finset.smul_sum] }
  have hxAff : ∀ (s : ℕ) (v₁ v₂ : EuclideanSpace ℝ (Fin L × Fin m × Fin n)) (a b : ℝ),
      a + b = 1 →
      piTrajAlg L N hL uData xHatData wHatSeq (e.symm (a • v₁ + b • v₂)) s =
        a • piTrajAlg L N hL uData xHatData wHatSeq (e.symm v₁) s +
          b • piTrajAlg L N hL uData xHatData wHatSeq (e.symm v₂) s := by
    intro s v₁ v₂ a b hab
    induction s using Nat.strong_induction_on with
    | ind s ih =>
      cases s with
      | zero => simp [piTrajAlg_zero]
      | succ τ =>
        rw [piTrajAlg_succ hL2, piTrajAlg_succ hL2, piTrajAlg_succ hL2]
        have huLin : ∀ k : ℕ,
            adacPolicyControl (e.symm (a • v₁ + b • v₂)) wHatSeq k =
              a • adacPolicyControl (e.symm v₁) wHatSeq k +
                b • adacPolicyControl (e.symm v₂) wHatSeq k := by
          intro k
          ext j
          simp [adacPolicyControl_def, map_add, map_smul, Matrix.add_mulVec,
            Matrix.smul_mulVec, Finset.sum_add_distrib, Finset.mul_sum]
        have hublkLin : uStepBlock L (adacPolicyControl (e.symm (a • v₁ + b • v₂)) wHatSeq) τ =
            a • uStepBlock L (adacPolicyControl (e.symm v₁) wHatSeq) τ +
              b • uStepBlock L (adacPolicyControl (e.symm v₂) wHatSeq) τ := by
          ext p
          simp only [uStepBlock_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          by_cases hle : L - 1 - p.1.1 ≤ τ + 1
          · rw [histVec_of_le _ hle, histVec_of_le _ hle, histVec_of_le _ hle]
            exact congr_fun (huLin _) p.2
          · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle),
              histVec_of_lt _ (Nat.not_le.mp hle)]
            simp
        have hxHistLin :
            histVec (piTrajAlg L N hL uData xHatData wHatSeq (e.symm (a • v₁ + b • v₂)))
              (τ + 1) (L - 1) =
              a • histVec (piTrajAlg L N hL uData xHatData wHatSeq (e.symm v₁))
                (τ + 1) (L - 1) +
                b • histVec (piTrajAlg L N hL uData xHatData wHatSeq (e.symm v₂))
                  (τ + 1) (L - 1) := by
          by_cases hle : L - 1 ≤ τ + 1
          · rw [histVec_of_le _ hle, histVec_of_le _ hle, histVec_of_le _ hle]
            exact ih (τ + 1 - (L - 1)) (by omega)
          · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle),
              histVec_of_lt _ (Nat.not_le.mp hle)]
            simp
        rw [hxHistLin, hublkLin, huLin (τ + 1), mulVec_add, mulVec_smul, mulVec_smul,
          mulVec_add, mulVec_smul, mulVec_smul, mulVec_add, mulVec_smul, mulVec_smul]
        ext r
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        linear_combination ((predictorH2 L N hL uData xHatData *ᵥ
          histVec wHatSeq τ (L - 1)) r - wHatSeq τ r) * hab
  let xLin : EuclideanSpace ℝ (Fin L × Fin m × Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun v ↦ WithLp.toLp 2 (piTrajAlg L N hL uData xHatData wHatSeq (e.symm v) t -
        piTrajAlg L N hL uData xHatData wHatSeq (e.symm 0) t)
      map_add' := fun v₁ v₂ ↦ by
        have h2 : v₁ + v₂ = (1 / 2 : ℝ) • ((2 : ℝ) • v₁) + (1 / 2 : ℝ) • ((2 : ℝ) • v₂) := by
          module
        have h1 := hxAff t ((2 : ℝ) • v₁) ((2 : ℝ) • v₂) (1 / 2) (1 / 2) (by norm_num)
        have h0a := hxAff t ((2 : ℝ) • v₁) 0 (1 / 2) (1 / 2) (by norm_num)
        have h0b := hxAff t ((2 : ℝ) • v₂) 0 (1 / 2) (1 / 2) (by norm_num)
        have hv1 : (1 / 2 : ℝ) • ((2 : ℝ) • v₁) + (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ _) = v₁ := by
          module
        have hv2 : (1 / 2 : ℝ) • ((2 : ℝ) • v₂) + (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ _) = v₂ := by
          module
        rw [hv1] at h0a
        rw [hv2] at h0b
        rw [h2, h1, h0a, h0b]
        ext r
        simp only [WithLp.ofLp_add, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun a v ↦ by
        have h1 : a • v = a • v + (1 - a) • (0 : EuclideanSpace ℝ (Fin L × Fin m × Fin n)) := by
          simp
        rw [h1, hxAff t v 0 a (1 - a) (by ring)]
        ext r
        simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
          smul_eq_mul]
        ring }
  let x₀ : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 (piTrajAlg L N hL uData xHatData wHatSeq (e.symm 0) t)
  let jointLin : EuclideanSpace ℝ (Fin L × Fin m × Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
    { toFun := fun v ↦ WithLp.toLp 2 (Sum.elim (uMap v).ofLp (xLin v).ofLp)
      map_add' := fun v₁ v₂ ↦ by
        ext idx
        rcases idx with j | i <;> simp [uMap.map_add, xLin.map_add]
      map_smul' := fun a v ↦ by
        ext idx
        rcases idx with j | i <;> simp [uMap.map_smul, xLin.map_smul] }
  let z₀ : EuclideanSpace ℝ (Fin m ⊕ Fin n) :=
    WithLp.toLp 2 (Sum.elim (0 : Fin m → ℝ) x₀.ofLp)
  have hjointEq : ∀ v : EuclideanSpace ℝ (Fin L × Fin m × Fin n),
      jointLin v + z₀ =
        WithLp.toLp 2 (Sum.elim
          (adacPolicyControl (e.symm v) wHatSeq t)
          (piTrajAlg L N hL uData xHatData wHatSeq (e.symm v) t)) := by
    intro v
    ext idx
    rcases idx with j | i
    · simp [jointLin, z₀, uMap]
    · simp [jointLin, z₀, xLin, x₀]
  have hGpos : 0 < G := hc.1
  obtain ⟨hconvC, hdiffC, _⟩ := hc.2.2 t
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
    have hpt :
        WithLp.toLp 2 (Sum.elim
          (adacPolicyControl (e.symm (a • v₁ + b • v₂)) wHatSeq t)
          (piTrajAlg L N hL uData xHatData wHatSeq (e.symm (a • v₁ + b • v₂)) t)) =
        a • WithLp.toLp 2 (Sum.elim
          (adacPolicyControl (e.symm v₁) wHatSeq t)
          (piTrajAlg L N hL uData xHatData wHatSeq (e.symm v₁) t)) +
        b • WithLp.toLp 2 (Sum.elim
          (adacPolicyControl (e.symm v₂) wHatSeq t)
          (piTrajAlg L N hL uData xHatData wHatSeq (e.symm v₂) t)) := by
      rw [← hjointEq, ← hjointEq, ← hjointEq, jointLin.map_add, jointLin.map_smul,
        jointLin.map_smul]
      have hsum1 : a + b = (1 : ℝ) := hab
      have hz0 : a • z₀ + b • z₀ = z₀ := by
        rw [← add_smul, hsum1, one_smul]
      calc (a • jointLin v₁ + b • jointLin v₂) + z₀
          = (a • jointLin v₁ + b • jointLin v₂) + (a • z₀ + b • z₀) := by rw [hz0]
        _ = a • (jointLin v₁ + z₀) + b • (jointLin v₂ + z₀) := by module
    have hcv := hconvC.2
      (x := WithLp.toLp 2 (Sum.elim
        (adacPolicyControl (e.symm v₁) wHatSeq t)
        (piTrajAlg L N hL uData xHatData wHatSeq (e.symm v₁) t)))
      (Set.mem_univ _)
      (y := WithLp.toLp 2 (Sum.elim
        (adacPolicyControl (e.symm v₂) wHatSeq t)
        (piTrajAlg L N hL uData xHatData wHatSeq (e.symm v₂) t)))
      (Set.mem_univ _) ha hb hab
    change (fun z : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦
        c t (fun j ↦ z.ofLp (Sum.inl j)) (fun i ↦ z.ofLp (Sum.inr i)))
      (WithLp.toLp 2 (Sum.elim
        (adacPolicyControl (e.symm (a • v₁ + b • v₂)) wHatSeq t)
        (piTrajAlg L N hL uData xHatData wHatSeq (e.symm (a • v₁ + b • v₂)) t))) ≤ _
    rw [hpt]
    exact hcv
  · have hfeq : f = (fun z : EuclideanSpace ℝ (Fin m ⊕ Fin n) ↦
        c t (fun j ↦ z.ofLp (Sum.inl j)) (fun i ↦ z.ofLp (Sum.inr i))) ∘
        (fun v ↦ jointLin v + z₀) := by
      ext v
      dsimp only [Function.comp_apply, f]
      rw [hjointEq]
      simp
    rw [hfeq]
    exact hdiffC.comp (jointLin.toContinuousLinearMap.differentiable.add_const z₀)
  · intro v
    have h1r : 0 < 1 - r := sub_pos.mpr hr1
    set K := G * ((L : ℝ) * Bw +
      (‖predictorH1 L N hL uData xHatData‖ + ‖predictorH0 L N hL uData xHatData‖) *
        (L : ℝ) ^ 2 * Bw / (1 - r))
    have hKnn : 0 ≤ K := by positivity
    refine fderiv_norm_le_of_lipschitz hKnn (fun v₁ v₂ ↦ ?_) v
    have hlip := IsAdversarialConvexCost.abs_sub_le hc t
      (adacPolicyControl (e.symm v₁) wHatSeq t) (adacPolicyControl (e.symm v₂) wHatSeq t)
      (piTrajAlg L N hL uData xHatData wHatSeq (e.symm v₁) t)
      (piTrajAlg L N hL uData xHatData wHatSeq (e.symm v₂) t)
    have huB := adacPolicyControl_sub_norm_le hBw hwBound (e.symm v₁) (e.symm v₂) t
    have hxB := piTrajAlg_sub_norm_le hL2 uData xHatData hBw hr0 hr1 hwBound hH2
      (e.symm v₁) (e.symm v₂) t
    rw [e.apply_symm_apply, e.apply_symm_apply] at huB hxB
    have hsum :
        euclideanVecNorm (adacPolicyControl (e.symm v₁) wHatSeq t -
          adacPolicyControl (e.symm v₂) wHatSeq t) +
        euclideanVecNorm (piTrajAlg L N hL uData xHatData wHatSeq (e.symm v₁) t -
          piTrajAlg L N hL uData xHatData wHatSeq (e.symm v₂) t) ≤
        ((L : ℝ) * Bw +
          (‖predictorH1 L N hL uData xHatData‖ + ‖predictorH0 L N hL uData xHatData‖) *
            (L : ℝ) ^ 2 * Bw / (1 - r)) * ‖v₁ - v₂‖ := by
      linarith [add_le_add huB hxB]
    calc |f v₁ - f v₂|
        ≤ G * (euclideanVecNorm (adacPolicyControl (e.symm v₁) wHatSeq t -
              adacPolicyControl (e.symm v₂) wHatSeq t) +
            euclideanVecNorm (piTrajAlg L N hL uData xHatData wHatSeq (e.symm v₁) t -
              piTrajAlg L N hL uData xHatData wHatSeq (e.symm v₂) t)) := hlip
      _ ≤ G * (((L : ℝ) * Bw +
            (‖predictorH1 L N hL uData xHatData‖ + ‖predictorH0 L N hL uData xHatData‖) *
              (L : ℝ) ^ 2 * Bw / (1 - r)) * ‖v₁ - v₂‖) :=
          mul_le_mul_of_nonneg_left hsum hGpos.le
      _ = K * ‖v₁ - v₂‖ := by dsimp [K]; ring

/-- Equivalence of Stage 2 controller updates `(cleanTrajADACHistory ... t).2.2.2` with
`ogdTraj` driven by the complete estimated disturbance sequence `wHatSeq`. -/
lemma stage2_MSeq_eq_ogdIterate {n m L N T : ℕ}
    (lti : LTIMatrices n m) (c : ℕ → (Fin m → ℝ) → (Fin n → ℝ) → ℝ)
    (w : ℕ → Fin n → ℝ) (hL2 : 2 ≤ L)
    {Mset : Set (Fin L → Matrix (Fin m) (Fin n) ℝ)} {D : ℝ}
    (hM : IsConvexControllerSet L Mset D) (G : ℝ)
    (uData : ℕ → Fin m → ℝ) (xHatData : ℕ → Fin n → ℝ) (t : ℕ) :
    let hL : 0 < L := by omega
    let e := controllerVecEquiv L m n
    let wHatSeq : ℕ → Fin n → ℝ := fun s ↦
      (cleanTrajADACHistory lti c w T L N hL hM G uData xHatData (s + 1)).2.2.1 s
    let gSeq : ℕ → EuclideanSpace ℝ (Fin L × Fin m × Fin n) := fun s ↦
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin L × Fin m × Fin n))).symm
        (fderiv ℝ (fun z ↦ c s (adacPolicyControl (e.symm z) wHatSeq s)
          (piTrajAlg L N hL uData xHatData wHatSeq (e.symm z) s))
          (e ((cleanTrajADACHistory lti c w T L N hL hM G uData xHatData s).2.2.2)))
    let stepSize := 2 * (L : ℝ) * D / (G * Real.sqrt T)
    e ((cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t).2.2.2) =
      ogdTraj (e '' Mset) stepSize 0 gSeq t := by
  intro hL e wHatSeq gSeq stepSize
  obtain ⟨_, _, hwPref⟩ := cleanTrajADACHistory_prefix lti c w T L N hL hM G uData xHatData
  induction t with
  | zero =>
    rw [cleanTrajADACHistory_zero, ogdTraj_zero]
    ext p; rfl
  | succ t ih =>
    rw [cleanTrajADACHistory_succ, cleanTrajADACStep_def]
    dsimp only
    let hproj := convexControllerImage_props hM
    rw [e.apply_symm_apply, ← metricProj_eq_hilbertProjection hproj.1 hproj.2.1 hproj.2.2,
      ogdTraj_succ, ← ih]
    let hist := cleanTrajADACHistory lti c w T L N hL hM G uData xHatData t
    let w_t := accNoiseAlg L N hL uData xHatData
      (uStepWindow L (Function.update hist.2.1 t (adacPolicyControl hist.2.2.2 hist.2.2.1 t)) t)
      (histVec (Function.update hist.1 (t + 1)
        (lti.A *ᵥ hist.1 t + lti.B *ᵥ adacPolicyControl hist.2.2.2 hist.2.2.1 t + w t))
        (t + 1) (L - 1))
      (lti.A *ᵥ hist.1 t + lti.B *ᵥ adacPolicyControl hist.2.2.2 hist.2.2.1 t + w t)
      (histVec hist.2.2.1 t (L - 1))
    let w_next := Function.update hist.2.2.1 t w_t
    have hwAgree : ∀ s ≤ t, w_next s = wHatSeq s := by
      intro s hs
      rcases Nat.lt_or_eq_of_le hs with hlt | rfl
      · dsimp only [w_next]
        rw [Function.update_of_ne (Nat.ne_of_lt hlt)]
        exact hwPref t s hlt
      · dsimp only [w_next, wHatSeq]
        rw [Function.update_self, cleanTrajADACHistory_succ, cleanTrajADACStep_def]
        dsimp only
        rw [Function.update_self]
    have huAgree : ∀ (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (s : ℕ), s ≤ t + 1 →
        adacPolicyControl M w_next s = adacPolicyControl M wHatSeq s := by
      intro M s hs
      simp only [adacPolicyControl_def]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      by_cases hle : i.1 + 1 ≤ s
      · rw [histVec_of_le _ hle, histVec_of_le _ hle]
        exact hwAgree _ (by omega)
      · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
    have hxAgree : ∀ (M : Fin L → Matrix (Fin m) (Fin n) ℝ) (τ : ℕ), τ ≤ t →
        piTrajAlg L N hL uData xHatData w_next M τ =
          piTrajAlg L N hL uData xHatData wHatSeq M τ := by
      intro M τ hτ
      induction τ using Nat.strong_induction_on with
      | ind τ ihτ =>
        cases τ with
        | zero => rfl
        | succ k =>
          rw [piTrajAlg_succ hL2, piTrajAlg_succ hL2]
          have hub : uStepBlock L (adacPolicyControl M w_next) k =
              uStepBlock L (adacPolicyControl M wHatSeq) k := by
            ext p
            simp only [uStepBlock_apply]
            by_cases hle : L - 1 - p.1.1 ≤ k + 1
            · rw [histVec_of_le _ hle, histVec_of_le _ hle]
              exact congr_fun (huAgree M _ (by omega)) p.2
            · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
          have hxh : histVec (piTrajAlg L N hL uData xHatData w_next M) (k + 1) (L - 1) =
              histVec (piTrajAlg L N hL uData xHatData wHatSeq M) (k + 1) (L - 1) := by
            by_cases hle : L - 1 ≤ k + 1
            · rw [histVec_of_le _ hle, histVec_of_le _ hle]
              exact ihτ (k + 1 - (L - 1)) (by omega) (by omega)
            · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
          have hwh : histVec w_next k (L - 1) = histVec wHatSeq k (L - 1) := by
            by_cases hle : L - 1 ≤ k
            · rw [histVec_of_le _ hle, histVec_of_le _ hle]
              exact hwAgree _ (by omega)
            · rw [histVec_of_lt _ (Nat.not_le.mp hle), histVec_of_lt _ (Nat.not_le.mp hle)]
          rw [hub, hxh, hwh, huAgree M (k + 1) (by omega), hwAgree k (by omega)]
    have hfunEq : (fun z : EuclideanSpace ℝ (Fin L × Fin m × Fin n) ↦
        c t (adacPolicyControl (e.symm z) w_next t)
          (piTrajAlg L N hL uData xHatData w_next (e.symm z) t)) =
        (fun z : EuclideanSpace ℝ (Fin L × Fin m × Fin n) ↦
          c t (adacPolicyControl (e.symm z) wHatSeq t)
            (piTrajAlg L N hL uData xHatData wHatSeq (e.symm z) t)) := by
      ext z
      rw [huAgree (e.symm z) t (Nat.le_succ t), hxAgree (e.symm z) t le_rfl]
    congr 2
    rw [hfunEq]

end OGDTrajectoryAndSimulator

end Papers.arxiv_2308_08138
