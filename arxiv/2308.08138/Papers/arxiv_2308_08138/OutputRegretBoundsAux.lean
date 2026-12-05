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

public import Papers.arxiv_2308_08138.OutputFeedback

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# Counterexample Plant and Horizon Schedule Helpers (`OutputRegretBoundsAux`)

Support definitions and lemmas (counterexample 2-state output-feedback plant `ceOutSys`,
controllability, observability, $(1, 1/2)$-exponential stability, and logarithmic horizon
schedule identities) factored out of `OutputRegretBounds.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2308_08138

open Filter Matrix Real
open scoped Matrix.Norms.L2Operator

/-! ### 1. Counterexample Plant, Controllability, Stability, and Observability -/

section CounterexamplePlant

/-- Counterexample $2 \times 2$ nilpotent state matrix `![![0, 1 / 2], ![0, 0]]`. -/
noncomputable def ceStateMat : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1 / 2; 0, 0]

@[simp]
lemma ceStateMat_apply_0_1 : ceStateMat 0 1 = 1 / 2 := by simp [ceStateMat]

@[simp]
lemma ceStateMat_apply_0_0 : ceStateMat 0 0 = 0 := by simp [ceStateMat]

@[simp]
lemma ceStateMat_apply_1 (j : Fin 2) : ceStateMat 1 j = 0 := by
  fin_cases j <;> simp [ceStateMat]

/-- Counterexample $2 \times 1$ input matrix `![![0], ![1]]`. -/
def ceInputMat : Matrix (Fin 2) (Fin 1) ℝ :=
  !![0; 1]

/-- Counterexample $1 \times 2$ output matrix `![![1, 1]]`. -/
def ceOutputMat : Matrix (Fin 1) (Fin 2) ℝ :=
  !![1, 1]

@[simp]
lemma ceOutputMat_apply (j : Fin 2) : ceOutputMat 0 j = 1 := by
  fin_cases j <;> simp [ceOutputMat]

@[simp]
lemma ceOutputMat_mulVec (v : Fin 2 → ℝ) : ceOutputMat *ᵥ v = ![v 0 + v 1] := by
  ext i
  fin_cases i
  simp [mulVec, dotProduct]

/-- Counterexample $2$-state, $1$-input, $1$-output LTI system $(A, B, C)$ for Theorem 4. -/
noncomputable def ceOutSys : OutputLTIMatrices 2 1 1 :=
  { toLTIMatrices := ⟨ceStateMat, ceInputMat⟩, C := ceOutputMat }

@[simp]
lemma ceOutSys_A : ceOutSys.A = ceStateMat := rfl

@[simp]
lemma ceOutSys_B : ceOutSys.B = ceInputMat := rfl

@[simp]
lemma ceOutSys_C : ceOutSys.C = ceOutputMat := rfl

lemma ceStateMat_sq : ceStateMat ^ 2 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ceStateMat, sq, Matrix.mul_apply]

lemma l2_opNorm_ceStateMat_le : ‖ceStateMat‖ ≤ 1 / 2 := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
  have hsq : ‖((toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)).trans
      LinearMap.toContinuousLinearMap) ceStateMat x‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖) ^ 2 := by
    have hnorm : ‖((toEuclideanLin (𝕜 := ℝ) (m := Fin 2) (n := Fin 2)).trans
        LinearMap.toContinuousLinearMap) ceStateMat x‖ ^ 2 =
        ∑ i : Fin 2, ‖(ceStateMat *ᵥ x.ofLp) i‖ ^ 2 :=
      EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (ceStateMat *ᵥ x.ofLp))
    rw [hnorm, mul_pow, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, ceStateMat, mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs,
      sq_abs]
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

lemma isControllableStable_ceOutSys :
    IsControllableStable ceOutSys.toLTIMatrices (1 / 2) := by
  refine ⟨?_, ⟨zero_lt_one, by norm_num, by norm_num, fun k hk ↦ ?_⟩⟩
  · rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
    intro v
    have hb0 : (ceStateMat ^ 0 * ceInputMat) *ᵥ ![1] = ![0, 1] := by
      ext i; fin_cases i <;> simp [ceStateMat, ceInputMat, mulVec, dotProduct]
    have hb1 : (ceStateMat ^ 1 * ceInputMat) *ᵥ ![2] = ![1, 0] := by
      ext i; fin_cases i <;> simp [ceStateMat, ceInputMat, mulVec, dotProduct]
    have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by ext i; fin_cases i <;> simp
    rw [hv]
    refine Submodule.add_mem _
      (Submodule.smul_mem _ (v 0) (hb1 ▸ pow_mul_mulVec_mem_reachableSubmodule _ _ 1 ![2]))
      (Submodule.smul_mem _ (v 1) (hb0 ▸ pow_mul_mulVec_mem_reachableSubmodule _ _ 0 ![1]))
  · rcases eq_or_lt_of_le hk with rfl | hk2
    · simpa [ceOutSys] using l2_opNorm_ceStateMat_le
    · have hk_eq : k = (k - 2) + 2 := by omega
      change ‖ceStateMat ^ k‖ ≤ 1 * (1 / 2 : ℝ) ^ k
      rw [hk_eq, pow_add, ceStateMat_sq, mul_zero, norm_zero]
      positivity

lemma isObservable_ceOutSys : Matrix.IsControllable ceOutSys.Aᵀ ceOutSys.Cᵀ := by
  rw [Matrix.isControllable_iff, Submodule.eq_top_iff']
  intro v
  have hb0 : (ceStateMatᵀ ^ 0 * ceOutputMatᵀ) *ᵥ ![1] = ![1, 1] := by
    ext i; fin_cases i <;> simp [ceStateMat, ceOutputMat, mulVec, dotProduct]
  have hb1 : (ceStateMatᵀ ^ 1 * ceOutputMatᵀ) *ᵥ ![2] = ![0, 1] := by
    ext i; fin_cases i <;>
      simp [ceStateMat, ceOutputMat, mulVec, dotProduct, Matrix.mul_apply]
  have hv : v = v 0 • ![1, 1] + (v 1 - v 0) • ![0, 1] := by
    ext i; fin_cases i <;> simp
  rw [hv]
  refine Submodule.add_mem _
    (Submodule.smul_mem _ (v 0) (hb0 ▸ pow_mul_mulVec_mem_reachableSubmodule _ _ 0 ![1]))
    (Submodule.smul_mem _ (v 1 - v 0)
      (hb1 ▸ pow_mul_mulVec_mem_reachableSubmodule _ _ 1 ![2]))

end CounterexamplePlant

/-! ### 2. Horizon Regime and Schedule Identities -/

section HorizonSchedule

lemma ce_T_rpow_two_thirds (k : ℕ) :
    ((2 ^ (3 * k) : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = ((2 ^ (2 * k) : ℕ) : ℝ) := by
  have hcast : ((2 ^ (3 * k) : ℕ) : ℝ) = (2 : ℝ) ^ (3 * k) := by push_cast; rfl
  rw [hcast, ← Real.rpow_natCast (2 : ℝ) (3 * k), ← Real.rpow_mul (by norm_num)]
  have hexp : ((3 * k : ℕ) : ℝ) * ((2 : ℝ) / 3) = ((2 * k : ℕ) : ℝ) := by
    push_cast; ring
  rw [hexp, Real.rpow_natCast]
  push_cast
  rfl

lemma ce_log_T_eq (k : ℕ) :
    Real.log ((2 ^ (3 * k) : ℕ) : ℝ) = (3 * (k : ℝ)) * Real.log 2 := by
  have hcast : ((2 ^ (3 * k) : ℕ) : ℝ) = (2 : ℝ) ^ (3 * k) := by push_cast; rfl
  rw [hcast, Real.log_pow]
  push_cast
  ring

lemma ce_L_bounds (k : ℕ) (hk : 7 ≤ k) :
    let L := Nat.ceil ((3 * (k : ℝ)) * Real.log 2)
    11 ≤ L ∧ L ≤ 3 * k ∧
      Real.log ((2 ^ (3 * k) : ℕ) : ℝ) ≤ (L : ℝ) ∧
      (L : ℝ) < Real.log ((2 ^ (3 * k) : ℕ) : ℝ) + 1 := by
  intro L
  have hlog_pos : 0 < (3 * (k : ℝ)) * Real.log 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    positivity
  have h11 : 11 ≤ L := by
    by_contra hlt
    have hle10 : L ≤ 10 := by omega
    have h1 : (3 * (k : ℝ)) * Real.log 2 ≤ 10 := by
      simpa using (Nat.ceil_le.mp hle10 : (3 * (k : ℝ)) * Real.log 2 ≤ (10 : ℕ))
    have hk7 : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hlog2 := Real.log_two_gt_d9
    nlinarith
  have h3k : L ≤ 3 * k := by
    refine Nat.ceil_le.mpr ?_
    have hlog2_le : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hk_nn : (0 : ℝ) ≤ 3 * (k : ℝ) := by positivity
    calc (3 * (k : ℝ)) * Real.log 2 ≤ (3 * (k : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left hlog2_le hk_nn
      _ = ((3 * k : ℕ) : ℝ) := by push_cast; ring
  refine ⟨h11, h3k, ?_, ?_⟩
  · rw [ce_log_T_eq]
    exact Nat.le_ceil _
  · rw [ce_log_T_eq]
    exact Nat.ceil_lt_add_one hlog_pos.le

lemma ce_nat_mul_le_two_pow (k : ℕ) (hk : 7 ≤ k) :
    12 * k < 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    rw [pow_succ']
    omega

lemma ce_isHorizonRegime_state (k : ℕ) (hk : 7 ≤ k) :
    let L := Nat.ceil ((3 * (k : ℝ)) * Real.log 2)
    IsHorizonRegime 1 2 L (4 * L) (2 ^ (3 * k)) := by
  intro L
  obtain ⟨h11, h3k, hlog_le, _⟩ := ce_L_bounds k hk
  refine ⟨by omega, hlog_le, by omega, ?_⟩
  rw [ce_T_rpow_two_thirds]
  have h4L : 4 * L < 2 ^ (2 * k) := by
    have hk_pow : 12 * k < 2 ^ k := ce_nat_mul_le_two_pow k hk
    have hpow2 : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact_mod_cast h4L

lemma ce_isHorizonRegime_output (k : ℕ) (hk : 7 ≤ k) :
    let L := Nat.ceil ((3 * (k : ℝ)) * Real.log 2)
    IsHorizonRegime 1 1 L (4 * L) (2 ^ (3 * k)) := by
  intro L
  have hs := ce_isHorizonRegime_state k hk
  exact ⟨le_trans (by decide) hs.1, hs.2.1, by omega, hs.2.2.2⟩

lemma ce_schedule_bounds (k : ℕ) (hk : 7 ≤ k) :
    let L := Nat.ceil ((3 * (k : ℝ)) * Real.log 2)
    let N := 4 * L
    let I₀ := (2 ^ (2 * k) + N - 1) / N
    let T := 2 ^ (3 * k)
    0 < I₀ ∧ 2 ^ k ≤ I₀ ∧
      2 ^ (2 * k) ≤ N * I₀ ∧ N * I₀ ≤ 2 * 2 ^ (2 * k) ∧
      2 * (N * I₀) ≤ T := by
  intro L N I₀ T
  obtain ⟨h11, h3k, _, _⟩ := ce_L_bounds k hk
  have hNpos : 0 < N := by omega
  have hN_lt : N < 2 ^ (2 * k) := by
    have hk_pow : 12 * k < 2 ^ k := ce_nat_mul_le_two_pow k hk
    have hpow2 : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by decide) (by omega)
    dsimp [N]
    omega
  have hModLt : (2 ^ (2 * k) + N - 1) % N < N := Nat.mod_lt _ hNpos
  have hDivMod : N * I₀ + (2 ^ (2 * k) + N - 1) % N = 2 ^ (2 * k) + N - 1 := by
    simpa [I₀, Nat.mul_comm] using Nat.div_add_mod (2 ^ (2 * k) + N - 1) N
  have hPow2k_le_NI : 2 ^ (2 * k) ≤ N * I₀ := by omega
  have hNI_le_twoPow2k : N * I₀ ≤ 2 * 2 ^ (2 * k) := by omega
  have hI₀_pos : 0 < I₀ := by
    by_contra h0
    have hI0 : I₀ = 0 := Nat.le_zero.mp (Nat.not_lt.mp h0)
    rw [hI0, mul_zero] at hPow2k_le_NI
    have hpos : 0 < 2 ^ (2 * k) := by positivity
    omega
  have hk_le_I₀ : 2 ^ k ≤ I₀ := by
    have hN_le_powk : N ≤ 2 ^ k := by
      have hk_pow := ce_nat_mul_le_two_pow k hk
      omega
    have hmul : N * 2 ^ k ≤ N * I₀ := by
      calc N * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hN_le_powk
        _ = 2 ^ (2 * k) := by rw [← pow_add]; congr 1; omega
        _ ≤ N * I₀ := hPow2k_le_NI
    exact Nat.le_of_mul_le_mul_left hmul hNpos
  have h2NI : 2 * (N * I₀) ≤ T := by
    have h2k2 : 2 * (2 * 2 ^ (2 * k)) = 2 ^ (2 * k + 2) := by
      rw [pow_add]; norm_num; ring
    have hle3k : 2 ^ (2 * k + 2) ≤ T := by
      dsimp [T]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact ⟨hI₀_pos, hk_le_I₀, hPow2k_le_NI, hNI_le_twoPow2k, h2NI⟩

end HorizonSchedule

end Papers.arxiv_2308_08138
