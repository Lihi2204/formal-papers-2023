module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Xie, Hengtao He, Shenghui Song, Yonina
   C. Eldar, "Model-Driven Sensing-Node Selection and Power Allocation for Tracking Maneuvering
   Targets in Perceptive Mobile Networks", arXiv:2307.04977 (v1),
   https://arxiv.org/abs/2307.04977. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04977.MMSurrogate

import Mathlib.Analysis.Matrix.Order

/-!
# Alternating Optimization and DAN Layer Definitions (`arXiv:2307.04977v1`, Section III)

Formalizes the Alternating Optimization (AO) decoupling and monotone-descent property for the
joint sensing-node selection and power-allocation problem, the
Deep-Alternative-Network (DAN) layer and inner ADMM recursions (`\label{fsmoment}`,
and `DAN_illu_test4.pdf`), the regret functional `danRegret`, the claimed constants `danC1` and
`danC2`, and shared recurrence/series bounds used by the Theorem 1 refutation
and repaired convex convergence proof of Lei Xie, Hengtao He, Shenghui Song, and Yonina C. Eldar,
*Model-Driven Sensing-Node Selection and Power Allocation for Tracking Maneuvering Targets in
Perceptive Mobile Networks*, `arXiv:2307.04977v1`.

All results are proved under standard Lean axioms.

## Main declarations

- **Alternating Optimization**: `problem0Obj_eq_sum_target`, `ao_target_decouple`,
  `ao_step_monotone`.
- **DAN layer and inner ADMM operators**: `danBeta1`, `danRhoA`, `danStepSize`, `danMomentum1`,
  `danMomentum2`, `danPhiDiag`, `danPhiInv`, `danDStar`, `danNu`, `danUpdate`, `sum_danUpdate_eq`,
  `danInnerStep`, `danInnerStep_u_sum`, `danInnerStep_v_mem_box`,
  `danInnerStep_fixedPoint_eq_danUpdate`, `danRegret`, `danC1`, `danC2`.
- **Shared recurrence, series, and 4D NCV helpers**: `danMomentum2_eq_sum`,
  `danMomentum2_nonneg`, `abs_danMomentum1_le`, `sum_Icc_sub_shift`, `sum_Icc_Icc_swap`,
  `sum_Icc_sub_geom_le`, `sum_Icc_rev_geom_le`, `sum_Icc_pow_le`, `sum_inv_sqrt_Icc_le`,
  `sqrt_sub_sqrt_pred_ge`, `ncvTwoSensorM`, `ncvTwoSensorM_posSemidef`,
  `ncvTwoSensor_totalFIM_eq`, `ncvTwoSensor_logDetCost_eq`, `ncvTwoSensor_grad_uHalf`,
  `snSimplex_fin2_diam`.

## Source correspondence

Compiled `main.tex` (`arXiv:2307.04977v1`):
- Section III (`main.tex:602-630`): Alternating Optimization updates `\label{subj2}` and
  `\label{subj1}`.
- Section III-B (`main.tex:1075-1257`) & `DAN_illu_test4.pdf`: DAN momentum/step-size layer
  updates `\label{fsmoment}`, regret `R_L`, and constants `C_1`, `C_2`.

## Formalization Notes

- `None` in this definitions module (errata for Section III-B and Appendix A are formalized in
  `Theorem1Refutation.lean`).
-/

public section

namespace Papers.arxiv_2307_04977

open scoped BigOperators Matrix

/-! ### Alternating Optimization Decoupling and Descent (`main.tex:602-630`) -/

section AlternatingOptimization

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Decomposition of the multi-target objective `problem0Obj` into per-target `logDetCost` terms
when fixing the power vector `p` (`\label{subj2}`, `main.tex:606-611, 629`). -/
theorem problem0Obj_eq_sum_target {Q N : ℕ} (JP : Fin Q → Matrix d d ℝ)
    (Mbar : Fin Q → Fin N → Matrix d d ℝ) (p : Fin Q → ℝ) (u : Fin Q → Fin N → ℝ) :
    problem0Obj JP Mbar p u =
      ∑ q : Fin Q, logDetCost (JP q) (fun n ↦ p q • Mbar q n) (u q) := by
  rw [problem0Obj_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [logDetCost_eq_log_det_pcrlbMatrix]

/-- **Per-target decoupling (`\label{subj2}`, `main.tex:607-611, 629`)**: minimizing `problem0Obj`
over `u ∈ ∏ q, Su q` for fixed `p` reduces to independent minimization on each target `q`. -/
theorem ao_target_decouple {Q N : ℕ} (JP : Fin Q → Matrix d d ℝ)
    (Mbar : Fin Q → Fin N → Matrix d d ℝ) (p : Fin Q → ℝ)
    (Su : Fin Q → Set (Fin N → ℝ)) {uNext u : Fin Q → Fin N → ℝ}
    (hu : ∀ q, u q ∈ Su q)
    (hopt : ∀ q, IsMinOn (logDetCost (JP q) (fun n ↦ p q • Mbar q n)) (Su q) (uNext q)) :
    problem0Obj JP Mbar p uNext ≤ problem0Obj JP Mbar p u := by
  rw [problem0Obj_eq_sum_target, problem0Obj_eq_sum_target]
  exact Finset.sum_le_sum fun q _ ↦ hopt q (hu q)

/-- **AO monotone descent (`\label{subj2}`, `main.tex:604-616`)**: one outer
Alternating Optimization cycle updating `u` per target and then `p` over `Sp` is non-increasing
in `problem0Obj`. -/
theorem ao_step_monotone {Q N : ℕ} (JP : Fin Q → Matrix d d ℝ)
    (Mbar : Fin Q → Fin N → Matrix d d ℝ) (Su : Fin Q → Set (Fin N → ℝ))
    (Sp : Set (Fin Q → ℝ)) {pCur pNext : Fin Q → ℝ} {uCur uNext : Fin Q → Fin N → ℝ}
    (huCur : ∀ q, uCur q ∈ Su q) (hpCur : pCur ∈ Sp)
    (huOpt : ∀ q,
      IsMinOn (logDetCost (JP q) (fun n ↦ pCur q • Mbar q n)) (Su q) (uNext q))
    (hpOpt : IsMinOn (fun p ↦ problem0Obj JP Mbar p uNext) Sp pNext) :
    problem0Obj JP Mbar pNext uNext ≤ problem0Obj JP Mbar pCur uNext ∧
      problem0Obj JP Mbar pCur uNext ≤ problem0Obj JP Mbar pCur uCur :=
  ⟨hpOpt hpCur, ao_target_decouple JP Mbar pCur Su huCur huOpt⟩

end AlternatingOptimization

/-! ### DAN Layer and Inner ADMM Definitions (`main.tex:1075-1257`, `DAN_illu_test4.pdf`) -/

section DANDefinitions

/-- Decaying first-order momentum factor `β_{1,l} = β₁ η₁^l` (`main.tex:1104`). -/
def danBeta1 (β₁ η₁ : ℝ) (l : ℕ) : ℝ := β₁ * η₁ ^ l

lemma danBeta1_def (β₁ η₁ : ℝ) (l : ℕ) : danBeta1 β₁ η₁ l = β₁ * η₁ ^ l := by rw [danBeta1]

/-- Decaying ADMM penalty `ρ_{a,l} = ρ_a η_a^l` (`main.tex:1112`). -/
def danRhoA (ρa ηa : ℝ) (l : ℕ) : ℝ := ρa * ηa ^ l

lemma danRhoA_def (ρa ηa : ℝ) (l : ℕ) : danRhoA ρa ηa l = ρa * ηa ^ l := by rw [danRhoA]

/-- Layer step-size schedule `α_{1,l} = αbar_l / √l` (`main.tex:1126`). -/
noncomputable def danStepSize (αbar : ℕ → ℝ) (l : ℕ) : ℝ := αbar l / Real.sqrt l

lemma danStepSize_def (αbar : ℕ → ℝ) (l : ℕ) : danStepSize αbar l = αbar l / Real.sqrt l := by
  rw [danStepSize]

/-- First-order DAN momentum `\hat{m}_l` (`\label{firstordermom}`, `main.tex:1097`),
initialized at `\hat{m}_0 = 0`. -/
def danMomentum1 {N : ℕ} (β₁ η₁ : ℝ) (grad : ℕ → Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => 0
  | l + 1 =>
      danBeta1 β₁ η₁ (l + 1) • danMomentum1 β₁ η₁ grad l +
        (1 - danBeta1 β₁ η₁ (l + 1)) • grad (l + 1)

lemma danMomentum1_zero {N : ℕ} (β₁ η₁ : ℝ) (grad : ℕ → Fin N → ℝ) :
    danMomentum1 β₁ η₁ grad 0 = 0 := by rw [danMomentum1]

@[simp]
lemma danMomentum1_zero_apply {N : ℕ} (β₁ η₁ : ℝ) (grad : ℕ → Fin N → ℝ) (i : Fin N) :
    danMomentum1 β₁ η₁ grad 0 i = 0 := by rw [danMomentum1_zero, Pi.zero_apply]

lemma danMomentum1_succ {N : ℕ} (β₁ η₁ : ℝ) (grad : ℕ → Fin N → ℝ) (l : ℕ) :
    danMomentum1 β₁ η₁ grad (l + 1) =
      danBeta1 β₁ η₁ (l + 1) • danMomentum1 β₁ η₁ grad l +
        (1 - danBeta1 β₁ η₁ (l + 1)) • grad (l + 1) := by rw [danMomentum1]

@[simp]
lemma danMomentum1_succ_apply {N : ℕ} (β₁ η₁ : ℝ) (grad : ℕ → Fin N → ℝ) (l : ℕ)
    (i : Fin N) :
    danMomentum1 β₁ η₁ grad (l + 1) i =
      danBeta1 β₁ η₁ (l + 1) * danMomentum1 β₁ η₁ grad l i +
        (1 - danBeta1 β₁ η₁ (l + 1)) * grad (l + 1) i := by
  rw [danMomentum1_succ, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

/-- Second-order DAN momentum `\hat{v}_l` (`\label{hatvl}`, `main.tex:1118`),
initialized at `\hat{v}_0 = 0`. -/
def danMomentum2 {N : ℕ} (β₂ : ℝ) (grad : ℕ → Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => 0
  | l + 1 =>
      β₂ • danMomentum2 β₂ grad l + (1 - β₂) • fun i ↦ (grad (l + 1) i) ^ 2

lemma danMomentum2_zero {N : ℕ} (β₂ : ℝ) (grad : ℕ → Fin N → ℝ) :
    danMomentum2 β₂ grad 0 = 0 := by rw [danMomentum2]

@[simp]
lemma danMomentum2_zero_apply {N : ℕ} (β₂ : ℝ) (grad : ℕ → Fin N → ℝ) (i : Fin N) :
    danMomentum2 β₂ grad 0 i = 0 := by rw [danMomentum2_zero, Pi.zero_apply]

lemma danMomentum2_succ {N : ℕ} (β₂ : ℝ) (grad : ℕ → Fin N → ℝ) (l : ℕ) :
    danMomentum2 β₂ grad (l + 1) =
      β₂ • danMomentum2 β₂ grad l + (1 - β₂) • fun i ↦ (grad (l + 1) i) ^ 2 := by
  rw [danMomentum2]

@[simp]
lemma danMomentum2_succ_apply {N : ℕ} (β₂ : ℝ) (grad : ℕ → Fin N → ℝ) (l : ℕ) (i : Fin N) :
    danMomentum2 β₂ grad (l + 1) i =
      β₂ * danMomentum2 β₂ grad l i + (1 - β₂) * (grad (l + 1) i) ^ 2 := by
  rw [danMomentum2_succ, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

/-- Diagonal preconditioner entry `φ_{l,i} = √|vHat_{l,i}| / α_{1,l} + ρ_{a,l}`
(`\label{dnntm}`, `main.tex:1110-1127`). -/
noncomputable def danPhiDiag {N : ℕ} (ρa ηa : ℝ) (αbar : ℕ → ℝ)
    (vHat : ℕ → Fin N → ℝ) (l : ℕ) (i : Fin N) : ℝ :=
  Real.sqrt |vHat l i| / danStepSize αbar l + danRhoA ρa ηa l

lemma danPhiDiag_def {N : ℕ} (ρa ηa : ℝ) (αbar : ℕ → ℝ) (vHat : ℕ → Fin N → ℝ) (l : ℕ) :
    danPhiDiag ρa ηa αbar vHat l =
      fun i ↦ Real.sqrt |vHat l i| / danStepSize αbar l + danRhoA ρa ηa l :=
  funext fun i ↦ by rw [danPhiDiag]

@[simp]
lemma danPhiDiag_apply {N : ℕ} (ρa ηa : ℝ) (αbar : ℕ → ℝ) (vHat : ℕ → Fin N → ℝ)
    (l : ℕ) (i : Fin N) :
    danPhiDiag ρa ηa αbar vHat l i =
      Real.sqrt |vHat l i| / danStepSize αbar l + danRhoA ρa ηa l := by rw [danPhiDiag]

/-- Inverse diagonal preconditioner entry `φ_{l,i}^{-1} = (φ_{l,i})⁻¹` (`main.tex:1127`). -/
noncomputable def danPhiInv {N : ℕ} (ρa ηa : ℝ) (αbar : ℕ → ℝ)
    (vHat : ℕ → Fin N → ℝ) (l : ℕ) (i : Fin N) : ℝ :=
  (danPhiDiag ρa ηa αbar vHat l i)⁻¹

lemma danPhiInv_def {N : ℕ} (ρa ηa : ℝ) (αbar : ℕ → ℝ) (vHat : ℕ → Fin N → ℝ) (l : ℕ) :
    danPhiInv ρa ηa αbar vHat l = fun i ↦ (danPhiDiag ρa ηa αbar vHat l i)⁻¹ :=
  funext fun i ↦ by rw [danPhiInv]

@[simp]
lemma danPhiInv_apply {N : ℕ} (ρa ηa : ℝ) (αbar : ℕ → ℝ) (vHat : ℕ → Fin N → ℝ)
    (l : ℕ) (i : Fin N) :
    danPhiInv ρa ηa αbar vHat l i = (danPhiDiag ρa ηa αbar vHat l i)⁻¹ := by rw [danPhiInv]

/-- Fixed-point linear term `d_⋆^{(k,l)} = \hat{m}_l - ρ_{a,l} (v_⋆ - z_⋆)`
(`\label{dstar}`, `main.tex:1153`). -/
def danDStar {N : ℕ} (mHat : Fin N → ℝ) (ρaL : ℝ) (vStar zStar : Fin N → ℝ)
    (i : Fin N) : ℝ :=
  mHat i - ρaL * (vStar i - zStar i)

lemma danDStar_def {N : ℕ} (mHat : Fin N → ℝ) (ρaL : ℝ) (vStar zStar : Fin N → ℝ) :
    danDStar mHat ρaL vStar zStar = fun i ↦ mHat i - ρaL * (vStar i - zStar i) :=
  funext fun i ↦ by rw [danDStar]

@[simp]
lemma danDStar_apply {N : ℕ} (mHat : Fin N → ℝ) (ρaL : ℝ) (vStar zStar : Fin N → ℝ)
    (i : Fin N) :
    danDStar mHat ρaL vStar zStar i = mHat i - ρaL * (vStar i - zStar i) := by rw [danDStar]

/-- Simplex Lagrange multiplier `ν_l = (1ᵀ Φ_l⁻¹ d_⋆) / (1ᵀ Φ_l⁻¹ 1)` (`main.tex:1153`). -/
noncomputable def danNu {N : ℕ} (φInv dStar : Fin N → ℝ) : ℝ :=
  (∑ i : Fin N, φInv i * dStar i) / (∑ i : Fin N, φInv i)

lemma danNu_def {N : ℕ} (φInv dStar : Fin N → ℝ) :
    danNu φInv dStar = (∑ i : Fin N, φInv i * dStar i) / (∑ i : Fin N, φInv i) := by rw [danNu]

/-- DAN layer update `u^{(k,l+1)} = u^{(k,l)} - Φ_l⁻¹ (d_⋆^{(k,l)} - ν_l 1)`
(`\label{um2netstar}`, `main.tex:1147`). -/
noncomputable def danUpdate {N : ℕ} (u φInv dStar : Fin N → ℝ) (i : Fin N) : ℝ :=
  u i - φInv i * (dStar i - danNu φInv dStar)

lemma danUpdate_def {N : ℕ} (u φInv dStar : Fin N → ℝ) :
    danUpdate u φInv dStar = fun i ↦ u i - φInv i * (dStar i - danNu φInv dStar) :=
  funext fun i ↦ by rw [danUpdate]

@[simp]
lemma danUpdate_apply {N : ℕ} (u φInv dStar : Fin N → ℝ) (i : Fin N) :
    danUpdate u φInv dStar i = u i - φInv i * (dStar i - danNu φInv dStar) := by rw [danUpdate]

/-- Sum preservation under `danUpdate` whenever `∑ i, φInv i ≠ 0`. -/
theorem sum_danUpdate_eq {N : ℕ} (u φInv dStar : Fin N → ℝ)
    (hsum : ∑ i : Fin N, φInv i ≠ 0) :
    ∑ i : Fin N, danUpdate u φInv dStar i = ∑ i : Fin N, u i := by
  simp only [danUpdate_apply, Finset.sum_sub_distrib, mul_sub, ← Finset.sum_mul]
  have hν : (∑ i : Fin N, φInv i) * danNu φInv dStar = ∑ i : Fin N, φInv i * dStar i := by
    rw [danNu_def, mul_div_cancel₀ _ hsum]
  linarith

/-- Single inner ADMM step `(u_m, v_m, z_m) ↦ (u_{m+1}, v_{m+1}, z_{m+1})` inside a DAN layer
(`main.tex:1087-1143`, `DAN_illu_test4.pdf`), combining the red-block momentum `mHat` and
preconditioner `T` with the alternating `u`, `v`, and `z` blocks. -/
noncomputable def danInnerStep {N : ℕ} (ρ ρaL γ : ℝ) (T : Matrix (Fin N) (Fin N) ℝ)
    (uCur mHat : Fin N → ℝ) (state : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)) :
    (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) :=
  let d := danDStar mHat ρaL state.2.1 state.2.2
  let uNext := uUpdateClosedForm T ρaL uCur d
  let vNext := vUpdateClosedForm ρ ρaL γ uCur uNext state.2.2
  let zNext := zUpdate uNext vNext state.2.2
  (uNext, vNext, zNext)

lemma danInnerStep_def {N : ℕ} (ρ ρaL γ : ℝ) (T : Matrix (Fin N) (Fin N) ℝ)
    (uCur mHat : Fin N → ℝ) (u v z : Fin N → ℝ) :
    danInnerStep ρ ρaL γ T uCur mHat (u, v, z) =
      let d := danDStar mHat ρaL v z
      let uNext := uUpdateClosedForm T ρaL uCur d
      let vNext := vUpdateClosedForm ρ ρaL γ uCur uNext z
      let zNext := zUpdate uNext vNext z
      (uNext, vNext, zNext) := by rw [danInnerStep]

/-- Each `danInnerStep` `u`-update preserves the simplex sum when `T.PosDef` and `0 < ρaL`. -/
theorem danInnerStep_u_sum {N : ℕ} (hN : 1 ≤ N) (ρ ρaL γ : ℝ) {T : Matrix (Fin N) (Fin N) ℝ}
    (hT : T.PosDef) (hρaL : 0 < ρaL) (uCur mHat u v z : Fin N → ℝ) :
    ∑ n : Fin N, (danInnerStep ρ ρaL γ T uCur mHat (u, v, z)).1 n = ∑ n : Fin N, uCur n := by
  rw [danInnerStep_def]
  dsimp only
  set Φ : Matrix (Fin N) (Fin N) ℝ := T + ρaL • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hΦinv : Φ⁻¹.PosDef := (hT.add (Matrix.PosDef.one.smul hρaL)).inv
  let ones : Fin N → ℝ := fun _ ↦ 1
  have hones_ne : ones ≠ 0 := fun h ↦ by
    have h0 := congrFun h ⟨0, hN⟩; norm_num [ones] at h0
  have hdenom_pos : 0 < ones ⬝ᵥ (Φ⁻¹ *ᵥ ones) := by
    simpa using hΦinv.dotProduct_mulVec_pos hones_ne
  set d := danDStar mHat ρaL v z
  have hdot : ones ⬝ᵥ uUpdateClosedForm T ρaL uCur d = ones ⬝ᵥ uCur := by
    have hsplit : uUpdateClosedForm T ρaL uCur d =
        uCur - Φ⁻¹ *ᵥ (d - ((ones ⬝ᵥ (Φ⁻¹ *ᵥ d)) / (ones ⬝ᵥ (Φ⁻¹ *ᵥ ones))) • ones) := by
      ext n; simp [uUpdateClosedForm_apply, Φ, ones]
    rw [hsplit, dotProduct_sub, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, div_mul_cancel₀ _ hdenom_pos.ne', sub_self, sub_zero]
  simpa [ones, dotProduct] using hdot

/-- Each `danInnerStep` `v`-update stays inside the box `[0, 1]^N`. -/
theorem danInnerStep_v_mem_box {N : ℕ} (ρ ρaL γ : ℝ) (T : Matrix (Fin N) (Fin N) ℝ)
    (uCur mHat u v z : Fin N → ℝ) (n : Fin N) :
    0 ≤ (danInnerStep ρ ρaL γ T uCur mHat (u, v, z)).2.1 n ∧
      (danInnerStep ρ ρaL γ T uCur mHat (u, v, z)).2.1 n ≤ 1 := by
  rw [danInnerStep_def]
  simp only [vUpdateClosedForm_apply]
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- For diagonal `Φ = T + ρaL • 1 = diag(φDiag)` with nonzero diagonal entries, any fixed point
`(uStar, vStar, zStar)` of `danInnerStep` satisfies `uStar = danUpdate uCur φDiag⁻¹ dStar`
(`\label{um2netstar}`, `main.tex:1147`). -/
theorem danInnerStep_fixedPoint_eq_danUpdate {N : ℕ} (ρ ρaL γ : ℝ)
    {T : Matrix (Fin N) (Fin N) ℝ} {φDiag uCur mHat uStar vStar zStar : Fin N → ℝ}
    (hdiag : T + ρaL • (1 : Matrix (Fin N) (Fin N) ℝ) = Matrix.diagonal φDiag)
    (hφ : ∀ i : Fin N, φDiag i ≠ 0)
    (hfp : danInnerStep ρ ρaL γ T uCur mHat (uStar, vStar, zStar) = (uStar, vStar, zStar)) :
    uStar = danUpdate uCur (fun i ↦ (φDiag i)⁻¹) (danDStar mHat ρaL vStar zStar) := by
  have hu_eq : uUpdateClosedForm T ρaL uCur (danDStar mHat ρaL vStar zStar) = uStar := by
    have := congrArg Prod.fst hfp
    simpa [danInnerStep_def] using this
  have hΦinv : (T + ρaL • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ =
      Matrix.diagonal fun i ↦ (φDiag i)⁻¹ := by
    rw [hdiag]
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [mul_inv_cancel₀ (hφ i)]
    · simp [hij]
  rw [← hu_eq]
  ext n
  rw [uUpdateClosedForm_apply, danUpdate_apply]
  dsimp only
  rw [hΦinv]
  set φInv : Fin N → ℝ := fun i ↦ (φDiag i)⁻¹
  set dStar : Fin N → ℝ := danDStar mHat ρaL vStar zStar
  have h1d : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (Matrix.diagonal φInv *ᵥ dStar) =
      ∑ i : Fin N, φInv i * dStar i := by
    simp [dotProduct, Matrix.mulVec_diagonal]
  have h11 : (fun _ : Fin N ↦ (1 : ℝ)) ⬝ᵥ (Matrix.diagonal φInv *ᵥ fun _ ↦ (1 : ℝ)) =
      ∑ i : Fin N, φInv i := by
    simp [dotProduct, Matrix.mulVec_diagonal]
  rw [h1d, h11, ← danNu_def, Matrix.mulVec_diagonal]
  dsimp only [φInv, dStar]
  simp

/-- DAN cumulative regret `R_L = ∑_{l=1}^L (G(u^{(k,l)}) - G(u^{(k,⋆)}))` (`main.tex:1171`).
-/
def danRegret {N : ℕ} (G : (Fin N → ℝ) → ℝ) (uSeq : ℕ → Fin N → ℝ) (uStar : Fin N → ℝ)
    (L : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 1 L, (G (uSeq l) - G uStar)

lemma danRegret_def {N : ℕ} (G : (Fin N → ℝ) → ℝ) (uSeq : ℕ → Fin N → ℝ)
    (uStar : Fin N → ℝ) (L : ℕ) :
    danRegret G uSeq uStar L = ∑ l ∈ Finset.Icc 1 L, (G (uSeq l) - G uStar) := by rw [danRegret]

/-- Leading `√L` constant `C_1` claimed in Theorem 1 (`main.tex:1199`). -/
noncomputable def danC1 (β₁ β₂ α₁Minus Du1 DΔ : ℝ) : ℝ :=
  Real.sqrt (1 - β₂) * Du1 * DΔ / (α₁Minus * (1 - Real.sqrt β₂) * (1 - β₁))

lemma danC1_def (β₁ β₂ α₁Minus Du1 DΔ : ℝ) :
    danC1 β₁ β₂ α₁Minus Du1 DΔ =
      Real.sqrt (1 - β₂) * Du1 * DΔ / (α₁Minus * (1 - Real.sqrt β₂) * (1 - β₁)) := by
  rw [danC1]

/-- Constant term `C_2` claimed in Theorem 1 (`\label{regbound}`, `main.tex:1249-1252`). -/
noncomputable def danC2 (β₁ β₂ η₁ ρa ηa α₁Minus α₁Plus Du1 DΔ DΔu2 Dφ Db1 Db2 : ℝ) : ℝ :=
  2 * ρa * DΔ * ηa / (1 - β₁) +
    Real.sqrt (1 - β₂) * Du1 * DΔ / (α₁Minus * (1 - Real.sqrt β₂) * (1 - β₁)) +
    α₁Plus * (3 + β₁) * Du1 /
      (2 * (1 - β₁) ^ 2 * (1 - β₁ / Real.sqrt β₂) * Real.sqrt (1 - β₂) * (1 - η₁ ^ 2)) +
    ρa * Dφ * (Db1 + Db2) / (2 * (1 - ηa) * (1 - β₁)) +
    Du1 * Dφ / (2 * (1 - η₁) * (1 - β₁) ^ 2) +
    β₁ * Real.sqrt (1 - β₂) * Du1 * DΔ /
      (2 * α₁Minus * (1 - Real.sqrt β₂) * (1 - η₁) ^ 2 * (1 - β₁)) +
    β₁ * ρa * DΔ / (2 * (1 - η₁ * ηa) * (1 - β₁)) +
    ρa * Real.sqrt (1 - β₂) * Du1 * DΔ /
      (2 * α₁Minus * (1 - Real.sqrt β₂) * (1 - ηa) ^ 2 * (1 - β₁)) +
    ρa ^ 2 * DΔ / (2 * (1 - ηa ^ 2) * (1 - β₁)) +
    3 * ρa ^ 2 * Dφ * Db2 / (2 * (1 - ηa ^ 2) * (1 - β₁)) +
    3 * Du1 ^ 2 * Dφ / ((1 - η₁ ^ 2) * (1 - β₁) ^ 3) +
    3 * ρa ^ 2 * Db1 ^ 2 * Dφ / ((1 - ηa ^ 2) * (1 - β₁)) +
    DΔu2 * Dφ / (1 - β₁) +
    (Du1 / ((1 - β₁) * (1 - η₁) ^ 2) + ρa * Db1 / (1 - ηa) ^ 2) *
      (Real.sqrt (1 - β₂) * Du1 * DΔ / (2 * α₁Minus * (1 - Real.sqrt β₂) * (1 - β₁))) +
    (Du1 / ((1 - β₁) * (1 - η₁) * (1 - ηa)) + ρa * Db1 / (1 - ηa) ^ 2) *
      (DΔ * ρa / (2 * (1 - β₁)))

lemma danC2_def (β₁ β₂ η₁ ρa ηa α₁Minus α₁Plus Du1 DΔ DΔu2 Dφ Db1 Db2 : ℝ) :
    danC2 β₁ β₂ η₁ ρa ηa α₁Minus α₁Plus Du1 DΔ DΔu2 Dφ Db1 Db2 =
      2 * ρa * DΔ * ηa / (1 - β₁) +
        Real.sqrt (1 - β₂) * Du1 * DΔ / (α₁Minus * (1 - Real.sqrt β₂) * (1 - β₁)) +
        α₁Plus * (3 + β₁) * Du1 /
          (2 * (1 - β₁) ^ 2 * (1 - β₁ / Real.sqrt β₂) * Real.sqrt (1 - β₂) * (1 - η₁ ^ 2)) +
        ρa * Dφ * (Db1 + Db2) / (2 * (1 - ηa) * (1 - β₁)) +
        Du1 * Dφ / (2 * (1 - η₁) * (1 - β₁) ^ 2) +
        β₁ * Real.sqrt (1 - β₂) * Du1 * DΔ /
          (2 * α₁Minus * (1 - Real.sqrt β₂) * (1 - η₁) ^ 2 * (1 - β₁)) +
        β₁ * ρa * DΔ / (2 * (1 - η₁ * ηa) * (1 - β₁)) +
        ρa * Real.sqrt (1 - β₂) * Du1 * DΔ /
          (2 * α₁Minus * (1 - Real.sqrt β₂) * (1 - ηa) ^ 2 * (1 - β₁)) +
        ρa ^ 2 * DΔ / (2 * (1 - ηa ^ 2) * (1 - β₁)) +
        3 * ρa ^ 2 * Dφ * Db2 / (2 * (1 - ηa ^ 2) * (1 - β₁)) +
        3 * Du1 ^ 2 * Dφ / ((1 - η₁ ^ 2) * (1 - β₁) ^ 3) +
        3 * ρa ^ 2 * Db1 ^ 2 * Dφ / ((1 - ηa ^ 2) * (1 - β₁)) +
        DΔu2 * Dφ / (1 - β₁) +
        (Du1 / ((1 - β₁) * (1 - η₁) ^ 2) + ρa * Db1 / (1 - ηa) ^ 2) *
          (Real.sqrt (1 - β₂) * Du1 * DΔ / (2 * α₁Minus * (1 - Real.sqrt β₂) * (1 - β₁))) +
        (Du1 / ((1 - β₁) * (1 - η₁) * (1 - ηa)) + ρa * Db1 / (1 - ηa) ^ 2) *
          (DΔ * ρa / (2 * (1 - β₁))) := by rw [danC2]

end DANDefinitions

/-! ### Shared Recurrence, Series, and 4D NCV Witness Helpers -/

section DANRecurrenceHelpers

/-- Closed-form expansion of `danMomentum2` as a discounted sum of squared gradients. -/
theorem danMomentum2_eq_sum {N : ℕ} (β₂ : ℝ) (grad : ℕ → Fin N → ℝ) (l : ℕ) (i : Fin N) :
    danMomentum2 β₂ grad l i =
      ∑ p ∈ Finset.Icc 1 l, (1 - β₂) * β₂ ^ (l - p) * (grad p i) ^ 2 := by
  induction l with
  | zero => simp
  | succ k ih =>
      rw [danMomentum2_succ_apply, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1),
        Finset.mul_sum, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [show k + 1 - p = (k - p) + 1 by have := (Finset.mem_Icc.mp hp).2; omega, pow_succ]
      ring

/-- Nonnegativity of `danMomentum2` for `0 ≤ β₂ ≤ 1`. -/
theorem danMomentum2_nonneg {N : ℕ} {β₂ : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ ≤ 1)
    (grad : ℕ → Fin N → ℝ) (l : ℕ) (i : Fin N) : 0 ≤ danMomentum2 β₂ grad l i := by
  rw [danMomentum2_eq_sum]
  exact Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ₂1) (pow_nonneg hβ₂0 _)) (sq_nonneg _)

/-- Upper bound on `|danMomentum1|` as a discounted sum of `|grad p i|`. -/
theorem abs_danMomentum1_le {N : ℕ} {β₁ η₁ : ℝ} (hβ₁0 : 0 ≤ β₁) (hβ₁1 : β₁ ≤ 1)
    (hη₁0 : 0 ≤ η₁) (hη₁1 : η₁ ≤ 1) (grad : ℕ → Fin N → ℝ) (l : ℕ) (i : Fin N) :
    |danMomentum1 β₁ η₁ grad l i| ≤ ∑ p ∈ Finset.Icc 1 l, β₁ ^ (l - p) * |grad p i| := by
  induction l with
  | zero => simp
  | succ k ih =>
      have hk1_0 : 0 ≤ danBeta1 β₁ η₁ (k + 1) := by
        rw [danBeta1_def]; exact mul_nonneg hβ₁0 (pow_nonneg hη₁0 _)
      have hk1_le : danBeta1 β₁ η₁ (k + 1) ≤ β₁ := by
        rw [danBeta1_def]; exact mul_le_of_le_one_right hβ₁0 (pow_le_one₀ hη₁0 hη₁1)
      rw [danMomentum1_succ_apply, Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.sub_self,
        pow_zero, one_mul]
      calc |danBeta1 β₁ η₁ (k + 1) * danMomentum1 β₁ η₁ grad k i +
              (1 - danBeta1 β₁ η₁ (k + 1)) * grad (k + 1) i|
          ≤ danBeta1 β₁ η₁ (k + 1) * |danMomentum1 β₁ η₁ grad k i| +
              (1 - danBeta1 β₁ η₁ (k + 1)) * |grad (k + 1) i| := by
            refine (abs_add_le _ _).trans_eq ?_
            rw [abs_mul, abs_mul, abs_of_nonneg hk1_0,
              abs_of_nonneg (by linarith : 0 ≤ 1 - danBeta1 β₁ η₁ (k + 1))]
        _ ≤ β₁ * (∑ p ∈ Finset.Icc 1 k, β₁ ^ (k - p) * |grad p i|) + 1 * |grad (k + 1) i| := by
            have h1 := mul_le_mul hk1_le ih (abs_nonneg _) hβ₁0
            have h2 := mul_le_mul_of_nonneg_right (by linarith : 1 - danBeta1 β₁ η₁ (k + 1) ≤ 1)
              (abs_nonneg (grad (k + 1) i))
            linarith
        _ = (∑ p ∈ Finset.Icc 1 k, β₁ ^ (k + 1 - p) * |grad p i|) + |grad (k + 1) i| := by
            rw [one_mul, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hp_le : p ≤ k := (Finset.mem_Icc.mp hp).2
            rw [show k + 1 - p = (k - p) + 1 by omega, pow_succ']
            ring

/-- Shifting-difference identity `∑_{l=1}^L (A l - B l) = A 1 - B L + ∑_{l=2}^L (A l - B(l-1))`.
-/
theorem sum_Icc_sub_shift (L : ℕ) (hL : 1 ≤ L) (A B : ℕ → ℝ) :
    ∑ l ∈ Finset.Icc 1 L, (A l - B l) = A 1 - B L + ∑ l ∈ Finset.Icc 2 L, (A l - B (l - 1)) := by
  induction L, hL using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih,
        Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), Nat.add_sub_cancel]
      ring

/-- Double-sum interchange over the triangle `1 ≤ p ≤ l ≤ L`. -/
theorem sum_Icc_Icc_swap (L : ℕ) (f : ℕ → ℕ → ℝ) :
    ∑ l ∈ Finset.Icc 1 L, ∑ p ∈ Finset.Icc 1 l, f p l =
      ∑ p ∈ Finset.Icc 1 L, ∑ l ∈ Finset.Icc p L, f p l := by
  induction L with
  | zero => simp
  | succ L ih =>
      have hlhs :
          ∑ l ∈ Finset.Icc 1 (L + 1), ∑ p ∈ Finset.Icc 1 l, f p l =
            (∑ l ∈ Finset.Icc 1 L, ∑ p ∈ Finset.Icc 1 l, f p l) +
              (∑ p ∈ Finset.Icc 1 L, f p (L + 1) + f (L + 1) (L + 1)) := by
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ L + 1),
          Finset.sum_Icc_succ_top (f := fun p ↦ f p (L + 1)) (by omega : 1 ≤ L + 1)]
      have hrhs :
          ∑ p ∈ Finset.Icc 1 (L + 1), ∑ l ∈ Finset.Icc p (L + 1), f p l =
            (∑ p ∈ Finset.Icc 1 L, ∑ l ∈ Finset.Icc p L, f p l) +
              ∑ p ∈ Finset.Icc 1 L, f p (L + 1) + f (L + 1) (L + 1) := by
        rw [Finset.sum_Icc_succ_top (f := fun p ↦ ∑ l ∈ Finset.Icc p (L + 1), f p l)
            (by omega : 1 ≤ L + 1),
          Finset.Icc_self, Finset.sum_singleton]
        have hsplit :
            ∑ p ∈ Finset.Icc 1 L, ∑ l ∈ Finset.Icc p (L + 1), f p l =
              (∑ p ∈ Finset.Icc 1 L, ∑ l ∈ Finset.Icc p L, f p l) +
                ∑ p ∈ Finset.Icc 1 L, f p (L + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          exact Finset.sum_Icc_succ_top (f := f p)
            ((Finset.mem_Icc.mp hp).2.trans (Nat.le_succ L))
        rw [hsplit]
      rw [hlhs, hrhs, ih]
      ring

/-- Geometric series bound `∑_{l=p}^L r^{l-p} ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
theorem sum_Icc_sub_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (p L : ℕ) :
    ∑ l ∈ Finset.Icc p L, r ^ (l - p) ≤ 1 / (1 - r) := by
  by_cases hpL : L < p
  · rw [Finset.Icc_eq_empty_of_lt hpL, Finset.sum_empty]
    exact div_nonneg zero_le_one (sub_pos.mpr hr1).le
  · push Not at hpL
    have hid : (1 - r) * ∑ l ∈ Finset.Icc p L, r ^ (l - p) = 1 - r ^ (L + 1 - p) := by
      induction L, hpL using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
          rw [Finset.sum_Icc_succ_top (a := p) (b := k) (by omega : p ≤ k + 1), mul_add, ih,
            show k + 1 - p = (k - p) + 1 by omega,
            show k + 1 + 1 - p = (k - p) + 1 + 1 by omega, pow_succ]
          ring
    have hnn : 0 ≤ r ^ (L + 1 - p) := pow_nonneg hr0 _
    rw [le_div_iff₀ (sub_pos.mpr hr1), mul_comm]
    linarith

/-- Reversed geometric series bound `∑_{p=1}^l r^{l-p} ≤ 1 / (1 - r)` for `0 ≤ r < 1`. -/
theorem sum_Icc_rev_geom_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (l : ℕ) :
    ∑ p ∈ Finset.Icc 1 l, r ^ (l - p) ≤ 1 / (1 - r) := by
  induction l with
  | zero => simp [hr1.le]
  | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), Nat.sub_self, pow_zero]
      have hshift :
          ∑ p ∈ Finset.Icc 1 k, r ^ (k + 1 - p) = r * ∑ p ∈ Finset.Icc 1 k, r ^ (k - p) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpk : p ≤ k := (Finset.mem_Icc.mp hp).2
        rw [show k + 1 - p = (k - p) + 1 by omega, pow_succ']
      rw [hshift]
      have hmul := mul_le_mul_of_nonneg_left ih hr0
      have h1mr : 0 < 1 - r := sub_pos.mpr hr1
      have hadd : r * (1 / (1 - r)) + 1 = 1 / (1 - r) := by
        field_simp [h1mr.ne']
        ring
      linarith

/-- Geometric tail bound `∑_{l=1}^L r^l ≤ r / (1 - r)` for `0 ≤ r < 1`. -/
theorem sum_Icc_pow_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (L : ℕ) :
    ∑ l ∈ Finset.Icc 1 L, r ^ l ≤ r / (1 - r) := by
  have hid : (1 - r) * ∑ l ∈ Finset.Icc 1 L, r ^ l = r - r ^ (L + 1) := by
    induction L with
    | zero => simp
    | succ k ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), mul_add, ih, pow_succ]
        ring
  have hnn : 0 ≤ r ^ (L + 1) := pow_nonneg hr0 _
  rw [le_div_iff₀ (sub_pos.mpr hr1), mul_comm]
  linarith

/-- Harmonic-sqrt bound `∑_{p=1}^L 1 / √p ≤ 2 √L`. -/
theorem sum_inv_sqrt_Icc_le (L : ℕ) :
    ∑ p ∈ Finset.Icc 1 L, (Real.sqrt p)⁻¹ ≤ 2 * Real.sqrt L := by
  induction L with
  | zero => simp
  | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hrt1 : (Real.sqrt (k + 1 : ℕ))⁻¹ ≤ 2 * (Real.sqrt (k + 1 : ℕ) - Real.sqrt k) := by
        have hle : Real.sqrt k ≤ Real.sqrt (k + 1 : ℕ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
        have hmul : (Real.sqrt (k + 1 : ℕ) - Real.sqrt k) *
            (Real.sqrt (k + 1 : ℕ) + Real.sqrt k) = 1 := by
          nlinarith [Real.mul_self_sqrt hk_nn, Real.mul_self_sqrt hk1_pos.le,
            show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring]
        rw [inv_eq_one_div, div_le_iff₀ (Real.sqrt_pos.mpr hk1_pos)]
        nlinarith [mul_le_mul_of_nonneg_left
          (by linarith : Real.sqrt (k + 1 : ℕ) + Real.sqrt k ≤ 2 * Real.sqrt (k + 1 : ℕ))
          (sub_nonneg.mpr hle)]
      linarith

private lemma nat_le_two_pow_pred {l : ℕ} (hl : 1 ≤ l) : (l : ℝ) ≤ (2 : ℝ) ^ (l - 1) := by
  induction l, hl using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      rw [Nat.add_sub_cancel]
      have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ m => simp [pow_succ, mul_comm]
      rw [hpow]
      push_cast
      linarith

/-- Lower bound `1 / 2^l ≤ √l - √(l - 1)` for `2 ≤ l`. -/
theorem sqrt_sub_sqrt_pred_ge {l : ℕ} (hl : 2 ≤ l) :
    (1 : ℝ) / (2 : ℝ) ^ l ≤ Real.sqrt l - Real.sqrt (l - 1 : ℕ) := by
  have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_one]
  have hl_nn : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hlm1_nn : (0 : ℝ) ≤ (l - 1 : ℕ) := Nat.cast_nonneg _
  have hmul : (Real.sqrt l - Real.sqrt (l - 1 : ℕ)) *
      (Real.sqrt l + Real.sqrt (l - 1 : ℕ)) = 1 := by
    nlinarith [Real.mul_self_sqrt hl_nn, Real.mul_self_sqrt hlm1_nn, hcast]
  have hsqrt_le : Real.sqrt (l - 1 : ℕ) ≤ Real.sqrt l :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le l 1)
  have hl_ge1 : (1 : ℝ) ≤ l := by exact_mod_cast (by omega : 1 ≤ l)
  have hl_sq : (l : ℝ) ≤ (l : ℝ) ^ 2 := by nlinarith
  have hsqrt_l : Real.sqrt l ≤ (l : ℝ) := Real.sqrt_le_iff.mpr ⟨hl_nn, hl_sq⟩
  have h2l : Real.sqrt l + Real.sqrt (l - 1 : ℕ) ≤ (2 : ℝ) ^ l := by
    have hpow_le := nat_le_two_pow_pred (by omega : 1 ≤ l)
    have hpow_eq : (2 : ℝ) ^ l = 2 * (2 : ℝ) ^ (l - 1) := by
      cases l with
      | zero => omega
      | succ m => simp [pow_succ, mul_comm]
    linarith
  rw [div_le_iff₀ (by positivity)]
  calc (1 : ℝ) = (Real.sqrt l - Real.sqrt (l - 1 : ℕ)) *
          (Real.sqrt l + Real.sqrt (l - 1 : ℕ)) := hmul.symm
    _ ≤ (Real.sqrt l - Real.sqrt (l - 1 : ℕ)) * (2 : ℝ) ^ l :=
        mul_le_mul_of_nonneg_left h2l (sub_nonneg.mpr hsqrt_le)

/-- Canonical two-sensor 4D NCV measurement information family `M_n = diag(1_{i.1 = n})`. -/
def ncvTwoSensorM (n : Fin 2) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
  Matrix.diagonal fun i : Fin 2 × Fin 2 ↦ if i.1 = n then (1 : ℝ) else 0

lemma ncvTwoSensorM_def (n : Fin 2) :
    ncvTwoSensorM n = Matrix.diagonal fun i : Fin 2 × Fin 2 ↦ if i.1 = n then (1 : ℝ) else 0 := by
  rw [ncvTwoSensorM]

@[simp]
lemma ncvTwoSensorM_apply (n : Fin 2) (i j : Fin 2 × Fin 2) :
    ncvTwoSensorM n i j =
      if i = j then (if i.1 = n then (1 : ℝ) else 0) else 0 := by
  rw [ncvTwoSensorM_def, Matrix.diagonal_apply]

/-- Each `ncvTwoSensorM n` is positive semidefinite. -/
theorem ncvTwoSensorM_posSemidef (n : Fin 2) : (ncvTwoSensorM n).PosSemidef := by
  rw [ncvTwoSensorM_def, Matrix.posSemidef_diagonal_iff]
  intro i
  split_ifs <;> norm_num

/-- Total FIM of the two-sensor 4D NCV model with `J_P = I₄`. -/
theorem ncvTwoSensor_totalFIM_eq (u : Fin 2 → ℝ) :
    (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) + ∑ k : Fin 2, u k • ncvTwoSensorM k =
      Matrix.diagonal fun i : Fin 2 × Fin 2 ↦ if i.1 = 0 then 1 + u 0 else 1 + u 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]

/-- Closed-form `logDetCost` on the two-sensor 4D NCV model when `u ≥ 0`. -/
theorem ncvTwoSensor_logDetCost_eq {u : Fin 2 → ℝ} (h0 : 0 ≤ u 0) (h1 : 0 ≤ u 1) :
    logDetCost (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) ncvTwoSensorM u =
      -2 * Real.log (1 + u 0) - 2 * Real.log (1 + u 1) := by
  rw [logDetCost_def, ncvTwoSensor_totalFIM_eq, Matrix.det_diagonal]
  have hprod :
      (∏ i : Fin 2 × Fin 2, if i.1 = 0 then 1 + u 0 else 1 + u 1) =
        (1 + u 0) ^ 2 * (1 + u 1) ^ 2 := by
    simp [Fintype.prod_prod_type, Fin.prod_univ_two]
    ring
  rw [hprod, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  norm_num
  ring

/-- Gradient of `logDetCost` at the symmetric midpoint `u = ![1/2, 1/2]` on the two-sensor
4D NCV model equals `(-4 / 3, -4 / 3)`. -/
theorem ncvTwoSensor_grad_uHalf :
    gradLogDetCost (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) ncvTwoSensorM
        (fun _ ↦ (1 / 2 : ℝ)) =
      fun _ ↦ (-4 / 3 : ℝ) := by
  have hJ : (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) +
        ∑ k : Fin 2, (1 / 2 : ℝ) • ncvTwoSensorM k =
      (3 / 2 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two] <;> norm_num
  have hJinv : ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) +
        ∑ k : Fin 2, (1 / 2 : ℝ) • ncvTwoSensorM k)⁻¹ =
      (2 / 3 : ℝ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) := by
    rw [hJ]
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fintype.sum_prod_type]
  ext n
  fin_cases n <;>
    · rw [gradLogDetCost_apply, hJinv]
      simp [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
      norm_num

/-- Squared Euclidean diameter of `snSimplexSet 2 1` equals `2`. -/
theorem snSimplex_fin2_diam {u v : Fin 2 → ℝ}
    (hu : u ∈ snSimplexSet 2 1) (hv : v ∈ snSimplexSet 2 1) :
    ∑ i : Fin 2, (u i - v i) ^ 2 ≤ 2 := by
  have hub := (mem_snSimplexSet_iff.mp hu).2
  have hvb := (mem_snSimplexSet_iff.mp hv).2
  rw [Fin.sum_univ_two]
  have h0 : (u 0 - v 0) ^ 2 ≤ 1 := by nlinarith [hub 0, hvb 0]
  have h1 : (u 1 - v 1) ^ 2 ≤ 1 := by nlinarith [hub 1, hvb 1]
  linarith

end DANRecurrenceHelpers

end Papers.arxiv_2307_04977
