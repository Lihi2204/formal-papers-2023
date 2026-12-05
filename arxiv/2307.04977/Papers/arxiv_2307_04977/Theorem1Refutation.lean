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

public import Papers.arxiv_2307_04977.DANDefs

import Mathlib.Analysis.Matrix.Order

/-!
# Case-2 Refutation of Theorem 1 and Appendix A Fallacies (`arXiv:2307.04977v1`)

Formalizes the non-vacuity witness and Case-2 disproof of Theorem 1
for the penalized Majorization-Minimization (MM) objective `mmCost`, the missing-hypothesis
counterexample in the convex regime (`ρ = 0`), and the four Appendix A proof fallacy
counterexamples from Section III-B and Appendix A of Lei Xie,
Hengtao He, Shenghui Song, and Yonina C. Eldar, *Model-Driven Sensing-Node Selection and Power
Allocation for Tracking Maneuvering Targets in Perceptive Mobile Networks*, `arXiv:2307.04977v1`.

All results are proved under standard Lean axioms.

## Main declarations

- **Theorem 1 non-vacuity and Case-2 refutations**: `isMinOn_mmCost_uOneZero`,
  `theorem1_nonvacuity_witness`, `theorem1_refuted_penalized`, `theorem1_universal_false`,
  `theorem1_refuted_convex_missing_hypotheses`.
- **Appendix A fallacy counterexamples**: `appendixA_term1_L1879_false`,
  `appendixA_term2_L1893_false`, `appendixA_term4_L1999_false`, `appendixA_nu_sign_L1813_false`.

## Source correspondence

Compiled `main.tex` (`arXiv:2307.04977v1`):
- Section III-B (`main.tex:1161-1257`): DAN regret `R_L`, Theorem 1,
  and claimed constants `C_1`, `C_2`.
- Appendix A (`main.tex:1725-2095`): regret proof steps.

## Formalization Notes

- **Erratum 5 (`main.tex:1190-1257`)**: Theorem 1 is false on the
  penalized MM cost `mmCost` (`ρ > 0`), even when every stated §II/§III/Theorem 1 hypothesis
  (including `β₁ < √β₂`, full inner ADMM fixed-point optimality for both `danDStar` and
  `admmLinearTermRepaired`, binary global optimality `uStar ∈ snBinarySet`, and exact
  `IsGreatest` maxima for `Du1`, `Dφ`, `Db1`, `Db2`, `DΔ`, `DΔu2`) holds jointly
  (`theorem1_nonvacuity_witness`, `theorem1_universal_false`): the DAN fixed point
  `u_l = ![1/2, 1/2]` incurs linear regret `R_L ≥ 990 * L` relative to the global minimizer
  `![1, 0]` (`isMinOn_mmCost_uOneZero`), violating `C_1 √20 + C_2` at `L = 20`
  (`theorem1_refuted_penalized`).
- **Erratum 6 (`main.tex:1190-1257`, convex missing hypotheses)**: even for convex `logDetCost`
  (`ρ = 0`), Theorem 1 omits the required constraint `β₁ < √β₂`; taking `β₁ = 1/2 > 1/3 = √β₂`
  makes `C_1 √20 + C_2 < 0 = R_20` (`theorem1_refuted_convex_missing_hypotheses`).
- **Erratum 7 (`main.tex:1813, 1879, 1893, 1999`)**: Appendix A contains four independent
  errors: `∑ (φ_{l,i} - φ_{l-1,i}) ≤ 2 D_φ` (`appendixA_term1_L1879_false`),
  `∏_{q=1}^{l-p} β_{1,l-q+1} ≤ β_1^{l-p} η_1^l` at `p = l` (`appendixA_term2_L1893_false`),
  missing dimension factor `N` in `∑ φ_{l,i}^{-1} ≤ D_φ` (`appendixA_term4_L1999_false`), and
  sign error multiplying Young's bound by `ν_l` when `ν_l < 0` (`appendixA_nu_sign_L1813_false`).
-/

public section

namespace Papers.arxiv_2307_04977

open scoped BigOperators Matrix

/-! ### Non-Vacuity and Case-2 Disproofs of Theorem 1 (`main.tex:1189-1257`) -/

section Theorem1Refutation

private lemma witness_exp_neg_fifty_lt : Real.exp (-50 : ℝ) < 1 / 10 ^ 14 := by
  have hexp1 : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
  have hexp50 : (2 : ℝ) ^ 50 < Real.exp 50 := by
    have hpow : (Real.exp 1) ^ 50 = Real.exp 50 := by rw [← Real.exp_nat_mul]; norm_num
    exact hpow ▸ pow_lt_pow_left₀ hexp1 (by norm_num) (by norm_num)
  have hpow50 : (10 : ℝ) ^ 14 < (2 : ℝ) ^ 50 := by norm_num
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 50) (by positivity)]
  linarith [show (1 / (1 / (10 : ℝ) ^ 14)) = (10 : ℝ) ^ 14 by norm_num]

private lemma witness_mmCost_pair_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    let JP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let u₀ : Fin 2 → ℝ := fun n ↦ if n = 0 then (1 : ℝ) else 0
    let ux : Fin 2 → ℝ := ![x, 1 - x]
    999 * x ≤ mmCost JP ncvTwoSensorM 1000 100 ux - mmCost JP ncvTwoSensorM 1000 100 u₀ := by
  intro JP u₀ ux
  have hlog : -x ≤ logDetCost JP ncvTwoSensorM ux - logDetCost JP ncvTwoSensorM u₀ := by
    rw [ncvTwoSensor_logDetCost_eq (by simpa [ux] using hx0) (by simp [ux]; linarith),
      ncvTwoSensor_logDetCost_eq (by simp [u₀]) (by simp [u₀])]
    simp only [ux, Matrix.cons_val_zero, Matrix.cons_val_one, u₀, ↓reduceIte, one_ne_zero,
      add_zero, Real.log_one, mul_zero, sub_zero]
    have h1x : 0 < 1 + x := by linarith
    have h2x : 0 < 2 - x := by linarith
    have hlog_le := Real.log_le_sub_one_of_pos (by positivity : 0 < (1 + x) * (2 - x) / 2)
    have hlog_eq : Real.log ((1 + x) * (2 - x) / 2) =
        Real.log (1 + x) + Real.log (2 - x) - Real.log 2 := by
      rw [Real.log_div (mul_ne_zero h1x.ne' h2x.ne') (by norm_num),
        Real.log_mul h1x.ne' h2x.ne']
    have hquad : (1 + x) * (2 - x) / 2 - 1 ≤ x / 2 := by nlinarith [sq_nonneg x]
    rw [show 1 + (1 - x) = 2 - x by ring, show (1 : ℝ) + 1 = 2 by norm_num]
    linarith
  have hl0 : x ≤ l0Approx 100 ux - l0Approx 100 u₀ := by
    let uMid : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let u01 : Fin 2 → ℝ := ![0, 1]
    have hcomb : ux = (1 - 2 * x) • u01 + (2 * x) • uMid := by
      ext i; fin_cases i <;> simp [ux, u01, uMid] <;> ring
    have hconc := (concaveOn_l0Approx (N := 2) 100).2 (Set.mem_univ u01) (Set.mem_univ uMid)
      (by linarith : 0 ≤ 1 - 2 * x) (by linarith : 0 ≤ 2 * x) (by ring)
    rw [← hcomb] at hconc
    have hl0_u₀ : l0Approx 100 u₀ = l0Approx 100 u01 := by
      simp [l0Approx_def, Fin.sum_univ_two, u₀, u01]; ring
    have hdiff_mid : 1 / 2 ≤ l0Approx 100 uMid - l0Approx 100 u01 := by
      simp only [l0Approx_def, Fin.sum_univ_two, uMid, u01, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_zero, Real.exp_zero, sub_self, zero_add, mul_one]
      have hexp50 : Real.exp (-50 : ℝ) < 1 / 4 := lt_trans witness_exp_neg_fifty_lt (by norm_num)
      have hexp100 : 0 ≤ Real.exp (-100 : ℝ) := (Real.exp_pos _).le
      linarith [show (-100 : ℝ) * (1 / 2) = -50 by norm_num,
        show (-100 : ℝ) * 1 = -100 by norm_num]
    rw [hl0_u₀]
    simp only [smul_eq_mul] at hconc
    have hgap : 2 * x * (l0Approx 100 uMid - l0Approx 100 u01) ≤
        l0Approx 100 ux - l0Approx 100 u01 := by linarith
    exact (by nlinarith : x ≤ 2 * x * (l0Approx 100 uMid - l0Approx 100 u01)).trans hgap
  simp only [mmCost_def]
  linarith

/-- Global optimality of `![1, 0]` for the penalized 4D NCV + 2-SN MM cost
`mmCost 1 ncvTwoSensorM 1000 100` on `snSimplexSet 2 1` (`main.tex:735`). -/
theorem isMinOn_mmCost_uOneZero :
    let JP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let uOneZero : Fin 2 → ℝ := fun n ↦ if n = 0 then (1 : ℝ) else 0
    uOneZero ∈ snBinarySet 2 1 ∧ uOneZero ∈ snSimplexSet 2 1 ∧
      IsMinOn (mmCost JP ncvTwoSensorM 1000 100) (snSimplexSet 2 1) uOneZero := by
  intro JP uOneZero
  have hbin : uOneZero ∈ snBinarySet 2 1 :=
    mem_snBinarySet_iff.mpr ⟨by simp [uOneZero], fun n ↦ by fin_cases n <;> simp [uOneZero]⟩
  have hsimp : uOneZero ∈ snSimplexSet 2 1 :=
    mem_snSimplexSet_iff.mpr ⟨by simp [uOneZero], fun n ↦ by fin_cases n <;> simp [uOneZero]⟩
  refine ⟨hbin, hsimp, fun u hu ↦ ?_⟩
  rcases mem_snSimplexSet_iff.mp hu with ⟨hu_sum, hu_box⟩
  rw [Fin.sum_univ_two] at hu_sum
  have hsymm : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      mmCost JP ncvTwoSensorM 1000 100 ![a, b] =
        mmCost JP ncvTwoSensorM 1000 100 ![b, a] := fun a b ha hb ↦ by
    have hL1 := ncvTwoSensor_logDetCost_eq (u := ![a, b]) (by simpa using ha) (by simpa using hb)
    have hL2 := ncvTwoSensor_logDetCost_eq (u := ![b, a]) (by simpa using hb) (by simpa using ha)
    dsimp only [JP]
    rw [mmCost_def, mmCost_def, hL1, hL2]
    simp only [l0Approx_def, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  rcases le_total (u 0) (u 1) with h01 | h10
  · have hu_eq : u = ![u 0, 1 - u 0] := by ext i; fin_cases i <;> simp; linarith
    change mmCost JP ncvTwoSensorM 1000 100 uOneZero ≤ mmCost JP ncvTwoSensorM 1000 100 u
    rw [hu_eq]
    linarith [witness_mmCost_pair_ge (hu_box 0).1 (by linarith), (hu_box 0).1]
  · have hu_eq : u = ![1 - u 1, u 1] := by ext i; fin_cases i <;> simp; linarith
    change mmCost JP ncvTwoSensorM 1000 100 uOneZero ≤ mmCost JP ncvTwoSensorM 1000 100 u
    rw [hu_eq, hsymm (1 - u 1) (u 1) (by linarith) (hu_box 1).1]
    linarith [witness_mmCost_pair_ge (hu_box 1).1 (by linarith), (hu_box 1).1]

private lemma witness_mHat_const {β₁ η₁ : ℝ} {grad : ℕ → Fin 2 → ℝ} {c : ℝ}
    (hgrad : ∀ l, grad l = fun _ ↦ c) (l : ℕ) :
    ∃ m : ℝ, danMomentum1 β₁ η₁ grad l = fun _ ↦ m := by
  induction l with
  | zero => exact ⟨0, by rw [danMomentum1_zero]; rfl⟩
  | succ l ih =>
      rcases ih with ⟨m, hm⟩
      exact ⟨danBeta1 β₁ η₁ (l + 1) * m + (1 - danBeta1 β₁ η₁ (l + 1)) * c,
        funext fun i ↦ by rw [danMomentum1_succ_apply, hm, hgrad (l + 1)]⟩

private lemma witness_vHat_eq {β₂ : ℝ} {grad : ℕ → Fin 2 → ℝ} {c : ℝ}
    (hgrad : ∀ l, grad l = fun _ ↦ c) (l : ℕ) (i : Fin 2) :
    danMomentum2 β₂ grad l i = (1 - β₂ ^ l) * c ^ 2 := by
  induction l with
  | zero => simp
  | succ l ih => rw [danMomentum2_succ_apply, ih, hgrad (l + 1)]; dsimp only; ring

private lemma witness_phi_mono {β₂ ρa : ℝ} (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1) (hρa : 0 ≤ ρa)
    (hρa_le : ρa ≤ 1 / 4) {grad : ℕ → Fin 2 → ℝ} {c : ℝ}
    (hgrad : ∀ l, grad l = fun _ ↦ c) (hc : (8 / 9 : ℝ) ≤ |c| * Real.sqrt (1 - β₂))
    (l : ℕ) (hl : 2 ≤ l) (i : Fin 2) :
    danPhiInv ρa (1 / 2) (fun _ ↦ 1) (danMomentum2 β₂ grad) l i ≤
      danPhiInv ρa (1 / 2) (fun _ ↦ 1) (danMomentum2 β₂ grad) (l - 1) i := by
  let vHat := danMomentum2 β₂ grad
  have hv_nonneg : ∀ k, 0 ≤ vHat k i := fun k ↦ by
    dsimp only [vHat]; rw [witness_vHat_eq hgrad]
    exact mul_nonneg (sub_nonneg.mpr (pow_le_one₀ hβ₂0 hβ₂1.le)) (sq_nonneg c)
  have hv_mono : vHat (l - 1) i ≤ vHat l i := by
    dsimp only [vHat]; rw [witness_vHat_eq hgrad (l - 1), witness_vHat_eq hgrad l]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_left (pow_le_pow_of_le_one hβ₂0 hβ₂1.le (Nat.sub_le l 1)) 1) (sq_nonneg c)
  have hv_lb : (64 / 81 : ℝ) ≤ vHat (l - 1) i := by
    have hv1 : (64 / 81 : ℝ) ≤ vHat 1 i := by
      dsimp only [vHat]; rw [witness_vHat_eq hgrad 1, pow_one]
      have hsq : (8 / 9 : ℝ) ^ 2 ≤ (|c| * Real.sqrt (1 - β₂)) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hc 2
      rw [mul_pow, sq_abs, Real.sq_sqrt (by linarith)] at hsq; linarith
    have hv_k : vHat 1 i ≤ vHat (l - 1) i := by
      dsimp only [vHat]; rw [witness_vHat_eq hgrad 1, witness_vHat_eq hgrad (l - 1), pow_one]
      have hpow : β₂ ^ (l - 1) ≤ β₂ := by
        simpa [pow_one] using pow_le_pow_of_le_one hβ₂0 hβ₂1.le (by omega : 1 ≤ l - 1)
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left hpow 1) (sq_nonneg c)
    linarith
  have hsqrt_v_lb : (8 / 9 : ℝ) ≤ Real.sqrt (vHat l i) := by
    rw [show (8 / 9 : ℝ) = Real.sqrt (64 / 81) by
      rw [show (64 / 81 : ℝ) = (8 / 9) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (hv_lb.trans hv_mono)
  have hphi_pos : 0 < danPhiDiag ρa (1 / 2) (fun _ ↦ 1) vHat (l - 1) i := by
    rw [danPhiDiag_apply, danStepSize_def, danRhoA_def, abs_of_nonneg (hv_nonneg _)]
    have hlm1 : (0 : ℝ) < Real.sqrt (l - 1 : ℕ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < l - 1))
    have hrt_pos : 0 < Real.sqrt (vHat (l - 1) i) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hphi_le :
      danPhiDiag ρa (1 / 2) (fun _ ↦ 1) vHat (l - 1) i ≤
        danPhiDiag ρa (1 / 2) (fun _ ↦ 1) vHat l i := by
    rw [danPhiDiag_apply, danPhiDiag_apply, danStepSize_def, danStepSize_def, danRhoA_def,
      danRhoA_def, abs_of_nonneg (hv_nonneg (l - 1)), abs_of_nonneg (hv_nonneg l)]
    have hdiv_eq : ∀ a b : ℝ, a / (1 / b) = b * a := fun a b ↦ by
      rw [div_div_eq_mul_div, div_one, mul_comm]
    rw [hdiv_eq, hdiv_eq]
    have h1 : Real.sqrt (l - 1 : ℕ) * Real.sqrt (vHat (l - 1) i) ≤
        Real.sqrt (l - 1 : ℕ) * Real.sqrt (vHat l i) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hv_mono) (Real.sqrt_nonneg _)
    have h2 : (8 / 9 : ℝ) * (1 / 2 : ℝ) ^ l ≤
        (Real.sqrt l - Real.sqrt (l - 1 : ℕ)) * Real.sqrt (vHat l i) := by
      calc (8 / 9 : ℝ) * (1 / 2 : ℝ) ^ l
          ≤ (8 / 9 : ℝ) * (Real.sqrt l - Real.sqrt (l - 1 : ℕ)) := by
            apply mul_le_mul_of_nonneg_left _ (by norm_num)
            simpa [one_div, inv_pow] using sqrt_sub_sqrt_pred_ge hl
        _ ≤ Real.sqrt (vHat l i) * (Real.sqrt l - Real.sqrt (l - 1 : ℕ)) :=
            mul_le_mul_of_nonneg_right hsqrt_v_lb
              (sub_nonneg.mpr (Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le l 1)))
        _ = (Real.sqrt l - Real.sqrt (l - 1 : ℕ)) * Real.sqrt (vHat l i) := mul_comm _ _
    have hpow_diff : ρa * (1 / 2 : ℝ) ^ (l - 1) - ρa * (1 / 2 : ℝ) ^ l = ρa * (1 / 2 : ℝ) ^ l := by
      have hpow : (1 / 2 : ℝ) ^ (l - 1) = 2 * (1 / 2 : ℝ) ^ l := by
        cases l with | zero => omega | succ m => simp [pow_succ]; ring
      rw [hpow]; ring
    have hrho_le : ρa * (1 / 2 : ℝ) ^ l ≤ (8 / 9 : ℝ) * (1 / 2 : ℝ) ^ l :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  rw [danPhiInv_apply, danPhiInv_apply]
  exact inv_anti₀ hphi_pos hphi_le

private lemma witness_dan_step_const {N : ℕ} (hN : 0 < N) {φInv dStar : Fin N → ℝ}
    (hφ : ∀ i, 0 < φInv i) (u : Fin N → ℝ) {d0 : ℝ} (hd : ∀ i, dStar i = d0) :
    danUpdate u φInv dStar = u := by
  ext i
  rw [danUpdate_apply]
  have hsum_pos : 0 < ∑ j : Fin N, φInv j :=
    Finset.sum_pos (fun j _ ↦ hφ j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hν : danNu φInv dStar = d0 := by
    rw [danNu_def]; simp_rw [hd, ← Finset.sum_mul, mul_div_cancel_left₀ _ hsum_pos.ne']
  rw [hd i, hν, sub_self, mul_zero, sub_zero]

private lemma witness_admm_fixed_point {ρ γ ρa ηa β₁ β₂ η₁ : ℝ}
    (hρa : 0 < ρa) (hηa : 0 < ηa) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (l : ℕ) (hl : 1 ≤ l) :
    let JP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let uHalf : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let grad : ℕ → Fin 2 → ℝ := fun _ ↦ gradLogDetCost JP ncvTwoSensorM uHalf
    let mHat := danMomentum1 β₁ η₁ grad l
    let vHat := danMomentum2 β₂ grad
    let αbar : ℕ → ℝ := fun _ ↦ 1
    let ρaL := danRhoA ρa ηa l
    let zStar : Fin 2 → ℝ := fun _ ↦ (ρ / ρaL) * gradL0Approx γ uHalf 0
    let T : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal fun i ↦ Real.sqrt |vHat l i| / danStepSize αbar l
    T.PosDef ∧
      T + ρaL • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.diagonal (danPhiDiag ρa ηa αbar vHat l) ∧
      danInnerStep ρ ρaL γ T uHalf mHat (uHalf, uHalf, zStar) = (uHalf, uHalf, zStar) ∧
      uHalf = vUpdateClosedForm ρ ρaL γ uHalf uHalf zStar ∧
      IsMinOn (fun v ↦ admmAugLag JP ncvTwoSensorM ρ γ T uHalf ρaL uHalf v zStar)
        {v : Fin 2 → ℝ | ∀ n, 0 ≤ v n ∧ v n ≤ 1} uHalf ∧
      zStar = zUpdate uHalf uHalf zStar ∧
      uHalf = uUpdateClosedForm T ρaL uHalf
        (admmLinearTermRepaired JP ncvTwoSensorM uHalf ρaL uHalf zStar) ∧
      IsMinOn (fun u ↦ admmAugLag JP ncvTwoSensorM ρ γ T uHalf ρaL u uHalf zStar)
        {u : Fin 2 → ℝ | ∑ n : Fin 2, u n = 1} uHalf ∧
      uHalf = uUpdateClosedForm T ρaL uHalf (danDStar mHat ρaL uHalf zStar) ∧
      uHalf = danUpdate uHalf (danPhiInv ρa ηa αbar vHat l) (danDStar mHat ρaL uHalf zStar) := by
  intro JP uHalf grad mHat vHat αbar ρaL zStar T
  have hgrad_c : ∀ k, grad k = fun _ ↦ (-4 / 3 : ℝ) := fun _ ↦ ncvTwoSensor_grad_uHalf
  have hρaL_pos : 0 < ρaL := by
    dsimp only [ρaL]; rw [danRhoA_def]; exact mul_pos hρa (pow_pos hηa l)
  have hv_pos : ∀ i : Fin 2, 0 < vHat l i := fun i ↦ by
    dsimp only [vHat]; rw [witness_vHat_eq hgrad_c l i]
    have h1 : β₂ ^ l < 1 := pow_lt_one₀ hβ₂0 hβ₂1 (by omega); nlinarith
  have hstep_pos : 0 < danStepSize αbar l := by
    rw [danStepSize_def]
    exact div_pos (by norm_num : (0 : ℝ) < αbar l)
      (Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < l)))
  have hT_pd : T.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦
    div_pos (Real.sqrt_pos.mpr (abs_pos.mpr (hv_pos i).ne')) hstep_pos
  have hT_phi : T + ρaL • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.diagonal (danPhiDiag ρa ηa αbar vHat l) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [T, danPhiDiag_apply, ρaL]
  have hv_eq : uHalf = vUpdateClosedForm ρ ρaL γ uHalf uHalf zStar := by
    ext n; rw [vUpdateClosedForm_apply]
    have hg_eq : gradL0Approx γ uHalf n = gradL0Approx γ uHalf 0 := by
      simp [gradL0Approx_apply, uHalf]
    dsimp only [zStar]; rw [hg_eq]; norm_num [uHalf]
  have hv_min : IsMinOn (fun v ↦ admmAugLag JP ncvTwoSensorM ρ γ T uHalf ρaL uHalf v zStar)
      {v : Fin 2 → ℝ | ∀ n, 0 ≤ v n ∧ v n ≤ 1} uHalf := by
    have h := (isMinOn_vUpdateClosedForm JP ncvTwoSensorM ρ γ T uHalf hρaL_pos uHalf zStar).2.1
    rwa [← hv_eq] at h
  have hz_eq : zStar = zUpdate uHalf uHalf zStar := by ext n; simp [zUpdate_apply]
  have hconst_update : ∀ c0 : ℝ, uHalf = uUpdateClosedForm T ρaL uHalf (fun _ ↦ c0) := fun c0 ↦ by
    let Φ := T + ρaL • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    have hΦinv_eq : Φ⁻¹ = Matrix.diagonal (danPhiInv ρa ηa αbar vHat l) := by
      rw [show Φ = Matrix.diagonal (danPhiDiag ρa ηa αbar vHat l) from hT_phi]
      refine Matrix.inv_eq_right_inv ?_; rw [Matrix.diagonal_mul_diagonal]
      ext i j; by_cases hij : i = j
      · subst hij
        have hpos : 0 < danPhiDiag ρa ηa αbar vHat l i := by rw [danPhiDiag_apply]; positivity
        rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, danPhiInv_apply,
          mul_inv_cancel₀ hpos.ne']
      · simp [hij]
    have hsum_pos : 0 < ∑ i : Fin 2, danPhiInv ρa ηa αbar vHat l i :=
      Finset.sum_pos (fun i _ ↦ by rw [danPhiInv_apply, danPhiDiag_apply]; positivity)
        ⟨0, Finset.mem_univ 0⟩
    ext n; rw [uUpdateClosedForm_apply]; dsimp only
    change uHalf n = uHalf n - (Φ⁻¹ *ᵥ ((fun _ ↦ c0) -
      (((fun _ ↦ 1) ⬝ᵥ (Φ⁻¹ *ᵥ (fun _ ↦ c0))) /
        ((fun _ ↦ 1) ⬝ᵥ (Φ⁻¹ *ᵥ (fun _ ↦ 1)))) • (fun _ ↦ 1))) n
    rw [hΦinv_eq]
    have hmul_c : (Matrix.diagonal (danPhiInv ρa ηa αbar vHat l)) *ᵥ (fun _ ↦ c0) =
        fun i ↦ danPhiInv ρa ηa αbar vHat l i * c0 :=
      funext fun i ↦ by simp [Matrix.mulVec_diagonal]
    have hmul_1 : (Matrix.diagonal (danPhiInv ρa ηa αbar vHat l)) *ᵥ (fun _ ↦ (1 : ℝ)) =
        danPhiInv ρa ηa αbar vHat l := funext fun i ↦ by simp [Matrix.mulVec_diagonal]
    have hν : ((fun _ ↦ (1 : ℝ)) ⬝ᵥ
          ((Matrix.diagonal (danPhiInv ρa ηa αbar vHat l)) *ᵥ (fun _ ↦ c0))) /
        ((fun _ ↦ (1 : ℝ)) ⬝ᵥ
          ((Matrix.diagonal (danPhiInv ρa ηa αbar vHat l)) *ᵥ (fun _ ↦ 1))) = c0 := by
      rw [hmul_c, hmul_1]
      simp only [dotProduct, one_mul, ← Finset.sum_mul, mul_div_cancel_left₀ _ hsum_pos.ne']
    rw [hν, show (fun _ : Fin 2 ↦ c0) - c0 • (fun _ : Fin 2 ↦ (1 : ℝ)) = 0 from
        funext fun _ ↦ by simp, Matrix.mulVec_zero, Pi.zero_apply, sub_zero]
  have hrep_const : ∃ c0 : ℝ,
      admmLinearTermRepaired JP ncvTwoSensorM uHalf ρaL uHalf zStar = fun _ ↦ c0 := by
    refine ⟨-4 / 3 + ρaL * ((ρ / ρaL) * gradL0Approx γ uHalf 0), funext fun n ↦ ?_⟩
    rw [admmLinearTermRepaired_apply,
      show gradLogDetCost JP ncvTwoSensorM uHalf n = grad 0 n from rfl, hgrad_c 0]
    dsimp only [uHalf, zStar]; ring
  rcases hrep_const with ⟨c0, hc0⟩
  have hu_rep : uHalf = uUpdateClosedForm T ρaL uHalf
      (admmLinearTermRepaired JP ncvTwoSensorM uHalf ρaL uHalf zStar) := by
    rw [hc0]; exact hconst_update c0
  have hu_min : IsMinOn (fun u ↦ admmAugLag JP ncvTwoSensorM ρ γ T uHalf ρaL u uHalf zStar)
      {u : Fin 2 → ℝ | ∑ n : Fin 2, u n = 1} uHalf := by
    have h := (isMinOn_uUpdateClosedForm (N := 2) (ρ := ρ) (γ := γ) (by norm_num) JP ncvTwoSensorM
      hT_pd hρaL_pos (by simp [uHalf] : ∑ n : Fin 2, uHalf n = 1) uHalf zStar).2.1
    rwa [← hu_rep] at h
  rcases witness_mHat_const (β₁ := β₁) (η₁ := η₁) hgrad_c l with ⟨m0, hm0⟩
  have hd_const : ∃ d0 : ℝ, danDStar mHat ρaL uHalf zStar = fun _ ↦ d0 := by
    refine ⟨m0 - ρaL * (1 / 2 - (ρ / ρaL) * gradL0Approx γ uHalf 0), funext fun n ↦ ?_⟩
    dsimp only [mHat]; rw [danDStar_apply, hm0]
  rcases hd_const with ⟨d0, hd0⟩
  have hu_dan1 : uHalf = uUpdateClosedForm T ρaL uHalf (danDStar mHat ρaL uHalf zStar) := by
    rw [hd0]; exact hconst_update d0
  have hu_dan2 : uHalf = danUpdate uHalf (danPhiInv ρa ηa αbar vHat l)
      (danDStar mHat ρaL uHalf zStar) :=
    (witness_dan_step_const (by norm_num)
      (fun i ↦ by rw [danPhiInv_apply, danPhiDiag_apply]; positivity)
      uHalf (fun i ↦ congrFun hd0 i)).symm
  have hinner :
      danInnerStep ρ ρaL γ T uHalf mHat (uHalf, uHalf, zStar) = (uHalf, uHalf, zStar) := by
    rw [danInnerStep_def]
    dsimp only
    rw [← hu_dan1, ← hv_eq, ← hz_eq]
  exact ⟨hT_pd, hT_phi, hinner, hv_eq, hv_min, hz_eq, hu_rep, hu_min, hu_dan1, hu_dan2⟩

private lemma witness_dphi_le_one {ρa ηa : ℝ} (hρa : 0 ≤ ρa) (hηa : 0 ≤ ηa)
    {vHat : ℕ → Fin 2 → ℝ} (hv : ∀ l ∈ Finset.Icc 1 20, ∀ i : Fin 2, (1 : ℝ) ≤ vHat l i ∨
      ((64 / 81 : ℝ) ≤ vHat l i ∧ (l = 1 ∧ 1 / 8 ≤ danRhoA ρa ηa l ∨ 2 ≤ l)))
    (l : ℕ) (hl : l ∈ Finset.Icc 1 20) (i : Fin 2) :
    danPhiInv ρa ηa (fun _ ↦ 1) vHat l i ≤ 1 := by
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have hrho_nn : 0 ≤ danRhoA ρa ηa l := by rw [danRhoA_def]; positivity
  have hdiag1 : (1 : ℝ) ≤ danPhiDiag ρa ηa (fun _ ↦ 1) vHat l i := by
    rcases hv l hl i with hge1 | ⟨h64, hcase⟩
    · have hnn : 0 ≤ vHat l i := by linarith
      rw [danPhiDiag_apply, danStepSize_def, abs_of_nonneg hnn]
      simp only [one_div, div_inv_eq_mul]
      have hsv : (1 : ℝ) ≤ Real.sqrt (vHat l i) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hge1
      have hsl : (1 : ℝ) ≤ Real.sqrt l := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hl1)
      nlinarith
    · have hnn : 0 ≤ vHat l i := by linarith
      rw [danPhiDiag_apply, danStepSize_def, abs_of_nonneg hnn]
      simp only [one_div, div_inv_eq_mul]
      have hsv : (8 / 9 : ℝ) ≤ Real.sqrt (vHat l i) := by
        rw [show (8 / 9 : ℝ) = Real.sqrt (64 / 81) by
          rw [show (64 / 81 : ℝ) = (8 / 9) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt h64
      rcases hcase with ⟨_, hrho⟩ | hl2
      · have hsl : (1 : ℝ) ≤ Real.sqrt l := by
          rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hl1)
        nlinarith
      · have hsl : (5 / 4 : ℝ) ≤ Real.sqrt l := by
          rw [show (5 / 4 : ℝ) = Real.sqrt (25 / 16) by
            rw [show (25 / 16 : ℝ) = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
          have hl2_r : (25 / 16 : ℝ) ≤ (l : ℝ) := by
            linarith [show (2 : ℝ) ≤ (l : ℝ) from by exact_mod_cast hl2]
          exact Real.sqrt_le_sqrt hl2_r
        nlinarith
  rw [danPhiInv_apply]; exact inv_le_one_of_one_le₀ hdiag1

private lemma witness_danC2_mono {β₁ β₂ η₁ ρa ηa α₁Minus α₁Plus Du1 DΔ : ℝ}
    {DΔu2 DΔu2' Dφ Dφ' Db1 Db1' Db2 Db2' : ℝ}
    (hβ₁1 : β₁ < 1) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hη₁0 : 0 ≤ η₁) (hη₁1 : η₁ < 1) (hρa : 0 ≤ ρa) (hηa0 : 0 ≤ ηa) (hηa1 : ηa < 1)
    (hα₁Minus : 0 < α₁Minus) (hDu1 : 0 ≤ Du1) (hDΔ : 0 ≤ DΔ)
    (hDΔu20 : 0 ≤ DΔu2) (hDΔu2 : DΔu2 ≤ DΔu2')
    (hDφ0 : 0 ≤ Dφ) (hDφ : Dφ ≤ Dφ')
    (hDb10 : 0 ≤ Db1) (hDb1 : Db1 ≤ Db1')
    (hDb20 : 0 ≤ Db2) (hDb2 : Db2 ≤ Db2') :
    danC2 β₁ β₂ η₁ ρa ηa α₁Minus α₁Plus Du1 DΔ DΔu2 Dφ Db1 Db2 ≤
      danC2 β₁ β₂ η₁ ρa ηa α₁Minus α₁Plus Du1 DΔ DΔu2' Dφ' Db1' Db2' := by
  have h1mβ₁ : 0 < 1 - β₁ := sub_pos.mpr hβ₁1
  have h1mη₁ : 0 < 1 - η₁ := sub_pos.mpr hη₁1
  have h1mηa : 0 < 1 - ηa := sub_pos.mpr hηa1
  have h1mη₁sq : 0 < 1 - η₁ ^ 2 := sub_pos.mpr (by nlinarith)
  have h1mηasq : 0 < 1 - ηa ^ 2 := sub_pos.mpr (by nlinarith)
  have h1mrtβ₂ : 0 < 1 - Real.sqrt β₂ := by
    rw [sub_pos, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hβ₂0 hβ₂1
  have hDφ'_nn : 0 ≤ Dφ' := hDφ0.trans hDφ
  have hDb1'_nn : 0 ≤ Db1' := hDb10.trans hDb1
  have hDΔu2'_nn : 0 ≤ DΔu2' := hDΔu20.trans hDΔu2
  rw [danC2_def, danC2_def]
  have ht4 : ρa * Dφ * (Db1 + Db2) / (2 * (1 - ηa) * (1 - β₁)) ≤
      ρa * Dφ' * (Db1' + Db2') / (2 * (1 - ηa) * (1 - β₁)) := by
    gcongr
  have ht5 : Du1 * Dφ / (2 * (1 - η₁) * (1 - β₁) ^ 2) ≤
      Du1 * Dφ' / (2 * (1 - η₁) * (1 - β₁) ^ 2) := by
    gcongr
  have ht10 : 3 * ρa ^ 2 * Dφ * Db2 / (2 * (1 - ηa ^ 2) * (1 - β₁)) ≤
      3 * ρa ^ 2 * Dφ' * Db2' / (2 * (1 - ηa ^ 2) * (1 - β₁)) := by
    gcongr
  have ht11 : 3 * Du1 ^ 2 * Dφ / ((1 - η₁ ^ 2) * (1 - β₁) ^ 3) ≤
      3 * Du1 ^ 2 * Dφ' / ((1 - η₁ ^ 2) * (1 - β₁) ^ 3) := by
    gcongr
  have ht12 : 3 * ρa ^ 2 * Db1 ^ 2 * Dφ / ((1 - ηa ^ 2) * (1 - β₁)) ≤
      3 * ρa ^ 2 * Db1' ^ 2 * Dφ' / ((1 - ηa ^ 2) * (1 - β₁)) := by
    gcongr
  have ht13 : DΔu2 * Dφ / (1 - β₁) ≤ DΔu2' * Dφ' / (1 - β₁) := by gcongr
  have ht14 : (Du1 / ((1 - β₁) * (1 - η₁) ^ 2) + ρa * Db1 / (1 - ηa) ^ 2) *
        (Real.sqrt (1 - β₂) * Du1 * DΔ / (2 * α₁Minus * (1 - Real.sqrt β₂) * (1 - β₁))) ≤
      (Du1 / ((1 - β₁) * (1 - η₁) ^ 2) + ρa * Db1' / (1 - ηa) ^ 2) *
        (Real.sqrt (1 - β₂) * Du1 * DΔ / (2 * α₁Minus * (1 - Real.sqrt β₂) * (1 - β₁))) := by
    gcongr
  have ht15 : (Du1 / ((1 - β₁) * (1 - η₁) * (1 - ηa)) + ρa * Db1 / (1 - ηa) ^ 2) *
        (DΔ * ρa / (2 * (1 - β₁))) ≤
      (Du1 / ((1 - β₁) * (1 - η₁) * (1 - ηa)) + ρa * Db1' / (1 - ηa) ^ 2) *
        (DΔ * ρa / (2 * (1 - β₁))) := by
    gcongr
  linarith

private lemma witness_isGreatest_snSimplex_diam :
    IsGreatest
      {r : ℝ | ∃ u ∈ snSimplexSet 2 1, ∃ v ∈ snSimplexSet 2 1, r = ∑ i : Fin 2, (u i - v i) ^ 2}
      2 := by
  let u10 : Fin 2 → ℝ := fun n ↦ if n = 0 then (1 : ℝ) else 0
  let u01 : Fin 2 → ℝ := fun n ↦ if n = 1 then (1 : ℝ) else 0
  refine ⟨⟨u10, mem_snSimplexSet_iff.mpr ⟨by simp [u10], fun n ↦ by fin_cases n <;> simp [u10]⟩,
      u01, mem_snSimplexSet_iff.mpr ⟨by simp [u01], fun n ↦ by fin_cases n <;> simp [u01]⟩,
      by simp [u10, u01, Fin.sum_univ_two]; norm_num⟩, ?_⟩
  rintro r ⟨u, hu, v, hv, rfl⟩
  exact snSimplex_fin2_diam hu hv

private lemma witness_danPhiInv_isGreatest (β₂ ρa : ℝ) (hβ₂0 : 0 ≤ β₂) (hβ₂1 : β₂ < 1)
    (hρa : 0 ≤ ρa) (hρa_le : ρa ≤ 1 / 4) {grad : ℕ → Fin 2 → ℝ} {c : ℝ}
    (hgrad : ∀ l, grad l = fun _ ↦ c) (hc : (8 / 9 : ℝ) ≤ |c| * Real.sqrt (1 - β₂))
    (L : ℕ) (hL : 1 ≤ L) :
    let vHat := danMomentum2 β₂ grad
    (∀ l ≥ 2, ∀ i : Fin 2,
      danPhiInv ρa (1 / 2) (fun _ ↦ 1) vHat l i ≤
        danPhiInv ρa (1 / 2) (fun _ ↦ 1) vHat (l - 1) i) ∧
    IsGreatest
      {r : ℝ | ∃ l ∈ Finset.Icc 1 L, ∃ i : Fin 2,
        r = danPhiInv ρa (1 / 2) (fun _ ↦ 1) vHat l i}
      (danPhiInv ρa (1 / 2) (fun _ ↦ 1) vHat 1 0) := by
  intro vHat
  have hmono : ∀ l ≥ 2, ∀ i : Fin 2,
      danPhiInv ρa (1 / 2) (fun _ ↦ 1) vHat l i ≤
        danPhiInv ρa (1 / 2) (fun _ ↦ 1) vHat (l - 1) i := fun l hl i ↦
    witness_phi_mono hβ₂0 hβ₂1 hρa hρa_le hgrad hc l hl i
  refine ⟨hmono, ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hL⟩, 0, rfl⟩, ?_⟩
  rintro r ⟨l, hl, i, rfl⟩
  have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
  have heq0 : danPhiInv ρa (1 / 2) (fun _ ↦ 1) vHat l i =
      danPhiInv ρa (1 / 2) (fun _ ↦ 1) vHat l 0 := by
    rw [danPhiInv_apply, danPhiInv_apply, danPhiDiag_apply, danPhiDiag_apply]
    dsimp only [vHat]
    rw [witness_vHat_eq hgrad l i, witness_vHat_eq hgrad l 0]
  rw [heq0]
  clear hl heq0
  induction l, hl1 using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (hmono (k + 1) (by omega) 0).trans ih

/-- Joint non-vacuity witness for every §II, §III, and Theorem 1 hypothesis (including `0 < ρ`,
`β₁ < √β₂`, full inner ADMM fixed points, `uStar ∈ snBinarySet`, and exact `IsGreatest` maxima)
on the 4D NCV + 2-SN penalized MM instance (`main.tex:1189-1257`). -/
theorem theorem1_nonvacuity_witness :
    let JP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let uHalf : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let uOneZero : Fin 2 → ℝ := fun n ↦ if n = 0 then (1 : ℝ) else 0
    let uSeq : ℕ → Fin 2 → ℝ := fun _ ↦ uHalf
    let vStar : ℕ → Fin 2 → ℝ := fun _ ↦ uHalf
    let grad : ℕ → Fin 2 → ℝ := fun l ↦ gradLogDetCost JP ncvTwoSensorM (uSeq l)
    let ρ : ℝ := 1000
    let γ : ℝ := 100
    let β₁ : ℝ := 1 / 2
    let β₂ : ℝ := 4 / 9
    let η₁ : ℝ := 1 / 2
    let ηa : ℝ := 1 / 2
    let ρa : ℝ := 1 / 4
    let αbar : ℕ → ℝ := fun _ ↦ 1
    let mHat := danMomentum1 β₁ η₁ grad
    let vHat := danMomentum2 β₂ grad
    let zStar : ℕ → Fin 2 → ℝ :=
      fun l _ ↦ (ρ / danRhoA ρa ηa l) * gradL0Approx γ uHalf 0
    let Du1 : ℝ := 8 / 3
    let Dφ : ℝ := danPhiInv ρa ηa αbar vHat 1 0
    let Db1 : ℝ := ∑ i : Fin 2, |vStar 1 i - zStar 1 i|
    let Db2 : ℝ := ∑ i : Fin 2, (vStar 1 i - zStar 1 i) ^ 2
    let DΔ : ℝ := 2
    let DΔu2 : ℝ := 1 / 4
    JP.PosDef ∧
      (∀ n, (ncvTwoSensorM n).PosSemidef) ∧
      0 < ρ ∧ 0 < γ ∧ 0 < β₁ ∧ β₁ < 1 ∧ 0 < β₂ ∧ β₂ < 1 ∧ β₁ < Real.sqrt β₂ ∧
      0 < η₁ ∧ η₁ < 1 ∧ 0 < ηa ∧ ηa < 1 ∧ 0 < ρa ∧
      uOneZero ∈ snBinarySet 2 1 ∧ uOneZero ∈ snSimplexSet 2 1 ∧
      IsMinOn (mmCost JP ncvTwoSensorM ρ γ) (snSimplexSet 2 1) uOneZero ∧
      (∀ l, uSeq l ∈ snSimplexSet 2 1) ∧
      (∀ l ≥ 1,
        let T : Matrix (Fin 2) (Fin 2) ℝ :=
          Matrix.diagonal fun i ↦ Real.sqrt |vHat l i| / danStepSize αbar l
        T.PosDef ∧
          T + danRhoA ρa ηa l • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
            Matrix.diagonal (danPhiDiag ρa ηa αbar vHat l) ∧
          danInnerStep ρ (danRhoA ρa ηa l) γ T (uSeq l) (mHat l)
            (uSeq (l + 1), vStar l, zStar l) = (uSeq (l + 1), vStar l, zStar l) ∧
          vStar l = vUpdateClosedForm ρ (danRhoA ρa ηa l) γ (uSeq l) (uSeq (l + 1)) (zStar l) ∧
          IsMinOn
            (fun v ↦ admmAugLag JP ncvTwoSensorM ρ γ T (uSeq l) (danRhoA ρa ηa l)
              (uSeq (l + 1)) v (zStar l))
            {v : Fin 2 → ℝ | ∀ n, 0 ≤ v n ∧ v n ≤ 1} (vStar l) ∧
          zStar l = zUpdate (uSeq (l + 1)) (vStar l) (zStar l) ∧
          uSeq (l + 1) = uUpdateClosedForm T (danRhoA ρa ηa l) (uSeq l)
            (admmLinearTermRepaired JP ncvTwoSensorM (uSeq l) (danRhoA ρa ηa l)
              (vStar l) (zStar l)) ∧
          IsMinOn
            (fun u ↦ admmAugLag JP ncvTwoSensorM ρ γ T (uSeq l) (danRhoA ρa ηa l)
              u (vStar l) (zStar l))
            {u : Fin 2 → ℝ | ∑ n : Fin 2, u n = 1} (uSeq (l + 1)) ∧
          uSeq (l + 1) = danUpdate (uSeq l) (danPhiInv ρa ηa αbar vHat l)
            (danDStar (mHat l) (danRhoA ρa ηa l) (vStar l) (zStar l))) ∧
      (∀ l ≥ 2, ∀ i : Fin 2,
        danPhiInv ρa ηa αbar vHat l i ≤ danPhiInv ρa ηa αbar vHat (l - 1) i) ∧
      IsGreatest {r : ℝ | ∃ l ∈ Finset.Icc 1 20, r = ∑ i : Fin 2, |grad l i|} Du1 ∧
      IsGreatest {r : ℝ | ∃ l ∈ Finset.Icc 1 20, ∃ i : Fin 2,
        r = danPhiInv ρa ηa αbar vHat l i} Dφ ∧
      IsGreatest {r : ℝ | ∃ l ∈ Finset.Icc 1 20, r = ∑ i : Fin 2, |vStar l i - zStar l i|} Db1 ∧
      IsGreatest
        {r : ℝ | ∃ l ∈ Finset.Icc 1 20, r = ∑ i : Fin 2, (vStar l i - zStar l i) ^ 2} Db2 ∧
      IsGreatest
        {r : ℝ | ∃ u ∈ snSimplexSet 2 1, ∃ v ∈ snSimplexSet 2 1, r = ∑ i : Fin 2, (u i - v i) ^ 2}
        DΔ ∧
      IsGreatest
        {r : ℝ | ∃ l ∈ Finset.Icc 1 21, ∃ i : Fin 2, r = (uSeq l i - uOneZero i) ^ 2} DΔu2 := by
  intro JP uHalf uOneZero uSeq vStar grad ρ γ β₁ β₂ η₁ ηa ρa αbar mHat vHat zStar
    Du1 Dφ Db1 Db2 DΔ DΔu2
  obtain ⟨huBin, huOneZero, hmin⟩ := isMinOn_mmCost_uOneZero
  have huSeq : ∀ l, uSeq l ∈ snSimplexSet 2 1 := fun l ↦
    mem_snSimplexSet_iff.mpr ⟨by simp [uSeq, uHalf], fun _ ↦ by norm_num [uSeq, uHalf]⟩
  have hgrad_c : ∀ l, grad l = fun _ ↦ (-4 / 3 : ℝ) := fun _ ↦ ncvTwoSensor_grad_uHalf
  have hc : (8 / 9 : ℝ) ≤ |(-4 / 3 : ℝ)| * Real.sqrt (1 - β₂) := by
    have hsq : (4 / 3 : ℝ) * Real.sqrt (5 / 9) = Real.sqrt (80 / 81) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3), ← Real.sqrt_mul (by norm_num)]; norm_num
    rw [show |(-4 / 3 : ℝ)| = 4 / 3 by norm_num, show (1 - β₂ : ℝ) = 5 / 9 by norm_num [β₂], hsq,
      show (8 / 9 : ℝ) = Real.sqrt (64 / 81) by
        rw [show (64 / 81 : ℝ) = (8 / 9) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨hphi_mono, hDphi_gr⟩ := witness_danPhiInv_isGreatest β₂ ρa (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hgrad_c hc 20 (by norm_num)
  have hsqrt49 : Real.sqrt β₂ = 2 / 3 := by
    rw [show β₂ = (2 / 3) ^ 2 by norm_num [β₂], Real.sqrt_sq (by norm_num)]
  have hz_bound : ∀ l ∈ Finset.Icc 1 20, ∀ i : Fin 2,
      zStar 1 i ≤ zStar l i ∧ zStar l i < 1 / 2 ∧ 0 < zStar 1 i := by
    intro l hl i
    have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
    have hl20 : l ≤ 20 := (Finset.mem_Icc.mp hl).2
    have hgrad_l0 : gradL0Approx γ uHalf 0 = 100 * Real.exp (-50 : ℝ) := by
      rw [gradL0Approx_apply]; norm_num [γ, uHalf]
    have hz_eq : ∀ k : ℕ, zStar k i = 400000 * (2 : ℝ) ^ k * Real.exp (-50 : ℝ) := fun k ↦ by
      have hr : danRhoA ρa ηa k = 1 / 4 * (1 / (2 : ℝ) ^ k) := by
        rw [danRhoA_def]; dsimp only [ρa, ηa]; rw [one_div_pow]
      dsimp only [zStar]; rw [hr, hgrad_l0]; dsimp only [ρ]
      field_simp; ring
    rw [hz_eq 1, hz_eq l]
    have hpow_l : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ l := pow_le_pow_right₀ (by norm_num) hl1
    have hpow_20 : (2 : ℝ) ^ l ≤ (2 : ℝ) ^ 20 := pow_le_pow_right₀ (by norm_num) hl20
    have hexp_pos : 0 < Real.exp (-50 : ℝ) := Real.exp_pos _
    have hexp_lt := witness_exp_neg_fifty_lt
    refine ⟨?_, ?_, by positivity⟩
    · nlinarith
    · have hnum : 400000 * (2 : ℝ) ^ l * Real.exp (-50 : ℝ) <
          400000 * (2 : ℝ) ^ 20 * (1 / 10 ^ 14) := by nlinarith
      linarith [show (400000 * (2 : ℝ) ^ 20 * (1 / 10 ^ 14) : ℝ) < 1 / 2 by norm_num]
  have hDb1_gr :
      IsGreatest {r : ℝ | ∃ l ∈ Finset.Icc 1 20, r = ∑ i : Fin 2, |vStar l i - zStar l i|} Db1 := by
    refine ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, rfl⟩, ?_⟩
    rintro r ⟨l, hl, rfl⟩
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨hz_le, hz_lt, hz1_pos⟩ := hz_bound l hl i
    dsimp only [vStar, uHalf]
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
    linarith
  have hDb2_gr : IsGreatest
      {r : ℝ | ∃ l ∈ Finset.Icc 1 20, r = ∑ i : Fin 2, (vStar l i - zStar l i) ^ 2} Db2 := by
    refine ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, rfl⟩, ?_⟩
    rintro r ⟨l, hl, rfl⟩
    refine Finset.sum_le_sum fun i _ ↦ ?_
    obtain ⟨hz_le, hz_lt, hz1_pos⟩ := hz_bound l hl i
    dsimp only [vStar, uHalf]
    nlinarith
  have hDu1_gr : IsGreatest {r : ℝ | ∃ l ∈ Finset.Icc 1 20, r = ∑ i : Fin 2, |grad l i|} Du1 := by
    refine ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, by simp [hgrad_c 1]; norm_num [Du1]⟩, ?_⟩
    rintro r ⟨l, _, rfl⟩
    simp [hgrad_c l]; norm_num [Du1]
  have hDΔu2_gr : IsGreatest
      {r : ℝ | ∃ l ∈ Finset.Icc 1 21, ∃ i : Fin 2, r = (uSeq l i - uOneZero i) ^ 2} DΔu2 := by
    refine ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, 0,
      by simp [uSeq, uHalf, uOneZero]; norm_num [DΔu2]⟩, ?_⟩
    rintro r ⟨l, _, i, rfl⟩
    fin_cases i <;> simp [uSeq, uHalf, uOneZero] <;> norm_num [DΔu2]
  refine ⟨Matrix.PosDef.one, ncvTwoSensorM_posSemidef, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by rw [hsqrt49]; norm_num [β₁], by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, huBin, huOneZero, hmin, huSeq, fun l hl ↦ ?_,
    hphi_mono, hDu1_gr, hDphi_gr, hDb1_gr, hDb2_gr, witness_isGreatest_snSimplex_diam, hDΔu2_gr⟩
  have hfp := witness_admm_fixed_point (ρ := ρ) (γ := γ) (β₁ := β₁) (η₁ := η₁)
    (by norm_num : 0 < ρa) (by norm_num : 0 < ηa) (by norm_num : 0 ≤ β₂) (by norm_num : β₂ < 1) l hl
  exact ⟨hfp.1, hfp.2.1, hfp.2.2.1, hfp.2.2.2.1, hfp.2.2.2.2.1, hfp.2.2.2.2.2.1,
    hfp.2.2.2.2.2.2.1, hfp.2.2.2.2.2.2.2.1, hfp.2.2.2.2.2.2.2.2.2⟩

private lemma witness_step_regret_ge :
    let JP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let uHalf : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let uOneZero : Fin 2 → ℝ := fun n ↦ if n = 0 then (1 : ℝ) else 0
    (990 : ℝ) ≤ mmCost JP ncvTwoSensorM 1000 100 uHalf -
      mmCost JP ncvTwoSensorM 1000 100 uOneZero := by
  intro JP uHalf uOneZero
  have hlog : -1 ≤ logDetCost JP ncvTwoSensorM uHalf - logDetCost JP ncvTwoSensorM uOneZero := by
    rw [ncvTwoSensor_logDetCost_eq (by norm_num) (by norm_num),
      ncvTwoSensor_logDetCost_eq (by simp [uOneZero]) (by simp [uOneZero])]
    simp only [uHalf, uOneZero, ↓reduceIte, one_ne_zero, add_zero, Real.log_one, mul_zero, sub_zero]
    have hlog98 : Real.log (9 / 8 : ℝ) = 2 * Real.log (3 / 2) - Real.log 2 := by
      rw [show (9 / 8 : ℝ) = (3 / 2) ^ 2 / 2 by norm_num,
        Real.log_div (by positivity) (by positivity), Real.log_pow]
      norm_num
    have hlog_eq : -2 * Real.log (1 + 1 / 2) - 2 * Real.log (1 + 1 / 2) - -2 * Real.log (1 + 1) =
        -2 * Real.log (9 / 8 : ℝ) := by
      rw [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num, show (1 + 1 : ℝ) = 2 by norm_num, hlog98]
      ring
    rw [hlog_eq]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9 / 8)]
  have hl0 : (999 : ℝ) ≤ 1000 * (l0Approx 100 uHalf - l0Approx 100 uOneZero) := by
    simp only [l0Approx_def, Fin.sum_univ_two, uHalf, uOneZero, ↓reduceIte, one_ne_zero, mul_zero,
      Real.exp_zero, sub_self, add_zero]
    have hexp50 := witness_exp_neg_fifty_lt
    have hexp100 : 0 ≤ Real.exp (-100 : ℝ) := (Real.exp_pos _).le
    rw [show -(100 : ℝ) * (1 / 2) = -50 by norm_num, show -(100 : ℝ) * 1 = -100 by norm_num]
    linarith
  simp only [mmCost_def]; linarith

/-- **Case-2 Disproof of Theorem 1 (`\label{MMconvergence}`, `main.tex:1190-1257`)**:
on the 4D NCV + 2-SN instance from `theorem1_nonvacuity_witness` (with exact `IsGreatest`
constants), the regret grows linearly (`≥ 990 * L`) and strictly violates
`danC1 * √20 + danC2` at `L = 20`. -/
theorem theorem1_refuted_penalized :
    let JP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let uHalf : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let uOneZero : Fin 2 → ℝ := fun n ↦ if n = 0 then (1 : ℝ) else 0
    let uSeq : ℕ → Fin 2 → ℝ := fun _ ↦ uHalf
    let vStar : ℕ → Fin 2 → ℝ := fun _ ↦ uHalf
    let grad : ℕ → Fin 2 → ℝ := fun l ↦ gradLogDetCost JP ncvTwoSensorM (uSeq l)
    let ρ : ℝ := 1000
    let γ : ℝ := 100
    let β₁ : ℝ := 1 / 2
    let β₂ : ℝ := 4 / 9
    let η₁ : ℝ := 1 / 2
    let ηa : ℝ := 1 / 2
    let ρa : ℝ := 1 / 4
    let α₁Minus : ℝ := 1
    let α₁Plus : ℝ := 1
    let αbar : ℕ → ℝ := fun _ ↦ 1
    let vHat := danMomentum2 β₂ grad
    let zStar : ℕ → Fin 2 → ℝ :=
      fun l _ ↦ (ρ / danRhoA ρa ηa l) * gradL0Approx γ uHalf 0
    let Du1 : ℝ := 8 / 3
    let Dφ : ℝ := danPhiInv ρa ηa αbar vHat 1 0
    let Db1 : ℝ := ∑ i : Fin 2, |vStar 1 i - zStar 1 i|
    let Db2 : ℝ := ∑ i : Fin 2, (vStar 1 i - zStar 1 i) ^ 2
    let DΔ : ℝ := 2
    let DΔu2 : ℝ := 1 / 4
    danC1 β₁ β₂ α₁Minus Du1 DΔ * Real.sqrt 20 +
        danC2 β₁ β₂ η₁ ρa ηa α₁Minus α₁Plus Du1 DΔ DΔu2 Dφ Db1 Db2 <
      danRegret (mmCost JP ncvTwoSensorM ρ γ) uSeq uOneZero 20 ∧
      ∀ L : ℕ, 990 * (L : ℝ) ≤ danRegret (mmCost JP ncvTwoSensorM ρ γ) uSeq uOneZero L := by
  intro JP uHalf uOneZero uSeq vStar grad ρ γ β₁ β₂ η₁ ηa ρa α₁Minus α₁Plus αbar vHat zStar
    Du1 Dφ Db1 Db2 DΔ DΔu2
  have hlin : ∀ L : ℕ,
      990 * (L : ℝ) ≤ danRegret (mmCost JP ncvTwoSensorM ρ γ) uSeq uOneZero L := fun L ↦ by
    rw [danRegret_def]
    calc 990 * (L : ℝ)
        = ∑ _l ∈ Finset.Icc 1 L, (990 : ℝ) := by
          rw [Finset.sum_const, show (Finset.Icc 1 L).card = L by simp [Nat.card_Icc],
            nsmul_eq_mul]
          ring
      _ ≤ ∑ l ∈ Finset.Icc 1 L,
            (mmCost JP ncvTwoSensorM ρ γ (uSeq l) - mmCost JP ncvTwoSensorM ρ γ uOneZero) :=
          Finset.sum_le_sum fun _ _ ↦ witness_step_regret_ge
  have hreg20 : (19800 : ℝ) ≤ danRegret (mmCost JP ncvTwoSensorM ρ γ) uSeq uOneZero 20 := by
    have h20 := hlin 20; norm_num at h20; exact h20
  have hsqrt49 : Real.sqrt (4 / 9 : ℝ) = 2 / 3 := by
    rw [show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  set s := Real.sqrt (5 / 9 : ℝ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
  have hs_ub : s ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs_lb : (1 / 2 : ℝ) ≤ s := by
    rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hsqrt20_ub : Real.sqrt (20 : ℝ) ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hC1_20 : danC1 β₁ β₂ α₁Minus Du1 DΔ * Real.sqrt 20 ≤ 160 := by
    rw [danC1_def]; simp only [β₁, β₂, α₁Minus, Du1, DΔ]
    rw [show (1 - 4 / 9 : ℝ) = 5 / 9 by norm_num, hsqrt49]
    have h1 : s * (8 / 3) * 2 / (1 * (1 - 2 / 3) * (1 - 1 / 2)) ≤ 32 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    have h2 : 0 ≤ s * (8 / 3) * 2 / (1 * (1 - 2 / 3) * (1 - 1 / 2)) := by positivity
    nlinarith [Real.sqrt_nonneg 20]
  have hDφ_nn : 0 ≤ Dφ := by
    dsimp only [Dφ]
    rw [danPhiInv_apply, danPhiDiag_apply, danStepSize_def, danRhoA_def]; positivity
  have hDφ_le : Dφ ≤ 1 := by
    have hv_nn : ∀ l ∈ Finset.Icc 1 20, ∀ i : Fin 2, (1 : ℝ) ≤ vHat l i ∨
        ((64 / 81 : ℝ) ≤ vHat l i ∧ (l = 1 ∧ 1 / 8 ≤ danRhoA ρa ηa l ∨ 2 ≤ l)) := by
      intro l hl i; right
      have hl1 : 1 ≤ l := (Finset.mem_Icc.mp hl).1
      refine ⟨?_, ?_⟩
      · dsimp only [vHat]
        rw [witness_vHat_eq (fun _ ↦ ncvTwoSensor_grad_uHalf) l i]
        have hpow : β₂ ^ l ≤ 4 / 9 := by
          simpa [β₂, pow_one] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 4 / 9)
            (by norm_num) hl1
        nlinarith
      · rcases eq_or_lt_of_le hl1 with rfl | hl2
        · left; refine ⟨rfl, ?_⟩; rw [danRhoA_def]; norm_num [ρa, ηa]
        · right; omega
    exact witness_dphi_le_one (by norm_num) (by norm_num) hv_nn 1
      (Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩) 0
  have hDb1_le : Db1 ≤ 1 := by
    obtain ⟨hz1_pos, _, hz1_lt⟩ : 0 < zStar 1 0 ∧ zStar 1 0 ≤ zStar 1 0 ∧ zStar 1 0 < 1 / 2 := by
      have hgrad_l0 : gradL0Approx γ uHalf 0 = 100 * Real.exp (-50 : ℝ) := by
        rw [gradL0Approx_apply]; norm_num [γ, uHalf]
      have hz_eq : zStar 1 0 = 800000 * Real.exp (-50 : ℝ) := by
        dsimp only [zStar]; rw [danRhoA_def, hgrad_l0]
        simp only [ρ, ρa, ηa, pow_one]; ring
      have hz_pos : 0 < zStar 1 0 := by rw [hz_eq]; positivity
      have hexp_lt := witness_exp_neg_fifty_lt
      exact ⟨hz_pos, le_rfl, by nlinarith⟩
    have hz_eq01 : zStar 1 1 = zStar 1 0 := rfl
    dsimp only [Db1]; rw [Fin.sum_univ_two, hz_eq01]
    dsimp only [vStar, uHalf]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hDb2_le : Db2 ≤ 1 / 2 := by
    have hgrad_l0 : gradL0Approx γ uHalf 0 = 100 * Real.exp (-50 : ℝ) := by
      rw [gradL0Approx_apply]; norm_num [γ, uHalf]
    have hz_eq : zStar 1 0 = 800000 * Real.exp (-50 : ℝ) := by
      dsimp only [zStar]; rw [danRhoA_def, hgrad_l0]
      simp only [ρ, ρa, ηa, pow_one]; ring
    have hz_pos : 0 < zStar 1 0 := by rw [hz_eq]; positivity
    have hz_lt : zStar 1 0 < 1 / 2 := by rw [hz_eq]; nlinarith [witness_exp_neg_fifty_lt]
    have hz_eq01 : zStar 1 1 = zStar 1 0 := rfl
    dsimp only [Db2]; rw [Fin.sum_univ_two, hz_eq01]
    dsimp only [vStar, uHalf]; nlinarith
  have hC2_mono : danC2 β₁ β₂ η₁ ρa ηa α₁Minus α₁Plus Du1 DΔ DΔu2 Dφ Db1 Db2 ≤
      danC2 β₁ β₂ η₁ ρa ηa α₁Minus α₁Plus Du1 DΔ 1 1 1 (1 / 2) :=
    witness_danC2_mono (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      hDφ_nn hDφ_le (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hDb1_le
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hDb2_le
  have hC2_ub : danC2 β₁ β₂ η₁ ρa ηa α₁Minus α₁Plus Du1 DΔ 1 1 1 (1 / 2) ≤ 1500 := by
    rw [danC2_def]; simp only [β₁, β₂, η₁, ρa, ηa, α₁Minus, α₁Plus, Du1, DΔ]
    rw [show (1 - 4 / 9 : ℝ) = 5 / 9 by norm_num, hsqrt49]
    have ht3 : (1 : ℝ) * (3 + 1 / 2) * (8 / 3) /
        (2 * (1 - 1 / 2) ^ 2 * (1 - 1 / 2 / (2 / 3)) * s * (1 - (1 / 2) ^ 2)) ≤ 200 := by
      rw [div_le_iff₀ (by nlinarith)]; nlinarith
    have hs1 : s * (8 / 3) * 2 / (1 * (1 - 2 / 3) * (1 - 1 / 2)) ≤ 32 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    have hs6 : 1 / 2 * s * (8 / 3) * 2 /
        (2 * 1 * (1 - 2 / 3) * (1 - 1 / 2) ^ 2 * (1 - 1 / 2)) ≤ 32 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    have hs8 : 1 / 4 * s * (8 / 3) * 2 /
        (2 * 1 * (1 - 2 / 3) * (1 - 1 / 2) ^ 2 * (1 - 1 / 2)) ≤ 16 := by
      rw [div_le_iff₀ (by norm_num)]; nlinarith
    have hs14 : (8 / 3 / ((1 - 1 / 2) * (1 - 1 / 2) ^ 2) + 1 / 4 * 1 / (1 - 1 / 2) ^ 2) *
        (s * (8 / 3) * 2 / (2 * 1 * (1 - 2 / 3) * (1 - 1 / 2))) ≤ 400 := by
      have h14b : s * (8 / 3) * 2 / (2 * 1 * (1 - 2 / 3) * (1 - 1 / 2)) ≤ 16 := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      nlinarith [show (8 / 3 / ((1 - 1 / 2) * (1 - 1 / 2) ^ 2) + 1 / 4 * 1 / (1 - 1 / 2) ^ 2 : ℝ) =
        67 / 3 by norm_num]
    have hrest :
        2 * (1 / 4 : ℝ) * 2 * (1 / 2) / (1 - 1 / 2) +
          (1 / 4 : ℝ) * 1 * (1 + 1 / 2) / (2 * (1 - 1 / 2) * (1 - 1 / 2)) +
          (8 / 3 : ℝ) * 1 / (2 * (1 - 1 / 2) * (1 - 1 / 2) ^ 2) +
          (1 / 2 : ℝ) * (1 / 4) * 2 / (2 * (1 - 1 / 2 * (1 / 2)) * (1 - 1 / 2)) +
          (1 / 4 : ℝ) ^ 2 * 2 / (2 * (1 - (1 / 2) ^ 2) * (1 - 1 / 2)) +
          3 * (1 / 4 : ℝ) ^ 2 * 1 * (1 / 2) / (2 * (1 - (1 / 2) ^ 2) * (1 - 1 / 2)) +
          3 * (8 / 3 : ℝ) ^ 2 * 1 / ((1 - (1 / 2) ^ 2) * (1 - 1 / 2) ^ 3) +
          3 * (1 / 4 : ℝ) ^ 2 * 1 ^ 2 * 1 / ((1 - (1 / 2) ^ 2) * (1 - 1 / 2)) +
          (1 : ℝ) * 1 / (1 - 1 / 2) +
          (8 / 3 / ((1 - 1 / 2) * (1 - 1 / 2) * (1 - 1 / 2)) + 1 / 4 * 1 / (1 - 1 / 2) ^ 2) *
            (2 * (1 / 4) / (2 * (1 - 1 / 2))) < 300 := by norm_num
    linarith
  exact ⟨by linarith, hlin⟩

/-- Negation of the universal Theorem 1 claim under all §II/§III
hypotheses (including `0 < ρ`, `β₁ < √β₂`, full inner ADMM fixed points, `uStar ∈ snBinarySet`,
and exact `IsGreatest` maxima), derived from `theorem1_nonvacuity_witness` and
`theorem1_refuted_penalized`. -/
theorem theorem1_universal_false :
    ¬ (∀ (N L : ℕ) (Nmax ρ γ β₁ β₂ η₁ ηa ρa α₁Minus α₁Plus : ℝ) (αbar : ℕ → ℝ)
        (JP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
        (M : Fin N → Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ)
        (uSeq vStar zStar : ℕ → Fin N → ℝ) (uStar : Fin N → ℝ)
        (Du1 Dφ Db1 Db2 DΔ DΔu2 : ℝ),
        0 < N → 1 ≤ L → JP.PosDef → (∀ n, (M n).PosSemidef) →
        0 < ρ → 0 < γ → 0 < β₁ → β₁ < 1 → 0 < β₂ → β₂ < 1 → β₁ < Real.sqrt β₂ →
        0 < η₁ → η₁ < 1 → 0 < ηa → ηa < 1 → 0 < ρa →
        0 < α₁Minus → α₁Minus ≤ α₁Plus →
        (∀ l ∈ Finset.Icc 1 L, α₁Minus ≤ αbar l ∧ αbar l ≤ α₁Plus) →
        uStar ∈ snBinarySet N Nmax → uStar ∈ snSimplexSet N Nmax →
        IsMinOn (mmCost JP M ρ γ) (snSimplexSet N Nmax) uStar →
        (∀ l, uSeq l ∈ snSimplexSet N Nmax) →
        (∀ l ≥ 1,
          let grad := fun k ↦ gradLogDetCost JP M (uSeq k)
          let mHat := danMomentum1 β₁ η₁ grad l
          let vHat := danMomentum2 β₂ grad
          let ρaL := danRhoA ρa ηa l
          let T : Matrix (Fin N) (Fin N) ℝ :=
            Matrix.diagonal fun i ↦ Real.sqrt |vHat l i| / danStepSize αbar l
          T.PosDef ∧
            T + ρaL • (1 : Matrix (Fin N) (Fin N) ℝ) =
              Matrix.diagonal (danPhiDiag ρa ηa αbar vHat l) ∧
            danInnerStep ρ ρaL γ T (uSeq l) mHat (uSeq (l + 1), vStar l, zStar l) =
              (uSeq (l + 1), vStar l, zStar l) ∧
            vStar l = vUpdateClosedForm ρ ρaL γ (uSeq l) (uSeq (l + 1)) (zStar l) ∧
            IsMinOn (fun v ↦ admmAugLag JP M ρ γ T (uSeq l) ρaL (uSeq (l + 1)) v (zStar l))
              {v : Fin N → ℝ | ∀ n, 0 ≤ v n ∧ v n ≤ 1} (vStar l) ∧
            zStar l = zUpdate (uSeq (l + 1)) (vStar l) (zStar l) ∧
            uSeq (l + 1) = uUpdateClosedForm T ρaL (uSeq l)
              (admmLinearTermRepaired JP M (uSeq l) ρaL (vStar l) (zStar l)) ∧
            IsMinOn (fun u ↦ admmAugLag JP M ρ γ T (uSeq l) ρaL u (vStar l) (zStar l))
              {u : Fin N → ℝ | ∑ n : Fin N, u n = Nmax} (uSeq (l + 1)) ∧
            uSeq (l + 1) = danUpdate (uSeq l) (danPhiInv ρa ηa αbar vHat l)
              (danDStar mHat ρaL (vStar l) (zStar l))) →
        (∀ l ∈ Finset.Icc 2 L, ∀ i : Fin N,
          danPhiInv ρa ηa αbar (danMomentum2 β₂ (fun k ↦ gradLogDetCost JP M (uSeq k))) l i ≤
            danPhiInv ρa ηa αbar
              (danMomentum2 β₂ (fun k ↦ gradLogDetCost JP M (uSeq k))) (l - 1) i) →
        IsGreatest
          {r : ℝ | ∃ l ∈ Finset.Icc 1 L, r = ∑ i : Fin N, |gradLogDetCost JP M (uSeq l) i|} Du1 →
        IsGreatest
          {r : ℝ | ∃ l ∈ Finset.Icc 1 L, ∃ i : Fin N,
            r = danPhiInv ρa ηa αbar
              (danMomentum2 β₂ (fun k ↦ gradLogDetCost JP M (uSeq k))) l i} Dφ →
        IsGreatest
          {r : ℝ | ∃ l ∈ Finset.Icc 1 L, r = ∑ i : Fin N, |vStar l i - zStar l i|} Db1 →
        IsGreatest
          {r : ℝ | ∃ l ∈ Finset.Icc 1 L, r = ∑ i : Fin N, (vStar l i - zStar l i) ^ 2} Db2 →
        IsGreatest
          {r : ℝ | ∃ u ∈ snSimplexSet N Nmax, ∃ v ∈ snSimplexSet N Nmax,
            r = ∑ i : Fin N, (u i - v i) ^ 2} DΔ →
        IsGreatest
          {r : ℝ | ∃ l ∈ Finset.Icc 1 (L + 1), ∃ i : Fin N, r = (uSeq l i - uStar i) ^ 2} DΔu2 →
        danRegret (mmCost JP M ρ γ) uSeq uStar L ≤
          danC1 β₁ β₂ α₁Minus Du1 DΔ * Real.sqrt L +
            danC2 β₁ β₂ η₁ ρa ηa α₁Minus α₁Plus Du1 DΔ DΔu2 Dφ Db1 Db2) := by
  intro hall
  obtain ⟨hJP, hM, hρ, hγ, hβ₁0, hβ₁1, hβ₂0, hβ₂1, hβ_lt, hη₁0, hη₁1, hηa0, hηa1, hρa,
    huBin, huStar, hmin, huSeq, hfp, hphi, hDu1, hDphi, hDb1, hDb2, hDDelta, hDDelta_u2⟩ :=
    theorem1_nonvacuity_witness
  have hbound := hall 2 20 1 1000 100 (1 / 2) (4 / 9) (1 / 2) (1 / 2) (1 / 4) 1 1 (fun _ ↦ 1)
    1 ncvTwoSensorM (fun _ _ ↦ (1 / 2 : ℝ)) (fun _ _ ↦ (1 / 2 : ℝ))
    (fun l _ ↦ (1000 / danRhoA (1 / 4) (1 / 2) l) * gradL0Approx 100 (fun _ ↦ (1 / 2 : ℝ)) 0)
    (fun n ↦ if n = 0 then (1 : ℝ) else 0) (8 / 3) _ _ _ 2 (1 / 4)
    (by norm_num) (by norm_num) hJP hM hρ hγ hβ₁0 hβ₁1 hβ₂0 hβ₂1 hβ_lt hη₁0 hη₁1 hηa0 hηa1 hρa
    (by norm_num) (by norm_num) (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) huBin huStar hmin huSeq hfp
    (fun l hl i ↦ hphi l (Finset.mem_Icc.mp hl).1 i) hDu1 hDphi hDb1 hDb2 hDDelta hDDelta_u2
  exact theorem1_refuted_penalized.1.not_ge hbound

/-- **Missing-hypothesis disproof in the convex regime (`ρ = 0`, `main.tex:1190-1257`)**:
Theorem 1 omits the constraint `β₁ < √β₂`; taking `β₁ = 1/2 > 1/3 = √(1/9) = √β₂` and
`α₁⁺ = 2000` with `u_l = u_⋆ = ![1/2, 1/2]` satisfies every stated hypothesis (including full
inner ADMM fixed points and exact `IsGreatest` constants) while yielding
`danC1 * √20 + danC2 < 0 = R_20`. -/
theorem theorem1_refuted_convex_missing_hypotheses :
    let JP : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := 1
    let uHalf : Fin 2 → ℝ := fun _ ↦ (1 / 2 : ℝ)
    let uSeq : ℕ → Fin 2 → ℝ := fun _ ↦ uHalf
    let vStar : ℕ → Fin 2 → ℝ := fun _ ↦ uHalf
    let zStar : ℕ → Fin 2 → ℝ := fun _ ↦ 0
    let β₁ : ℝ := 1 / 2
    let β₂ : ℝ := 1 / 9
    let η₁ : ℝ := 1 / 2
    let ηa : ℝ := 1 / 2
    let ρa : ℝ := 1 / 4
    let α₁Minus : ℝ := 1
    let α₁Plus : ℝ := 2000
    let αbar : ℕ → ℝ := fun _ ↦ 1
    let grad : ℕ → Fin 2 → ℝ := fun l ↦ gradLogDetCost JP ncvTwoSensorM (uSeq l)
    let mHat := danMomentum1 β₁ η₁ grad
    let vHat := danMomentum2 β₂ grad
    let Du1 : ℝ := 8 / 3
    let Dφ : ℝ := danPhiInv ρa ηa αbar vHat 1 0
    let Db1 : ℝ := 1
    let Db2 : ℝ := 1 / 2
    let DΔ : ℝ := 2
    let DΔu2 : ℝ := 0
    JP.PosDef ∧
      (∀ n, (ncvTwoSensorM n).PosSemidef) ∧
      uHalf ∈ snSimplexSet 2 1 ∧
      IsMinOn (logDetCost JP ncvTwoSensorM) (snSimplexSet 2 1) uHalf ∧
      (∀ l ≥ 1,
        let T : Matrix (Fin 2) (Fin 2) ℝ :=
          Matrix.diagonal fun i ↦ Real.sqrt |vHat l i| / danStepSize αbar l
        T.PosDef ∧
          T + danRhoA ρa ηa l • (1 : Matrix (Fin 2) (Fin 2) ℝ) =
            Matrix.diagonal (danPhiDiag ρa ηa αbar vHat l) ∧
          danInnerStep 0 (danRhoA ρa ηa l) 1 T (uSeq l) (mHat l)
            (uSeq (l + 1), vStar l, zStar l) = (uSeq (l + 1), vStar l, zStar l) ∧
          uSeq (l + 1) = danUpdate (uSeq l) (danPhiInv ρa ηa αbar vHat l)
            (danDStar (mHat l) (danRhoA ρa ηa l) (vStar l) (zStar l))) ∧
      (∀ l ≥ 2, ∀ i : Fin 2, danPhiInv ρa ηa αbar vHat l i ≤ danPhiInv ρa ηa αbar vHat (l - 1) i) ∧
      (∀ l ∈ Finset.Icc 1 20, α₁Minus ≤ αbar l ∧ αbar l ≤ α₁Plus) ∧
      IsGreatest {r : ℝ | ∃ l ∈ Finset.Icc 1 20, r = ∑ i : Fin 2, |grad l i|} Du1 ∧
      IsGreatest {r : ℝ | ∃ l ∈ Finset.Icc 1 20, ∃ i : Fin 2,
        r = danPhiInv ρa ηa αbar vHat l i} Dφ ∧
      IsGreatest {r : ℝ | ∃ l ∈ Finset.Icc 1 20, r = ∑ i : Fin 2, |vStar l i - zStar l i|} Db1 ∧
      IsGreatest
        {r : ℝ | ∃ l ∈ Finset.Icc 1 20, r = ∑ i : Fin 2, (vStar l i - zStar l i) ^ 2} Db2 ∧
      IsGreatest
        {r : ℝ | ∃ u ∈ snSimplexSet 2 1, ∃ v ∈ snSimplexSet 2 1, r = ∑ i : Fin 2, (u i - v i) ^ 2}
        DΔ ∧
      IsGreatest
        {r : ℝ | ∃ l ∈ Finset.Icc 1 21, ∃ i : Fin 2, r = (uSeq l i - uHalf i) ^ 2} DΔu2 ∧
      danC1 β₁ β₂ α₁Minus Du1 DΔ * Real.sqrt 20 +
          danC2 β₁ β₂ η₁ ρa ηa α₁Minus α₁Plus Du1 DΔ DΔu2 Dφ Db1 Db2 < 0 ∧
      danRegret (logDetCost JP ncvTwoSensorM) uSeq uHalf 20 = 0 := by
  intro JP uHalf uSeq vStar zStar β₁ β₂ η₁ ηa ρa α₁Minus α₁Plus αbar grad mHat vHat
    Du1 Dφ Db1 Db2 DΔ DΔu2
  have huHalf : uHalf ∈ snSimplexSet 2 1 :=
    mem_snSimplexSet_iff.mpr ⟨by simp [uHalf], fun _ ↦ by norm_num [uHalf]⟩
  have hmin : IsMinOn (logDetCost JP ncvTwoSensorM) (snSimplexSet 2 1) uHalf := fun u hu ↦ by
    rcases mem_snSimplexSet_iff.mp hu with ⟨hsum, hbox⟩
    rw [Fin.sum_univ_two] at hsum
    change logDetCost JP ncvTwoSensorM uHalf ≤ logDetCost JP ncvTwoSensorM u
    rw [ncvTwoSensor_logDetCost_eq (by norm_num) (by norm_num),
      ncvTwoSensor_logDetCost_eq (hbox 0).1 (hbox 1).1]
    have hprod : (1 + u 0) * (1 + u 1) ≤ (1 + uHalf 0) * (1 + uHalf 1) := by
      have hsq : 4 * (u 0 * u 1) ≤ (u 0 + u 1) ^ 2 := by nlinarith [sq_nonneg (u 0 - u 1)]
      rw [hsum, one_pow] at hsq
      have hsum1 : u 0 * u 1 ≤ 1 / 4 := by linarith
      norm_num [uHalf]; linarith
    rw [show -2 * Real.log (1 + u 0) - 2 * Real.log (1 + u 1) =
        -2 * Real.log ((1 + u 0) * (1 + u 1)) by
      rw [Real.log_mul (by linarith [(hbox 0).1]) (by linarith [(hbox 1).1])]; ring,
      show -2 * Real.log (1 + uHalf 0) - 2 * Real.log (1 + uHalf 1) =
        -2 * Real.log ((1 + uHalf 0) * (1 + uHalf 1)) by
      rw [Real.log_mul (by norm_num [uHalf]) (by norm_num [uHalf])]; ring]
    linarith [Real.log_le_log (by nlinarith [(hbox 0).1, (hbox 1).1]) hprod]
  have hgrad_c : ∀ l, grad l = fun _ ↦ (-4 / 3 : ℝ) := fun _ ↦ ncvTwoSensor_grad_uHalf
  have hc : (8 / 9 : ℝ) ≤ |(-4 / 3 : ℝ)| * Real.sqrt (1 - β₂) := by
    have hsq : (4 / 3 : ℝ) * Real.sqrt (8 / 9) = Real.sqrt (128 / 81) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3), ← Real.sqrt_mul (by norm_num)]; norm_num
    rw [show |(-4 / 3 : ℝ)| = 4 / 3 by norm_num, show (1 - β₂ : ℝ) = 8 / 9 by norm_num [β₂], hsq,
      show (8 / 9 : ℝ) = Real.sqrt (64 / 81) by
        rw [show (64 / 81 : ℝ) = (8 / 9) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  obtain ⟨hphi_mono, hDphi_gr⟩ := witness_danPhiInv_isGreatest β₂ ρa (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hgrad_c hc 20 (by norm_num)
  have hDφ_nn : 0 ≤ Dφ := by
    dsimp only [Dφ]
    rw [danPhiInv_apply, danPhiDiag_apply, danStepSize_def, danRhoA_def]; positivity
  have hDφ_le : Dφ ≤ 1 := witness_dphi_le_one (by norm_num) (by norm_num) (fun l hl i ↦ by
    left; dsimp only [vHat]; rw [witness_vHat_eq hgrad_c l i]
    have hpow : β₂ ^ l ≤ 1 / 9 := by
      simpa [β₂, pow_one] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 9)
        (by norm_num) (Finset.mem_Icc.mp hl).1
    nlinarith) 1 (Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩) 0
  have hC2_mono : danC2 β₁ β₂ η₁ ρa ηa α₁Minus α₁Plus Du1 DΔ DΔu2 Dφ Db1 Db2 ≤
      danC2 β₁ β₂ η₁ ρa ηa α₁Minus α₁Plus Du1 DΔ DΔu2 1 Db1 Db2 :=
    witness_danC2_mono (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl hDφ_nn hDφ_le
      (by norm_num) le_rfl (by norm_num) le_rfl
  have hneg : danC1 β₁ β₂ α₁Minus Du1 DΔ * Real.sqrt 20 +
      danC2 β₁ β₂ η₁ ρa ηa α₁Minus α₁Plus Du1 DΔ DΔu2 Dφ Db1 Db2 < 0 := by
    have hsqrt19 : Real.sqrt (1 / 9 : ℝ) = 1 / 3 := by
      rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    set s := Real.sqrt (8 / 9 : ℝ)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (by norm_num)
    have hs_ub : s ≤ 1 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hsqrt20_ub : Real.sqrt (20 : ℝ) ≤ 5 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hC1_20 : danC1 β₁ β₂ α₁Minus Du1 DΔ * Real.sqrt 20 ≤ 80 := by
      rw [danC1_def]; simp only [β₁, β₂, α₁Minus, Du1, DΔ]
      rw [show (1 - 1 / 9 : ℝ) = 8 / 9 by norm_num, hsqrt19]
      have h1 : s * (8 / 3) * 2 / (1 * (1 - 1 / 3) * (1 - 1 / 2)) ≤ 16 := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      have h2 : 0 ≤ s * (8 / 3) * 2 / (1 * (1 - 1 / 3) * (1 - 1 / 2)) := by positivity
      nlinarith [Real.sqrt_nonneg 20]
    have hC2_lt : danC2 β₁ β₂ η₁ ρa ηa α₁Minus α₁Plus Du1 DΔ DΔu2 1 Db1 Db2 < -80 := by
      rw [danC2_def]; simp only [β₁, β₂, η₁, ρa, ηa, α₁Minus, α₁Plus, Du1, DΔ, DΔu2, Db1, Db2]
      rw [show (1 - 1 / 9 : ℝ) = 8 / 9 by norm_num, hsqrt19]
      have ht3 : (2000 : ℝ) * (3 + 1 / 2) * (8 / 3) /
          (2 * (1 - 1 / 2) ^ 2 * (1 - 1 / 2 / (1 / 3)) * s * (1 - (1 / 2) ^ 2)) ≤ -90000 := by
        rw [div_le_iff_of_neg (by nlinarith)]; nlinarith
      have hs2 : s * (8 / 3) * 2 / (1 * (1 - 1 / 3) * (1 - 1 / 2)) ≤ 16 := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      have hs6 : 1 / 2 * s * (8 / 3) * 2 /
          (2 * 1 * (1 - 1 / 3) * (1 - 1 / 2) ^ 2 * (1 - 1 / 2)) ≤ 16 := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      have hs8 : 1 / 4 * s * (8 / 3) * 2 /
          (2 * 1 * (1 - 1 / 3) * (1 - 1 / 2) ^ 2 * (1 - 1 / 2)) ≤ 8 := by
        rw [div_le_iff₀ (by norm_num)]; nlinarith
      have hs14 : (8 / 3 / ((1 - 1 / 2) * (1 - 1 / 2) ^ 2) + 1 / 4 * 1 / (1 - 1 / 2) ^ 2) *
          (s * (8 / 3) * 2 / (2 * 1 * (1 - 1 / 3) * (1 - 1 / 2))) ≤ 200 := by
        have h14b : s * (8 / 3) * 2 / (2 * 1 * (1 - 1 / 3) * (1 - 1 / 2)) ≤ 8 := by
          rw [div_le_iff₀ (by norm_num)]; nlinarith
        nlinarith [show (8 / 3 / ((1 - 1 / 2) * (1 - 1 / 2) ^ 2) +
            1 / 4 * 1 / (1 - 1 / 2) ^ 2 : ℝ) = 67 / 3 by norm_num]
      have hrest :
          2 * (1 / 4 : ℝ) * 2 * (1 / 2) / (1 - 1 / 2) +
            (1 / 4 : ℝ) * 1 * (1 + 1 / 2) / (2 * (1 - 1 / 2) * (1 - 1 / 2)) +
            (8 / 3 : ℝ) * 1 / (2 * (1 - 1 / 2) * (1 - 1 / 2) ^ 2) +
            (1 / 2 : ℝ) * (1 / 4) * 2 / (2 * (1 - 1 / 2 * (1 / 2)) * (1 - 1 / 2)) +
            (1 / 4 : ℝ) ^ 2 * 2 / (2 * (1 - (1 / 2) ^ 2) * (1 - 1 / 2)) +
            3 * (1 / 4 : ℝ) ^ 2 * 1 * (1 / 2) / (2 * (1 - (1 / 2) ^ 2) * (1 - 1 / 2)) +
            3 * (8 / 3 : ℝ) ^ 2 * 1 / ((1 - (1 / 2) ^ 2) * (1 - 1 / 2) ^ 3) +
            3 * (1 / 4 : ℝ) ^ 2 * 1 ^ 2 * 1 / ((1 - (1 / 2) ^ 2) * (1 - 1 / 2)) +
            (0 : ℝ) * 1 / (1 - 1 / 2) +
            (8 / 3 / ((1 - 1 / 2) * (1 - 1 / 2) * (1 - 1 / 2)) + 1 / 4 * 1 / (1 - 1 / 2) ^ 2) *
              (2 * (1 / 4) / (2 * (1 - 1 / 2))) < 300 := by norm_num
      linarith
    linarith
  have hDu1_gr : IsGreatest {r : ℝ | ∃ l ∈ Finset.Icc 1 20, r = ∑ i : Fin 2, |grad l i|} Du1 := by
    refine ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, by simp [hgrad_c 1]; norm_num [Du1]⟩, ?_⟩
    rintro r ⟨l, _, rfl⟩; simp [hgrad_c l]; norm_num [Du1]
  have hDb1_gr :
      IsGreatest {r : ℝ | ∃ l ∈ Finset.Icc 1 20, r = ∑ i : Fin 2, |vStar l i - zStar l i|} Db1 := by
    refine ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, by simp [vStar, zStar, uHalf, Db1]⟩, ?_⟩
    rintro r ⟨l, _, rfl⟩; simp [vStar, zStar, uHalf, Db1]
  have hDb2_gr : IsGreatest
      {r : ℝ | ∃ l ∈ Finset.Icc 1 20, r = ∑ i : Fin 2, (vStar l i - zStar l i) ^ 2} Db2 := by
    refine ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩,
      by simp [vStar, zStar, uHalf, Db2]; norm_num⟩, ?_⟩
    rintro r ⟨l, _, rfl⟩; simp [vStar, zStar, uHalf, Db2]; norm_num
  have hDΔu2_gr : IsGreatest
      {r : ℝ | ∃ l ∈ Finset.Icc 1 21, ∃ i : Fin 2, r = (uSeq l i - uHalf i) ^ 2} DΔu2 := by
    refine ⟨⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩, 0, by simp [uSeq, DΔu2]⟩, ?_⟩
    rintro r ⟨l, _, i, rfl⟩; simp [uSeq, DΔu2]
  refine ⟨Matrix.PosDef.one, ncvTwoSensorM_posSemidef, huHalf, hmin, fun l hl ↦ ?_, hphi_mono,
    fun _ _ ↦ by norm_num [αbar, α₁Minus, α₁Plus], hDu1_gr, hDphi_gr, hDb1_gr, hDb2_gr,
    witness_isGreatest_snSimplex_diam, hDΔu2_gr, hneg, by simp [danRegret_def, uSeq]⟩
  have hfp := witness_admm_fixed_point (ρ := 0) (γ := 1) (β₁ := β₁) (η₁ := η₁)
    (by norm_num : 0 < ρa) (by norm_num : 0 < ηa) (by norm_num : 0 ≤ β₂) (by norm_num : β₂ < 1) l hl
  have hz0 : (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := by ext; simp
  refine ⟨hfp.1, hfp.2.1, ?_, ?_⟩
  · simpa [JP, uHalf, zStar, vStar, uSeq, grad, mHat, vHat, αbar, zero_div, zero_mul, hz0] using
      hfp.2.2.1
  · simpa [JP, uHalf, zStar, vStar, uSeq, grad, mHat, vHat, αbar, zero_div, zero_mul, hz0] using
      hfp.2.2.2.2.2.2.2.2.2

end Theorem1Refutation

/-! ### Appendix A Fallacy Counterexamples (`main.tex:1725-2095`) -/

section AppendixAFallacies

/-- **Appendix A Fallacy 1 (`main.tex:1879`)**: `∑_{l=2}^L (φ_{l,i} - φ_{l-1,i})` grows like
`Ω(√L)` rather than being bounded by `2 D_φ`, even with `φ_{l,0}^{-1} ≤ 1 = D_φ` decreasing and
`0 < β₂, ηa < 1`, `0 < ρa`. At `L = 9`, `2 * D_φ = 2 < ∑_{l=2}^9 (φ_{l,0} - φ_{l-1,0})`. -/
theorem appendixA_term1_L1879_false :
    let grad : ℕ → Fin 1 → ℝ := fun _ _ ↦ 1
    let vHat := danMomentum2 (1 / 2) grad
    let αbar : ℕ → ℝ := fun _ ↦ 1 / 2
    let Dφ : ℝ := 1
    (∀ l ≥ 1, danPhiInv (1 / 4) (1 / 2) αbar vHat l 0 ≤ Dφ) ∧
      (∀ l ≥ 2, danPhiInv (1 / 4) (1 / 2) αbar vHat l 0 ≤
        danPhiInv (1 / 4) (1 / 2) αbar vHat (l - 1) 0) ∧
      2 * Dφ < ∑ l ∈ Finset.Icc 2 9,
        (danPhiDiag (1 / 4) (1 / 2) αbar vHat l 0 -
          danPhiDiag (1 / 4) (1 / 2) αbar vHat (l - 1) 0) ∧
      ∀ L : ℕ, 9 ≤ L →
        2 * Real.sqrt L * (7 / 8 : ℝ) - 13 / 8 <
          ∑ l ∈ Finset.Icc 2 L,
            (danPhiDiag (1 / 4) (1 / 2) αbar vHat l 0 -
              danPhiDiag (1 / 4) (1 / 2) αbar vHat (l - 1) 0) := by
  intro grad vHat αbar Dφ
  have hv_eq : ∀ l : ℕ, vHat l 0 = 1 - (1 / 2 : ℝ) ^ l := fun l ↦ by
    induction l with
    | zero => simp [vHat]
    | succ k ih =>
        dsimp only [vHat] at ih ⊢; rw [danMomentum2_succ_apply, ih]; simp [grad]; ring
  have hv_nn : ∀ l : ℕ, 0 ≤ vHat l 0 := fun l ↦ by
    rw [hv_eq]; linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := l)]
  have hphi_eq : ∀ l : ℕ, 1 ≤ l →
      danPhiDiag (1 / 4) (1 / 2) αbar vHat l 0 =
        2 * Real.sqrt l * Real.sqrt (1 - (1 / 2 : ℝ) ^ l) + (1 / 4) * (1 / 2 : ℝ) ^ l := by
    intro l _
    rw [danPhiDiag_apply, danStepSize_def, danRhoA_def, abs_of_nonneg (hv_nn l), hv_eq l]
    simp only [αbar]; rw [div_div_eq_mul_div, div_div_eq_mul_div]; ring
  have htel : ∀ L : ℕ, 1 ≤ L →
      ∑ l ∈ Finset.Icc 2 L,
        (danPhiDiag (1 / 4) (1 / 2) αbar vHat l 0 -
          danPhiDiag (1 / 4) (1 / 2) αbar vHat (l - 1) 0) =
        danPhiDiag (1 / 4) (1 / 2) αbar vHat L 0 - danPhiDiag (1 / 4) (1 / 2) αbar vHat 1 0 := by
    intro L hL
    induction L, hL using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
        rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ k + 1), ih, Nat.add_sub_cancel]; ring
  have hphi1_ub : danPhiDiag (1 / 4) (1 / 2) αbar vHat 1 0 < 13 / 8 := by
    rw [hphi_eq 1 le_rfl]; simp only [Nat.cast_one, Real.sqrt_one, pow_one]
    have hrt : Real.sqrt (1 - 1 / 2 : ℝ) < 3 / 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith
  have hphi1_lb : (1 : ℝ) ≤ danPhiDiag (1 / 4) (1 / 2) αbar vHat 1 0 := by
    rw [hphi_eq 1 le_rfl]; simp only [Nat.cast_one, Real.sqrt_one, pow_one]
    have hrt : (1 / 2 : ℝ) ≤ Real.sqrt (1 - 1 / 2 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
    linarith
  have hmono : ∀ l ≥ 2,
      danPhiDiag (1 / 4) (1 / 2) αbar vHat (l - 1) 0 ≤
        danPhiDiag (1 / 4) (1 / 2) αbar vHat l 0 := fun l hl ↦ by
    rw [hphi_eq l (by omega), hphi_eq (l - 1) (by omega)]
    have hv_mono : Real.sqrt (1 - (1 / 2 : ℝ) ^ (l - 1)) ≤ Real.sqrt (1 - (1 / 2 : ℝ) ^ l) := by
      have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num) (Nat.sub_le l 1)
      exact Real.sqrt_le_sqrt (by linarith)
    have hv_lb : (1 / 2 : ℝ) ≤ Real.sqrt (1 - (1 / 2 : ℝ) ^ l) := by
      refine Real.le_sqrt_of_sq_le ?_
      have hp : (1 / 2 : ℝ) ^ l ≤ 1 / 2 := by
        simpa [pow_one] using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num) (by omega : 1 ≤ l)
      linarith
    have h1 : 2 * Real.sqrt (l - 1 : ℕ) * Real.sqrt (1 - (1 / 2 : ℝ) ^ (l - 1)) ≤
        2 * Real.sqrt (l - 1 : ℕ) * Real.sqrt (1 - (1 / 2 : ℝ) ^ l) :=
      mul_le_mul_of_nonneg_left hv_mono (by positivity)
    have h2 : (1 / 2 : ℝ) ^ l ≤
        2 * (Real.sqrt l - Real.sqrt (l - 1 : ℕ)) * Real.sqrt (1 - (1 / 2 : ℝ) ^ l) := by
      have hsd : (1 : ℝ) * (1 / 2 : ℝ) ^ l ≤ Real.sqrt l - Real.sqrt (l - 1 : ℕ) := by
        simpa [one_div, inv_pow] using sqrt_sub_sqrt_pred_ge hl
      have hle : ((l - 1 : ℕ) : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.sub_le l 1
      nlinarith [sub_nonneg.mpr (Real.sqrt_le_sqrt hle)]
    have hpow_diff : (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (l - 1) - (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ l =
        (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ l := by
      have hp : (1 / 2 : ℝ) ^ (l - 1) = 2 * (1 / 2 : ℝ) ^ l := by
        cases l with | zero => omega | succ m => simp [pow_succ]; ring
      rw [hp]; ring
    linarith [show 2 * (Real.sqrt l - Real.sqrt (l - 1 : ℕ)) * Real.sqrt (1 - (1 / 2 : ℝ) ^ l) =
        2 * Real.sqrt l * Real.sqrt (1 - (1 / 2 : ℝ) ^ l) -
          2 * Real.sqrt (l - 1 : ℕ) * Real.sqrt (1 - (1 / 2 : ℝ) ^ l) by ring,
      show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l by positivity]
  have hdiag_ge1 : ∀ l ≥ 1, (1 : ℝ) ≤ danPhiDiag (1 / 4) (1 / 2) αbar vHat l 0 := by
    intro l hl; induction l, hl using Nat.le_induction with
    | base => exact hphi1_lb
    | succ k hk ih => exact ih.trans (hmono (k + 1) (by omega))
  have hgrowth : ∀ L : ℕ, 9 ≤ L →
      2 * Real.sqrt L * (7 / 8 : ℝ) - 13 / 8 <
        ∑ l ∈ Finset.Icc 2 L,
          (danPhiDiag (1 / 4) (1 / 2) αbar vHat l 0 -
            danPhiDiag (1 / 4) (1 / 2) αbar vHat (l - 1) 0) := fun L hL ↦ by
    rw [htel L (by omega), hphi_eq L (by omega)]
    have hpow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) hL
    have hv_lb : (7 / 8 : ℝ) ≤ Real.sqrt (1 - (1 / 2 : ℝ) ^ L) :=
      Real.le_sqrt_of_sq_le (by linarith [show (1 / 2 : ℝ) ^ 9 = 1 / 512 by norm_num])
    have hterm1 : 2 * Real.sqrt L * (7 / 8 : ℝ) ≤
        2 * Real.sqrt L * Real.sqrt (1 - (1 / 2 : ℝ) ^ L) :=
      mul_le_mul_of_nonneg_left hv_lb (by positivity)
    linarith [show (0 : ℝ) ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ L by positivity]
  refine ⟨fun l hl ↦ by rw [danPhiInv_apply]; exact inv_le_one_of_one_le₀ (hdiag_ge1 l hl),
    fun l hl ↦ by
      rw [danPhiInv_apply, danPhiInv_apply]
      exact inv_anti₀ (lt_of_lt_of_le zero_lt_one (hdiag_ge1 (l - 1) (by omega))) (hmono l hl),
    ?_, hgrowth⟩
  have h9 := hgrowth 9 le_rfl
  rw [show Real.sqrt (9 : ℕ) = 3 by
    rw [Nat.cast_ofNat, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h9
  linarith

/-- **Appendix A Fallacy 2 (`main.tex:1893, 1899`)**: at `p = l ≥ 1`, the empty product
`∏_{q=1}^{l-p} β_{1,l-q+1}` equals `1`, which strictly exceeds `β₁^{l-p} η₁^l = η₁^l`
for `η₁ ∈ (0, 1)`. -/
theorem appendixA_term2_L1893_false {β₁ η₁ : ℝ} {l : ℕ}
    (hη0 : 0 < η₁) (hη1 : η₁ < 1) (hl : 1 ≤ l) :
    β₁ ^ (l - l) * η₁ ^ l < ∏ q ∈ Finset.Icc 1 (l - l), danBeta1 β₁ η₁ (l - q + 1) := by
  simp only [Nat.sub_self, pow_zero, one_mul, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1),
    Finset.prod_empty]
  exact pow_lt_one₀ hη0.le hη1 (by omega)

/-- **Appendix A Fallacy 4 (`main.tex:1999`)**: `‖Φ_l^{-1/2} 1‖^2 = ∑_{i=1}^N φ_{l,i}^{-1}`
is bounded by `N * D_φ`, not `D_φ`; for `N ≥ 2` and `φInv = fun _ ↦ 1`, `D_φ = 1 < N`. -/
theorem appendixA_term4_L1999_false {N : ℕ} (hN : 2 ≤ N) :
    let φInv : Fin N → ℝ := fun _ ↦ 1
    (∀ i : Fin N, φInv i ≤ 1) ∧ (1 : ℝ) < ∑ i : Fin N, φInv i := by
  intro φInv
  refine ⟨fun _ ↦ le_rfl, ?_⟩
  simp only [φInv, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  exact_mod_cast (by omega : 1 < N)

/-- **Appendix A Sign Fallacy (`main.tex:1774, 1813`)**: when `ν_l < 0` (`d_⋆ < 0`),
multiplying Young's bound by `ν_l` yields a strictly negative quantity less than
`ν_l * ∑ i, (u_i - u_⋆,i) = 0` on `snSimplexSet`. -/
theorem appendixA_nu_sign_L1813_false {N : ℕ} (hN : 0 < N) {Nmax : ℝ}
    {φInv dStar u uStar : Fin N → ℝ} (hφ : ∀ i, 0 < φInv i) (hd : ∀ i, dStar i < 0)
    (hu : u ∈ snSimplexSet N Nmax) (huStar : uStar ∈ snSimplexSet N Nmax) :
    danNu φInv dStar < 0 ∧
      danNu φInv dStar * ∑ i : Fin N, (u i - uStar i) = 0 ∧
      danNu φInv dStar *
          ((∑ i : Fin N, φInv i) / 2 + (∑ i : Fin N, (φInv i)⁻¹ * (u i - uStar i) ^ 2) / 2) <
        danNu φInv dStar * ∑ i : Fin N, (u i - uStar i) := by
  have hsum_pos : 0 < ∑ i : Fin N, φInv i :=
    Finset.sum_pos (fun i _ ↦ hφ i) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hnum_neg : ∑ i : Fin N, φInv i * dStar i < 0 :=
    Finset.sum_neg (fun i _ ↦ mul_neg_of_pos_of_neg (hφ i) (hd i)) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hν_neg : danNu φInv dStar < 0 := by
    rw [danNu_def]; exact div_neg_of_neg_of_pos hnum_neg hsum_pos
  have hΔ_zero : ∑ i : Fin N, (u i - uStar i) = 0 := by
    rw [Finset.sum_sub_distrib, (mem_snSimplexSet_iff.mp hu).1,
      (mem_snSimplexSet_iff.mp huStar).1, sub_self]
  have hquad_pos : 0 < (∑ i : Fin N, φInv i) / 2 +
      (∑ i : Fin N, (φInv i)⁻¹ * (u i - uStar i) ^ 2) / 2 := by
    have hnn : 0 ≤ ∑ i : Fin N, (φInv i)⁻¹ * (u i - uStar i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (inv_nonneg.mpr (hφ i).le) (sq_nonneg _)
    linarith
  refine ⟨hν_neg, by rw [hΔ_zero, mul_zero], ?_⟩
  rw [hΔ_zero, mul_zero]; exact mul_neg_of_neg_of_pos hν_neg hquad_pos

end AppendixAFallacies

end Papers.arxiv_2307_04977
