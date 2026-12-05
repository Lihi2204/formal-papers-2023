module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Abdalmoaty, Jared Miller, Mingzhou
   Yin, Roy S. Smith, "Frequency-Domain Identification of Discrete-Time Systems using
   Sum-of-Rational Optimization", arXiv:2312.15722 (v1), https://arxiv.org/abs/2312.15722v1, DOI:
   https://doi.org/10.3929/ethz-b-000646581. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_15722.Defs

/-!
# Source-Paper Errata for Sum-of-Rational System Identification

This module formalizes four errata in `arXiv:2312.15722v1` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Counterexample to unguarded `\label{thm:meas_lower_bound}` (`n = 1, N_f = 1`)**: over
   `K_0 = {(-1, 0)} ∪ {(a, 2a + 2) : a ∈ [0, 1]}` with `ω_1 = 0`, `G_1 = 0`, `W_1 = 1`, both
   `Assumption1` (at `a* = -1, b* = 0`) and `Assumption2` (at `(0, 2)`) hold. Since `B(z⁻¹) = 0`
   identically, the transfer function vanishes for `z ≠ 1` with removable-singularity MSE limit
   `0` as `z → 1` (`err1_freqMSE_tendsto_zero`), matching Lean's totalized `weightedFreqMSE` value
   `0` at `(-1, 0)` solely because `b* = 0` and `G_1 = 0` (`sysidOpt = 0`), while the MSE on the
   regular locus is identically `4` (`err1_regularLocus_mse`). Every feasible measure-LP pair has
   objective `4`, so `sysidMeasLP = 4 > 0 = sysidOpt`, refuting `\label{thm:meas_lower_bound}` as
   stated.
2. **Proof-step refutation (`sections/rational_sysid.tex:187-198`)**: setting `μ = dirac x` and
   `ν_f = 0` (or any measure vanishing off `{y | eval y (qPoly n (ω f)) ≠ 0}`, including
   `c • dirac x` at a pole) violates the `(0, 0)` moment-matching constraint `0 = 1`.
3. **Nontrivial `n = 2, N_f = 1` pole-zero cancellation witness**: over the two-point compact set
   `K_0 = {0, (-3/2, 1/2, 1, -1)}` with `ω_1 = 0`, `G_1 = 2`, `W_1 = 1`, `Assumption1` and
   `Assumption2` hold, `1 + A(z⁻¹) = (1 - z⁻¹)(1 - z⁻¹ / 2)` and `B(z⁻¹) = (1 - z⁻¹) z⁻¹ ≠ 0`
   cancel for `z ≠ 1` to yield removable-singularity transfer limit `2 = G_1` and analytic MSE
   limit `0` as `z → 1`, while `p_1(xBar_err2) = q_1(xBar_err2) = 0`, the regular-locus MSE is
   `4`, and `sysidMeasLP = 4`.
4. **Table 1 and Section 4.2 combinatorial errata (`sections/rational_sdp.tex:58,65`)**:
   the stray index `k` in Table 1, the binomial index mismatch `binom(2n+d+1, 2n+1) ≠ binom(2n+d+1,
   d+1)` (`4 ≠ 6` at `n = 1, d = 1`, vs. `binom(2n+d+1, 2n) = binom(2n+d+1, d+1)`), and the
   exact criterion `2n + d + 1 ≤ n(d + 1)` under which the stabilizing-PMI block dominates the
   moment block (failing at `n = 3, d = 1`, `21 < 28`).

## Main declarations

- **Counterexample (`n = 1, N_f = 1`)**: `G_err1`, `ω_err1` (`ω_err1_def`), `Gdata_err1`, `W_err1`,
  `aStar_err1`, `bStar_err1`, `K0Set_G_err1_eq`, `err1_assumption1`, `err1_minimizer`,
  `err1_assumption2`, `err1_denPolyVal_ne_zero`, `err1_transferFunction_eq_zero`,
  `err1_transferFunction_tendsto_zero`, `err1_freqMSE_tendsto_zero`, `err1_regularLocus_mse`,
  `err1_sysidOpt_eq_zero`, `err1_sysidMeasLP_eq_four`, `err1_refutes_thm_meas_lower_bound`.
- **Proof-step refutations**: `proof_step_ae_qPoly_zero_infeasible`,
  `proof_step_dirac_at_pole_infeasible`, `proof_step_dirac_zero_nu_infeasible`.
- **Pole-zero cancellation witness (`n = 2, N_f = 1`)**: `G_err2`, `ω_err2` (`ω_err2_def`),
  `Gdata_err2`, `W_err2`, `aBar_err2`, `bBar_err2`, `xBar_err2`, `err2_assumption1`,
  `err2_assumption2`, `denPolyVal_aBar_err2`, `numPolyVal_bBar_err2`,
  `numPolyVal_bBar_err2_ne_zero`, `err2_transferFunction_tendsto_two`, `err2_freqMSE_tendsto_zero`,
  `err2_regularLocus_mse`, `err2_sysidMeasLP_eq_four`, `err2_pole_zero_cancellation_witness`.
- **Table 1 / Section 4.2 combinatorial errata**: `table1_binomial_index_mismatch_witness`,
  `table1_card_nu_blocks`, `table1_pmi_dominance_iff`,
  `table1_pmi_dominance_iff_and_counterexample`.
-/

public section

open Complex MvPolynomial MeasureTheory Optimization.SumOfSquares
open scoped Topology

namespace Papers.arxiv_2312_15722

/-! ### 1. Counterexample to unguarded `thm:meas_lower_bound` (`n = 1, N_f = 1`) -/

/-- BSA generator set `G_err1` cutting out `{(-1, 0)} ∪ {(a, 2a + 2) : a ∈ [0, 1]}`. -/
noncomputable def G_err1 : Set (MvPolynomial (Fin 1 ⊕ Fin 1) ℝ) :=
  {X (Sum.inl 0) + 1, 1 - X (Sum.inl 0), X (Sum.inr 0), 4 - X (Sum.inr 0),
    X (Sum.inl 0) * (X (Sum.inl 0) + 1),
    X (Sum.inr 0) - 2 * X (Sum.inl 0) - 2,
    2 * X (Sum.inl 0) + 2 - X (Sum.inr 0)}

theorem G_err1_def : G_err1 =
    {X (Sum.inl 0) + 1, 1 - X (Sum.inl 0), X (Sum.inr 0), 4 - X (Sum.inr 0),
      X (Sum.inl 0) * (X (Sum.inl 0) + 1),
      X (Sum.inr 0) - 2 * X (Sum.inl 0) - 2,
      2 * X (Sum.inl 0) + 2 - X (Sum.inr 0)} := by rfl

/-- Frequency vector `ω_err1 = ![0]` for the `n = 1` counterexample. -/
def ω_err1 : Fin 1 → ℝ := 0
theorem ω_err1_def : ω_err1 = (0 : Fin 1 → ℝ) := by rfl
@[simp, grind =] theorem ω_err1_apply (f : Fin 1) : ω_err1 f = 0 := by rfl

/-- Data vector `Gdata_err1 = ![0]` for the `n = 1` counterexample. -/
def Gdata_err1 : Fin 1 → ℂ := 0
theorem Gdata_err1_def : Gdata_err1 = (0 : Fin 1 → ℂ) := by rfl
@[simp, grind =] theorem Gdata_err1_apply (f : Fin 1) : Gdata_err1 f = 0 := by rfl

/-- Weight vector `W_err1 = ![1]` for the `n = 1` counterexample. -/
def W_err1 : Fin 1 → ℂ := 1
theorem W_err1_def : W_err1 = (1 : Fin 1 → ℂ) := by rfl
@[simp, grind =] theorem W_err1_apply (f : Fin 1) : W_err1 f = 1 := by rfl

/-- True/optimal denominator coefficient `aStar_err1 = ![-1]`. -/
def aStar_err1 : Fin 1 → ℝ := ![-1]
theorem aStar_err1_def : aStar_err1 = ![-1] := by rfl
@[simp, grind =] theorem aStar_err1_apply (k : Fin 1) : aStar_err1 k = -1 := by
  fin_cases k; rfl

/-- True/optimal numerator coefficient `bStar_err1 = ![0]`. -/
def bStar_err1 : Fin 1 → ℝ := ![0]
theorem bStar_err1_def : bStar_err1 = ![0] := by rfl
@[simp, grind =] theorem bStar_err1_apply (k : Fin 1) : bStar_err1 k = 0 := by
  fin_cases k; rfl

/-- Coordinate characterization of `K0Set G_err1`. -/
theorem mem_K0Set_G_err1_iff {x : Fin 1 ⊕ Fin 1 → ℝ} :
    x ∈ K0Set G_err1 ↔
      (x (Sum.inl 0) = -1 ∧ x (Sum.inr 0) = 0) ∨
        (0 ≤ x (Sum.inl 0) ∧ x (Sum.inl 0) ≤ 1 ∧
          x (Sum.inr 0) = 2 * x (Sum.inl 0) + 2) := by
  rw [mem_K0Set_iff, G_err1_def]
  constructor
  · intro hx
    have hev {p : MvPolynomial (Fin 1 ⊕ Fin 1) ℝ} (hp : p ∈ _) :
        0 ≤ MvPolynomial.eval x p := hx p hp
    have h1 := hev (show X (Sum.inl 0) + 1 ∈ _ by simp)
    have h2 := hev (show 1 - X (Sum.inl 0) ∈ _ by simp)
    have h5 := hev (show X (Sum.inl 0) * (X (Sum.inl 0) + 1) ∈ _ by simp)
    have h6 := hev (show X (Sum.inr 0) - 2 * X (Sum.inl 0) - 2 ∈ _ by simp)
    have h7 := hev (show 2 * X (Sum.inl 0) + 2 - X (Sum.inr 0) ∈ _ by simp)
    simp only [map_add, map_sub, map_mul, map_one, map_ofNat, eval_X] at h1 h2 h5 h6 h7
    have hb : x (Sum.inr 0) = 2 * x (Sum.inl 0) + 2 := by linarith
    by_cases ha : x (Sum.inl 0) + 1 = 0
    · left; refine ⟨by linarith, by linarith⟩
    · right
      have hpos : 0 < x (Sum.inl 0) + 1 := lt_of_le_of_ne h1 (Ne.symm ha)
      have ha0 : 0 ≤ x (Sum.inl 0) := nonneg_of_mul_nonneg_left h5 hpos
      exact ⟨ha0, by linarith, hb⟩
  · rintro (⟨ha, hb⟩ | ⟨ha0, ha1, hb⟩) g hg
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [map_add, map_sub, map_mul, map_one, map_ofNat, eval_X, ha, hb] <;> norm_num
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [map_add, map_sub, map_mul, map_one, map_ofNat, eval_X, hb] <;>
        linarith [mul_nonneg ha0 (by linarith : 0 ≤ x (Sum.inl 0) + 1)]

/-- Explicit decomposition `K0Set G_err1 = {(-1, 0)} ∪ {(a, 2a + 2) : a ∈ [0, 1]}`. -/
theorem K0Set_G_err1_eq :
    K0Set G_err1 =
      {x | x (Sum.inl 0) = -1 ∧ x (Sum.inr 0) = 0} ∪
        {x | x (Sum.inl 0) ∈ Set.Icc 0 1 ∧ x (Sum.inr 0) = 2 * x (Sum.inl 0) + 2} := by
  ext x
  rw [mem_K0Set_G_err1_iff]
  simp [Set.mem_Icc, and_assoc]

private lemma err1_b_eq_two_mul_a_add_two {x : Fin 1 ⊕ Fin 1 → ℝ} (hx : x ∈ K0Set G_err1) :
    bPart x 0 = 2 * aPart x 0 + 2 := by
  rcases mem_K0Set_G_err1_iff.mp hx with ⟨ha, hb⟩ | ⟨_, _, hb⟩
  · simp [aPart_apply, bPart_apply, ha, hb]
  · simp [aPart_apply, bPart_apply, hb]

/-- On `K0Set G_err1`, `p_1(a, b) = 4 q_1(a)` identically. -/
theorem err1_pPoly_eq_four_mul_qPoly {x : Fin 1 ⊕ Fin 1 → ℝ} (hx : x ∈ K0Set G_err1) :
    MvPolynomial.eval x (pPoly 1 (ω_err1 0) (Gdata_err1 0) (W_err1 0)) =
      4 * MvPolynomial.eval x (qPoly 1 (ω_err1 0)) := by
  have hb := err1_b_eq_two_mul_a_add_two hx
  rw [eval_pPoly, eval_qPoly, ω_err1_apply, Gdata_err1_apply, W_err1_apply,
    denPolyVal_apply, numPolyVal_apply]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, inv_one, one_pow, mul_one,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, zero_mul, zero_sub, norm_neg,
    one_mul]
  have hden : (1 + (aPart x 0 : ℂ)) = ((1 + aPart x 0 : ℝ) : ℂ) := by push_cast; ring
  rw [hden, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, hb]
  ring

/-- `Assumption1` holds for `(G_err1, aStar_err1, bStar_err1)`. -/
theorem err1_assumption1 : Assumption1 G_err1 aStar_err1 bStar_err1 := by
  rw [assumption1_iff]
  refine ⟨?_, ?_, ?_⟩
  · rw [G_err1_def]
    simp
  · refine isArchimedeanQuadraticModule_of_box_bounds (G := G_err1)
      (a := Sum.elim ![-1] ![0]) (b := Sum.elim ![1] ![4]) ?_ ?_
    · intro i
      rw [G_err1_def]
      rcases i with i | i <;> fin_cases i
      · simp [sub_neg_eq_add]
      · right; right; left; simp
    · intro i
      rw [G_err1_def]
      rcases i with i | i <;> fin_cases i
      · right; left; simp
      · right; right; right; left; simp [map_ofNat]
  · rw [mem_K0Set_G_err1_iff]
    left
    simp [mkParam_apply]

private lemma err1_weightedFreqMSE_aStar_bStar :
    weightedFreqMSE ω_err1 Gdata_err1 W_err1 aStar_err1 bStar_err1 = 0 := by
  -- Note: `transferFunction aStar_err1 bStar_err1 1 = 0 / 0`, so Lean's totalized `ℂ` division
  -- yields `0`, matching the analytic removable-singularity limit (`err1_freqMSE_tendsto_zero`)
  -- solely because `bStar_err1 = 0` and `Gdata_err1 = 0`.
  rw [weightedFreqMSE_apply]
  simp [transferFunction_apply, numPolyVal_apply]

/-- `mkParam aStar_err1 bStar_err1` is a global minimizer of Lean's `weightedFreqMSE` on
`K0Set G_err1` (at `(-1, 0)`, totalized `0 / 0 = 0` coincides with the removable-singularity
analytic limit `0` solely because `bStar_err1 = 0` and `Gdata_err1 = 0`). -/
theorem err1_minimizer :
    IsMinOn (fun x ↦ weightedFreqMSE ω_err1 Gdata_err1 W_err1 (aPart x) (bPart x))
      (K0Set G_err1) (mkParam aStar_err1 bStar_err1) := by
  intro x _
  change weightedFreqMSE ω_err1 Gdata_err1 W_err1
    (aPart (mkParam aStar_err1 bStar_err1)) (bPart (mkParam aStar_err1 bStar_err1)) ≤
    weightedFreqMSE ω_err1 Gdata_err1 W_err1 (aPart x) (bPart x)
  rw [aPart_mkParam, bPart_mkParam, err1_weightedFreqMSE_aStar_bStar]
  exact weightedFreqMSE_nonneg ω_err1 Gdata_err1 W_err1 (aPart x) (bPart x)

/-- `Assumption2` holds for `(G_err1, ω_err1)` via the regular point `(0, 2) ∈ K0Set G_err1`. -/
theorem err1_assumption2 : Assumption2 G_err1 ω_err1 := by
  rw [assumption2_iff]
  refine ⟨mkParam ![0] ![2], ?_, ?_⟩
  · rw [mem_K0Set_G_err1_iff]
    right
    simp [mkParam_apply]
  · rw [mem_regularLocus_iff]
    intro f
    fin_cases f
    rw [ω_err1_apply, denPolyVal_apply, aPart_mkParam]
    simp

/-- `numPolyVal bStar_err1 z = 0` identically for all `z : ℂ`. -/
theorem numPolyVal_bStar_err1_eq_zero (z : ℂ) : numPolyVal bStar_err1 z = 0 := by
  rw [numPolyVal_apply]
  simp

/-- Away from `z = 1`, `denPolyVal aStar_err1 z = 1 - z⁻¹` is nonzero. -/
theorem err1_denPolyVal_ne_zero {z : ℂ} (hz1 : z ≠ 1) :
    denPolyVal aStar_err1 z ≠ 0 := by
  rw [denPolyVal_apply]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, aStar_err1_apply,
    Complex.ofReal_neg, Complex.ofReal_one, Fin.coe_ofNat_eq_mod, Nat.zero_mod, zero_add,
    pow_one, neg_mul, one_mul, ← sub_eq_add_neg]
  exact sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr hz1))

/-- Away from the pole `z = 1`, `denPolyVal aStar_err1 z ≠ 0` and
`transferFunction aStar_err1 bStar_err1 z = 0` without relying on `0 / 0 = 0`. -/
theorem err1_transferFunction_eq_zero {z : ℂ} (hz1 : z ≠ 1) :
    transferFunction aStar_err1 bStar_err1 z = 0 := by
  rw [transferFunction_apply]
  exact (div_eq_iff (err1_denPolyVal_ne_zero hz1)).mpr
    (by rw [numPolyVal_bStar_err1_eq_zero, zero_mul])

/-- As a removable singularity as `z → 1` (`z ≠ 1`), the limit transfer value at
`(aStar_err1, bStar_err1)` is `0 = Gdata_err1 0`. -/
theorem err1_transferFunction_tendsto_zero :
    Filter.Tendsto (transferFunction aStar_err1 bStar_err1)
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds (Gdata_err1 0)) := by
  rw [Gdata_err1_apply]
  refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz1
  exact (err1_transferFunction_eq_zero hz1).symm

/-- As `z → 1` (`z ≠ 1`), the analytic frequency-domain MSE at `(aStar_err1, bStar_err1)` tends
to `0` without evaluating at `z = 1`. -/
theorem err1_freqMSE_tendsto_zero :
    Filter.Tendsto
      (fun z : ℂ ↦ ‖W_err1 0 * (Gdata_err1 0 - transferFunction aStar_err1 bStar_err1 z)‖ ^ 2)
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds 0) := by
  have h : Filter.Tendsto
      (fun z : ℂ ↦ ‖W_err1 0 * (Gdata_err1 0 - transferFunction aStar_err1 bStar_err1 z)‖ ^ 2)
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds (‖W_err1 0 * (Gdata_err1 0 - Gdata_err1 0)‖ ^ 2)) :=
    (((continuous_const.sub continuous_id).const_mul (W_err1 0)).norm.pow 2).continuousAt.tendsto
      |>.comp err1_transferFunction_tendsto_zero
  simpa using h

/-- Every point on the regular locus `K0Set G_err1 ∩ regularLocus 1 1 ω_err1` has `weightedFreqMSE`
equal to `4`. -/
theorem err1_regularLocus_mse :
    ∀ x ∈ K0Set G_err1 ∩ regularLocus 1 1 ω_err1,
      weightedFreqMSE ω_err1 Gdata_err1 W_err1 (aPart x) (bPart x) = 4 := by
  intro x hx
  have hden := mem_regularLocus_iff.mp hx.2
  have hq0 : MvPolynomial.eval x (qPoly 1 (ω_err1 0)) ≠ 0 :=
    ((eval_qPoly_pos_iff x (ω_err1 0)).mpr (hden 0)).ne'
  rw [weightedFreqMSE_aPart_bPart_eq_sumOfRatiosEval ω_err1 Gdata_err1 W_err1 hden,
    sumOfRatiosEval_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    err1_pPoly_eq_four_mul_qPoly hx.1]
  exact mul_div_cancel_right₀ 4 hq0

/-- Lean's MSE infimum `sysidOpt` over `K0Set G_err1` is `0` (matching the analytic
removable-singularity MSE limit `0` at `(-1, 0)` solely because `bStar_err1 = 0` and
`Gdata_err1 = 0`). -/
theorem err1_sysidOpt_eq_zero :
    sysidOpt ω_err1 Gdata_err1 W_err1 (K0Set G_err1) = 0 := by
  have hx : mkParam aStar_err1 bStar_err1 ∈ K0Set G_err1 :=
    (assumption1_iff.mp err1_assumption1).2.2
  have hle : sysidOpt ω_err1 Gdata_err1 W_err1 (K0Set G_err1) ≤ 0 := by
    refine (sysidOpt_le_eval ω_err1 Gdata_err1 W_err1 hx).trans_eq ?_
    rw [aPart_mkParam, bPart_mkParam, err1_weightedFreqMSE_aStar_bStar]
  exact le_antisymm hle (sysidOpt_nonneg ω_err1 Gdata_err1 W_err1 (K0Set G_err1))

/-- Every feasible measure-LP pair on `K0Set G_err1` has objective `4`. -/
theorem err1_measObj_eq_four_of_feasible
    {μ : Measure (Fin 1 ⊕ Fin 1 → ℝ)} {ν : Fin 1 → Measure (Fin 1 ⊕ Fin 1 → ℝ)}
    (hfeas : IsSumOfRatiosMeasFeasible (K0Set G_err1) (fun f ↦ qPoly 1 (ω_err1 f)) μ ν) :
    sumOfRatiosMeasObj (fun f ↦ pPoly 1 (ω_err1 f) (Gdata_err1 f) (W_err1 f)) ν = 4 := by
  rcases isSumOfRatiosMeasFeasible_iff.mp hfeas with ⟨_, _, hμ1, _, hν, _⟩
  have hae : ∀ᵐ x ∂(ν 0),
      MvPolynomial.eval x (pPoly 1 (ω_err1 0) (Gdata_err1 0) (W_err1 0)) =
        4 * MvPolynomial.eval x (qPoly 1 (ω_err1 0)) :=
    (ae_iff.mpr (hν 0).2.1).mono fun x hx ↦ err1_pPoly_eq_four_mul_qPoly hx
  have hq_int : ∫ x, MvPolynomial.eval x (qPoly 1 (ω_err1 0)) ∂(ν 0) = 1 := by
    have hmul := hfeas.integral_mul 1 0
    rw [one_mul] at hmul
    simpa [Measure.real_def, hμ1] using hmul
  rw [sumOfRatiosMeasObj_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    integral_congr_ae hae, integral_const_mul, hq_int, mul_one]

/-- Every feasible measure-LP pair on `K0Set G_err1` has objective `4`, and `dirac (0, 2)` is
feasible, so `sysidMeasLP = 4`. -/
theorem err1_sysidMeasLP_eq_four :
    sysidMeasLP ω_err1 Gdata_err1 W_err1 (K0Set G_err1) = 4 := by
  have hx0 : mkParam ![0] ![2] ∈ K0Set G_err1 := by
    rw [mem_K0Set_G_err1_iff]; right; simp [mkParam_apply]
  have hq0 : ∀ f : Fin 1, 0 < MvPolynomial.eval (mkParam ![0] ![2]) (qPoly 1 (ω_err1 f)) := by
    intro f; fin_cases f
    rw [eval_qPoly_pos_iff, ω_err1_apply, denPolyVal_apply, aPart_mkParam]
    simp
  obtain ⟨hf0, -⟩ := isSumOfRatiosMeasFeasible_dirac
    (p := fun f ↦ pPoly 1 (ω_err1 f) (Gdata_err1 f) (W_err1 f)) hx0 hq0
  have hset :
      {v | ∃ μ ν, IsSumOfRatiosMeasFeasible (K0Set G_err1) (fun f ↦ qPoly 1 (ω_err1 f)) μ ν ∧
        v = sumOfRatiosMeasObj (fun f ↦ pPoly 1 (ω_err1 f) (Gdata_err1 f) (W_err1 f)) ν} =
        {4} := by
    ext v
    constructor
    · rintro ⟨_, _, hf, rfl⟩
      exact err1_measObj_eq_four_of_feasible hf
    · rintro rfl
      exact ⟨_, _, hf0, (err1_measObj_eq_four_of_feasible hf0).symm⟩
  rw [sysidMeasLP_def, sumOfRatiosMeasLP_def, hset, csInf_singleton]

/-- Direct refutation of `thm:meas_lower_bound` (`sections/rational_sysid.tex:171-202`), combining
the literal inequality refutation (`sysidMeasLP = 4 > 0 = sysidOpt`), the non-totalized
removable-singularity MSE limit `0` alongside regular-locus MSE `4` and `sysidMeasLP = 4`, and
the universally quantified negations (even with `IsMinOn`). -/
theorem err1_refutes_thm_meas_lower_bound :
    ¬ (sysidMeasLP ω_err1 Gdata_err1 W_err1 (K0Set G_err1) ≤
        sysidOpt ω_err1 Gdata_err1 W_err1 (K0Set G_err1)) ∧
    (Filter.Tendsto
        (fun z : ℂ ↦ ‖W_err1 0 * (Gdata_err1 0 - transferFunction aStar_err1 bStar_err1 z)‖ ^ 2)
        (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds 0) ∧
      (∀ x ∈ K0Set G_err1 ∩ regularLocus 1 1 ω_err1,
        weightedFreqMSE ω_err1 Gdata_err1 W_err1 (aPart x) (bPart x) = 4) ∧
      sysidMeasLP ω_err1 Gdata_err1 W_err1 (K0Set G_err1) = 4) ∧
    ¬ (∀ (n N_f : ℕ) (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
        (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (aStar bStar : Fin n → ℝ),
        Assumption1 Gset aStar bStar → Assumption2 Gset ω →
          sysidMeasLP ω G W (K0Set Gset) ≤ sysidOpt ω G W (K0Set Gset)) ∧
    ¬ (∀ (n N_f : ℕ) (ω : Fin N_f → ℝ) (G W : Fin N_f → ℂ)
        (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (aStar bStar : Fin n → ℝ),
        Assumption1 Gset aStar bStar → Assumption2 Gset ω →
          IsMinOn (fun x ↦ weightedFreqMSE ω G W (aPart x) (bPart x))
            (K0Set Gset) (mkParam aStar bStar) →
          sysidMeasLP ω G W (K0Set Gset) ≤ sysidOpt ω G W (K0Set Gset)) := by
  have h1 : ¬ (sysidMeasLP ω_err1 Gdata_err1 W_err1 (K0Set G_err1) ≤
      sysidOpt ω_err1 Gdata_err1 W_err1 (K0Set G_err1)) := by
    rw [err1_sysidMeasLP_eq_four, err1_sysidOpt_eq_zero]
    norm_num
  refine ⟨h1, ⟨err1_freqMSE_tendsto_zero, err1_regularLocus_mse, err1_sysidMeasLP_eq_four⟩,
    fun H ↦ h1 (H 1 1 ω_err1 Gdata_err1 W_err1 G_err1 aStar_err1 bStar_err1
      err1_assumption1 err1_assumption2),
    fun H ↦ h1 (H 1 1 ω_err1 Gdata_err1 W_err1 G_err1 aStar_err1 bStar_err1
      err1_assumption1 err1_assumption2 err1_minimizer)⟩

/-! ### 2. Refutation of the `ν_f = 0` proof step (`sections/rational_sysid.tex:187-198`) -/

/-- Any `ν` with `(ν f) {y | eval y (qPoly n (ω f)) ≠ 0} = 0` fails the `(0, 0)` moment constraint
against every probability measure `μ`, regardless of poles. -/
theorem proof_step_ae_qPoly_zero_infeasible {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (f : Fin N_f)
    (μ : Measure (Fin n ⊕ Fin n → ℝ)) (ν : Fin N_f → Measure (Fin n ⊕ Fin n → ℝ))
    (hν_null : (ν f) {y | MvPolynomial.eval y (qPoly n (ω f)) ≠ 0} = 0) :
    ¬ IsSumOfRatiosMeasFeasible (K0Set Gset) (fun i ↦ qPoly n (ω i)) μ ν := by
  intro hfeas
  rcases isSumOfRatiosMeasFeasible_iff.mp hfeas with ⟨_, _, hμ1, _, _, hmom⟩
  have h0 := hmom 0 f
  have hae : ∀ᵐ y ∂(ν f), MvPolynomial.eval y (qPoly n (ω f)) = 0 := ae_iff.mpr hν_null
  have hlhs :
      ∫ y, MvPolynomial.eval y (MvPolynomial.monomial 0 (1 : ℝ) * qPoly n (ω f)) ∂(ν f) = 0 := by
    have h1 : (MvPolynomial.monomial 0 (1 : ℝ) : MvPolynomial (Fin n ⊕ Fin n) ℝ) = 1 := by
      simp
    rw [h1, one_mul, integral_congr_ae hae, integral_zero]
  have hrhs : ∫ y, MvPolynomial.eval y (MvPolynomial.monomial 0 (1 : ℝ)) ∂μ = 1 := by
    simp [Measure.real_def, hμ1]
  linarith

/-- Setting `ν f = c • Measure.dirac x` at any pole `eval x (qPoly n (ω f)) = 0` violates
`IsSumOfRatiosMeasFeasible` for every `μ`. -/
theorem proof_step_dirac_at_pole_infeasible {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (f : Fin N_f)
    (μ : Measure (Fin n ⊕ Fin n → ℝ)) (ν : Fin N_f → Measure (Fin n ⊕ Fin n → ℝ))
    {x : Fin n ⊕ Fin n → ℝ} (hq0 : MvPolynomial.eval x (qPoly n (ω f)) = 0)
    (c : ENNReal) (hν : ν f = c • Measure.dirac x) :
    ¬ IsSumOfRatiosMeasFeasible (K0Set Gset) (fun i ↦ qPoly n (ω i)) μ ν := by
  intro hfeas
  rcases isSumOfRatiosMeasFeasible_iff.mp hfeas with ⟨_, _, hμ1, _, _, hmom⟩
  have h0 := hmom 0 f
  have h1 : (MvPolynomial.monomial 0 (1 : ℝ) : MvPolynomial (Fin n ⊕ Fin n) ℝ) = 1 := by simp
  rw [h1, one_mul, hν, integral_smul_measure, integral_dirac, hq0, smul_zero] at h0
  simp only [map_one, integral_const, smul_eq_mul, mul_one, Measure.real_def, hμ1,
    ENNReal.toReal_one] at h0
  linarith

/-- Refutation of the exact `μ = dirac x`, `ν f = 0` step in `rational_sysid.tex:187-198`:
`Measure.dirac x` is a valid probability measure on `K0Set Gset`, yet the `(0, 0)` moment-matching
constraint evaluates to `0 = 1`, making `(Measure.dirac x, ν)` infeasible. -/
theorem proof_step_dirac_zero_nu_infeasible {n N_f : ℕ} (ω : Fin N_f → ℝ)
    (Gset : Set (MvPolynomial (Fin n ⊕ Fin n) ℝ)) (f : Fin N_f)
    {x : Fin n ⊕ Fin n → ℝ} (hx : x ∈ K0Set Gset)
    (ν : Fin N_f → Measure (Fin n ⊕ Fin n → ℝ)) (hν : ν f = 0) :
    IsFiniteMeasure (Measure.dirac x) ∧
      (Measure.dirac x) (K0Set Gset)ᶜ = 0 ∧
      (Measure.dirac x) Set.univ = 1 ∧
      (∫ y, MvPolynomial.eval y (MvPolynomial.monomial 0 (1 : ℝ) * qPoly n (ω f)) ∂(ν f)) = 0 ∧
      (∫ y, MvPolynomial.eval y (MvPolynomial.monomial 0 (1 : ℝ)) ∂(Measure.dirac x)) = 1 ∧
      ¬ IsSumOfRatiosMeasFeasible (K0Set Gset) (fun i ↦ qPoly n (ω i)) (Measure.dirac x) ν := by
  refine ⟨inferInstance, by simp [Measure.dirac_apply, hx],
    Measure.dirac_apply_of_mem (Set.mem_univ x), ?_, by simp, ?_⟩
  · rw [hν]; simp
  · exact proof_step_ae_qPoly_zero_infeasible ω Gset f (Measure.dirac x) ν (by rw [hν]; simp)

/-! ### 3. Nontrivial `n = 2, N_f = 1` pole-zero cancellation witness -/

/-- BSA generator set `G_err2` cutting out `{0, (-3/2, 1/2, 1, -1)}` in `ℝ^4`. -/
noncomputable def G_err2 : Set (MvPolynomial (Fin 2 ⊕ Fin 2) ℝ) :=
  {X (Sum.inl 0) + 2, -X (Sum.inl 0),
    X (Sum.inl 1), C (1 / 2 : ℝ) - X (Sum.inl 1),
    X (Sum.inr 0), 1 - X (Sum.inr 0),
    X (Sum.inr 1) + 1, -X (Sum.inr 1),
    X (Sum.inl 1) * (2 * X (Sum.inl 1) - 1),
    X (Sum.inl 0) + 3 * X (Sum.inl 1), -(X (Sum.inl 0) + 3 * X (Sum.inl 1)),
    X (Sum.inr 0) - 2 * X (Sum.inl 1), 2 * X (Sum.inl 1) - X (Sum.inr 0),
    X (Sum.inr 1) + 2 * X (Sum.inl 1), -(X (Sum.inr 1) + 2 * X (Sum.inl 1))}

theorem G_err2_def : G_err2 =
    {X (Sum.inl 0) + 2, -X (Sum.inl 0),
      X (Sum.inl 1), C (1 / 2 : ℝ) - X (Sum.inl 1),
      X (Sum.inr 0), 1 - X (Sum.inr 0),
      X (Sum.inr 1) + 1, -X (Sum.inr 1),
      X (Sum.inl 1) * (2 * X (Sum.inl 1) - 1),
      X (Sum.inl 0) + 3 * X (Sum.inl 1), -(X (Sum.inl 0) + 3 * X (Sum.inl 1)),
      X (Sum.inr 0) - 2 * X (Sum.inl 1), 2 * X (Sum.inl 1) - X (Sum.inr 0),
      X (Sum.inr 1) + 2 * X (Sum.inl 1), -(X (Sum.inr 1) + 2 * X (Sum.inl 1))} := by rfl

/-- Frequency vector `ω_err2 = ![0]` for the `n = 2` cancellation witness. -/
def ω_err2 : Fin 1 → ℝ := 0
theorem ω_err2_def : ω_err2 = (0 : Fin 1 → ℝ) := by rfl
@[simp, grind =] theorem ω_err2_apply (f : Fin 1) : ω_err2 f = 0 := by rfl

/-- Data vector `Gdata_err2 = ![2]` matching the removable-singularity limit `2` at `z = 1`. -/
def Gdata_err2 : Fin 1 → ℂ := fun _ ↦ 2
theorem Gdata_err2_def : Gdata_err2 = fun _ : Fin 1 ↦ (2 : ℂ) := by rfl
@[simp, grind =] theorem Gdata_err2_apply (f : Fin 1) : Gdata_err2 f = 2 := by rfl

/-- Weight vector `W_err2 = ![1]` for the `n = 2` cancellation witness. -/
def W_err2 : Fin 1 → ℂ := 1
theorem W_err2_def : W_err2 = (1 : Fin 1 → ℂ) := by rfl
@[simp, grind =] theorem W_err2_apply (f : Fin 1) : W_err2 f = 1 := by rfl

/-- Denominator coefficients `aBar_err2 = ![-3/2, 1/2]` giving `(1 - z⁻¹)(1 - z⁻¹ / 2)`. -/
noncomputable def aBar_err2 : Fin 2 → ℝ := ![-3 / 2, 1 / 2]
theorem aBar_err2_def : aBar_err2 = ![-3 / 2, 1 / 2] := by rfl
@[simp, grind =] theorem aBar_err2_zero : aBar_err2 0 = -3 / 2 := by rfl
@[simp, grind =] theorem aBar_err2_one : aBar_err2 1 = 1 / 2 := by rfl

/-- Numerator coefficients `bBar_err2 = ![1, -1]` giving `(1 - z⁻¹) z⁻¹`. -/
def bBar_err2 : Fin 2 → ℝ := ![1, -1]
theorem bBar_err2_def : bBar_err2 = ![1, -1] := by rfl
@[simp, grind =] theorem bBar_err2_zero : bBar_err2 0 = 1 := by rfl
@[simp, grind =] theorem bBar_err2_one : bBar_err2 1 = -1 := by rfl

/-- Joint parameter point `xBar_err2 = (-3/2, 1/2, 1, -1)` in `Fin 2 ⊕ Fin 2 → ℝ`. -/
noncomputable def xBar_err2 : Fin 2 ⊕ Fin 2 → ℝ := mkParam aBar_err2 bBar_err2
theorem xBar_err2_def : xBar_err2 = mkParam aBar_err2 bBar_err2 := by rfl

/-- Coordinate characterization `K0Set G_err2 = {0, xBar_err2}`. -/
theorem mem_K0Set_G_err2_iff {x : Fin 2 ⊕ Fin 2 → ℝ} :
    x ∈ K0Set G_err2 ↔ x = 0 ∨ x = xBar_err2 := by
  rw [mem_K0Set_iff, G_err2_def]
  constructor
  · intro hx
    have hev {p : MvPolynomial (Fin 2 ⊕ Fin 2) ℝ} (hp : p ∈ _) :
        0 ≤ MvPolynomial.eval x p := hx p hp
    have h3 := hev (show X (Sum.inl 1) ∈ _ by simp)
    have h4 := hev (show C (1 / 2 : ℝ) - X (Sum.inl 1) ∈ _ by simp)
    have h9 := hev (show X (Sum.inl 1) * (2 * X (Sum.inl 1) - 1) ∈ _ by simp)
    have h10 := hev (show X (Sum.inl 0) + 3 * X (Sum.inl 1) ∈ _ by simp)
    have h11 := hev (show -(X (Sum.inl 0) + 3 * X (Sum.inl 1)) ∈ _ by simp)
    have h12 := hev (show X (Sum.inr 0) - 2 * X (Sum.inl 1) ∈ _ by simp)
    have h13 := hev (show 2 * X (Sum.inl 1) - X (Sum.inr 0) ∈ _ by simp)
    have h14 := hev (show X (Sum.inr 1) + 2 * X (Sum.inl 1) ∈ _ by simp)
    have h15 := hev (show -(X (Sum.inr 1) + 2 * X (Sum.inl 1)) ∈ _ by simp)
    simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, eval_X, eval_C]
      at h3 h4 h9 h10 h11 h12 h13 h14 h15
    have ha0 : x (Sum.inl 0) = -3 * x (Sum.inl 1) := by linarith
    have hb0 : x (Sum.inr 0) = 2 * x (Sum.inl 1) := by linarith
    have hb1 : x (Sum.inr 1) = -2 * x (Sum.inl 1) := by linarith
    by_cases ha1 : x (Sum.inl 1) = 0
    · left; ext i; rcases i with i | i <;> fin_cases i <;> simp [ha0, hb0, hb1, ha1]
    · right
      have hpos : 0 < x (Sum.inl 1) := lt_of_le_of_ne h3 (Ne.symm ha1)
      have hhalf : 0 ≤ 2 * x (Sum.inl 1) - 1 := nonneg_of_mul_nonneg_right h9 hpos
      have ha1_eq : x (Sum.inl 1) = 1 / 2 := by linarith
      ext i; rcases i with i | i <;> fin_cases i <;>
        simp [xBar_err2_def, mkParam_apply, ha0, hb0, hb1, ha1_eq]; norm_num
  · rintro (rfl | rfl) g hg
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;>
        simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, eval_X, eval_C,
          Pi.zero_apply] <;> norm_num
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl <;>
        simp only [map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, eval_X, eval_C,
          xBar_err2_def, mkParam_apply, Sum.elim_inl, Sum.elim_inr, aBar_err2_zero, aBar_err2_one,
          bBar_err2_zero, bBar_err2_one] <;> norm_num

/-- Set identity `K0Set G_err2 = {0, xBar_err2}`. -/
theorem K0Set_G_err2_eq : K0Set G_err2 = {0, xBar_err2} := by
  ext x; rw [mem_K0Set_G_err2_iff]; simp

private lemma err2_isArchimedean :
    (AddSubmonoid.quadraticModuleClosure G_err2).IsArchimedeanQuadraticModule := by
  refine isArchimedeanQuadraticModule_of_box_bounds (G := G_err2)
    (a := Sum.elim ![-2, 0] ![0, -1]) (b := Sum.elim ![0, 1 / 2] ![1, 0]) ?_ ?_
  · intro i; rw [G_err2_def]
    rcases i with i | i <;> fin_cases i
    · left; simp [sub_neg_eq_add, map_ofNat]
    · right; right; left; simp
    · right; right; right; right; left; simp
    · right; right; right; right; right; right; left; simp [sub_neg_eq_add]
  · intro i; rw [G_err2_def]
    rcases i with i | i <;> fin_cases i
    · right; left; simp
    · right; right; right; left; simp
    · right; right; right; right; right; left; simp
    · right; right; right; right; right; right; right; left; simp

/-- `Assumption1` holds for `G_err2` at `(aBar_err2, bBar_err2)` and at `(0, 0)`. -/
theorem err2_assumption1 :
    Assumption1 G_err2 aBar_err2 bBar_err2 ∧ Assumption1 G_err2 0 0 := by
  have hfin : G_err2.Finite := by rw [G_err2_def]; simp
  refine ⟨assumption1_iff.mpr ⟨hfin, err2_isArchimedean, ?_⟩,
    assumption1_iff.mpr ⟨hfin, err2_isArchimedean, ?_⟩⟩
  · rw [mem_K0Set_G_err2_iff]; right; rfl
  · rw [mem_K0Set_G_err2_iff]; left; ext i; rcases i with i | i <;> simp [mkParam_apply]

/-- `Assumption2` holds for `(G_err2, ω_err2)` via `0 ∈ K0Set G_err2`. -/
theorem err2_assumption2 : Assumption2 G_err2 ω_err2 := by
  rw [assumption2_iff]
  refine ⟨0, mem_K0Set_G_err2_iff.mpr (Or.inl rfl), ?_⟩
  rw [mem_regularLocus_iff]
  intro f; fin_cases f
  rw [ω_err2_apply, denPolyVal_apply]
  simp [aPart_apply]

/-- Factorization `denPolyVal aBar_err2 z = (1 - z⁻¹) * (1 - (1 / 2) * z⁻¹)`. -/
theorem denPolyVal_aBar_err2 (z : ℂ) :
    denPolyVal aBar_err2 z = (1 - z⁻¹) * (1 - (1 / 2 : ℂ) * z⁻¹) := by
  rw [denPolyVal_apply, Fin.sum_univ_two]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.reduceAdd, aBar_err2_zero,
    Nat.mod_succ, aBar_err2_one]
  push_cast
  ring

/-- Factorization `numPolyVal bBar_err2 z = (1 - z⁻¹) * z⁻¹`. -/
theorem numPolyVal_bBar_err2 (z : ℂ) :
    numPolyVal bBar_err2 z = (1 - z⁻¹) * z⁻¹ := by
  rw [numPolyVal_apply, Fin.sum_univ_two]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, Nat.reduceAdd, bBar_err2_zero,
    Nat.mod_succ, bBar_err2_one]
  push_cast
  ring

/-- The numerator `numPolyVal bBar_err2` is genuinely nonzero (e.g. `1 / 4` at `z = 2`). -/
theorem numPolyVal_bBar_err2_ne_zero : numPolyVal bBar_err2 ≠ 0 := by
  intro h
  have h2 := congrFun h 2
  rw [numPolyVal_bBar_err2] at h2
  norm_num at h2

/-- Off `z = 1`, `transferFunction aBar_err2 bBar_err2 z` cancels `(1 - z⁻¹)` to
`z⁻¹ / (1 - (1 / 2) * z⁻¹)`. -/
theorem transferFunction_err2_eq {z : ℂ} (hz1 : z ≠ 1) :
    transferFunction aBar_err2 bBar_err2 z = z⁻¹ / (1 - (1 / 2 : ℂ) * z⁻¹) := by
  have hne : 1 - z⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm (inv_ne_one.mpr hz1))
  rw [transferFunction_apply, numPolyVal_bBar_err2, denPolyVal_aBar_err2, mul_div_mul_left _ _ hne]

/-- At the pole `z = 1`, the removable-singularity limit of `transferFunction aBar_err2 bBar_err2`
is `2 = Gdata_err2 0`, yielding zero analytic MSE. -/
theorem err2_transferFunction_tendsto_two :
    Filter.Tendsto (transferFunction aBar_err2 bBar_err2)
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds (Gdata_err2 0)) := by
  let g : ℂ → ℂ := fun z ↦ z⁻¹ / (1 - (1 / 2 : ℂ) * z⁻¹)
  have hcont : ContinuousAt g 1 := by
    refine ContinuousAt.div (continuousAt_inv₀ one_ne_zero) ?_ (by norm_num)
    exact continuousAt_const.sub (continuousAt_const.mul (continuousAt_inv₀ one_ne_zero))
  have hg1 : g 1 = Gdata_err2 0 := by dsimp [g]; rw [Gdata_err2_apply]; norm_num
  have htend : Filter.Tendsto g (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds (Gdata_err2 0)) :=
    hg1 ▸ hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz1
  exact (transferFunction_err2_eq hz1).symm

/-- As `z → 1` (`z ≠ 1`), the squared frequency residual at `(aBar_err2, bBar_err2)` tends to `0`,
even though `sysidMeasLP = 4`. -/
theorem err2_freqMSE_tendsto_zero :
    Filter.Tendsto
      (fun z : ℂ ↦ ‖W_err2 0 * (Gdata_err2 0 - transferFunction aBar_err2 bBar_err2 z)‖ ^ 2)
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds 0) := by
  have h : Filter.Tendsto
      (fun z : ℂ ↦ ‖W_err2 0 * (Gdata_err2 0 - transferFunction aBar_err2 bBar_err2 z)‖ ^ 2)
      (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds (‖W_err2 0 * (Gdata_err2 0 - Gdata_err2 0)‖ ^ 2)) :=
    (((continuous_const.sub continuous_id).const_mul (W_err2 0)).norm.pow 2).continuousAt.tendsto
      |>.comp err2_transferFunction_tendsto_two
  simpa using h

/-- Both `q_1` and `p_1` vanish at `xBar_err2`. -/
theorem err2_eval_xBar :
    MvPolynomial.eval xBar_err2 (qPoly 2 (ω_err2 0)) = 0 ∧
      MvPolynomial.eval xBar_err2 (pPoly 2 (ω_err2 0) (Gdata_err2 0) (W_err2 0)) = 0 := by
  rw [eval_qPoly, eval_pPoly, xBar_err2_def, aPart_mkParam, bPart_mkParam, ω_err2_apply,
    Gdata_err2_apply, W_err2_apply]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, denPolyVal_aBar_err2,
    numPolyVal_bBar_err2, inv_one, sub_self, zero_mul, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, and_self]

/-- On `K0Set G_err2 = {0, xBar_err2}`, `p_1 = 4 q_1` pointwise (`0 = 4 * 0` and `4 = 4 * 1`). -/
theorem err2_pPoly_eq_four_mul_qPoly {x : Fin 2 ⊕ Fin 2 → ℝ} (hx : x ∈ K0Set G_err2) :
    MvPolynomial.eval x (pPoly 2 (ω_err2 0) (Gdata_err2 0) (W_err2 0)) =
      4 * MvPolynomial.eval x (qPoly 2 (ω_err2 0)) := by
  rcases mem_K0Set_G_err2_iff.mp hx with rfl | rfl
  · rw [eval_pPoly, eval_qPoly, ω_err2_apply, Gdata_err2_apply, W_err2_apply,
      denPolyVal_apply, numPolyVal_apply]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, inv_one, one_pow, mul_one,
      Pi.zero_apply, aPart_apply, bPart_apply, Finset.sum_const_zero, add_zero, sub_zero,
      norm_one, one_pow, mul_one]
    norm_num
  · rw [err2_eval_xBar.1, err2_eval_xBar.2, mul_zero]

/-- Every point on the regular locus `K0Set G_err2 ∩ regularLocus 2 1 ω_err2` has `weightedFreqMSE`
equal to `4`. -/
theorem err2_regularLocus_mse :
    ∀ x ∈ K0Set G_err2 ∩ regularLocus 2 1 ω_err2,
      weightedFreqMSE ω_err2 Gdata_err2 W_err2 (aPart x) (bPart x) = 4 := by
  intro x hx
  have hden := mem_regularLocus_iff.mp hx.2
  have hq0 : MvPolynomial.eval x (qPoly 2 (ω_err2 0)) ≠ 0 :=
    ((eval_qPoly_pos_iff x (ω_err2 0)).mpr (hden 0)).ne'
  rw [weightedFreqMSE_aPart_bPart_eq_sumOfRatiosEval ω_err2 Gdata_err2 W_err2 hden,
    sumOfRatiosEval_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    err2_pPoly_eq_four_mul_qPoly hx.1]
  exact mul_div_cancel_right₀ 4 hq0

/-- Every feasible measure-LP pair on `K0Set G_err2` has objective `4`. -/
theorem err2_measObj_eq_four_of_feasible
    {μ : Measure (Fin 2 ⊕ Fin 2 → ℝ)} {ν : Fin 1 → Measure (Fin 2 ⊕ Fin 2 → ℝ)}
    (hfeas : IsSumOfRatiosMeasFeasible (K0Set G_err2) (fun f ↦ qPoly 2 (ω_err2 f)) μ ν) :
    sumOfRatiosMeasObj (fun f ↦ pPoly 2 (ω_err2 f) (Gdata_err2 f) (W_err2 f)) ν = 4 := by
  rcases isSumOfRatiosMeasFeasible_iff.mp hfeas with ⟨_, _, hμ1, _, hν, _⟩
  have hae : ∀ᵐ x ∂(ν 0),
      MvPolynomial.eval x (pPoly 2 (ω_err2 0) (Gdata_err2 0) (W_err2 0)) =
        4 * MvPolynomial.eval x (qPoly 2 (ω_err2 0)) :=
    (ae_iff.mpr (hν 0).2.1).mono fun x hx ↦ err2_pPoly_eq_four_mul_qPoly hx
  have hq_int : ∫ x, MvPolynomial.eval x (qPoly 2 (ω_err2 0)) ∂(ν 0) = 1 := by
    have hmul := hfeas.integral_mul 1 0
    rw [one_mul] at hmul
    simpa [Measure.real_def, hμ1] using hmul
  rw [sumOfRatiosMeasObj_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    integral_congr_ae hae, integral_const_mul, hq_int, mul_one]

/-- Every feasible measure-LP pair on `K0Set G_err2` has objective `4`, so `sysidMeasLP = 4`. -/
theorem err2_sysidMeasLP_eq_four :
    sysidMeasLP ω_err2 Gdata_err2 W_err2 (K0Set G_err2) = 4 := by
  have hx0 : (0 : Fin 2 ⊕ Fin 2 → ℝ) ∈ K0Set G_err2 := mem_K0Set_G_err2_iff.mpr (Or.inl rfl)
  have hq0 : ∀ f : Fin 1,
      0 < MvPolynomial.eval (0 : Fin 2 ⊕ Fin 2 → ℝ) (qPoly 2 (ω_err2 f)) := by
    intro f; fin_cases f
    rw [eval_qPoly_pos_iff, ω_err2_apply, denPolyVal_apply]
    simp [aPart_apply]
  obtain ⟨hf0, -⟩ := isSumOfRatiosMeasFeasible_dirac
    (p := fun f ↦ pPoly 2 (ω_err2 f) (Gdata_err2 f) (W_err2 f)) hx0 hq0
  have hset :
      {v | ∃ μ ν, IsSumOfRatiosMeasFeasible (K0Set G_err2) (fun f ↦ qPoly 2 (ω_err2 f)) μ ν ∧
        v = sumOfRatiosMeasObj (fun f ↦ pPoly 2 (ω_err2 f) (Gdata_err2 f) (W_err2 f)) ν} =
        {4} := by
    ext v
    constructor
    · rintro ⟨_, _, hf, rfl⟩
      exact err2_measObj_eq_four_of_feasible hf
    · rintro rfl
      exact ⟨_, _, hf0, (err2_measObj_eq_four_of_feasible hf0).symm⟩
  rw [sysidMeasLP_def, sumOfRatiosMeasLP_def, hset, csInf_singleton]

/-- Combined `n = 2` pole-zero cancellation witness: `numPolyVal bBar_err2 ≠ 0`, yet `(1 - z⁻¹)`
cancels at `z = 1` so the removable-singularity transfer limit is `Gdata_err2 0 = 2` and the
analytic MSE limit is `0`, while `p_1(xBar_err2) = q_1(xBar_err2) = 0`, the regular-locus MSE is
`4`, and `sysidMeasLP = 4 > 0`. -/
theorem err2_pole_zero_cancellation_witness :
    Assumption1 G_err2 aBar_err2 bBar_err2 ∧
      Assumption2 G_err2 ω_err2 ∧
      numPolyVal bBar_err2 ≠ 0 ∧
      Filter.Tendsto (transferFunction aBar_err2 bBar_err2)
        (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds (Gdata_err2 0)) ∧
      Filter.Tendsto
        (fun z : ℂ ↦ ‖W_err2 0 * (Gdata_err2 0 - transferFunction aBar_err2 bBar_err2 z)‖ ^ 2)
        (nhdsWithin 1 {(1 : ℂ)}ᶜ) (nhds 0) ∧
      (MvPolynomial.eval xBar_err2 (qPoly 2 (ω_err2 0)) = 0 ∧
        MvPolynomial.eval xBar_err2 (pPoly 2 (ω_err2 0) (Gdata_err2 0) (W_err2 0)) = 0) ∧
      (∀ x ∈ K0Set G_err2 ∩ regularLocus 2 1 ω_err2,
        weightedFreqMSE ω_err2 Gdata_err2 W_err2 (aPart x) (bPart x) = 4) ∧
      sysidMeasLP ω_err2 Gdata_err2 W_err2 (K0Set G_err2) = 4 :=
  ⟨err2_assumption1.1, err2_assumption2, numPolyVal_bBar_err2_ne_zero,
    err2_transferFunction_tendsto_two, err2_freqMSE_tendsto_zero, err2_eval_xBar,
    err2_regularLocus_mse, err2_sysidMeasLP_eq_four⟩

/-! ### 4. Table 1 and Section 4.2 combinatorial errata (`sections/rational_sdp.tex:58,65`) -/

/-- The text in `sections/rational_sdp.tex:65` writes `binom(2n+d+1, 2n+1)` instead of
`binom(2n+d+1, 2n) = binom(2n+d+1, d+1)`: at `n = 1, d = 1` this gives `4 ≠ 6`. -/
theorem table1_binomial_index_mismatch_witness :
    Nat.choose (2 * 1 + 1 + 1) (2 * 1 + 1) = 4 ∧
      Nat.choose (2 * 1 + 1 + 1) (1 + 1) = 6 ∧
      Nat.choose (2 * 1 + 1 + 1) (2 * 1 + 1) ≠ Nat.choose (2 * 1 + 1 + 1) (1 + 1) ∧
      ∀ n d : ℕ, Nat.choose (2 * n + d + 1) (2 * n) = Nat.choose (2 * n + d + 1) (d + 1) := by
  refine ⟨by decide, by decide, by decide, fun n d ↦ ?_⟩
  rw [show 2 * n + d + 1 = (d + 1) + 2 * n by omega, Nat.choose_symm_add]

/-- Exact `Fintype.card` formulas for the `ν_f` moment and stabilizing-PMI blocks in Table 1. -/
theorem table1_card_nu_blocks (n d : ℕ) :
    Fintype.card (BoundedDegreeIndex (Fin n ⊕ Fin n) (d + 1)) =
      Nat.choose (2 * n + d + 1) (d + 1) ∧
    Fintype.card (Fin n × BoundedDegreeIndex (Fin n ⊕ Fin n) d) =
      n * Nat.choose (2 * n + d) d := by
  rw [card_boundedDegreeIndex, Fintype.card_prod, card_boundedDegreeIndex, card_paramIndex,
    Fintype.card_fin]
  refine ⟨?_, ?_⟩
  · rw [show d + 1 + 2 * n = 2 * n + (d + 1) by omega, Nat.choose_symm_add,
      show 2 * n + (d + 1) = 2 * n + d + 1 by omega]
  · rw [show d + 2 * n = 2 * n + d by omega, Nat.choose_symm_add]

/-- Exact condition for the stabilizing-PMI block `n * binom(2n+d, d)` to be at least as large as
the `ν_f` moment block `binom(2n+d+1, d+1)`: `2n + d + 1 ≤ n * (d + 1)`. -/
theorem table1_pmi_dominance_iff (n d : ℕ) :
    Nat.choose (2 * n + d + 1) (d + 1) ≤ n * Nat.choose (2 * n + d) d ↔
      2 * n + d + 1 ≤ n * (d + 1) := by
  have hc : 0 < Nat.choose (2 * n + d) d := Nat.choose_pos (Nat.le_add_left d (2 * n))
  rw [← Nat.mul_le_mul_left_iff (Nat.succ_pos d),
    show (d + 1) * Nat.choose (2 * n + d + 1) (d + 1) =
      (2 * n + d + 1) * Nat.choose (2 * n + d) d by
        rw [mul_comm, ← Nat.add_one_mul_choose_eq (2 * n + d) d, mul_comm],
    show (d + 1) * (n * Nat.choose (2 * n + d) d) =
      (n * (d + 1)) * Nat.choose (2 * n + d) d by ring]
  exact Nat.mul_le_mul_right_iff hc

/-- At `n = 3, d = 1`, the stabilizing-PMI block has size `21 < 28` (strictly smaller than the
`ν_f` moment block), refuting uniform dominance (`sections/rational_sdp.tex:63-65`). -/
theorem table1_pmi_dominance_iff_and_counterexample :
    3 * Nat.choose (2 * 3 + 1) 1 = 21 ∧
      Nat.choose (2 * 3 + 1 + 1) (1 + 1) = 28 ∧
      3 * Nat.choose (2 * 3 + 1) 1 < Nat.choose (2 * 3 + 1 + 1) (1 + 1) ∧
      Fintype.card (Fin 3 × BoundedDegreeIndex (Fin 3 ⊕ Fin 3) 1) <
        Fintype.card (BoundedDegreeIndex (Fin 3 ⊕ Fin 3) (1 + 1)) ∧
      (∀ n d : ℕ,
        Nat.choose (2 * n + d + 1) (d + 1) ≤ n * Nat.choose (2 * n + d) d ↔
          2 * n + d + 1 ≤ n * (d + 1)) := by
  refine ⟨by decide, by decide, by decide, ?_, table1_pmi_dominance_iff⟩
  rw [(table1_card_nu_blocks 3 1).1, (table1_card_nu_blocks 3 1).2]
  decide

end Papers.arxiv_2312_15722
