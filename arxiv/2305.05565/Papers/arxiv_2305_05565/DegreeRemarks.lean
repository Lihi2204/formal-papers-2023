module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Arpino, Daniil Dmitriev, Nicolo
   Grometto, "Greedy Heuristics and Linear Relaxations for the Random Hitting Set Problem",
   arXiv:2305.05565 (v1), https://arxiv.org/abs/2305.05565v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05565.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2305_05565.MaxDegree
import Papers.arxiv_2305_05565.ProgramBounds

/-!
# Maximum-Degree Regime Remarks, Chebyshev Refutations, and `find_one_col_lb` Errata

Formalization of the regime-scaling remarks in Section 5 and Appendix A of `arXiv:2305.05565v1`,
together with asymptotic refutations of unconditioned claims, proved under standard Lean axioms:

- **Universal lower bound**: `1 / 2 ≤ expectedDMax (m n) n (p n)` eventually for every
  `IsBernoulliHSRegime m p δ` (`one_half_le_expectedDMax`).
- **Appendix A (`appendix.tex:27-29`) Chebyshev refutations**: `exists_not_chebyshev_whp_threshold`
  and `exists_not_chebyshev_whp_sparse` show that neither `m p / (c 𝔼[d_max])^2` nor the repaired
  `𝔼[d_max] / (c 𝔼[d_max])^2` vanishes polynomially in threshold regimes or vanishes in `m p ≪ 1`
  sparse regimes.
- **Section 5 (`main.tex:479-481`) degree scaling remark**: `m p ≪ 𝔼[d_max] ≪ log n` in the
  sparse regime (`tendsto_mul_div_expectedDMax_sparse`, `tendsto_expectedDMax_div_log_sparse`),
  `m p ~ 𝔼[d_max] ~ log n` in the threshold regime
  (`exists_pos_eventually_expectedDMax_theta_threshold`), and `𝔼[d_max] ~ m p ≫ log n` in the
  dense regime (`tendsto_expectedDMax_div_mul_dense`, `tendsto_expectedDMax_div_log_dense`).
- **Errata refutation for `\label{lemma:find_one_col_lb}` (`main.tex:610-650`)**:
  `exists_bernoulliHSRegime_not_find_one_col_lb_subconst` refutes the unconditioned sparse branch
  when `m p ≪ 1` (`m(n) = ⌈n^{1/4}⌉₊`, `p(n) = n^{-7/8}`).

## Main declarations

- `Papers.arxiv_2305_05565.one_half_le_expectedDMax`
- `Papers.arxiv_2305_05565.exists_not_chebyshev_whp_threshold`,
  `Papers.arxiv_2305_05565.exists_not_chebyshev_whp_sparse`
- `Papers.arxiv_2305_05565.tendsto_mul_div_expectedDMax_sparse`,
  `Papers.arxiv_2305_05565.tendsto_expectedDMax_div_log_sparse`,
  `Papers.arxiv_2305_05565.exists_pos_eventually_expectedDMax_theta_threshold`,
  `Papers.arxiv_2305_05565.tendsto_expectedDMax_div_mul_dense`,
  `Papers.arxiv_2305_05565.tendsto_expectedDMax_div_log_dense`
- `Papers.arxiv_2305_05565.exists_bernoulliHSRegime_not_find_one_col_lb_subconst`
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

/-! ### Section 1: Analytic Helpers and Universal `expectedDMax` Lower Bound -/

section Helpers

private lemma one_le_log_of_ge_sixteen {n : ℕ} (hn : 16 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Real.log_exp 1).symm.le.trans
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))

private lemma log_pos_of_ge_sixteen {n : ℕ} (hn : 16 ≤ n) : 0 < Real.log (n : ℝ) :=
  lt_of_lt_of_le one_pos (one_le_log_of_ge_sixteen hn)

private lemma log_div_rpow_tendsto_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ c) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ((tendsto_rpow_neg_atTop (half_pos hc)).comp
      tendsto_natCast_atTop_atTop).const_mul (2 / c))
    (eventually_ge_atTop 1 |>.mono fun n hn ↦
      div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) ^ (c / 2) / (c / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (c / 2))
    rw [Real.log_rpow hn_pos] at h1
    rw [le_div_iff₀ (half_pos hc), mul_comm]; linarith
  exact (div_le_div_of_nonneg_right hlog (by positivity)).trans_eq (by
    rw [div_div, div_eq_mul_inv, mul_inv, ← Real.rpow_neg hn_pos.le, mul_left_comm,
      ← Real.rpow_add hn_pos, show c / 2 + -c = -(c / 2) by ring, inv_div])

private lemma log_div_self_tendsto_zero :
    Tendsto (fun u : ℝ ↦ Real.log u / u) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2)
    (eventually_ge_atTop 1 |>.mono fun u hu ↦
      div_nonneg (Real.log_nonneg hu) (by linarith)) ?_
  filter_upwards [eventually_ge_atTop 1] with u hu
  have hu_pos : 0 < u := lt_of_lt_of_le one_pos hu
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
  have hlog : Real.log u ≤ 2 * Real.sqrt u := by
    linarith [Real.log_le_sub_one_of_pos hsq_pos, Real.log_sqrt hu_pos.le]
  have hmul : (u : ℝ) ^ (1 / 2 : ℝ) * (u : ℝ) ^ (1 / 2 : ℝ) = u := by
    rw [← Real.rpow_add hu_pos]; norm_num
  have hsq_rpow : Real.sqrt u = u ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow u
  refine (div_le_div_of_nonneg_right hlog hu_pos.le).trans_eq ?_
  calc 2 * Real.sqrt u / u
      = 2 * u ^ (1 / 2 : ℝ) / (u ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) := by rw [hsq_rpow, hmul]
    _ = 2 * (u ^ (1 / 2 : ℝ))⁻¹ := by
        field_simp [(Real.rpow_pos_of_pos hu_pos (1 / 2 : ℝ)).ne']
    _ = 2 * u ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_neg hu_pos.le]
    _ = 2 * u ^ (-(2⁻¹ : ℝ)) := by norm_num

private lemma tendsto_log_div_mul_atTop {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ)
    (hsparse : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ))) atTop atTop := by
  rw [tendsto_atTop]; intro K
  set M : ℝ := max K 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right K 1)
  filter_upwards [eventually_ge_atTop 16, h.eventually_m_pos, h.eventually_p_pos,
    hsparse.eventually_lt_const (inv_pos.mpr hM)] with n hn hm hp hlt
  have hmp_pos : 0 < (m n : ℝ) * (p n : ℝ) := mul_pos (Nat.cast_pos.mpr hm) hp
  exact (le_max_left K 1).trans ((lt_div_iff₀ hmp_pos).mpr
    ((mul_lt_mul_of_pos_left ((div_lt_iff₀ (log_pos_of_ge_sixteen hn)).mp hlt) hM).trans_eq
      (by rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]))).le

private lemma measureReal_dMax_le_zero_eq (m n : ℕ) (p : unitInterval) :
    (bernoulliMatrixMeasure m n p).real {A | dMax A ≤ 0} = (1 - (p : ℝ)) ^ (m * n) := by
  let P := bernoulliMatrixMeasure m n p
  have hsub : {A : Matrix (Fin m) (Fin n) (Fin 2) | dMax A ≤ 0} =
      ⋂ j ∈ (Finset.univ : Finset (Fin n)), {A | colDeg A j ≤ 0} := by
    ext A; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_univ, forall_true_left,
      dMax_le_iff]
  have hmeas : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      MeasurableSet[(inferInstance : MeasurableSpace ℕ).comap
        (fun A : Matrix (Fin m) (Fin n) (Fin 2) ↦ colDeg A j)] {A | colDeg A j ≤ 0} :=
    fun _ _ ↦ ⟨Set.Iic 0, measurableSet_Iic, rfl⟩
  change P.real {A | dMax A ≤ 0} = _
  rw [hsub, measureReal_def, (iIndepFun_colDeg m n p).meas_biInter hmeas, ENNReal.toReal_prod]
  simp_rw [← measureReal_def]
  change (∏ j ∈ (Finset.univ : Finset (Fin n)), P.real {A | colDeg A j ≤ 0}) = _
  have hcol : ∀ j : Fin n, P.real {A | colDeg A j ≤ 0} = (1 - (p : ℝ)) ^ m := fun j ↦ by
    rw [(hasLaw_colDeg m n p j).measureReal_eq measurableSet_Iic,
      show ({x : ℕ | x ≤ 0} : Set ℕ) = ({0} : Set ℕ) from by ext k; simp, binomial_real_zero]
  simp_rw [hcol]
  rw [Finset.prod_const, Finset.card_fin, ← pow_mul]

/-- Universal eventual lower bound `1 / 2 ≤ expectedDMax (m n) n (p n)` for every
`IsBernoulliHSRegime m p δ`. -/
theorem one_half_le_expectedDMax {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ) :
    ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ≤ expectedDMax (m n) n (p n) := by
  filter_upwards [h.eventually_m_pos, h.eventually_p_pos,
    h.tendsto_np_atTop.eventually_ge_atTop (Real.log 2)] with n hm_pos hp_pos hnp
  let P := bernoulliMatrixMeasure (m n) n (p n)
  have h0_le : P.real {A | dMax A ≤ 0} ≤ 1 / 2 := by
    rw [measureReal_dMax_le_zero_eq]
    have h1p_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (unitInterval.le_one (p n))
    calc (1 - (p n : ℝ)) ^ (m n * n)
        ≤ (1 - (p n : ℝ)) ^ n :=
          pow_le_pow_of_le_one h1p_nn (sub_le_self 1 hp_pos.le) (Nat.le_mul_of_pos_left n hm_pos)
      _ ≤ (Real.exp (-(p n : ℝ))) ^ n :=
          pow_le_pow_left₀ h1p_nn (by linarith [Real.add_one_le_exp (-(p n : ℝ))]) n
      _ = Real.exp (-((n : ℝ) * (p n : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  have h1_ge : 1 / 2 ≤ P.real {A | 1 ≤ dMax A} := by
    rw [show {A : Matrix (Fin (m n)) (Fin n) (Fin 2) | 1 ≤ dMax A} = ({A | dMax A ≤ 0})ᶜ from
        by ext A; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; omega,
      probReal_compl_eq_one_sub MeasurableSet.of_discrete]
    linarith
  have hpt : ∀ A : Matrix (Fin (m n)) (Fin n) (Fin 2),
      ({B | 1 ≤ dMax B} : Set _).indicator (fun _ ↦ (1 : ℝ)) A ≤ (dMax A : ℝ) := fun A ↦ by
    by_cases hA : 1 ≤ dMax A
    · rw [Set.indicator_of_mem (show A ∈ {B | 1 ≤ dMax B} from hA)]; exact_mod_cast hA
    · rw [Set.indicator_of_notMem (show A ∉ {B | 1 ≤ dMax B} from hA)]; positivity
  have hint := integral_mono (μ := P) Integrable.of_finite Integrable.of_finite hpt
  rw [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_one] at hint
  exact h1_ge.trans (hint.trans_eq (expectedDMax_def _ _ _).symm)

end Helpers

/-! ### Section 2: Remarks (`appendix.tex:27-29`, `main.tex:479-481`) and `find_one_col_lb` -/

section RemarksAndErrata

private lemma two_le_rpow_quarter_sched {n : ℕ} (hn : 16 ≤ n) :
    (2 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
  have h16 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  exact h16.le.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn) (by norm_num))

private noncomputable def pQuarterRemark (n : ℕ) : unitInterval :=
  ⟨if n < 16 then (1 / 2 : ℝ) else 1 / (n : ℝ) ^ (1 / 4 : ℝ), by
    split_ifs with hn
    · constructor <;> norm_num
    · exact ⟨by positivity,
        (one_div_le_one_div_of_le (by norm_num)
          (two_le_rpow_quarter_sched (not_lt.mp hn))).trans (by norm_num)⟩⟩

private noncomputable def mSparseRemark (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 8 : ℝ)⌉₊

private lemma pQuarterRemark_of_ge {n : ℕ} (hn : 16 ≤ n) :
    (pQuarterRemark n : ℝ) = 1 / (n : ℝ) ^ (1 / 4 : ℝ) := by
  simp [pQuarterRemark, not_lt.mpr hn]

/-- Refutation of `arXiv:2305.05565v1`, Appendix A (`appendix.tex:27-29`) in the threshold regime
`m p ~ log n`: on `(mThresholdWitness, pQuarterWitness, 1 / 4)`, neither `m p / (c 𝔼[d_max])^2`
nor the repaired `𝔼[d_max] / (c 𝔼[d_max])^2` decays as `n^{-γ}` for any `c, γ > 0`. -/
theorem exists_not_chebyshev_whp_threshold :
    ∃ (m : ℕ → ℕ) (p : ℕ → unitInterval) (δ : ℝ), IsBernoulliHSRegime m p δ ∧
      (∀ᶠ n : ℕ in atTop,
        Real.log (n : ℝ) ≤ (m n : ℝ) * (p n : ℝ) ∧
          (m n : ℝ) * (p n : ℝ) ≤ 2 * Real.log (n : ℝ)) ∧
      ∀ (c γ : ℝ), 0 < c → 0 < γ → ∀ᶠ n : ℕ in atTop,
        (n : ℝ) ^ (-γ) <
            (m n : ℝ) * (p n : ℝ) / (c * expectedDMax (m n) n (p n)) ^ 2 ∧
          (n : ℝ) ^ (-γ) <
            expectedDMax (m n) n (p n) / (c * expectedDMax (m n) n (p n)) ^ 2 := by
  obtain ⟨hreg, _, htheta⟩ := isBernoulliHSRegime_threshold_witness
  refine ⟨mThresholdWitness, pQuarterWitness, 1 / 4, hreg, htheta, fun c γ hc hγ ↦ ?_⟩
  obtain ⟨C, hC_pos, hE_le⟩ := exists_pos_eventually_expectedDMax_le_mul_of_log_le
    (m := mThresholdWitness) (p := pQuarterWitness) (c₀ := 1) (by norm_num)
    (htheta.mono fun _ h ↦ by simpa using h.1)
  let A_thr : ℝ := 4 * C ^ 2 * c ^ 2
  filter_upwards [eventually_ge_atTop 16, htheta, hE_le,
    (log_div_rpow_tendsto_zero hγ).eventually_lt_const
      (div_pos one_pos (by positivity : 0 < A_thr))] with n hn hth hE hsmall
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos := log_pos_of_ge_sixteen hn
  have hmp_ge : Real.log (n : ℝ) ≤ (mThresholdWitness n : ℝ) * (pQuarterWitness n : ℝ) := hth.1
  have hmp_nn : 0 ≤ (mThresholdWitness n : ℝ) * (pQuarterWitness n : ℝ) := by linarith
  have hE_ge_mp : (mThresholdWitness n : ℝ) * (pQuarterWitness n : ℝ) ≤
      expectedDMax (mThresholdWitness n) n (pQuarterWitness n) :=
    mul_le_expectedDMax (mThresholdWitness n) (by omega : 1 ≤ n) _
  have hE_pos : 0 < expectedDMax (mThresholdWitness n) n (pQuarterWitness n) := by linarith
  have hE_ub : expectedDMax (mThresholdWitness n) n (pQuarterWitness n) ≤
      2 * C * Real.log (n : ℝ) := hE.trans (by nlinarith [hth.2])
  have hden_ub : (c * expectedDMax (mThresholdWitness n) n (pQuarterWitness n)) ^ 2 ≤
      A_thr * (Real.log (n : ℝ)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hc.le hE_pos.le)
      (mul_le_mul_of_nonneg_left hE_ub hc.le) 2
    exact h1.trans_eq (by dsimp [A_thr]; ring)
  have hratio_lb : 1 / (A_thr * Real.log (n : ℝ)) ≤
      (mThresholdWitness n : ℝ) * (pQuarterWitness n : ℝ) /
        (c * expectedDMax (mThresholdWitness n) n (pQuarterWitness n)) ^ 2 := by
    calc 1 / (A_thr * Real.log (n : ℝ))
        = Real.log (n : ℝ) / (A_thr * (Real.log (n : ℝ)) ^ 2) := by
          field_simp [hlog_pos.ne', (by positivity : A_thr ≠ 0)]
      _ ≤ ((mThresholdWitness n : ℝ) * (pQuarterWitness n : ℝ)) /
            (c * expectedDMax (mThresholdWitness n) n (pQuarterWitness n)) ^ 2 :=
          div_le_div₀ hmp_nn hmp_ge (sq_pos_of_pos (mul_pos hc hE_pos)) hden_ub
  have hrpow_lt : (n : ℝ) ^ (-γ) < 1 / (A_thr * Real.log (n : ℝ)) := by
    have hlt := (div_lt_div_iff₀ (Real.rpow_pos_of_pos hn_pos γ)
      (by positivity : 0 < A_thr)).mp hsmall
    rw [Real.rpow_neg hn_pos.le, ← one_div,
      div_lt_div_iff₀ (Real.rpow_pos_of_pos hn_pos γ) (mul_pos (by positivity) hlog_pos)]
    linarith
  have hmp_lt := hrpow_lt.trans_le hratio_lb
  exact ⟨hmp_lt, hmp_lt.trans_le (div_le_div_of_nonneg_right hE_ge_mp (sq_nonneg _))⟩

/-- Refutation of `arXiv:2305.05565v1`, Appendix A (`appendix.tex:27-29`) in the `m p ≪ 1`
sparse regime: on `(mSparseRemark, pQuarterRemark, 1 / 4)`, `𝔼[d_max]` remains bounded above,
so even the repaired ratio `𝔼[d_max] / (c 𝔼[d_max])^2` stays bounded away from `0`. -/
theorem exists_not_chebyshev_whp_sparse :
    ∃ (m : ℕ → ℕ) (p : ℕ → unitInterval) (δ : ℝ), IsBernoulliHSRegime m p δ ∧
      Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) ∧
      ∀ c : ℝ, 0 < c → ∀ᶠ n : ℕ in atTop,
        1 / (32 * c ^ 2) ≤ expectedDMax (m n) n (p n) / (c * expectedDMax (m n) n (p n)) ^ 2 := by
  have hreg : IsBernoulliHSRegime mSparseRemark pQuarterRemark (1 / 4) := by
    rw [isBernoulliHSRegime_def]
    refine ⟨⟨1 / 8, by norm_num, 2, by norm_num, ?_⟩, by norm_num [Set.mem_Ioo], ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp [mSparseRemark]
      refine ⟨?_, ?_⟩ <;> linarith [Nat.le_ceil ((n : ℝ) ^ (1 / 8 : ℝ)),
        (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (1 / 8 : ℝ))).le,
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 8 : ℝ) ≤ 2),
        Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 2)]
    · filter_upwards [eventually_ge_atTop 16] with n hn
      rw [pQuarterRemark_of_ge hn]
      exact ⟨le_rfl, one_div_le_one_div_of_le (by norm_num) (two_le_rpow_quarter_sched hn)⟩
  have hmp_le_ev : ∀ᶠ n : ℕ in atTop,
      (mSparseRemark n : ℝ) * (pQuarterRemark n : ℝ) ≤ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 16] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le one_pos hn1
    have hm_le : (mSparseRemark n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 8 : ℝ) := by
      dsimp [mSparseRemark]
      linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (1 / 8 : ℝ))).le,
        Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    rw [pQuarterRemark_of_ge hn]
    exact (mul_le_mul_of_nonneg_right hm_le (by positivity)).trans_eq (by
      rw [one_div ((n : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_neg hn_pos.le, mul_assoc,
        ← Real.rpow_add hn_pos]; norm_num)
  have hsparse :
      Tendsto (fun n : ℕ ↦ (mSparseRemark n : ℝ) * (pQuarterRemark n : ℝ) / Real.log (n : ℝ))
        atTop (nhds 0) := by
    have hup : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        tendsto_natCast_atTop_atTop).const_mul 2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
      (eventually_ge_atTop 16 |>.mono fun n hn ↦
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg _))
          (log_pos_of_ge_sixteen hn).le) ?_
    filter_upwards [eventually_ge_atTop 16, hmp_le_ev] with n hn hmp
    exact (div_le_self (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg _))
      (one_le_log_of_ge_sixteen hn)).trans hmp
  refine ⟨mSparseRemark, pQuarterRemark, 1 / 4, hreg, hsparse, fun c hc ↦ ?_⟩
  have hE_ub := eventually_expectedDMax_le_one_add_mul_sparse hreg hsparse one_pos
  filter_upwards [eventually_ge_atTop (2 ^ 16), one_half_le_expectedDMax hreg, hE_ub,
    hmp_le_ev] with n hn hE_pos hE_le hmp_le
  have hn16 : 16 ≤ n := by omega
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le one_pos hn1
  have hlog_pos := log_pos_of_ge_sixteen hn16
  have hmp_pos : 0 < (mSparseRemark n : ℝ) * (pQuarterRemark n : ℝ) := by
    rw [pQuarterRemark_of_ge hn16]
    exact mul_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) (Nat.le_ceil _)) (by positivity)
  have h2_le_16 : (2 : ℝ) ≤ (n : ℝ) ^ (1 / 16 : ℝ) := by
    have hbase : (2 : ℝ) = ((2 ^ 16 : ℕ) : ℝ) ^ (1 / 16 : ℝ) := by
      rw [show ((2 ^ 16 : ℕ) : ℝ) = (2 : ℝ) ^ (16 : ℝ) by norm_num,
        ← Real.rpow_mul (by norm_num)]; norm_num
    exact hbase.trans_le (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hn) (by norm_num))
  have h116_le : (n : ℝ) ^ (1 / 16 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 2 := by
    have hmul : (n : ℝ) ^ (1 / 16 : ℝ) * (n : ℝ) ^ (1 / 16 : ℝ) = (n : ℝ) ^ (1 / 8 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    rw [le_div_iff₀ two_pos, ← hmul]
    exact mul_le_mul_of_nonneg_left h2_le_16 (by positivity)
  have hratio_ge : (n : ℝ) ^ (1 / 16 : ℝ) ≤
      Real.log (n : ℝ) / ((mSparseRemark n : ℝ) * (pQuarterRemark n : ℝ)) := by
    have hlog1 : 1 ≤ Real.log (n : ℝ) := one_le_log_of_ge_sixteen hn16
    calc (n : ℝ) ^ (1 / 16 : ℝ)
        ≤ (n : ℝ) ^ (1 / 8 : ℝ) / 2 := h116_le
      _ = 1 / (2 * (n : ℝ) ^ (-(1 / 8 : ℝ))) := by
          rw [Real.rpow_neg hn_pos.le]; field_simp [(Real.rpow_pos_of_pos hn_pos _).ne']
      _ ≤ Real.log (n : ℝ) / ((mSparseRemark n : ℝ) * (pQuarterRemark n : ℝ)) :=
          div_le_div₀ hlog_pos.le hlog1 hmp_pos hmp_le
  have hlog_ratio : (1 / 16 : ℝ) * Real.log (n : ℝ) ≤
      Real.log (Real.log (n : ℝ) / ((mSparseRemark n : ℝ) * (pQuarterRemark n : ℝ))) := by
    have := Real.log_le_log (by positivity) hratio_ge
    rwa [Real.log_rpow hn_pos] at this
  have hE_le_32 : expectedDMax (mSparseRemark n) n (pQuarterRemark n) ≤ 32 := by
    have hdiv := div_le_div_of_nonneg_left hlog_pos.le
      (by positivity : 0 < (1 / 16 : ℝ) * Real.log (n : ℝ)) hlog_ratio
    rw [show Real.log (n : ℝ) / ((1 / 16 : ℝ) * Real.log (n : ℝ)) = 16 by
      field_simp [hlog_pos.ne']] at hdiv
    linarith [hE_le]
  have hE_gt0 : 0 < expectedDMax (mSparseRemark n) n (pQuarterRemark n) := by linarith
  calc 1 / (32 * c ^ 2)
      ≤ 1 / (expectedDMax (mSparseRemark n) n (pQuarterRemark n) * c ^ 2) :=
        one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right hE_le_32 (sq_nonneg c))
    _ = expectedDMax (mSparseRemark n) n (pQuarterRemark n) /
          (c * expectedDMax (mSparseRemark n) n (pQuarterRemark n)) ^ 2 := by
        field_simp [hE_gt0.ne', hc.ne']

/-- Sparse degree comparison `m p ≪ 𝔼[d_max]` (`arXiv:2305.05565v1`, Section 5, Remark at
`main.tex:479-481`). -/
theorem tendsto_mul_div_expectedDMax_sparse {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ)
    (hsparse : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / expectedDMax (m n) n (p n)) atTop (nhds 0) := by
  let b : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ))
  have hb_top : Tendsto b atTop atTop := tendsto_log_div_mul_atTop h hsparse
  have hlim : Tendsto (fun n ↦ 128 * (Real.log (b n) / b n)) atTop (nhds 0) := by
    simpa using (log_div_self_tendsto_zero.comp hb_top).const_mul 128
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n ↦ div_nonneg
      (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg _)) (expectedDMax_nonneg _ _ _)) ?_
  filter_upwards [eventually_ge_atTop 16, h.eventually_m_pos, h.eventually_p_pos,
    expectedDMax_ge_sparse_const h, hsparse.eventually_le_const (Real.exp_pos (-10)),
    hb_top.eventually_gt_atTop 1] with n hn hm hp hsparse_lb hsp hb1
  have hlog_pos := log_pos_of_ge_sixteen hn
  have hmp_pos : 0 < (m n : ℝ) * (p n : ℝ) := mul_pos (Nat.cast_pos.mpr hm) hp
  have hsp_pt : (m n : ℝ) * (p n : ℝ) ≤ Real.exp (-10) * Real.log (n : ℝ) :=
    (div_le_iff₀ hlog_pos).mp hsp
  have hE_lb := hsparse_lb hsp_pt
  have hlogb_pos : 0 < Real.log (b n) := Real.log_pos hb1
  have hg_pos : 0 < (1 / 128 : ℝ) * (Real.log (n : ℝ) / Real.log (b n)) := by positivity
  refine (div_le_div_of_nonneg_left (by positivity) hg_pos hE_lb).trans_eq ?_
  dsimp [b]; field_simp [hmp_pos.ne', hlog_pos.ne', hlogb_pos.ne']

/-- Sparse upper scale comparison `𝔼[d_max] ≪ log n` (`arXiv:2305.05565v1`, Section 5, Remark at
`main.tex:479-481`). -/
theorem tendsto_expectedDMax_div_log_sparse {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ)
    (hsparse : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ expectedDMax (m n) n (p n) / Real.log (n : ℝ)) atTop (nhds 0) := by
  let b : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ))
  have hb_top : Tendsto b atTop atTop := tendsto_log_div_mul_atTop h hsparse
  have hlim : Tendsto (fun n ↦ 2 / Real.log (b n)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hb_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (eventually_ge_atTop 16 |>.mono fun n hn ↦
      div_nonneg (expectedDMax_nonneg _ _ _) (log_pos_of_ge_sixteen hn).le) ?_
  have hE_ev := eventually_expectedDMax_le_one_add_mul_sparse h hsparse one_pos
  filter_upwards [eventually_ge_atTop 16, hE_ev, hb_top.eventually_gt_atTop 1] with
    n hn hE_le hb1
  have hlog_pos := log_pos_of_ge_sixteen hn
  have hlogb_pos : 0 < Real.log (b n) := Real.log_pos hb1
  refine (div_le_div_of_nonneg_right hE_le hlog_pos.le).trans_eq ?_
  dsimp [b]; field_simp [hlog_pos.ne', hlogb_pos.ne']; ring

/-- Threshold degree equivalence `m p ~ 𝔼[d_max] ~ log n` (`arXiv:2305.05565v1`, Section 5,
Remark at `main.tex:479-481`). -/
theorem exists_pos_eventually_expectedDMax_theta_threshold {m : ℕ → ℕ} {p : ℕ → unitInterval}
    {c₀ D : ℝ} (hc₀ : 0 < c₀) (hmp : ∀ᶠ n : ℕ in atTop,
      c₀ * Real.log (n : ℝ) ≤ (m n : ℝ) * (p n : ℝ) ∧
        (m n : ℝ) * (p n : ℝ) ≤ D * Real.log (n : ℝ)) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ᶠ n : ℕ in atTop,
      c₀ * Real.log (n : ℝ) ≤ (m n : ℝ) * (p n : ℝ) ∧
        (m n : ℝ) * (p n : ℝ) ≤ expectedDMax (m n) n (p n) ∧
        expectedDMax (m n) n (p n) ≤ C₁ * ((m n : ℝ) * (p n : ℝ)) ∧
        expectedDMax (m n) n (p n) ≤ C₂ * Real.log (n : ℝ) := by
  obtain ⟨C₁, hC₁, hE_le⟩ := exists_pos_eventually_expectedDMax_le_mul_of_log_le hc₀
    (hmp.mono fun _ h ↦ h.1)
  let C₂ : ℝ := max (C₁ * D) 1
  refine ⟨C₁, C₂, hC₁, lt_of_lt_of_le one_pos (le_max_right _ _), ?_⟩
  filter_upwards [eventually_ge_atTop 16, hmp, hE_le] with n hn hmp_n hE_n
  have h1 := mul_le_expectedDMax (m n) (by omega : 1 ≤ n) (p n)
  have h2 : C₁ * ((m n : ℝ) * (p n : ℝ)) ≤ C₂ * Real.log (n : ℝ) := by
    have hCD : C₁ * D ≤ C₂ := le_max_left _ _
    have h16 := (log_pos_of_ge_sixteen hn).le
    exact ((mul_le_mul_of_nonneg_left hmp_n.2 hC₁.le).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hCD h16)
  exact ⟨hmp_n.1, h1, hE_n, hE_n.trans h2⟩

/-- Dense ratio limit `𝔼[d_max] / (m p) → 1` (`arXiv:2305.05565v1`, Section 5, Remark at
`main.tex:479-481`). -/
theorem tendsto_expectedDMax_div_mul_dense {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ)
    (hdense : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ expectedDMax (m n) n (p n) / ((m n : ℝ) * (p n : ℝ))) atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := (eventually_ge_atTop 16 |>.and (h.eventually_m_pos.and (h.eventually_p_pos.and
    (eventually_expectedDMax_le_one_add_mul_dense hdense (half_pos hε))))).exists_forall_of_atTop
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hn16, hm, hp, hE⟩ := hN n hn
  have hmp_pos : 0 < (m n : ℝ) * (p n : ℝ) := mul_pos (Nat.cast_pos.mpr hm) hp
  have h1 : 1 ≤ expectedDMax (m n) n (p n) / ((m n : ℝ) * (p n : ℝ)) :=
    (one_le_div hmp_pos).mpr (mul_le_expectedDMax (m n) (by omega : 1 ≤ n) (p n))
  have h2 : expectedDMax (m n) n (p n) / ((m n : ℝ) * (p n : ℝ)) ≤ 1 + ε / 2 :=
    (div_le_iff₀ hmp_pos).mpr hE
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- Dense logarithmic dominance `𝔼[d_max] / log n → ∞` (`arXiv:2305.05565v1`, Section 5, Remark at
`main.tex:479-481`). -/
theorem tendsto_expectedDMax_div_log_dense {m : ℕ → ℕ} {p : ℕ → unitInterval}
    (hdense : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop) :
    Tendsto (fun n : ℕ ↦ expectedDMax (m n) n (p n) / Real.log (n : ℝ)) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ hdense
  filter_upwards [eventually_ge_atTop 16] with n hn
  exact div_le_div_of_nonneg_right (mul_le_expectedDMax (m n) (by omega : 1 ≤ n) (p n))
    (log_pos_of_ge_sixteen hn).le

private noncomputable def mQuarterCounterSched (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 4 : ℝ)⌉₊

private lemma two_le_rpow_seven_eighths_sched {n : ℕ} (hn : 16 ≤ n) :
    (2 : ℝ) ≤ (n : ℝ) ^ (7 / 8 : ℝ) := by
  have h16 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  exact (h16.le.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn)
    (by norm_num))).trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))

private noncomputable def pSevenEighthsSched (n : ℕ) : unitInterval :=
  ⟨if n < 16 then (1 / 2 : ℝ) else 1 / (n : ℝ) ^ (7 / 8 : ℝ), by
    split_ifs with hn
    · constructor <;> norm_num
    · exact ⟨by positivity, (one_div_le_one_div_of_le (by norm_num)
        (two_le_rpow_seven_eighths_sched (not_lt.mp hn))).trans (by norm_num)⟩⟩

private lemma pSevenEighthsSched_of_ge {n : ℕ} (hn : 16 ≤ n) :
    (pSevenEighthsSched n : ℝ) = 1 / (n : ℝ) ^ (7 / 8 : ℝ) := by
  simp [pSevenEighthsSched, not_lt.mpr hn]

/-- Refutation of unconditioned `\label{lemma:find_one_col_lb}` (`arXiv:2305.05565v1`, Section 5,
`main.tex:610-650`) when `m p ≪ 1`: for `m(n) = ⌈n^{1/4}⌉₊`, `p(n) = n^{-7/8}` (`δ = 7 / 8`),
neither the initial literal geometric target nor any schedule `(K, f)` with `K ≤ m - 1` and
`F_K ≥ m - K` attains stepwise probability `≥ n^{-1/2}`. -/
theorem exists_bernoulliHSRegime_not_find_one_col_lb_subconst :
    ∃ (m : ℕ → ℕ) (p : ℕ → unitInterval) (δ : ℝ), IsBernoulliHSRegime m p δ ∧
      (∀ᶠ n : ℕ in atTop, (m n : ℝ) * (p n : ℝ) ≤ Real.log (n : ℝ)) ∧
      (∀ (τ α β : ℝ), 0 < τ → 1 < α → α < β → ∀ᶠ n : ℕ in atTop,
        Bin(m n, p n).real {x | ⌈(α / β) ^ (0 : ℕ) * τ * expectedDMax (m n) n (p n)⌉₊ ≤ x} <
          (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      (∀ (K : ℕ → ℕ) (f : ℕ → ℕ → ℕ),
        (∀ᶠ n : ℕ in atTop, K n ≤ m n - 1 ∧ m n - K n ≤ ∑ t ∈ Finset.range (K n), f n t) →
        ∀ᶠ n : ℕ in atTop, ∃ t < K n,
          Bin(m n - ∑ s ∈ Finset.range t, f n s, p n).real (Set.Ici (f n t)) <
            (n : ℝ) ^ (-(1 / 2 : ℝ))) := by
  have hmp_le : ∀ᶠ n : ℕ in atTop,
      (mQuarterCounterSched n : ℝ) * (pSevenEighthsSched n : ℝ) ≤ 2 * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
    filter_upwards [eventually_ge_atTop 16] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hm_le : (mQuarterCounterSched n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp [mQuarterCounterSched]
      linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ))).le,
        Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ n)
          (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    rw [pSevenEighthsSched_of_ge hn]
    exact (mul_le_mul_of_nonneg_right hm_le (by positivity)).trans_eq (by
      rw [one_div ((n : ℝ) ^ (7 / 8 : ℝ)), ← Real.rpow_neg hn_pos.le, mul_assoc,
        ← Real.rpow_add hn_pos]; norm_num)
  have hreg : IsBernoulliHSRegime mQuarterCounterSched pSevenEighthsSched (7 / 8) := by
    rw [isBernoulliHSRegime_def]
    refine ⟨⟨1 / 4, by norm_num, 2, by norm_num, ?_⟩, by norm_num [Set.mem_Ioo], ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp [mQuarterCounterSched]
      refine ⟨?_, ?_⟩ <;> linarith [Nat.le_ceil ((n : ℝ) ^ (1 / 4 : ℝ)),
        (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ))).le,
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 4 : ℝ) ≤ 2),
        Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 2)]
    · filter_upwards [eventually_ge_atTop 16] with n hn
      rw [pSevenEighthsSched_of_ge hn]
      exact ⟨le_rfl, one_div_le_one_div_of_le (by norm_num) (two_le_rpow_seven_eighths_sched hn)⟩
  have hbin_le_mp : ∀ {M r : ℕ} {q : unitInterval}, 1 ≤ r →
      Bin(M, q).real (Set.Ici r) ≤ (M : ℝ) * (q : ℝ) := fun {M r q} hr ↦ by
    have hsub : (Set.Ici r : Set ℕ) ⊆ ({0} : Set ℕ)ᶜ := fun k hk ↦ by
      simp only [Set.mem_Ici, Set.mem_compl_iff, Set.mem_singleton_iff] at hk ⊢; omega
    have hle := measureReal_mono (μ := Bin(M, q)) hsub (measure_ne_top _ _)
    rw [probReal_compl_eq_one_sub (measurableSet_singleton 0), binomial_real_zero] at hle
    have hbern : 1 - (M : ℝ) * (q : ℝ) ≤ (1 - (q : ℝ)) ^ M := by
      simpa [sub_eq_add_neg, mul_neg] using
        one_add_mul_le_pow (a := -(q : ℝ)) (by linarith [unitInterval.le_one q]) M
    linarith
  have hmp_lt_sqrt : ∀ᶠ n : ℕ in atTop,
      (mQuarterCounterSched n : ℝ) * (pSevenEighthsSched n : ℝ) < (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hr18 : Tendsto (fun n : ℕ ↦ 2 * (n : ℝ) ^ (-(1 / 8 : ℝ))) atTop (nhds 0) := by
      simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 8)).comp
        tendsto_natCast_atTop_atTop).const_mul 2
    filter_upwards [eventually_ge_atTop 16, hmp_le, hr18.eventually_lt_const one_pos] with
      n hn hmp hlt18
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    exact hmp.trans_lt (lt_of_eq_of_lt (by
      rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num)
      (mul_lt_of_lt_one_left (Real.rpow_pos_of_pos hn_pos _) hlt18))
  refine ⟨mQuarterCounterSched, pSevenEighthsSched, 7 / 8, hreg, ?_, ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop 16, hmp_lt_sqrt] with n hn hmp
    have hpow_le : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
    exact hmp.le.trans (hpow_le.trans (one_le_log_of_ge_sixteen hn))
  · intro τ α β hτ _ _
    filter_upwards [one_half_le_expectedDMax hreg, hmp_lt_sqrt] with n hE hlt
    have hr1 : 1 ≤ ⌈(α / β) ^ (0 : ℕ) * τ *
        expectedDMax (mQuarterCounterSched n) n (pSevenEighthsSched n)⌉₊ :=
      Nat.ceil_pos.mpr (by simp only [pow_zero, one_mul]; exact mul_pos hτ (by linarith))
    exact (hbin_le_mp hr1).trans_lt hlt
  · intro K f hKf
    filter_upwards [hreg.eventually_m_pos, hKf, hmp_lt_sqrt] with n hm_pos ⟨hKm, hsum⟩ hlt
    have hex : ∃ t < K n, 1 ≤ f n t := by
      by_contra hno; push Not at hno
      have hz : (∑ t ∈ Finset.range (K n), f n t) = 0 :=
        Finset.sum_eq_zero fun t ht ↦ Nat.eq_zero_of_le_zero
          (Nat.lt_one_iff.mp (hno t (Finset.mem_range.mp ht)) |>.le)
      rw [hz] at hsum; omega
    let t₀ := Nat.find hex
    have ht₀_spec := Nat.find_spec hex
    have ht₀_K : t₀ < K n := ht₀_spec.1
    have ht₀_ge1 : 1 ≤ f n t₀ := ht₀_spec.2
    have hzero_prev : (∑ s ∈ Finset.range t₀, f n s) = 0 :=
      Finset.sum_eq_zero fun s hs ↦ by
        have hs' := Finset.mem_range.mp hs
        have hnot := Nat.find_min hex hs'
        push Not at hnot
        exact Nat.lt_one_iff.mp (hnot (hs'.trans ht₀_K))
    refine ⟨t₀, ht₀_K, ?_⟩
    rw [hzero_prev, Nat.sub_zero]
    exact (hbin_le_mp ht₀_ge1).trans_lt hlt

end RemarksAndErrata

end Papers.arxiv_2305_05565
