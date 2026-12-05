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

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Integral
import Papers.arxiv_2305_05565.BinomialBounds
import Papers.arxiv_2305_05565.ProgramBounds
import Papers.arxiv_2305_05565.VarianceConcentration
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Maximum Column Degree: Conquering Bound, Expected Asymptotics, and Concentration

Asymptotic and finite-sample analysis of the maximum column degree `dMax` in the Bernoulli random
hitting set model (`arXiv:2305.05565v1`, Section 5):
- `\label{lemma:mp<logn_conquering_logn}`: counterexample
  (`exists_bernoulliHSRegime_not_mp_lt_logn_conquering_logn`) and sharp repair assuming
  `log n / log (log n / (m p)) → ∞` (`eventually_binomial_real_conquering_logn_ge`).
- `\label{lemma:maximal_ineq}`: MGF upper bound (`expectedDMax_le_log_add_mul_div`), sparse
  Lambert $W$ upper bound (`eventually_expectedDMax_le_one_add_mul_sparse`), unconditional sparse
  lower bounds (`expectedDMax_ge_sparse_const`,
  `exists_pos_eventually_mul_le_expectedDMax_sparse`), and dense/threshold bounds
  (`mul_le_expectedDMax`, `expectedDMax_le_mul_of_log_le`,
  `exists_pos_eventually_expectedDMax_le_mul_of_log_le`,
  `eventually_expectedDMax_le_one_add_mul_dense`).
- `\label{lemma:d_max_concentration_whp}`: unconditional `1 / n` tail bound
  (`exists_pos_eventually_measureReal_mul_expectedDMax_lt_le_inv`) and `HoldsWHP` corollary
  (`exists_pos_holdsWHP_dMax_le_mul_expectedDMax`) for every `IsBernoulliHSRegime m p δ`.

## Main declarations

- `Papers.arxiv_2305_05565.exists_bernoulliHSRegime_not_mp_lt_logn_conquering_logn`,
  `Papers.arxiv_2305_05565.eventually_binomial_real_conquering_logn_ge`,
  `Papers.arxiv_2305_05565.expectedDMax_le_log_add_mul_div`,
  `Papers.arxiv_2305_05565.eventually_expectedDMax_le_one_add_mul_sparse`,
  `Papers.arxiv_2305_05565.expectedDMax_ge_sparse_const`,
  `Papers.arxiv_2305_05565.exists_pos_eventually_mul_le_expectedDMax_sparse`,
  `Papers.arxiv_2305_05565.mul_le_expectedDMax`,
  `Papers.arxiv_2305_05565.expectedDMax_le_mul_of_log_le`,
  `Papers.arxiv_2305_05565.exists_pos_eventually_expectedDMax_le_mul_of_log_le`,
  `Papers.arxiv_2305_05565.eventually_expectedDMax_le_one_add_mul_dense`,
  `Papers.arxiv_2305_05565.exists_pos_eventually_measureReal_mul_expectedDMax_lt_le_inv`,
  `Papers.arxiv_2305_05565.exists_pos_holdsWHP_dMax_le_mul_expectedDMax`

## Source correspondence & errata

- `arXiv:2305.05565v1`, Section 5.
- Erratum in `\label{lemma:mp<logn_conquering_logn}`: `m p ≪ log n` alone fails when `m p → 0`
  polynomially (`m(n) = ⌈n^(1/4)⌉`, `p(n) = n^(-7/8)`, `δ = 7/8`, `ε = 1/2`), where
  `Bin(m, p){⌈...⌉} ≤ m p < n^(-1/2)`; adding `g_n → ∞` repairs the lower bound.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory unitInterval NNReal ENNReal

namespace Papers.arxiv_2305_05565

/-! ### Shared Analytic Helpers -/

section Helpers

private lemma one_le_log_of_ge_sixteen {n : ℕ} (hn : 16 ≤ n) : 1 ≤ Real.log (n : ℝ) := by
  have h16 : (16 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact (Real.log_exp 1).symm.le.trans
    (Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9]))

private lemma log_pos_of_ge_sixteen {n : ℕ} (hn : 16 ≤ n) : 0 < Real.log (n : ℝ) :=
  lt_of_lt_of_le one_pos (one_le_log_of_ge_sixteen hn)

private lemma tendsto_const_mul_rpow_neg_atTop_zero (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ a * (n : ℝ) ^ (-c)) atTop (nhds 0) := by
  simpa using ((tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop).const_mul a

private lemma log_le_rpow_div {x η : ℝ} (hx : 0 < x) (hη : 0 < η) :
    Real.log x ≤ x ^ η / η := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx η)
  rw [Real.log_rpow hx] at h1; rw [le_div_iff₀ hη, mul_comm]; linarith

private lemma tendsto_log_div_rpow_atTop_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ c) atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_rpow_neg_atTop_zero (2 / c) (half_pos hc))
    (eventually_ge_atTop 1 |>.mono fun n hn ↦
      div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsub : (n : ℝ) ^ (c / 2) * (n : ℝ) ^ (-c) = (n : ℝ) ^ (-(c / 2)) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  exact (div_le_div_of_nonneg_right (log_le_rpow_div hn_pos (half_pos hc))
    (by positivity)).trans_eq (by rw [div_div, div_eq_mul_inv, mul_inv,
      ← Real.rpow_neg hn_pos.le, mul_left_comm, hsub, inv_div])

private lemma tendsto_const_mul_log_div_rpow_atTop_zero (a : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦ a * (Real.log (n : ℝ) / (n : ℝ) ^ c)) atTop (nhds 0) := by
  simpa using (tendsto_log_div_rpow_atTop_zero hc).const_mul a

private lemma tendsto_self_div_log_atTop :
    Tendsto (fun u : ℝ ↦ u / Real.log u) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_sqrt_atTop.atTop_div_const two_pos)
  filter_upwards [eventually_ge_atTop 4] with u hu
  have hsq_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
  have hlog_le : Real.log u ≤ 2 * Real.sqrt u := by
    linarith [Real.log_le_sub_one_of_pos hsq_pos, Real.log_sqrt (by linarith : 0 ≤ u)]
  rw [show Real.sqrt u / 2 = u / (2 * Real.sqrt u) by
    field_simp [hsq_pos.ne']; rw [Real.sq_sqrt (by linarith)]]
  exact div_le_div_of_nonneg_left (by linarith) (Real.log_pos (by linarith)) hlog_le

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

private lemma exp_ten_le_log_div {L mp : ℝ} (hmp : 0 < mp) (hle : mp ≤ Real.exp (-10) * L) :
    Real.exp 10 ≤ L / mp :=
  (le_div_iff₀ hmp).mpr <| by
    have := mul_le_mul_of_nonneg_left hle (Real.exp_pos 10).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this

private lemma exp_neg_two_mul_le_one_sub {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Real.exp (-2 * x) ≤ 1 - x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by linarith [hx.2] : 0 ≤ 1 - 2 * x) (by linarith [hx.1] : 0 ≤ 2 * x) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  rw [show 2 * x * -1 = -2 * x by ring] at hconv
  have h2_inv : 2 * Real.exp (-1) ≤ 1 := by linarith [Real.exp_neg_one_lt_d9]
  nlinarith [hx.1]

end Helpers

/-! ### Section 1: Sparse Binomial Conquering Bound (`lemma:mp<logn_conquering_logn`) -/

section SparseConqueringBound

private noncomputable def mQuarterCounter (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (1 / 4 : ℝ)⌉₊

private lemma two_le_rpow_seven_eighths {n : ℕ} (hn : 16 ≤ n) :
    (2 : ℝ) ≤ (n : ℝ) ^ (7 / 8 : ℝ) := by
  have h16 : (2 : ℝ) = (16 : ℝ) ^ (1 / 4 : ℝ) := by
    rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  exact (h16.le.trans (Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hn)
    (by norm_num))).trans (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num))

private noncomputable def pSevenEighthsWitness (n : ℕ) : unitInterval :=
  ⟨if n < 16 then (1 / 2 : ℝ) else 1 / (n : ℝ) ^ (7 / 8 : ℝ), by
    split_ifs with hn
    · constructor <;> norm_num
    · exact ⟨by positivity, (one_div_le_one_div_of_le (by norm_num)
        (two_le_rpow_seven_eighths (not_lt.mp hn))).trans (by norm_num)⟩⟩

private lemma pSevenEighthsWitness_of_ge {n : ℕ} (hn : 16 ≤ n) :
    (pSevenEighthsWitness n : ℝ) = 1 / (n : ℝ) ^ (7 / 8 : ℝ) := by
  simp [pSevenEighthsWitness, not_lt.mpr hn]

private lemma mQuarterCounter_mul_pSevenEighths_le :
    ∀ᶠ n : ℕ in atTop,
      (mQuarterCounter n : ℝ) * (pSevenEighthsWitness n : ℝ) ≤ 2 * (n : ℝ) ^ (-(5 / 8 : ℝ)) := by
  filter_upwards [eventually_ge_atTop 16] with n hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le one_pos hn1
  have hm_le : (mQuarterCounter n : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    dsimp [mQuarterCounter]
    linarith [(Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ))).le,
      Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  rw [pSevenEighthsWitness_of_ge hn]
  exact (mul_le_mul_of_nonneg_right hm_le (by positivity)).trans_eq
    (by rw [one_div ((n : ℝ) ^ (7 / 8 : ℝ)), ← Real.rpow_neg hn_pos.le, mul_assoc,
      ← Real.rpow_add hn_pos]; norm_num)

/-- Erratum counterexample to `arXiv:2305.05565v1`, Section 5,
`\label{lemma:mp<logn_conquering_logn}`: `m(n) = ⌈n ^ (1 / 4)⌉`, `p(n) = n ^ (-7 / 8)`
(`δ = 7 / 8`), and `ε = 1 / 2` satisfy `IsBernoulliHSRegime` and `m p / log n → 0`, yet
eventually `Bin(m, p){⌈(ε / 8) * log n / log(log n / (m p))⌉} < n ^ (-ε)`. -/
theorem exists_bernoulliHSRegime_not_mp_lt_logn_conquering_logn :
    ∃ (m : ℕ → ℕ) (p : ℕ → unitInterval) (δ ε : ℝ),
      IsBernoulliHSRegime m p δ ∧
        Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0) ∧
        0 < ε ∧
        ∀ᶠ n : ℕ in atTop,
          Bin(m n, p n).real
              {⌈(ε / 8) *
                (Real.log (n : ℝ) /
                  Real.log (Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ))))⌉₊} <
            (n : ℝ) ^ (-ε) := by
  refine ⟨mQuarterCounter, pSevenEighthsWitness, 7 / 8, 1 / 2, ?_, ?_, by norm_num, ?_⟩
  · rw [isBernoulliHSRegime_def]
    refine ⟨⟨1 / 4, by norm_num, 2, by norm_num, ?_⟩, by norm_num [Set.mem_Ioo], ?_⟩
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      dsimp [mQuarterCounter]
      refine ⟨?_, ?_⟩ <;> linarith [Nat.le_ceil ((n : ℝ) ^ (1 / 4 : ℝ)),
        (Nat.ceil_lt_add_one (by positivity : 0 ≤ (n : ℝ) ^ (1 / 4 : ℝ))).le,
        Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 / 4 : ℝ) ≤ 2),
        Real.one_le_rpow hn1 (by norm_num : (0 : ℝ) ≤ 2)]
    · filter_upwards [eventually_ge_atTop 16] with n hn
      rw [pSevenEighthsWitness_of_ge hn]
      exact ⟨le_rfl, one_div_le_one_div_of_le (by norm_num) (two_le_rpow_seven_eighths hn)⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_mul_rpow_neg_atTop_zero 2 (by norm_num : (0 : ℝ) < 5 / 8))
      (eventually_ge_atTop 16 |>.mono fun n hn ↦
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg _))
          (log_pos_of_ge_sixteen hn).le) ?_
    filter_upwards [eventually_ge_atTop 16, mQuarterCounter_mul_pSevenEighths_le] with n hn hmp
    exact (div_le_self (mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg _))
      (one_le_log_of_ge_sixteen hn)).trans hmp
  · filter_upwards [eventually_ge_atTop 16, mQuarterCounter_mul_pSevenEighths_le,
      (tendsto_const_mul_rpow_neg_atTop_zero 2
        (by norm_num : (0 : ℝ) < 1 / 8)).eventually_lt_const one_pos,
      (tendsto_const_mul_rpow_neg_atTop_zero 2
        (by norm_num : (0 : ℝ) < 5 / 8)).eventually_lt_const one_pos] with
      n hn hmp_le hlt18 hlt58
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog_pos := log_pos_of_ge_sixteen hn
    have hmp_pos : 0 < (mQuarterCounter n : ℝ) * (pSevenEighthsWitness n : ℝ) := by
      rw [pSevenEighthsWitness_of_ge hn]
      exact mul_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hn_pos _) (Nat.le_ceil _))
        (by positivity)
    have hlog_ratio_pos : 0 < Real.log (Real.log (n : ℝ) /
        ((mQuarterCounter n : ℝ) * (pSevenEighthsWitness n : ℝ))) :=
      Real.log_pos ((one_lt_div hmp_pos).mpr
        ((hmp_le.trans_lt hlt58).trans_le (one_le_log_of_ge_sixteen hn)))
    set r := ⌈(1 / 2 / 8 : ℝ) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ) /
      ((mQuarterCounter n : ℝ) * (pSevenEighthsWitness n : ℝ))))⌉₊
    have hr1 : 1 ≤ r := Nat.ceil_pos.mpr (by positivity)
    have hbin_le := measureReal_mono (μ := Bin(mQuarterCounter n, pSevenEighthsWitness n))
      (fun k hk ↦ by simp only [Set.mem_singleton_iff, Set.mem_compl_iff] at hk ⊢; omega :
        ({r} : Set ℕ) ⊆ ({0} : Set ℕ)ᶜ) (measure_ne_top _ _)
    rw [probReal_compl_eq_one_sub (measurableSet_singleton 0), binomial_real_zero] at hbin_le
    have hbern : 1 - (mQuarterCounter n : ℝ) * (pSevenEighthsWitness n : ℝ) ≤
        (1 - (pSevenEighthsWitness n : ℝ)) ^ mQuarterCounter n := by
      simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow
        (a := -(pSevenEighthsWitness n : ℝ))
        (by linarith [unitInterval.le_one (pSevenEighthsWitness n)]) (mQuarterCounter n)
    have hrpow_lt : 2 * (n : ℝ) ^ (-(5 / 8 : ℝ)) < (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
      lt_of_eq_of_lt (by rw [mul_assoc, ← Real.rpow_add hn_pos]; norm_num)
        (mul_lt_of_lt_one_left (Real.rpow_pos_of_pos hn_pos _) hlt18)
    linarith

/-- Sharp repair of `arXiv:2305.05565v1`, Section 5, `\label{lemma:mp<logn_conquering_logn}`:
assuming `IsBernoulliHSRegime m p δ`, `m p / log n → 0`, and `log n / log (log n / (m p)) → ∞`,
for every `ε > 0`, eventually `n ^ (-ε) ≤ Bin(m n, p n).real {⌈(ε / 8) * g n⌉₊}`. -/
theorem eventually_binomial_real_conquering_logn_ge {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ ε : ℝ}
    (h : IsBernoulliHSRegime m p δ)
    (hsparse : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0))
    (hg_top : Tendsto
      (fun n : ℕ ↦ Real.log (n : ℝ) / Real.log (Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ))))
      atTop atTop)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (-ε) ≤
        Bin(m n, p n).real
          {⌈(ε / 8) *
            (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ))))⌉₊} := by
  let a : ℕ → ℝ := fun n ↦ (m n : ℝ)
  let u : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ))
  let g : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) / Real.log (u n)
  let b : ℕ → ℝ := fun n ↦ (ε / 8) * g n
  have hu_top : Tendsto u atTop atTop := tendsto_log_div_mul_atTop h hsparse
  have hb_top : Tendsto b atTop atTop := hg_top.const_mul_atTop (by positivity)
  have hm_ev := h.eventually_m_pos; have hp_ev := h.eventually_p_pos
  have hm_top := h.tendsto_m_atTop
  rw [isBernoulliHSRegime_def] at h
  obtain ⟨c, hc, _, _, hm⟩ := h.1
  have hp0 : Tendsto (fun n ↦ (p n : ℝ)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_mul_log_div_rpow_atTop_zero (1 / c) hc)
      (Filter.Eventually.of_forall fun n ↦ unitInterval.nonneg (p n)) ?_
    filter_upwards [eventually_ge_atTop 16, hm, hm_ev,
      hsparse.eventually_lt_const one_pos] with n hn hmn hm_pos hmp_lt
    have hlog_pos := log_pos_of_ge_sixteen hn
    refine ((le_div_iff₀' (Nat.cast_pos.mpr hm_pos)).mpr
      ((div_lt_one hlog_pos).mp hmp_lt).le).trans
      ((div_le_div_of_nonneg_left hlog_pos.le (by positivity) hmn.1).trans_eq (by ring))
  have hba : Tendsto (fun n ↦ b n / Real.sqrt (a n)) atTop (nhds 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_mul_log_div_rpow_atTop_zero ((ε / 8) / Real.sqrt c) (half_pos hc))
      (hb_top.eventually_ge_atTop 0 |>.mono fun _ hbn ↦ div_nonneg hbn (Real.sqrt_nonneg _)) ?_
    filter_upwards [eventually_ge_atTop 16, hm, hu_top.eventually_ge_atTop (Real.exp 1)] with
      n hn hmn hu_e
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlogu1 : 1 ≤ Real.log (u n) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hu_e
    have hb_le : b n ≤ (ε / 8) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_left (div_le_self (log_pos_of_ge_sixteen hn).le hlogu1) (by positivity)
    have hsq_ge : Real.sqrt c * (n : ℝ) ^ (c / 2) ≤ Real.sqrt (a n) := by
      have hsq_eq : Real.sqrt (c * (n : ℝ) ^ c) = Real.sqrt c * (n : ℝ) ^ (c / 2) := by
        rw [Real.sqrt_mul hc.le, ← Real.sqrt_sq (Real.rpow_nonneg hn_pos.le (c / 2))]
        congr 2; rw [sq, ← Real.rpow_add hn_pos, add_halves]
      exact hsq_eq.symm.le.trans (Real.sqrt_le_sqrt hmn.1)
    exact (div_le_div₀ (by positivity) hb_le (by positivity) hsq_ge).trans_eq (by ring)
  have hbap : Tendsto (fun n ↦ b n / (a n * (p n : ℝ))) atTop atTop := by
    refine ((tendsto_self_div_log_atTop.comp hu_top).const_mul_atTop
      (r := ε / 8) (by positivity)).congr' ?_
    filter_upwards [eventually_ge_atTop 16, hm_ev, hp_ev] with n hn hm_pos hp_pos
    have hlog_pos := log_pos_of_ge_sixteen hn
    have hmp_pos : 0 < (m n : ℝ) * (p n : ℝ) := mul_pos (Nat.cast_pos.mpr hm_pos) hp_pos
    dsimp [a, b, g, u]; field_simp [hlog_pos.ne', hmp_pos.ne']
  have hlb := eventually_log_binomial_real_ceil_ge_large_b
    (a := a) (b := b) (p := p) (η := 1) hb_top hba hp0 hp_ev hbap one_pos
  have ha_top : Tendsto a atTop atTop := tendsto_natCast_atTop_iff.mpr hm_top
  filter_upwards [eventually_ge_atTop 16, hlb, hp_ev, h.2.2, hb_top.eventually_gt_atTop 0,
    hba.eventually_lt_const one_pos, ha_top.eventually_ge_atTop 4, hu_top.eventually_gt_atTop 1,
    (Real.tendsto_log_atTop.comp hu_top).eventually_ge_atTop (max 1 (ε / 8))] with
    n hn hlog_bin hp_pos hp_half hb_pos hba_lt ha4 hu1 hlogu_ge
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos := log_pos_of_ge_sixteen hn
  have hb_lt_m : ⌈b n⌉₊ ≤ m n := Nat.ceil_le.mpr
    (((div_lt_one (Real.sqrt_pos.mpr (by linarith))).mp hba_lt).le.trans
      ((Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq (by linarith))))
  have hbin_pos : 0 < Bin(m n, p n).real {⌈b n⌉₊} := by
    rw [binomial_real_singleton]
    have h1p : 0 < 1 - (p n : ℝ) := by linarith [hp_half.2]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hb_lt_m)) (pow_pos hp_pos _))
      (pow_pos h1p _)
  have hmp_pos : 0 < a n * (p n : ℝ) := mul_pos (by linarith) hp_pos
  have hlogu_pos : 0 < Real.log (u n) := Real.log_pos hu1
  have harg_le : b n / (a n * (p n : ℝ)) ≤ u n := by
    rw [show b n / (a n * (p n : ℝ)) = ((ε / 8) / Real.log (u n)) * u n by
      dsimp [a, b, g, u]; field_simp [hlog_pos.ne', hmp_pos.ne']]
    exact mul_le_of_le_one_left (zero_lt_one.trans hu1).le
      ((div_le_one hlogu_pos).mpr ((le_max_right _ _).trans hlogu_ge))
  have hprod_le : b n * Real.log (b n / (a n * (p n : ℝ))) ≤ (ε / 8) * Real.log (n : ℝ) :=
    (mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hb_pos hmp_pos) harg_le)
      hb_pos.le).trans_eq (by dsimp [b, g]; field_simp [hlogu_pos.ne'])
  rw [Nat.ceil_natCast (m n)] at hlog_bin
  rw [Real.rpow_def_of_pos hn_pos, mul_comm, ← Real.exp_log hbin_pos]
  exact Real.exp_le_exp.mpr (by nlinarith [hε, hlog_pos])

end SparseConqueringBound

/-! ### Section 2: Expectation of `dMax` (`lemma:maximal_ineq`) -/

section MaximalInequality

private lemma hasLaw_natCast_colDeg (m n : ℕ) (p : unitInterval) (j : Fin n) :
    HasLaw (fun A : Matrix (Fin m) (Fin n) (Fin 2) ↦ (colDeg A j : ℝ)) Bin(ℝ, m, p)
      (bernoulliMatrixMeasure m n p) :=
  (⟨Measurable.of_discrete.aemeasurable, rfl⟩ :
    HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, m, p) Bin(m, p)).comp (hasLaw_colDeg m n p j)

/-- General moment-generating-function / Jensen upper bound on `expectedDMax m n p`
(`arXiv:2305.05565v1`, Section 5): for `1 ≤ n` and `0 < lam`,
`expectedDMax m n p ≤ (log n + m * p * (exp lam - 1)) / lam`. -/
theorem expectedDMax_le_log_add_mul_div (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) {lam : ℝ}
    (hlam : 0 < lam) :
    expectedDMax m n p ≤ (Real.log (n : ℝ) + (m : ℝ) * (p : ℝ) * (Real.exp lam - 1)) / lam := by
  let P := bernoulliMatrixMeasure m n p
  have hjensen : Real.exp (lam * expectedDMax m n p) ≤ ∫ A, Real.exp (lam * (dMax A : ℝ)) ∂P := by
    rw [expectedDMax_def, ← integral_const_mul]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _)
      Integrable.of_finite Integrable.of_finite
  have hpt : ∀ A : Matrix (Fin m) (Fin n) (Fin 2),
      Real.exp (lam * (dMax A : ℝ)) ≤ ∑ j : Fin n, Real.exp (lam * (colDeg A j : ℝ)) := fun A ↦ by
    obtain ⟨j₀, hj₀⟩ := exists_colDeg_eq_dMax A hn; rw [← hj₀]
    exact Finset.single_le_sum (f := fun j : Fin n ↦ Real.exp (lam * (colDeg A j : ℝ)))
      (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)
  have hcol_mgf : ∀ j : Fin n, ∫ A, Real.exp (lam * (colDeg A j : ℝ)) ∂P ≤
      Real.exp ((m : ℝ) * (p : ℝ) * (Real.exp lam - 1)) := fun j ↦ by
    have hmgf := mgf_le_exp_of_hasLaw_map_cast_binomial (hasLaw_natCast_colDeg m n p j) lam
    change (∫ A, Real.exp (lam * (colDeg A j : ℝ)) ∂P) ≤ _ at hmgf
    simpa [mul_comm (p : ℝ) (m : ℝ)] using hmgf
  have hchain : Real.exp (lam * expectedDMax m n p) ≤
      Real.exp (Real.log (n : ℝ) + (m : ℝ) * (p : ℝ) * (Real.exp lam - 1)) :=
    calc Real.exp (lam * expectedDMax m n p) ≤ ∫ A, Real.exp (lam * (dMax A : ℝ)) ∂P := hjensen
      _ ≤ ∑ j : Fin n, ∫ A, Real.exp (lam * (colDeg A j : ℝ)) ∂P :=
          (integral_mono Integrable.of_finite Integrable.of_finite hpt).trans_eq
            (integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite)
      _ ≤ ∑ _j : Fin n, Real.exp ((m : ℝ) * (p : ℝ) * (Real.exp lam - 1)) :=
          Finset.sum_le_sum fun j _ ↦ hcol_mgf j
      _ = Real.exp (Real.log (n : ℝ) + (m : ℝ) * (p : ℝ) * (Real.exp lam - 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul, Real.exp_add, Real.exp_log (Nat.cast_pos.mpr hn)]
  exact (le_div_iff₀' hlam).mpr (Real.exp_le_exp.mp hchain)

/-- Sparse-regime `(1 + η)` asymptotic upper bound on `expectedDMax`
(`arXiv:2305.05565v1`, Section 5): under `IsBernoulliHSRegime`
and `m p / log n → 0`, for every `η > 0`, eventually
`expectedDMax (m n) n (p n) ≤ (1 + η) * (log n / log (log n / (m p)))`. -/
theorem eventually_expectedDMax_le_one_add_mul_sparse {m : ℕ → ℕ} {p : ℕ → unitInterval}
    {δ η : ℝ} (h : IsBernoulliHSRegime m p δ)
    (hsparse : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0))
    (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop,
      expectedDMax (m n) n (p n) ≤
        (1 + η) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ)))) := by
  let b : ℕ → ℝ := fun n ↦ Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ))
  let bStar : ℕ → ℝ := fun n ↦ (b n - 1) / Real.exp 1
  have hb_top : Tendsto b atTop atTop := tendsto_log_div_mul_atTop h hsparse
  have hbStar_top : Tendsto bStar atTop atTop :=
    tendsto_atTop.mpr fun K ↦ (hb_top.eventually_ge_atTop (K * Real.exp 1 + 1)).mono
      fun _ hn ↦ (le_div_iff₀ (Real.exp_pos 1)).mpr (by linarith)
  have hlogStar_div_log :
      Tendsto (fun n ↦ Real.log (bStar n) / Real.log (b n)) atTop (nhds 1) := by
    have hlow :
        Tendsto (fun n ↦ 1 - Real.log (2 * Real.exp 1) / Real.log (b n)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp hb_top))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [hb_top.eventually_ge_atTop (max 2 (2 * Real.exp 1))] with n hbn
      have hbn2 : 2 ≤ b n := (le_max_left _ _).trans hbn
      have hlogb_pos : 0 < Real.log (b n) := Real.log_pos (by linarith)
      have hlb : b n / (2 * Real.exp 1) ≤ bStar n := by
        rw [show b n / (2 * Real.exp 1) = (b n / 2) / Real.exp 1 by ring]
        exact div_le_div_of_nonneg_right (by linarith) (Real.exp_pos 1).le
      have hlog_lb := Real.log_le_log (div_pos (by linarith) (by positivity)) hlb
      rw [Real.log_div (by linarith) (by positivity)] at hlog_lb
      exact (by field_simp [hlogb_pos.ne'] : 1 - Real.log (2 * Real.exp 1) / Real.log (b n) =
        (Real.log (b n) - Real.log (2 * Real.exp 1)) / Real.log (b n)).trans_le
        (div_le_div_of_nonneg_right hlog_lb hlogb_pos.le)
    · filter_upwards [hb_top.eventually_ge_atTop (2 * Real.exp 1)] with n hbn
      have he1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hle : bStar n ≤ b n := (div_le_div_of_nonneg_right (by linarith)
        (Real.exp_pos 1).le).trans (div_le_self (by linarith) he1)
      exact (div_le_one (Real.log_pos (by linarith))).mpr
        (Real.log_le_log (div_pos (by linarith) (Real.exp_pos 1)) hle)
  have hlog_div_w :
      Tendsto (fun n ↦ Real.log (b n) / Real.lambertW (bStar n)) atTop (nhds 1) := by
    have hw_div : Tendsto (fun n ↦ Real.lambertW (bStar n) / Real.log (b n)) atTop (nhds 1) := by
      simpa using ((Real.tendsto_lambertW_div_log_atTop.comp hbStar_top).mul
        hlogStar_div_log).congr' (by
          filter_upwards [hbStar_top.eventually_gt_atTop 1] with n hbS
          dsimp only [Function.comp_apply]; rw [div_mul_div_cancel₀ (Real.log_pos hbS).ne'])
    simpa [inv_one] using hw_div.inv₀ one_ne_zero
  filter_upwards [eventually_ge_atTop 16, h.eventually_m_pos, h.eventually_p_pos,
    hbStar_top.eventually_ge_atTop (Real.exp 1),
    hlog_div_w.eventually_le_const (by linarith : (1 : ℝ) < 1 + η)] with
    n hn hm_pos hp_pos hbS_e hratio
  have hlog_pos := log_pos_of_ge_sixteen hn
  have hmp_pos : 0 < (m n : ℝ) * (p n : ℝ) := mul_pos (Nat.cast_pos.mpr hm_pos) hp_pos
  have hbS_pos : 0 < bStar n := (Real.exp_pos 1).trans_le hbS_e
  have hb_gt2 : 2 < b n := by
    have := (le_div_iff₀ (Real.exp_pos 1)).mp hbS_e; nlinarith [Real.add_one_le_exp (1 : ℝ)]
  set W : ℝ := Real.lambertW (bStar n)
  have hW_pos : 0 < W := lt_of_lt_of_le one_pos ((Real.le_lambertW_iff
    ((neg_nonpos.mpr (Real.exp_nonneg (-1))).trans hbS_pos.le)
    (by norm_num : (-1 : ℝ) ≤ 1)).mpr (by simpa using hbS_e))
  have hlam_pos : 0 < 1 + W := by positivity
  have hexp_lam : Real.exp (1 + W) = (b n - 1) / W := by
    have hW_eq := Real.exp_lambertW
      ((neg_nonpos.mpr (Real.exp_nonneg (-1))).trans hbS_pos.le) hW_pos.ne'
    change Real.exp W = bStar n / W at hW_eq
    rw [Real.exp_add, hW_eq]; dsimp [bStar]; field_simp [(Real.exp_pos 1).ne', hW_pos.ne']
  have hmgf := expectedDMax_le_log_add_mul_div (m n) (by omega : 1 ≤ n) (p n) hlam_pos
  have hmp_eq : (m n : ℝ) * (p n : ℝ) = Real.log (n : ℝ) / b n := by
    dsimp [b]; field_simp [hmp_pos.ne']
  rw [show (Real.log (n : ℝ) + (m n : ℝ) * (p n : ℝ) * (Real.exp (1 + W) - 1)) / (1 + W) =
    (1 - 1 / b n) * (Real.log (n : ℝ) / W) by
      rw [hmp_eq, hexp_lam]; field_simp [(by linarith : b n ≠ 0), hW_pos.ne', hlam_pos.ne']; ring]
    at hmgf
  have hlogb_pos : 0 < Real.log (b n) := Real.log_pos (by linarith)
  calc expectedDMax (m n) n (p n) ≤ (1 - 1 / b n) * (Real.log (n : ℝ) / W) := hmgf
    _ ≤ 1 * (Real.log (n : ℝ) / W) :=
        mul_le_mul_of_nonneg_right (sub_le_self 1 (by positivity)) (by positivity)
    _ = (Real.log (b n) / W) * (Real.log (n : ℝ) / Real.log (b n)) := by
        field_simp [hW_pos.ne', hlogb_pos.ne']
    _ ≤ (1 + η) * (Real.log (n : ℝ) / Real.log (b n)) :=
        mul_le_mul_of_nonneg_right hratio (div_nonneg hlog_pos.le hlogb_pos.le)

private lemma measureReal_dMax_le_eq_pow (m n k : ℕ) (p : unitInterval) :
    (bernoulliMatrixMeasure m n p).real {A | dMax A ≤ k} = (Bin(m, p).real (Set.Iic k)) ^ n := by
  let P := bernoulliMatrixMeasure m n p
  have hsub : {A : Matrix (Fin m) (Fin n) (Fin 2) | dMax A ≤ k} =
      ⋂ j ∈ (Finset.univ : Finset (Fin n)), {A | colDeg A j ≤ k} := by ext A; simp [dMax_le_iff]
  have hmeas : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      MeasurableSet[(inferInstance : MeasurableSpace ℕ).comap
        (fun A : Matrix (Fin m) (Fin n) (Fin 2) ↦ colDeg A j)] {A | colDeg A j ≤ k} :=
    fun _ _ ↦ ⟨Set.Iic k, measurableSet_Iic, rfl⟩
  rw [show (bernoulliMatrixMeasure m n p).real {A | dMax A ≤ k} =
      P.real {A | dMax A ≤ k} from rfl, hsub, measureReal_def,
    (iIndepFun_colDeg m n p).meas_biInter hmeas, ENNReal.toReal_prod]
  simp_rw [← measureReal_def]
  change (∏ j ∈ (Finset.univ : Finset (Fin n)), P.real {A | colDeg A j ≤ k}) = _
  simp only [show ∀ j : Fin n, P.real {A | colDeg A j ≤ k} = Bin(m, p).real (Set.Iic k) from
    fun j ↦ (hasLaw_colDeg m n p j).measureReal_eq measurableSet_Iic,
    Finset.prod_const, Finset.card_fin]

private lemma measureReal_dMax_ge_of_singleton_ge {m n r : ℕ} {p : unitInterval} (hn : 16 ≤ n)
    (hr1 : 1 ≤ r) (hbin : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Bin(m, p).real {r}) :
    1 / 2 ≤ (bernoulliMatrixMeasure m n p).real {A | r ≤ dMax A} := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hle1 : Bin(m, p).real (Set.Iic (r - 1) ∪ {r}) ≤ 1 := measureReal_le_one
  rw [measureReal_union (by rw [Set.disjoint_singleton_right, Set.mem_Iic]; omega)
    (measurableSet_singleton r)] at hle1
  have hbin_le : Bin(m, p).real (Set.Iic (r - 1)) ≤ 1 - (n : ℝ) ^ (-(1 / 2 : ℝ)) := by linarith
  have hn_half_le : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg hn_pos.le, ← one_div, div_le_one (Real.rpow_pos_of_pos hn_pos _)]
    exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have h1_le_sqrt : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have hd_lt_le : (bernoulliMatrixMeasure m n p).real {A | dMax A ≤ r - 1} ≤ 1 / 2 := by
    rw [measureReal_dMax_le_eq_pow]
    calc (Bin(m, p).real (Set.Iic (r - 1))) ^ n
        ≤ (1 - (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ n := pow_le_pow_left₀ measureReal_nonneg hbin_le n
      _ ≤ (Real.exp (-((n : ℝ) ^ (-(1 / 2 : ℝ))))) ^ n := pow_le_pow_left₀
          (sub_nonneg.mpr hn_half_le)
          (by linarith [Real.add_one_le_exp (-((n : ℝ) ^ (-(1 / 2 : ℝ))))]) n
      _ = Real.exp (-((n : ℝ) ^ (1 / 2 : ℝ))) := by
          rw [← Real.exp_nat_mul, mul_neg]
          congr 2; nth_rw 1 [← Real.rpow_one (n : ℝ)]; rw [← Real.rpow_add hn_pos]; norm_num
      _ ≤ Real.exp (-Real.log 2) :=
          Real.exp_le_exp.mpr (by linarith [Real.log_le_sub_one_of_pos two_pos])
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
  rw [show {A : Matrix (Fin m) (Fin n) (Fin 2) | r ≤ dMax A} = ({A | dMax A ≤ r - 1})ᶜ from
    by ext A; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; omega,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete]; linarith

private lemma mul_measureReal_le_expectedDMax (m n r : ℕ) (p : unitInterval) :
    (r : ℝ) * (bernoulliMatrixMeasure m n p).real {A | r ≤ dMax A} ≤ expectedDMax m n p := by
  rw [expectedDMax_def]
  have hpt : ∀ A : Matrix (Fin m) (Fin n) (Fin 2),
      ({B | r ≤ dMax B} : Set _).indicator (fun _ ↦ (r : ℝ)) A ≤ (dMax A : ℝ) := fun A ↦ by
    by_cases hA : r ≤ dMax A
    · rw [Set.indicator_of_mem (show A ∈ {B | r ≤ dMax B} from hA)]; exact_mod_cast hA
    · rw [Set.indicator_of_notMem (show A ∉ {B | r ≤ dMax B} from hA)]; positivity
  have hint := integral_mono (μ := bernoulliMatrixMeasure m n p)
    Integrable.of_finite Integrable.of_finite hpt
  rwa [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul, mul_comm] at hint

/-- Pointwise sparse-regime lower bound on `expectedDMax` (`arXiv:2305.05565v1`, Section 5):
under `IsBernoulliHSRegime m p δ` alone, for all sufficiently large
`n` satisfying `m n * p n ≤ exp (-10) * log n`,
`(1 / 128) * (log n / log (log n / (m p))) ≤ expectedDMax (m n) n (p n)`. -/
theorem expectedDMax_ge_sparse_const {m : ℕ → ℕ} {p : ℕ → unitInterval} {δ : ℝ}
    (h : IsBernoulliHSRegime m p δ) :
    ∀ᶠ n : ℕ in atTop,
      (m n : ℝ) * (p n : ℝ) ≤ Real.exp (-10) * Real.log (n : ℝ) →
        (1 / 128 : ℝ) *
            (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ)))) ≤
          expectedDMax (m n) n (p n) := by
  have hm_ev := h.eventually_m_pos; have hp_ev := h.eventually_p_pos
  have hnp_top := h.tendsto_np_atTop
  rw [isBernoulliHSRegime_def] at h
  obtain ⟨c, hc, _, _, hm⟩ := h.1
  filter_upwards [eventually_ge_atTop 16, hm, h.2.2, hm_ev, hp_ev,
    hnp_top.eventually_ge_atTop (Real.log 2),
    (tendsto_log_div_rpow_atTop_zero (half_pos hc)).eventually_le_const
      (Real.sqrt_pos.mpr (half_pos hc)),
    (tendsto_log_div_rpow_atTop_zero (by norm_num : (0 : ℝ) < 1 / 4)).eventually_le_const
      (by positivity : 0 < 1 / (2 * Real.exp 1))] with
    n hn hmn hpn hm_pos hp_pos hnp_log2 hlog_c hlog_q
  intro hsparse_pt
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos := log_pos_of_ge_sixteen hn
  have hmp_pos : 0 < (m n : ℝ) * (p n : ℝ) := mul_pos (Nat.cast_pos.mpr hm_pos) hp_pos
  set b : ℝ := Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ))
  set g : ℝ := Real.log (n : ℝ) / Real.log b
  have hb_ge_e10 : Real.exp 10 ≤ b := exp_ten_le_log_div hmp_pos hsparse_pt
  have hlogb_ge10 : 10 ≤ Real.log b := by simpa using Real.log_le_log (Real.exp_pos 10) hb_ge_e10
  have hlogb_pos : 0 < Real.log b := by linarith
  let P := bernoulliMatrixMeasure (m n) n (p n)
  by_cases hg_lt : g < 64
  · have hd0_le : P.real {A | dMax A ≤ 0} ≤ 1 / 2 := by
      change (bernoulliMatrixMeasure (m n) n (p n)).real {A | dMax A ≤ 0} ≤ 1 / 2
      rw [measureReal_dMax_le_eq_pow, show Set.Iic (0 : ℕ) = {0} from by ext k; simp,
        binomial_real_zero, ← pow_mul]
      have h1p_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (unitInterval.le_one (p n))
      calc (1 - (p n : ℝ)) ^ (m n * n)
          ≤ (1 - (p n : ℝ)) ^ n := pow_le_pow_of_le_one h1p_nn (sub_le_self 1 hp_pos.le)
            (Nat.le_mul_of_pos_left n hm_pos)
        _ ≤ (Real.exp (-(p n : ℝ))) ^ n := pow_le_pow_left₀ h1p_nn
            (by linarith [Real.add_one_le_exp (-(p n : ℝ))]) n
        _ = Real.exp (-((n : ℝ) * (p n : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
        _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
        _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    have hge1 : 1 / 2 ≤ P.real {A | 1 ≤ dMax A} := by
      rw [show {A : Matrix (Fin (m n)) (Fin n) (Fin 2) | 1 ≤ dMax A} = ({A | dMax A ≤ 0})ᶜ from
        by ext A; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]; omega,
        probReal_compl_eq_one_sub MeasurableSet.of_discrete]; linarith
    exact (by linarith : (1 / 128 : ℝ) * g ≤ 1 / 2).trans (hge1.trans
      (by simpa using mul_measureReal_le_expectedDMax (m n) n 1 (p n)))
  · push Not at hg_lt
    set r : ℕ := ⌈(1 / 16 : ℝ) * g⌉₊
    have hr_ge_real : (1 / 16 : ℝ) * g ≤ (r : ℝ) := Nat.le_ceil _
    have hr_lt_real : (r : ℝ) < (1 / 16 : ℝ) * g + 1 := Nat.ceil_lt_add_one (by positivity)
    have hr1 : 1 ≤ r := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (r : ℝ))
    have hr_le_log : (r : ℝ) ≤ Real.log (n : ℝ) := by
      linarith [div_le_div_of_nonneg_left hlog_pos.le (by norm_num : (0 : ℝ) < 10) hlogb_ge10]
    have h2r_sq : 2 * (r : ℝ) ^ 2 ≤ (m n : ℝ) := by
      have hsq := pow_le_pow_left₀ (div_nonneg hlog_pos.le (by positivity)) hlog_c 2
      rw [div_pow, Real.sq_sqrt (half_pos hc).le, ← Real.rpow_natCast ((n : ℝ) ^ (c / 2)) 2,
        ← Real.rpow_mul hn_pos.le, show (c / 2) * (2 : ℕ) = c by push_cast; ring,
        div_le_iff₀ (Real.rpow_pos_of_pos hn_pos c)] at hsq
      have := pow_le_pow_left₀ (Nat.cast_nonneg r) hr_le_log 2; linarith [hmn.1]
    have hr2_nat : r ^ 2 ≤ m n := by
      exact_mod_cast (by nlinarith [sq_nonneg (r : ℝ)] : (r : ℝ) ^ 2 ≤ (m n : ℝ))
    have hfac1 : Real.exp (-(1 / 4 : ℝ) * Real.log (n : ℝ)) ≤
        (1 - (r : ℝ) ^ 2 / (m n : ℝ)) / (Real.exp 1 * (r : ℝ)) := by
      have h1_sub : 1 / 2 ≤ 1 - (r : ℝ) ^ 2 / (m n : ℝ) := by
        rw [le_sub_comm, div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]; linarith
      have hden_le : 2 * Real.exp 1 * (r : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
        (mul_le_mul_of_nonneg_left hr_le_log (by positivity)).trans
          ((mul_le_mul_of_nonneg_left ((div_le_iff₀ (Real.rpow_pos_of_pos hn_pos (1 / 4 : ℝ))).mp
            hlog_q) (by positivity)).trans_eq (by field_simp [(Real.exp_pos 1).ne']))
      rw [mul_comm, ← Real.rpow_def_of_pos hn_pos, Real.rpow_neg hn_pos.le, ← one_div]
      exact (one_div_le_one_div_of_le (by positivity) hden_le).trans
        ((by ring : 1 / (2 * Real.exp 1 * (r : ℝ)) = (1 / 2) / (Real.exp 1 * (r : ℝ))).le.trans
          (div_le_div_of_nonneg_right h1_sub (by positivity)))
    have hfac2 : Real.exp (-(5 / 64 : ℝ) * Real.log (n : ℝ)) ≤
        ((m n : ℝ) * Real.exp 1 * (p n : ℝ) / (r : ℝ)) ^ r := by
      have hbase_ge : 8 * Real.exp 1 * Real.log b / b ≤
          (m n : ℝ) * Real.exp 1 * (p n : ℝ) / (r : ℝ) := by
        rw [show 8 * Real.exp 1 * Real.log b / b = Real.exp 1 * (Real.log (n : ℝ) / b) /
            ((1 / 8) * g) by dsimp [g]; field_simp [hlog_pos.ne', hlogb_pos.ne',
              (by positivity : 0 < b)],
          show (m n : ℝ) * Real.exp 1 * (p n : ℝ) = Real.exp 1 * (Real.log (n : ℝ) / b) by
            dsimp [b]; field_simp [hmp_pos.ne']]
        exact div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hr1) (by linarith)
      have hlog_base : -Real.log b ≤ Real.log (8 * Real.exp 1 * Real.log b / b) := by
        rw [Real.log_div (by positivity) ((Real.exp_pos 10).trans_le hb_ge_e10).ne',
          Real.log_mul (by positivity) hlogb_pos.ne']
        linarith [Real.log_nonneg
            (by linarith [Real.add_one_le_exp (1 : ℝ)] : 1 ≤ 8 * Real.exp 1),
          Real.log_nonneg (by linarith : 1 ≤ Real.log b)]
      have h564 : -(5 / 64 : ℝ) * Real.log (n : ℝ) ≤ -((r : ℝ) * Real.log b) := by
        have hmul := mul_le_mul_of_nonneg_right
          (by linarith : (r : ℝ) ≤ (5 / 64 : ℝ) * g) hlogb_pos.le
        rw [mul_assoc, div_mul_cancel₀ _ hlogb_pos.ne'] at hmul; linarith
      have hexp_r :
          Real.exp (-((r : ℝ) * Real.log b)) ≤ (8 * Real.exp 1 * Real.log b / b) ^ r := by
        rw [← Real.rpow_natCast (8 * Real.exp 1 * Real.log b / b) r,
          Real.rpow_def_of_pos (by positivity)]
        exact Real.exp_le_exp.mpr
          (by linarith [mul_le_mul_of_nonneg_right hlog_base (Nat.cast_nonneg r)])
      exact (Real.exp_le_exp.mpr h564).trans
        (hexp_r.trans (pow_le_pow_left₀ (by positivity) hbase_ge r))
    have hfac3 : Real.exp (-(1 / 500 : ℝ) * Real.log (n : ℝ)) ≤ (1 - (p n : ℝ)) ^ (m n - r) := by
      have h1 : Real.exp (-2 * (m n : ℝ) * (p n : ℝ)) ≤ (1 - (p n : ℝ)) ^ m n := by
        rw [show -2 * (m n : ℝ) * (p n : ℝ) = (m n : ℕ) * (-2 * (p n : ℝ)) by ring,
          Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos _).le
          (exp_neg_two_mul_le_one_sub ⟨hp_pos.le, hpn.2⟩) (m n)
      have he10 : Real.exp (-10) ≤ 1 / 1024 := by
        rw [Real.exp_neg, one_div, show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact inv_anti₀ (by norm_num) ((by norm_num : (1024 : ℝ) ≤ 2 ^ 10).trans
          (pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 10))
      have h3 := hsparse_pt.trans (mul_le_mul_of_nonneg_right he10 hlog_pos.le)
      exact (Real.exp_le_exp.mpr (by linarith)).trans (h1.trans (pow_le_pow_of_le_one
        (sub_nonneg.mpr (unitInterval.le_one (p n))) (sub_le_self 1 hp_pos.le)
        (Nat.sub_le (m n) r)))
    have hbin_half : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ Bin(m n, p n).real {r} := by
      have hprod := mul_le_mul
        (mul_le_mul hfac1 hfac2 (Real.exp_pos _).le ((Real.exp_pos _).le.trans hfac1)) hfac3
        (Real.exp_pos _).le
        (mul_nonneg ((Real.exp_pos _).le.trans hfac1) (pow_nonneg (by positivity) r))
      rw [← Real.exp_add, ← Real.exp_add] at hprod
      rw [Real.rpow_def_of_pos hn_pos, mul_comm]
      exact (Real.exp_le_exp.mpr (by linarith)).trans
        (hprod.trans (binomial_real_singleton_ge_of_sq_le hr1 hr2_nat (p n)))
    calc (1 / 128 : ℝ) * g ≤ ((1 / 16 : ℝ) * g) * (1 / 2 : ℝ) := by linarith
      _ ≤ (r : ℝ) * P.real {A | r ≤ dMax A} := mul_le_mul hr_ge_real
          (measureReal_dMax_ge_of_singleton_ge hn hr1 hbin_half) (by norm_num) (Nat.cast_nonneg r)
      _ ≤ expectedDMax (m n) n (p n) := mul_measureReal_le_expectedDMax (m n) n r (p n)

/-- Unconditional sparse-regime asymptotic lower bound on `expectedDMax`
(`arXiv:2305.05565v1`, Section 5): under `IsBernoulliHSRegime m p δ`
and `m p / log n → 0` (with no extra `g_n → ∞` hypothesis), there exists `c > 0` such that
eventually `c * (log n / log (log n / (m p))) ≤ expectedDMax (m n) n (p n)`. -/
theorem exists_pos_eventually_mul_le_expectedDMax_sparse {m : ℕ → ℕ} {p : ℕ → unitInterval}
    {δ : ℝ} (h : IsBernoulliHSRegime m p δ)
    (hsparse : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop (nhds 0)) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ)))) ≤
        expectedDMax (m n) n (p n) := by
  refine ⟨1 / 128, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 16, expectedDMax_ge_sparse_const h,
    hsparse.eventually_le_const (Real.exp_pos (-10))] with n hn hge hsp
  exact hge ((div_le_iff₀ (log_pos_of_ge_sixteen hn)).mp hsp)

/-- Universal finite lower bound `(m : ℝ) * p ≤ expectedDMax m n p` for every `1 ≤ n`
(`arXiv:2305.05565v1`, Section 5). -/
theorem mul_le_expectedDMax (m : ℕ) {n : ℕ} (hn : 1 ≤ n) (p : unitInterval) :
    (m : ℝ) * (p : ℝ) ≤ expectedDMax m n p := by
  let j₀ : Fin n := ⟨0, hn⟩
  have hmean : ∫ A, (colDeg A j₀ : ℝ) ∂bernoulliMatrixMeasure m n p = (m : ℝ) * (p : ℝ) := by
    simpa [mul_comm] using ProbabilityTheory.integral_of_hasLaw_binomial
      (hasLaw_natCast_colDeg m n p j₀)
  rw [← hmean, expectedDMax_def]
  exact integral_mono Integrable.of_finite Integrable.of_finite
    fun A ↦ Nat.cast_le.mpr (colDeg_le_dMax A j₀)

/-- Finite threshold/dense upper bound on `expectedDMax` (`arXiv:2305.05565v1`, Section 5):
whenever `1 ≤ n` and `c₀ * log n ≤ m * p` (`0 < c₀`),
`expectedDMax m n p ≤ (1 / c₀ + (exp 1 - 1)) * (m * p)`. -/
theorem expectedDMax_le_mul_of_log_le {m n : ℕ} (hn : 1 ≤ n) (p : unitInterval) {c₀ : ℝ}
    (hc₀ : 0 < c₀) (hlog : c₀ * Real.log (n : ℝ) ≤ (m : ℝ) * (p : ℝ)) :
    expectedDMax m n p ≤ (1 / c₀ + (Real.exp 1 - 1)) * ((m : ℝ) * (p : ℝ)) := by
  have hmgf := expectedDMax_le_log_add_mul_div m hn p one_pos
  have hlog_le : Real.log (n : ℝ) ≤ (1 / c₀) * ((m : ℝ) * (p : ℝ)) := by
    rw [one_div_mul_eq_div, le_div_iff₀ hc₀, mul_comm]; exact hlog
  rw [div_one] at hmgf; linarith

/-- Threshold/dense upper bound `expectedDMax ≲ m p` whenever `c₀ * log n ≤ m * p` eventually
(`arXiv:2305.05565v1`, Section 5). -/
theorem exists_pos_eventually_expectedDMax_le_mul_of_log_le {m : ℕ → ℕ} {p : ℕ → unitInterval}
    {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hlog : ∀ᶠ n : ℕ in atTop, c₀ * Real.log (n : ℝ) ≤ (m n : ℝ) * (p n : ℝ)) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      expectedDMax (m n) n (p n) ≤ C * ((m n : ℝ) * (p n : ℝ)) := by
  have hexp1 : 0 ≤ Real.exp 1 - 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨1 / c₀ + (Real.exp 1 - 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hlog] with n hn hlogn
  exact expectedDMax_le_mul_of_log_le hn (p n) hc₀ hlogn

/-- Sharp dense-regime asymptotic upper bound
`expectedDMax (m n) n (p n) ≤ (1 + η) * (m n * p n)` when `m n * p n / log n → ∞`
(`arXiv:2305.05565v1`, Section 5). -/
theorem eventually_expectedDMax_le_one_add_mul_dense {m : ℕ → ℕ} {p : ℕ → unitInterval}
    (hdense : Tendsto (fun n : ℕ ↦ (m n : ℝ) * (p n : ℝ) / Real.log (n : ℝ)) atTop atTop)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, expectedDMax (m n) n (p n) ≤ (1 + η) * ((m n : ℝ) * (p n : ℝ)) := by
  let lam : ℝ := min (1 / 2) (η / 4)
  have hlam_pos : 0 < lam := lt_min (by norm_num) (by positivity)
  have hexp_ratio : (Real.exp lam - 1) / lam ≤ 1 + η / 2 := by
    have hbd := Real.exp_bound_div_one_sub_of_interval' hlam_pos
      ((min_le_left _ _).trans_lt (by norm_num))
    have h2 : (1 / (1 - lam) - 1) / lam = 1 + lam / (1 - lam) := by
      field_simp [hlam_pos.ne', (by linarith [min_le_left (1 / 2) (η / 4)] : 1 - lam ≠ 0)]; ring
    have h3 : lam / (1 - lam) ≤ η / 2 :=
      (div_le_div_of_nonneg_left hlam_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith [min_le_left (1 / 2) (η / 4)])).trans
        (by linarith [min_le_right (1 / 2) (η / 4)])
    linarith [div_le_div_of_nonneg_right (sub_le_sub_right hbd.le 1) hlam_pos.le]
  filter_upwards [eventually_ge_atTop 16, hdense.eventually_ge_atTop (2 / (lam * η))] with
    n hn hmp_ge
  have hlog_pos := log_pos_of_ge_sixteen hn
  have hmgf := expectedDMax_le_log_add_mul_div (m n) (by omega : 1 ≤ n) (p n) hlam_pos
  have hlog_term : Real.log (n : ℝ) / lam ≤ (η / 2) * ((m n : ℝ) * (p n : ℝ)) :=
    (by field_simp [hlam_pos.ne', hη.ne'] : Real.log (n : ℝ) / lam =
      (η / 2) * ((2 / (lam * η)) * Real.log (n : ℝ))).trans_le
      (mul_le_mul_of_nonneg_left ((le_div_iff₀ hlog_pos).mp hmp_ge) (by positivity))
  have hmul := mul_le_mul_of_nonneg_left hexp_ratio
    (mul_nonneg (Nat.cast_nonneg (m n)) (unitInterval.nonneg (p n)))
  linarith [show (Real.log (n : ℝ) + (m n : ℝ) * (p n : ℝ) * (Real.exp lam - 1)) / lam =
    Real.log (n : ℝ) / lam + ((m n : ℝ) * (p n : ℝ)) * ((Real.exp lam - 1) / lam) by ring]

end MaximalInequality

/-! ### Section 3: Unconditional `w.h.p.` Concentration of `dMax` -/

section DMaxConcentrationWHP

/-- Quantitative unconditional `w.h.p.` upper-tail bound for `dMax` (`arXiv:2305.05565v1`,
Section 5): for every `m`, `p`, `δ` satisfying
`IsBernoulliHSRegime m p δ` (with no asymptotic convergence hypothesis on `m p / log n`),
there exists `C > 0` such that eventually `ℙ(C * expectedDMax (m n) n (p n) < dMax A) ≤ 1 / n`. -/
theorem exists_pos_eventually_measureReal_mul_expectedDMax_lt_le_inv {m : ℕ → ℕ}
    {p : ℕ → unitInterval} {δ : ℝ} (h : IsBernoulliHSRegime m p δ) :
    ∃ C > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (bernoulliMatrixMeasure (m n) n (p n)).real
          {A | C * expectedDMax (m n) n (p n) < (dMax A : ℝ)} ≤
        1 / (n : ℝ) := by
  refine ⟨250001, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 16, h.eventually_m_pos, h.eventually_p_pos,
    expectedDMax_ge_sparse_const h] with n hn hm_pos hp_pos hsparse_lb
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog_pos := log_pos_of_ge_sixteen hn
  have hmp_pos : 0 < (m n : ℝ) * (p n : ℝ) := mul_pos (Nat.cast_pos.mpr hm_pos) hp_pos
  let P := bernoulliMatrixMeasure (m n) n (p n)
  by_cases hmp_cmp : (m n : ℝ) * (p n : ℝ) ≤ Real.exp (-10) * Real.log (n : ℝ)
  · set b : ℝ := Real.log (n : ℝ) / ((m n : ℝ) * (p n : ℝ))
    set g : ℝ := Real.log (n : ℝ) / Real.log b
    set lam : ℝ := Real.log b
    have hb_ge_e10 : Real.exp 10 ≤ b := exp_ten_le_log_div hmp_pos hmp_cmp
    have hlam_pos : 0 < lam := by
      have := Real.log_le_log (Real.exp_pos 10) hb_ge_e10; rw [Real.log_exp] at this; linarith
    have hthresh : 3 * g ≤ (250001 : ℝ) * expectedDMax (m n) n (p n) := by
      have hg_nn : 0 ≤ g := div_nonneg hlog_pos.le hlam_pos.le
      have hlb : (1 / 128 : ℝ) * g ≤ expectedDMax (m n) n (p n) := hsparse_lb hmp_cmp
      linarith
    let S : Matrix (Fin (m n)) (Fin n) (Fin 2) → ℝ :=
      fun A ↦ ∑ j : Fin n, Real.exp (lam * (colDeg A j : ℝ))
    have hsub : {A : Matrix (Fin (m n)) (Fin n) (Fin 2) |
          (250001 : ℝ) * expectedDMax (m n) n (p n) < (dMax A : ℝ)} ⊆
        {A | Real.exp (3 * Real.log (n : ℝ)) ≤ S A} := fun A hA ↦ by
      have hmul := mul_le_mul_of_nonneg_left (hthresh.trans hA.le) hlam_pos.le
      rw [show lam * (3 * g) = 3 * Real.log (n : ℝ) by
        have hne : Real.log b ≠ 0 := hlam_pos.ne'; dsimp [lam, g]; field_simp [hne]] at hmul
      obtain ⟨j₀, hj₀⟩ := exists_colDeg_eq_dMax A hn1
      exact (Real.exp_le_exp.mpr hmul).trans ((by rw [hj₀] :
        Real.exp (lam * (dMax A : ℝ)) = Real.exp (lam * (colDeg A j₀ : ℝ))).le.trans
        (Finset.single_le_sum (f := fun j : Fin n ↦ Real.exp (lam * (colDeg A j : ℝ)))
          (fun j _ ↦ (Real.exp_pos _).le) (Finset.mem_univ j₀)))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := P) (f := S)
      (Filter.Eventually.of_forall fun A ↦ Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le)
      Integrable.of_finite (Real.exp (3 * Real.log (n : ℝ)))
    have hint_S : ∫ A, S A ∂P ≤ Real.exp (2 * Real.log (n : ℝ)) := by
      have hcol_mgf : ∀ j : Fin n, ∫ A, Real.exp (lam * (colDeg A j : ℝ)) ∂P ≤
          Real.exp (Real.log (n : ℝ)) := fun j ↦ by
        have hmgf := mgf_le_exp_of_hasLaw_map_cast_binomial
          (hasLaw_natCast_colDeg (m n) n (p n) j) lam
        change (∫ A, Real.exp (lam * (colDeg A j : ℝ)) ∂P) ≤ _ at hmgf
        exact hmgf.trans (Real.exp_le_exp.mpr (by
          rw [Real.exp_log ((Real.exp_pos 10).trans_le hb_ge_e10)]
          have hid : (p n : ℝ) * (m n : ℝ) * b = Real.log (n : ℝ) := by
            dsimp [b]; field_simp [hmp_pos.ne']
          nlinarith [hmp_pos]))
      calc ∫ A, S A ∂P = ∑ j : Fin n, ∫ A, Real.exp (lam * (colDeg A j : ℝ)) ∂P :=
            integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite
        _ ≤ ∑ _j : Fin n, Real.exp (Real.log (n : ℝ)) := Finset.sum_le_sum fun j _ ↦ hcol_mgf j
        _ = Real.exp (2 * Real.log (n : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul, two_mul, Real.exp_add, Real.exp_log hn_pos]
    rw [← le_div_iff₀' (Real.exp_pos _)] at hmarkov
    refine (measureReal_mono hsub (measure_ne_top P _)).trans (hmarkov.trans
      ((div_le_div_of_nonneg_right hint_S (Real.exp_pos _).le).trans_eq ?_))
    rw [← Real.exp_sub, show 2 * Real.log (n : ℝ) - 3 * Real.log (n : ℝ) = -Real.log (n : ℝ) by
      ring, Real.exp_neg, Real.exp_log hn_pos, one_div]
  · push Not at hmp_cmp
    have hsub : {A : Matrix (Fin (m n)) (Fin n) (Fin 2) |
          (250001 : ℝ) * expectedDMax (m n) n (p n) < (dMax A : ℝ)} ⊆
        ⋃ j ∈ (Finset.univ : Finset (Fin n)),
          {A | (1 + (250000 : ℝ)) * ((m n : ℝ) * (p n : ℝ)) ≤ (colDeg A j : ℝ)} := fun A hA ↦ by
      obtain ⟨j, hj⟩ := exists_colDeg_eq_dMax A hn1
      exact Set.mem_biUnion (Finset.mem_univ j) (by
        have := mul_le_expectedDMax (m n) hn1 (p n)
        simpa [hj] using show (1 + (250000 : ℝ)) * ((m n : ℝ) * (p n : ℝ)) ≤ (dMax A : ℝ) by
          linarith [show (250001 : ℝ) * expectedDMax (m n) n (p n) < (dMax A : ℝ) from hA])
    have hcoef_ge2 : (2 : ℝ) ≤ ((250000 : ℝ) ^ 2 / (2 + 250000)) * Real.exp (-10) := by
      have he10 : Real.exp 10 < 59049 := by
        rw [show (10 : ℝ) = (10 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact (pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9]) (Real.exp_pos 1).le
          (by norm_num) : (Real.exp 1) ^ 10 < (3 : ℝ) ^ 10).trans_eq (by norm_num)
      have hexp_m10 : (1 / 59049 : ℝ) ≤ Real.exp (-10) := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 10) he10.le
      exact (by norm_num : (2 : ℝ) ≤ ((250000 : ℝ) ^ 2 / (2 + 250000)) * (1 / 59049)).trans
        (mul_le_mul_of_nonneg_left hexp_m10 (by positivity))
    have hexp_le : -(250000 : ℝ) ^ 2 * ((m n : ℝ) * (p n : ℝ)) / (2 + 250000) ≤
        -2 * Real.log (n : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hmp_cmp.le
        (by positivity : 0 ≤ (250000 : ℝ) ^ 2 / (2 + 250000))
      have h2 := mul_le_mul_of_nonneg_right hcoef_ge2 hlog_pos.le
      rw [mul_assoc] at h2
      linarith [show -(250000 : ℝ) ^ 2 * ((m n : ℝ) * (p n : ℝ)) / (2 + 250000) =
        -((250000 : ℝ) ^ 2 / (2 + 250000) * ((m n : ℝ) * (p n : ℝ))) by ring]
    calc P.real {A | (250001 : ℝ) * expectedDMax (m n) n (p n) < (dMax A : ℝ)}
        ≤ P.real (⋃ j ∈ (Finset.univ : Finset (Fin n)),
            {A | (1 + (250000 : ℝ)) * ((m n : ℝ) * (p n : ℝ)) ≤ (colDeg A j : ℝ)}) :=
          measureReal_mono hsub (measure_ne_top P _)
      _ ≤ ∑ j ∈ (Finset.univ : Finset (Fin n)),
            P.real {A | (1 + (250000 : ℝ)) * ((m n : ℝ) * (p n : ℝ)) ≤ (colDeg A j : ℝ)} :=
          measureReal_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin n)), Real.exp (-2 * Real.log (n : ℝ)) :=
          Finset.sum_le_sum fun j _ ↦
            (measureReal_ge_one_add_mul_le_exp_div_two_add_of_hasLaw_binomial
              (hasLaw_colDeg (m n) n (p n) j) (by norm_num)).trans
              (Real.exp_le_exp.mpr hexp_le)
      _ = Real.exp (Real.log (n : ℝ)) * Real.exp (-2 * Real.log (n : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul, Real.exp_log hn_pos]
      _ = 1 / (n : ℝ) := by
          rw [← Real.exp_add, show Real.log (n : ℝ) + -2 * Real.log (n : ℝ) =
            -Real.log (n : ℝ) by ring, Real.exp_neg, Real.exp_log hn_pos, one_div]

/-- Unconditional `w.h.p.` upper bound `dMax A ≤ C * expectedDMax (m n) n (p n)`
(`arXiv:2305.05565v1`, Section 5) holding for every
`IsBernoulliHSRegime m p δ` without any regime-convergence assumption. -/
theorem exists_pos_holdsWHP_dMax_le_mul_expectedDMax {m : ℕ → ℕ} {p : ℕ → unitInterval}
    {δ : ℝ} (h : IsBernoulliHSRegime m p δ) :
    ∃ C > (0 : ℝ), HoldsWHP (fun n ↦ bernoulliMatrixMeasure (m n) n (p n))
      (fun n ↦ {A | (dMax A : ℝ) ≤ C * expectedDMax (m n) n (p n)}) := by
  obtain ⟨C, hC, hev⟩ := exists_pos_eventually_measureReal_mul_expectedDMax_lt_le_inv h
  refine ⟨C, hC, ?_⟩; rw [holdsWHP_def]; refine ⟨1, one_pos, ?_⟩
  filter_upwards [eventually_ge_atTop 1, hev] with n hn hfail
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [show {A : Matrix (Fin (m n)) (Fin n) (Fin 2) |
      (dMax A : ℝ) ≤ C * expectedDMax (m n) n (p n)} =
      ({A | C * expectedDMax (m n) n (p n) < (dMax A : ℝ)})ᶜ from
    by ext A; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt],
    probReal_compl_eq_one_sub MeasurableSet.of_discrete, Real.rpow_neg hn_pos.le, Real.rpow_one,
    ← one_div]; linarith

end DMaxConcentrationWHP

end Papers.arxiv_2305_05565
