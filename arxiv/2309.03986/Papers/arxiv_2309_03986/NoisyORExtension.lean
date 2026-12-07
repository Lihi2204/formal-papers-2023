module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Banghua Zhu, Ziao Wang, Nadim Ghaddar,
   Jiantao Jiao, Lele Wang, "Noisy Computing of the $\mathsf{OR}$ and $\mathsf{MAX}$ Functions",
   arXiv:2309.03986 (v1), https://arxiv.org/abs/2309.03986. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03986.Basic
public import Papers.arxiv_2309_03986.NoisyOR
public import Papers.arxiv_2309_03986.NoisyORAlgo
public import Papers.arxiv_2309_03986.NoisyORLower
public import Papers.arxiv_2309_03986.Subroutines

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Extension to Varying Crossover Probability $p$

This module formalizes Section 5 (varying crossover probability $p \to 1/2^-$ and $p \to 0^+$
across the three regimes $\frac{\log(1/\delta)}{\log(1/p)} = \omega(1)$, $o(1)$, and $\Theta(1)$)
for both the actual algorithm `noisyOrRescaledPolicy` and arbitrary unbounded randomized
sequential policies `RandSeqPolicy`, together with intended-domain witnesses, from Banghua Zhu,
Ziao Wang, Nadim Ghaddar, Jiantao Jiao, and Lele Wang, *"Noisy Computing of the $\mathsf{OR}$ and
$\mathsf{MAX}$ Functions"* (`arXiv:2309.03986v1`), under standard Lean axioms.

## Main declarations

- **KL Divergence Asymptotics (`p → 1/2⁻` and `p → 0⁺`)**:
  - `bscKL_sandwich_near_half`, `bscKL_ratio_near_half_tendsto_one`,
    `bscKL_le_log_one_div`, `bscKL_ratio_near_zero_tendsto_one`.
- **Stage 1 & `noisyOrRescaledPolicy` Varying-`p` Guarantees**:
  - `varyingP_stage1_ratio_le`, `varyingP_stage1_ratio_tendsto_one`,
    `noisyOrRescaledPolicy_varyingP_errorProb_and_queries`,
    `noisyOrRepairedExpectedQueriesBound_omega_ratio_tendsto_one`.
- **Regimes $p \to 1/2^-$ and $p \to 0^+$ with $\frac{\log(1/\delta)}{\log(1/p)} = \omega(1)$
  (lines 701–705)**:
  - `noisyOrRescaledPolicy_near_half_upper`, `noisyOr_near_half_lower_seq`,
    `noisyOrRescaledPolicy_small_p_omega_upper`, `noisyOr_small_p_omega_lower_seq`.
- **Regime $p \to 0^+$ with $\frac{\log(1/\delta)}{\log(1/p)} = o(1)$
  (lines 707–715)**:
  - `checkBitThreshold_eq_one_of_le`, `checkBitThreshold_eq_one_of_lt`,
    `checkBitExpectedQueries_eq_one_of_threshold_eq_one`,
    `varyingP_stage1_queries_eq_of_le`, `varyingP_stage1_small_p_ratio_tendsto_one`,
    `noisyOrRepairedExpectedQueriesBound_small_p_ratio_tendsto_one`,
    `noisyOrRescaledPolicy_small_p_o_one_upper`.
  - `QueryTree.one_sub_errorProb_le_expectedQueryCount`,
    `QueryTree.one_sub_two_mul_delta_le_expectedQueryCount`,
    `QueryTree.noisyOr_all_bits_queried_lower_bound`,
    `RandSeqPolicy.one_sub_two_mul_delta_le_ennrealExpectedQueryCount`,
    `RandSeqPolicy.one_sub_two_mul_delta_le_expectedQueryCount`,
    `noisyOr_all_bits_queried_lower_bound_ennreal_seq`,
    `noisyOr_all_bits_queried_lower_bound_seq`,
    `noisyOr_small_p_o_one_lower_seq`.
- **Regime $p \to 0^+$ with $\frac{\log(1/\delta)}{\log(1/p)} = \Theta(1)$
  (line 717)**:
  - `varyingP_theta_one_sandwich_ennreal_seq`, `varyingP_theta_one_sandwich_seq`,
    `noisyOr_small_p_theta_one_asymptotic_seq`.
- **Intended-Domain Non-Vacuity Witnesses**:
  - `exists_noisyOr_intended_domain_witness`,
    `exists_noisyOrExtension_intended_domain_witness`.

## Source correspondence

- `journal_paper.tex`:
  - Section 5 (lines 696–718).

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal unitInterval

namespace Papers.arxiv_2309_03986

/-! ### Section 5: Extension to Varying Crossover Probability $p$ -/

private lemma tendsto_log_one_div_atTop_ext {δ : ℕ → ℝ} (hδ0 : ∀ k, 0 < δ k)
    (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k ↦ Real.log (1 / δ k)) atTop atTop := by
  have hpos : Tendsto δ atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ hδ_lim
      (Eventually.of_forall fun k ↦ hδ0 k)
  have hinv : Tendsto (fun k ↦ (δ k)⁻¹) atTop atTop :=
    tendsto_inv_nhdsGT_zero.comp hpos
  have heq : (fun k ↦ Real.log (1 / δ k)) = fun k ↦ Real.log (δ k)⁻¹ := by
    ext k; rw [one_div]
  rw [heq]
  exact Real.tendsto_log_atTop.comp hinv

/-- **Section 5, Case 1 ($p \to 1/2^-$) and Case 2a ($p \to 0^+$ with
$\frac{\log(1/\delta)}{\log(1/p)} \to \infty$) Non-Asymptotic Stage 1 Ceiling Ratio Bound**
(lines 701–705 of `.tex`): for any $n \ge 1$, $\delta \in (0, 1/2)$, and $p \in (0, 1/2)$,
$$\frac{\frac{n}{1 - 2p}\left\lceil \frac{\log((1-\delta)/\delta)}{\log((1-p)/p)} \right\rceil}
       {\frac{n \log(1/\delta)}{D_{\mathsf{KL}}(p \| 1-p)}}
  \le 1 + \frac{\log((1-p)/p)}{\log(1/\delta)}
  \le 1 + \left(\frac{\log((1-\delta)/\delta)}{\log((1-p)/p)}\right)^{-1}.$$ -/
theorem varyingP_stage1_ratio_le {n : ℕ} (hn : 1 ≤ n) {δ p : ℝ}
    (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    ((n : ℝ) * (checkBitThreshold δ p : ℝ) / (1 - 2 * p)) /
        ((n : ℝ) * Real.log (1 / δ) / bscKL p) ≤
      1 + Real.log ((1 - p) / p) / Real.log (1 / δ) ∧
    1 + Real.log ((1 - p) / p) / Real.log (1 / δ) ≤
      1 + (Real.log ((1 - δ) / δ) / Real.log ((1 - p) / p))⁻¹ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h12 : 0 < 1 - 2 * p := by linarith
  have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
  have hlog_p : 0 < Real.log ((1 - p) / p) := Real.log_pos ((one_lt_div hp0).mpr (by linarith))
  have hrat_δ : 1 < (1 - δ) / δ := (one_lt_div hδ0).mpr (by linarith)
  have hlog_δ_rat : 0 < Real.log ((1 - δ) / δ) := Real.log_pos hrat_δ
  have hlog_δ : 0 < Real.log (1 / δ) := Real.log_pos ((one_lt_div hδ0).mpr (by linarith))
  have hlog_mono : Real.log ((1 - δ) / δ) ≤ Real.log (1 / δ) :=
    Real.log_le_log (zero_lt_one.trans hrat_δ) (div_le_div_of_nonneg_right (by linarith) hδ0.le)
  obtain ⟨_, _, _, _, hcb, _⟩ := checkBit_error_and_queries_bounds hδ0 hδ12 hp0 hp12
  have hden_pos : 0 < (n : ℝ) * Real.log (1 / δ) / bscKL p := by positivity
  refine ⟨?_, by rw [inv_div]; gcongr⟩
  have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcb hn_pos.le) hden_pos.le
  have hsim :
      ((n : ℝ) * (Real.log (1 / δ) / bscKL p + 1 / (1 - 2 * p))) /
          ((n : ℝ) * Real.log (1 / δ) / bscKL p) =
        1 + Real.log ((1 - p) / p) / Real.log (1 / δ) := by
    rw [bscKL_def]; field_simp [hn_pos.ne', h12.ne', hlog_p.ne', hlog_δ.ne']
  rwa [show (n : ℝ) * ((checkBitThreshold δ p : ℝ) / (1 - 2 * p)) =
    (n : ℝ) * (checkBitThreshold δ p : ℝ) / (1 - 2 * p) by ring, hsim] at hdiv

/-- **Section 5, Case 1 & Case 2a Asymptotic $(1 + o(1))$ Stage 1 Ratio**
(lines 701–705 of `.tex`): whenever $p_k, \delta_k \in (0, 1/2)$, $\delta_k \to 0$, and
$\frac{\log((1-\delta_k)/\delta_k)}{\log((1-p_k)/p_k)} \to \infty$ (covering both $p_k \to 1/2^-$
and $p_k \to 0^+$ with $\frac{\log(1/\delta_k)}{\log(1/p_k)} \to \infty$), the Stage 1 ceiling
query bound is $(1 + o(1)) \frac{n_k \log(1/\delta_k)}{D_{\mathsf{KL}}(p_k \| 1-p_k)}$. -/
theorem varyingP_stage1_ratio_tendsto_one {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn : ∀ k, 1 ≤ n k) (hδ0 : ∀ k, 0 < δ k) (hδ12 : ∀ k, δ k < 1 / 2)
    (hp0 : ∀ k, 0 < p k) (hp12 : ∀ k, p k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0))
    (hratio_top :
      Tendsto (fun k ↦ Real.log ((1 - δ k) / δ k) / Real.log ((1 - p k) / p k)) atTop atTop) :
    Tendsto
      (fun k ↦
        ((n k : ℝ) * (checkBitThreshold (δ k) (p k) : ℝ) / (1 - 2 * p k)) /
          ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)))
      atTop (nhds 1) := by
  have hlog_top := tendsto_log_one_div_atTop_ext hδ0 hδ_lim
  have hlow_lim : Tendsto (fun k ↦ 1 - Real.log 2 / Real.log (1 / δ k)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hlog_top)
  have hhigh_lim : Tendsto
      (fun k ↦ 1 + (Real.log ((1 - δ k) / δ k) / Real.log ((1 - p k) / p k))⁻¹)
      atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp hratio_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_
    (Eventually.of_forall fun k ↦ by
      obtain ⟨h1, h2⟩ := varyingP_stage1_ratio_le (hn k) (hδ0 k) (hδ12 k) (hp0 k) (hp12 k)
      exact h1.trans h2)
  filter_upwards [hlog_top.eventually_gt_atTop 0] with k hlog_pos
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr (hn k)
  have h12 : 0 < 1 - 2 * p k := by linarith [hp12 k]
  have hkl_pos : 0 < bscKL (p k) := bscKL_pos (hp0 k) (hp12 k)
  have hδk0 : 0 < δ k := hδ0 k
  have hK_ge : Real.log ((1 - δ k) / δ k) / Real.log ((1 - p k) / p k) ≤
      (checkBitThreshold (δ k) (p k) : ℝ) := by rw [checkBitThreshold_def]; exact Nat.le_ceil _
  have hhalf_le : 1 / (2 * δ k) ≤ (1 - δ k) / δ k := by
    rw [div_le_div_iff₀ (by positivity) hδk0]; nlinarith [hδk0, hδ12 k]
  have hlog_half : Real.log (1 / δ k) - Real.log 2 ≤ Real.log ((1 - δ k) / δ k) := by
    have h1 := Real.log_le_log (by positivity) hhalf_le
    rwa [show 1 / (2 * δ k) = (1 / δ k) / 2 by ring,
      Real.log_div (one_div_pos.mpr hδk0).ne' (by norm_num)] at h1
  have h1 : (Real.log (1 / δ k) - Real.log 2) / bscKL (p k) ≤
      (checkBitThreshold (δ k) (p k) : ℝ) / (1 - 2 * p k) := by
    calc (Real.log (1 / δ k) - Real.log 2) / bscKL (p k)
      _ ≤ Real.log ((1 - δ k) / δ k) / bscKL (p k) :=
        div_le_div_of_nonneg_right hlog_half hkl_pos.le
      _ = (Real.log ((1 - δ k) / δ k) / Real.log ((1 - p k) / p k)) / (1 - 2 * p k) := by
          rw [bscKL_def, div_div, mul_comm (1 - 2 * p k)]
      _ ≤ (checkBitThreshold (δ k) (p k) : ℝ) / (1 - 2 * p k) :=
          div_le_div_of_nonneg_right hK_ge h12.le
  have hnum_ge : (n k : ℝ) * ((Real.log (1 / δ k) - Real.log 2) / bscKL (p k)) ≤
      (n k : ℝ) * (checkBitThreshold (δ k) (p k) : ℝ) / (1 - 2 * p k) := by
    have hmul := mul_le_mul_of_nonneg_left h1 hn_pos.le; linarith [show (n k : ℝ) *
      ((checkBitThreshold (δ k) (p k) : ℝ) / (1 - 2 * p k)) =
      (n k : ℝ) * (checkBitThreshold (δ k) (p k) : ℝ) / (1 - 2 * p k) by ring]
  have hdiv := div_le_div_of_nonneg_right hnum_ge
    (by positivity : 0 ≤ (n k : ℝ) * Real.log (1 / δ k) / bscKL (p k))
  rwa [show ((n k : ℝ) * ((Real.log (1 / δ k) - Real.log 2) / bscKL (p k))) /
      ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) = 1 - Real.log 2 / Real.log (1 / δ k) by
    field_simp [hn_pos.ne', hkl_pos.ne', hlog_pos.ne']] at hdiv

/-- **Section 5, Case 2b (equation (709) of `.tex`)**:
whenever $0 < p \le \delta < 1/2$, we have
$0 < \frac{\log((1-\delta)/\delta)}{\log((1-p)/p)} \le 1$, so the stopping threshold
`checkBitThreshold δ p` equals $1$ (a single query suffices in the noiseless limit
$p \ll \delta$). -/
theorem checkBitThreshold_eq_one_of_le {δ p : ℝ}
    (hp0 : 0 < p) (hpδ : p ≤ δ) (hδ12 : δ < 1 / 2) :
    checkBitThreshold δ p = 1 := by
  rw [checkBitThreshold_def]
  have hδ0 : 0 < δ := hp0.trans_le hpδ
  have hrat_δ : 1 < (1 - δ) / δ := (one_lt_div hδ0).mpr (by linarith)
  have hlog_δ : 0 < Real.log ((1 - δ) / δ) := Real.log_pos hrat_δ
  have hlog_p : 0 < Real.log ((1 - p) / p) := Real.log_pos ((one_lt_div hp0).mpr (by linarith))
  have hlog_le : Real.log ((1 - δ) / δ) ≤ Real.log ((1 - p) / p) :=
    Real.log_le_log (zero_lt_one.trans hrat_δ) (by rw [div_le_div_iff₀ hδ0 hp0]; linarith)
  exact le_antisymm (Nat.ceil_le.mpr (by exact_mod_cast (div_le_one hlog_p).mpr hlog_le))
    (Nat.ceil_pos.mpr (div_pos hlog_δ hlog_p))

/-- Strict-inequality specialization of `checkBitThreshold_eq_one_of_le`: whenever
$0 < p < \delta < 1/2$, `checkBitThreshold δ p = 1`. -/
theorem checkBitThreshold_eq_one_of_lt {δ p : ℝ}
    (hp0 : 0 < p) (hpδ : p < δ) (hδ12 : δ < 1 / 2) :
    checkBitThreshold δ p = 1 :=
  checkBitThreshold_eq_one_of_le hp0 hpδ.le hδ12

/-- **Equation (709) of Section 5**: whenever $0 < p \le \delta < 1/2$, the Stage 1 expected query
upper bound $\frac{n}{1 - 2p}\left\lceil \frac{\log((1-\delta)/\delta)}{\log((1-p)/p)} \right\rceil$
simplifies identically to $\frac{n}{1 - 2p}$. -/
theorem varyingP_stage1_queries_eq_of_le (n : ℕ) {δ p : ℝ}
    (hp0 : 0 < p) (hpδ : p ≤ δ) (hδ12 : δ < 1 / 2) :
    (n : ℝ) * (checkBitThreshold δ p : ℝ) / (1 - 2 * p) = (n : ℝ) / (1 - 2 * p) ∧
    (n : ℝ) * checkBitExpectedQueries δ p ≤ (n : ℝ) / (1 - 2 * p) := by
  have h1 := checkBitThreshold_eq_one_of_le hp0 hpδ hδ12
  obtain ⟨_, _, _, hcb, _⟩ :=
    checkBit_error_and_queries_bounds (hp0.trans_le hpδ) hδ12 hp0 (hpδ.trans_lt hδ12)
  have heq : (n : ℝ) * (checkBitThreshold δ p : ℝ) / (1 - 2 * p) = (n : ℝ) / (1 - 2 * p) := by
    rw [h1, Nat.cast_one, mul_one]
  refine ⟨heq, ?_⟩
  have hmul := mul_le_mul_of_nonneg_left hcb (Nat.cast_nonneg n)
  linarith [show (n : ℝ) * ((checkBitThreshold δ p : ℝ) / (1 - 2 * p)) =
    (n : ℝ) * (checkBitThreshold δ p : ℝ) / (1 - 2 * p) by ring]

/-- **Equation (709) $(1 + o(1))n$ Asymptotic Limit for $p_k \to 0^+$ with $p_k \le \delta_k$**:
whenever $0 < p_k \le \delta_k < 1/2$, $n_k \ge 1$, and $p_k \to 0$,
$$\lim_{k \to \infty}
  \frac{(n_k : \mathbb{R}) * (\mathrm{checkBitThreshold}(\delta_k, p_k) : \mathbb{R}) /
          (1 - 2 p_k)}
       {(n_k : \mathbb{R})} = 1.$$ -/
theorem varyingP_stage1_small_p_ratio_tendsto_one {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn : ∀ k, 1 ≤ n k) (hp0 : ∀ k, 0 < p k) (hpδ : ∀ k, p k ≤ δ k)
    (hδ12 : ∀ k, δ k < 1 / 2) (hp_lim : Tendsto p atTop (nhds 0)) :
    Tendsto
      (fun k ↦
        ((n k : ℝ) * (checkBitThreshold (δ k) (p k) : ℝ) / (1 - 2 * p k)) / (n k : ℝ))
      atTop (nhds 1) := by
  have hden : Tendsto (fun k ↦ 1 - 2 * p k) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hp_lim.const_mul 2)
  have hinv : Tendsto (fun k ↦ (1 - 2 * p k)⁻¹) atTop (nhds 1) := by
    simpa using hden.inv₀ one_ne_zero
  refine hinv.congr' (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hn k; omega)
  rw [(varyingP_stage1_queries_eq_of_le (n k) (hp0 k) (hpδ k) (hδ12 k)).left]
  field_simp [hn_ne]

private lemma orQueryEnv_mem_Icc_ext {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (x : Fin n → Bool) (i : Fin n) : orQueryEnv p x i ∈ Set.Icc 0 1 := by
  rw [orQueryEnv_def]; exact bscBitParam_mem_Icc hp0 hp1 _

/-- **Per-coordinate single-query lower bound for `QueryTree`** (Section 5, line 707 of `.tex`):
for any $p \in [0, 1]$ and any `T : QueryTree (Fin n) Bool`, on every coordinate $j \in [n]$,
$$1 - \left(\mathbb{P}_{\mathbf{x}_0}^T(\hat{\mu} \neq \mathsf{OR}(\mathbf{x}_0)) +
    \mathbb{P}_{\mathbf{x}_j}^T(\hat{\mu} \neq \mathsf{OR}(\mathbf{x}_j))\right)
  \le \mathbb{E}_{\mathbf{x}_0}^T[M_j].$$ -/
theorem QueryTree.one_sub_errorProb_le_expectedQueryCount {n : ℕ}
    (T : QueryTree (Fin n) Bool) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin n) :
    1 - (T.errorProb (orQueryEnv p (orZeroVec n)) (noisyOrFun (orZeroVec n)) +
          T.errorProb (orQueryEnv p (orUnitVec j)) (noisyOrFun (orUnitVec j))) ≤
      T.expectedQueryCount (orQueryEnv p (orZeroVec n)) j := by
  have h_other : ∀ i : Fin n, i ≠ j →
      orQueryEnv p (orZeroVec n) i = orQueryEnv p (orUnitVec j) i := fun i hij ↦ by
    simp [orZeroVec_apply, orUnitVec_apply, hij]
  have hlecam := (T.leCam_two_point_errorProb (orQueryEnv_mem_Icc_ext hp0 hp1 (orZeroVec n))
    (orQueryEnv_mem_Icc_ext hp0 hp1 (orUnitVec j)) (noisyOrFun_orZeroVec_ne_orUnitVec j)).left
  have htv := T.transcriptTV_le_expectedQueryCount (orQueryEnv_mem_Icc_ext hp0 hp1 (orZeroVec n))
    (orQueryEnv_mem_Icc_ext hp0 hp1 (orUnitVec j)) h_other
  linarith

/-- If `T : QueryTree (Fin n) Bool` achieves error probability at most $\delta$ on both
$\mathbf{x}_0$ and $\mathbf{x}_j$, then coordinate $j$ must be queried at least $1 - 2\delta$ times
in expectation under $\mathbf{x}_0$. -/
theorem QueryTree.one_sub_two_mul_delta_le_expectedQueryCount {n : ℕ}
    (T : QueryTree (Fin n) Bool) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin n)
    (h0 : T.errorProb (orQueryEnv p (orZeroVec n)) (noisyOrFun (orZeroVec n)) ≤ δ)
    (hj : T.errorProb (orQueryEnv p (orUnitVec j)) (noisyOrFun (orUnitVec j)) ≤ δ) :
    1 - 2 * δ ≤ T.expectedQueryCount (orQueryEnv p (orZeroVec n)) j := by
  linarith [T.one_sub_errorProb_le_expectedQueryCount hp0 hp1 j]

/-- **Section 5 Converse Lower Bound for `QueryTree`** (line 707 of `.tex`):
for any $p \in [0, 1]$ and any `T : QueryTree (Fin n) Bool` with worst-case error probability at
most $\delta$, every coordinate $j \in [n]$ satisfies $\mathbb{E}_{\mathbf{x}_0}^T[M_j] \ge
1 - 2\delta$ and $\mathbb{E}_{\mathbf{x}_0}^T[M] \ge (1 - 2\delta)n$. -/
theorem QueryTree.noisyOr_all_bits_queried_lower_bound {n : ℕ}
    (T : QueryTree (Fin n) Bool) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (herr : ∀ x : Fin n → Bool, T.errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ) :
    (∀ j : Fin n, 1 - 2 * δ ≤ T.expectedQueryCount (orQueryEnv p (orZeroVec n)) j) ∧
    (1 - 2 * δ) * (n : ℝ) ≤ T.expectedTotalQueries (orQueryEnv p (orZeroVec n)) := by
  have hcoord : ∀ j : Fin n, 1 - 2 * δ ≤ T.expectedQueryCount (orQueryEnv p (orZeroVec n)) j :=
    fun j ↦ T.one_sub_two_mul_delta_le_expectedQueryCount hp0 hp1 j
      (herr (orZeroVec n)) (herr (orUnitVec j))
  refine ⟨hcoord, ?_⟩
  rw [← T.sum_expectedQueryCount_eq_expectedTotalQueries (orQueryEnv p (orZeroVec n))]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ ↦ hcoord j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm] at hsum

/-- **Per-coordinate single-query `ℝ≥0∞` lower bound for `RandSeqPolicy`**
(Section 5, line 707 of `.tex`): for any $p \in [0, 1]$ and any unbounded randomized sequential
policy `pol : RandSeqPolicy Ω (Fin n) Bool` achieving error probability at most $\delta$ on
$\mathbf{x}_0$ and $\mathbf{x}_j$,
$$\mathrm{ENNReal.ofReal}(1 - 2\delta) \le
  \mathrm{pol}.\mathrm{ennrealExpectedQueryCount}\ (\mathrm{orQueryEnv}\ p\ \mathbf{x}_0)\ j.$$ -/
theorem RandSeqPolicy.one_sub_two_mul_delta_le_ennrealExpectedQueryCount
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (pol : RandSeqPolicy Ω (Fin n) Bool) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin n)
    (h0 : pol.errorProb (orQueryEnv p (orZeroVec n)) (noisyOrFun (orZeroVec n)) ≤ δ)
    (hj : pol.errorProb (orQueryEnv p (orUnitVec j)) (noisyOrFun (orUnitVec j)) ≤ δ) :
    ENNReal.ofReal (1 - 2 * δ) ≤
      pol.ennrealExpectedQueryCount (orQueryEnv p (orZeroVec n)) j := by
  have h_other : ∀ i : Fin n, i ≠ j →
      orQueryEnv p (orZeroVec n) i = orQueryEnv p (orUnitVec j) i := fun i hij ↦ by
    simp [orZeroVec_apply, orUnitVec_apply, hij]
  have htv := pol.one_sub_errorProb_le_ennrealExpectedQueryCount
    (orQueryEnv_mem_Icc_ext hp0 hp1 (orZeroVec n)) (orQueryEnv_mem_Icc_ext hp0 hp1 (orUnitVec j))
    h_other (noisyOrFun_orZeroVec_ne_orUnitVec j)
  exact (ENNReal.ofReal_le_ofReal (by linarith)).trans htv

/-- **Per-coordinate single-query real-valued lower bound for `RandSeqPolicy`**
(Section 5, line 707 of `.tex`): when `pol.ennrealExpectedQueryCount (orQueryEnv p x₀) j ≠ ⊤`,
coordinate $j$ is queried at least $1 - 2\delta$ times in expectation under $\mathbf{x}_0$. -/
theorem RandSeqPolicy.one_sub_two_mul_delta_le_expectedQueryCount
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (pol : RandSeqPolicy Ω (Fin n) Bool) {p δ : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin n)
    (h0 : pol.errorProb (orQueryEnv p (orZeroVec n)) (noisyOrFun (orZeroVec n)) ≤ δ)
    (hj : pol.errorProb (orQueryEnv p (orUnitVec j)) (noisyOrFun (orUnitVec j)) ≤ δ)
    (hfin : pol.ennrealExpectedQueryCount (orQueryEnv p (orZeroVec n)) j ≠ ⊤) :
    1 - 2 * δ ≤ pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) j := by
  rw [RandSeqPolicy.expectedQueryCount_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    (pol.one_sub_two_mul_delta_le_ennrealExpectedQueryCount hp0 hp1 j h0 hj)

/-- **Section 5 `ℝ≥0∞` Converse Lower Bound for Unbounded `RandSeqPolicy`** (line 707 of `.tex`,
"each of the $n$ bits must be queried at least once to achieve any error probability
$\delta < 1/2$"): for any $p \in [0, 1]$ and any unbounded randomized policy `pol` with worst-case
error probability at most $\delta$, every coordinate $j \in [n]$ satisfies
$\mathbb{E}_{\mathbf{x}_0}^{\mathrm{pol}}[M_j] \ge 1 - 2\delta$ and
$\mathbb{E}_{\mathbf{x}_0}^{\mathrm{pol}}[M] \ge (1 - 2\delta)n$ in `ℝ≥0∞`. -/
theorem noisyOr_all_bits_queried_lower_bound_ennreal_seq
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (pol : RandSeqPolicy Ω (Fin n) Bool) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (herr : ∀ x : Fin n → Bool, pol.errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ) :
    (∀ j : Fin n,
      ENNReal.ofReal (1 - 2 * δ) ≤
        pol.ennrealExpectedQueryCount (orQueryEnv p (orZeroVec n)) j) ∧
    ENNReal.ofReal ((1 - 2 * δ) * (n : ℝ)) ≤
      pol.ennrealExpectedTotalQueries (orQueryEnv p (orZeroVec n)) := by
  have hcoord : ∀ j : Fin n,
      ENNReal.ofReal (1 - 2 * δ) ≤
        pol.ennrealExpectedQueryCount (orQueryEnv p (orZeroVec n)) j :=
    fun j ↦ pol.one_sub_two_mul_delta_le_ennrealExpectedQueryCount hp0 hp1 j
      (herr (orZeroVec n)) (herr (orUnitVec j))
  refine ⟨hcoord, ?_⟩
  rw [← pol.sum_ennrealExpectedQueryCount_eq_ennrealExpectedTotalQueries
    (orQueryEnv_mem_Icc_ext hp0 hp1 (orZeroVec n))]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ hcoord j
  have hlhs :
      ENNReal.ofReal ((1 - 2 * δ) * (n : ℝ)) = ∑ _j : Fin n, ENNReal.ofReal (1 - 2 * δ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ENNReal.ofReal_mul' (Nat.cast_nonneg n), ENNReal.ofReal_natCast, mul_comm]
  exact hlhs.symm ▸ hsum

/-- **Section 5 Real-Valued Converse Lower Bound for Unbounded `RandSeqPolicy`**
(line 707 of `.tex`): when `pol.ennrealExpectedTotalQueries (orQueryEnv p x₀) ≠ ⊤`, every
coordinate satisfies `1 - 2 * δ ≤ pol.expectedQueryCount ... j` and
`(1 - 2 * δ) * n ≤ pol.expectedTotalQueries ...`. -/
theorem noisyOr_all_bits_queried_lower_bound_seq
    {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (pol : RandSeqPolicy Ω (Fin n) Bool) {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (herr : ∀ x : Fin n → Bool, pol.errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ)
    (hfin : pol.ennrealExpectedTotalQueries (orQueryEnv p (orZeroVec n)) ≠ ⊤) :
    (∀ j : Fin n, 1 - 2 * δ ≤ pol.expectedQueryCount (orQueryEnv p (orZeroVec n)) j) ∧
    (1 - 2 * δ) * (n : ℝ) ≤ pol.expectedTotalQueries (orQueryEnv p (orZeroVec n)) := by
  obtain ⟨hcoord_e, htot_e⟩ := noisyOr_all_bits_queried_lower_bound_ennreal_seq pol hp0 hp1 herr
  have hq_fin : ∀ j : Fin n,
      pol.ennrealExpectedQueryCount (orQueryEnv p (orZeroVec n)) j ≠ ⊤ := fun j htop ↦ by
    have hle :
        pol.ennrealExpectedQueryCount (orQueryEnv p (orZeroVec n)) j ≤
          pol.ennrealExpectedTotalQueries (orQueryEnv p (orZeroVec n)) := by
      rw [← pol.sum_ennrealExpectedQueryCount_eq_ennrealExpectedTotalQueries
        (orQueryEnv_mem_Icc_ext hp0 hp1 (orZeroVec n))]
      exact Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ j)
    rw [htop, top_le_iff] at hle; exact hfin hle
  refine ⟨fun j ↦ ?_, ?_⟩
  · rw [RandSeqPolicy.expectedQueryCount_def]
    exact (ENNReal.ofReal_le_iff_le_toReal (hq_fin j)).mp (hcoord_e j)
  · rw [RandSeqPolicy.expectedTotalQueries_def]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp htot_e

/-- **Section 5, Case 2c Two-Sided `ℝ≥0∞` Sandwich Bound for Unbounded `RandSeqPolicy` and
Actual `noisyOrRescaledPolicy`** (line 717 of `.tex`): for any $n \ge 1$, $p \in (0, 1/2)$, and
$\delta \in (0, 1/2)$, any unbounded randomized policy `pol` with worst-case error $\le \delta$
satisfies
$$\mathrm{ENNReal.ofReal}\left(\max\left((1 - 2\delta)n, \,
    \frac{n \log(1 / (4\delta))}{D_{\mathsf{KL}}(p \| 1-p)}\right)\right)
  \le \mathrm{pol}.\mathrm{ennrealExpectedTotalQueries}\ (\mathrm{orQueryEnv}\ p\ \mathbf{x}_0),$$
while `noisyOrRescaledPolicy n δ p` makes finite expected queries bounded by
`noisyOrRepairedExpectedQueriesBound n (δ / 2) p`. -/
theorem varyingP_theta_one_sandwich_ennreal_seq {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (pol : RandSeqPolicy Ω (Fin n) Bool) {p δ : ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (herr : ∀ x : Fin n → Bool, pol.errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ) :
    ENNReal.ofReal
        (max ((1 - 2 * δ) * (n : ℝ)) ((n : ℝ) * Real.log (1 / (4 * δ)) / bscKL p)) ≤
      pol.ennrealExpectedTotalQueries (orQueryEnv p (orZeroVec n)) ∧
    (∀ x : Fin n → Bool,
      (noisyOrRescaledPolicy n δ p).ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ ∧
      (noisyOrRescaledPolicy n δ p).expectedTotalQueries (orQueryEnv p x) ≤
        noisyOrRepairedExpectedQueriesBound n (δ / 2) p) := by
  have hlow1 :=
    (noisyOr_all_bits_queried_lower_bound_ennreal_seq pol hp0.le (by linarith) herr).right
  have hlow2 := noisyOr_ennreal_query_complexity_lower_bound_seq pol hp0 hp12 hδ0 herr
  refine ⟨?_, fun x ↦ ?_⟩
  · by_cases hle : (1 - 2 * δ) * (n : ℝ) ≤ (n : ℝ) * Real.log (1 / (4 * δ)) / bscKL p
    · rwa [max_eq_right hle]
    · push Not at hle; rwa [max_eq_left hle.le]
  · rw [noisyOrRescaledPolicy_def, RandSeqPolicy.deterministic_ennrealExpectedTotalQueries,
      RandSeqPolicy.deterministic_expectedTotalQueries]
    exact noisyOrRescaledSeq_expectedTotalQueries_le n hδ0 hδ12 hp0 hp12 x

/-- **Section 5, Case 2c Two-Sided Real-Valued Sandwich Bound for Unbounded `RandSeqPolicy` and
Actual `noisyOrRescaledPolicy`** (line 717 of `.tex`). -/
theorem varyingP_theta_one_sandwich_seq {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} [NeZero n] (pol : RandSeqPolicy Ω (Fin n) Bool) {p δ m : ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (hδ0 : 0 < δ) (hδ12 : δ < 1 / 2)
    (herr : ∀ x : Fin n → Bool, pol.errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ)
    (hfin : pol.ennrealExpectedTotalQueries (orQueryEnv p (orZeroVec n)) ≠ ⊤)
    (hm : pol.expectedTotalQueries (orQueryEnv p (orZeroVec n)) ≤ m) :
    max ((1 - 2 * δ) * (n : ℝ)) ((n : ℝ) * Real.log (1 / (4 * δ)) / bscKL p) ≤ m ∧
    (∀ x : Fin n → Bool,
      (noisyOrRescaledPolicy n δ p).expectedTotalQueries (orQueryEnv p x) ≤
        noisyOrRepairedExpectedQueriesBound n (δ / 2) p) := by
  obtain ⟨h_lb, h_ub⟩ := varyingP_theta_one_sandwich_ennreal_seq pol hp0 hp12 hδ0 hδ12 herr
  have hlow : max ((1 - 2 * δ) * (n : ℝ)) ((n : ℝ) * Real.log (1 / (4 * δ)) / bscKL p) ≤
      pol.expectedTotalQueries (orQueryEnv p (orZeroVec n)) := by
    rw [RandSeqPolicy.expectedTotalQueries_def]
    exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp h_lb
  exact ⟨hlow.trans hm, fun x ↦ (h_ub x).right⟩

/-! ### KL Divergence Asymptotics (`p → 1/2⁻` and `p → 0⁺`) and Stage 2 Scaling Helpers -/

private lemma log_le_two_mul_sqrt_ext {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 2 * √x := by
  have hlog_sq : Real.log x = 2 * Real.log (√x) := by
    conv_lhs => rw [← Real.sq_sqrt hx.le]
    rw [Real.log_pow]; ring
  linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)]

private lemma tendsto_log_nat_div_zero_ext {n : ℕ → ℕ}
    (hn_lim : Tendsto n atTop atTop) :
    Tendsto (fun k ↦ Real.log (n k : ℝ) / (n k : ℝ)) atTop (nhds 0) := by
  have hsqrt_inv : Tendsto (fun k ↦ 2 / √(n k : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hn_lim))
  refine squeeze_zero' ((hn_lim.eventually_ge_atTop 1).mono fun k hk ↦
    div_nonneg (Real.log_nonneg (by exact_mod_cast hk)) (by positivity)) ?_ hsqrt_inv
  filter_upwards [hn_lim.eventually_ge_atTop 1] with k hk
  have hk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hk
  have hdiv := div_le_div_of_nonneg_right (log_le_two_mul_sqrt_ext hk_pos) hk_pos.le
  rwa [show 2 * √(n k : ℝ) / (n k : ℝ) = 2 / √(n k : ℝ) by
    calc 2 * √(n k : ℝ) / (n k : ℝ) = 2 * √(n k : ℝ) / (√(n k : ℝ) * √(n k : ℝ)) := by
          rw [Real.mul_self_sqrt hk_pos.le]
      _ = 2 / √(n k : ℝ) := by field_simp [(Real.sqrt_pos.mpr hk_pos).ne']] at hdiv

private lemma tendsto_mul_log_one_div_zero_ext {δ : ℕ → ℝ}
    (hδ0 : ∀ k, 0 < δ k) (hδ1 : ∀ k, δ k < 1) (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k ↦ δ k * Real.log (1 / δ k)) atTop (nhds 0) := by
  have hsqrt : Tendsto (fun k ↦ 2 * √(δ k)) atTop (nhds 0) := by
    simpa using ((Real.continuous_sqrt.tendsto 0).comp hδ_lim).const_mul 2
  refine squeeze_zero (fun k ↦ mul_nonneg (hδ0 k).le
    (Real.log_nonneg ((one_le_div (hδ0 k)).mpr (hδ1 k).le))) (fun k ↦ ?_) hsqrt
  have hmul := mul_le_mul_of_nonneg_left (log_le_two_mul_sqrt_ext (one_div_pos.mpr (hδ0 k)))
    (hδ0 k).le
  rwa [show δ k * (2 * √(1 / δ k)) = 2 * √(δ k) by
    rw [Real.sqrt_div zero_le_one (δ k), Real.sqrt_one]
    have hsq_ne : √(δ k) ≠ 0 := (Real.sqrt_pos.mpr (hδ0 k)).ne'
    calc δ k * (2 * (1 / √(δ k))) = (√(δ k)) ^ 2 * (2 * (1 / √(δ k))) := by
          rw [Real.sq_sqrt (hδ0 k).le]
      _ = 2 * √(δ k) := by field_simp [hsq_ne]] at hmul

private lemma tendsto_noisyOrStage1Cutoff_div_zero_ext {n : ℕ → ℕ} {δ : ℕ → ℝ}
    (hn_lim : Tendsto n atTop atTop) (hδ0 : ∀ k, 0 < δ k) (hδ1 : ∀ k, δ k < 1)
    (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k ↦ noisyOrStage1Cutoff (n k) (δ k) / (n k : ℝ)) atTop (nhds 0) := by
  have hmax := (tendsto_log_nat_div_zero_ext hn_lim).max
    (tendsto_mul_log_one_div_zero_ext hδ0 hδ1 hδ_lim)
  rw [max_self] at hmax
  refine hmax.congr' ((hn_lim.eventually_ge_atTop 1).mono fun k hk ↦ ?_)
  have hk_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hk
  dsimp only
  rw [noisyOrStage1Cutoff_def, div_eq_mul_inv (max _ _),
    max_mul_of_nonneg _ _ (inv_nonneg.mpr hk_pos.le)]
  congr 1; field_simp [hk_pos.ne']

/-- **Non-asymptotic KL sandwich near $p = 1/2$**: for every $p \in (0, 1/2)$,
$$2(1 - 2p)^2 \le D_{\mathsf{KL}}(p \| 1-p) \le \frac{1 + 2p}{4p} \cdot 2(1 - 2p)^2.$$ -/
theorem bscKL_sandwich_near_half {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    2 * (1 - 2 * p) ^ 2 ≤ bscKL p ∧
    bscKL p ≤ ((1 + 2 * p) / (4 * p)) * (2 * (1 - 2 * p) ^ 2) := by
  have hp1 : p < 1 := by linarith
  have h1p0 : 0 < 1 - p := by linarith
  have h12 : 0 < 1 - 2 * p := by linarith
  refine ⟨?_, ?_⟩
  · let pui : unitInterval := ⟨p, hp0.le, hp1.le⟩
    let qui : unitInterval := ⟨1 - p, h1p0.le, by linarith⟩
    have hkl := InformationTheory.ofReal_two_mul_sq_sub_le_binaryKL pui qui
    have hrhs :
        (pui : ℝ) * Real.log ((pui : ℝ) / (qui : ℝ)) +
          (1 - (pui : ℝ)) * Real.log ((1 - (pui : ℝ)) / (1 - (qui : ℝ))) = bscKL p := by
      rw [bscKL_eq_binaryKLDiv hp0 hp1, InformationTheory.binaryKLDiv_def]
    rw [InformationTheory.binaryKL_of_pos_of_lt_one pui h1p0 (by dsimp only [qui]; linarith),
      hrhs] at hkl
    have hlhs : 2 * ((pui : ℝ) - (qui : ℝ)) ^ 2 = 2 * (1 - 2 * p) ^ 2 := by
      dsimp only [pui, qui]; ring
    rw [hlhs] at hkl
    exact (ENNReal.ofReal_le_ofReal_iff (bscKL_pos hp0 hp12).le).mp hkl
  · set u : ℝ := 1 - 2 * p
    have h1u_pos : 0 < 1 + u := by dsimp only [u]; linarith
    have h1sub_pos : 0 < 1 - u := by dsimp only [u]; linarith
    have hlog_eq : Real.log ((1 - p) / p) = Real.log (1 + u) + Real.log (1 / (1 - u)) := by
      rw [show (1 - p) / p = (1 + u) * (1 / (1 - u)) by dsimp only [u]; field_simp [hp0.ne']; ring,
        Real.log_mul h1u_pos.ne' (one_div_pos.mpr h1sub_pos).ne']
    have hlog1 : Real.log (1 + u) ≤ u := by linarith [Real.log_le_sub_one_of_pos h1u_pos]
    have hlog2 : Real.log (1 / (1 - u)) ≤ u / (1 - u) :=
      (Real.log_le_sub_one_of_pos (one_div_pos.mpr h1sub_pos)).trans_eq
        (by field_simp [h1sub_pos.ne']; ring)
    have hlog_le : Real.log ((1 - p) / p) ≤ u * (1 + 2 * p) / (2 * p) :=
      hlog_eq.symm ▸ (add_le_add hlog1 hlog2).trans_eq
        (by dsimp only [u]; field_simp [hp0.ne']; ring)
    have hmul := mul_le_mul_of_nonneg_left hlog_le h12.le
    rw [← bscKL_def] at hmul
    refine hmul.trans_eq ?_; dsimp only [u]; field_simp [hp0.ne']; ring

/-- **KL divergence equivalence as $p_k \to 1/2^-$** (Section 5, line 701):
$D_{\mathsf{KL}}(p_k \| 1 - p_k) \sim 2(1 - 2 p_k)^2 = 8(1/2 - p_k)^2$. -/
theorem bscKL_ratio_near_half_tendsto_one {p : ℕ → ℝ}
    (hp0 : ∀ k, 0 < p k) (hp12 : ∀ k, p k < 1 / 2)
    (hp_lim : Tendsto p atTop (nhds (1 / 2))) :
    Tendsto (fun k ↦ bscKL (p k) / (2 * (1 - 2 * p k) ^ 2)) atTop (nhds 1) ∧
    Tendsto (fun k ↦ bscKL (p k) / (8 * (1 / 2 - p k) ^ 2)) atTop (nhds 1) := by
  have hhigh_lim : Tendsto (fun k ↦ (1 + 2 * p k) / (4 * p k)) atTop (nhds 1) := by
    have hq := ((tendsto_const_nhds (x := (1 : ℝ))).add (hp_lim.const_mul 2)).div
      (hp_lim.const_mul 4) (by norm_num)
    rwa [show ((1 : ℝ) + 2 * (1 / 2)) / (4 * (1 / 2)) = 1 by norm_num] at hq
  have hmain : Tendsto (fun k ↦ bscKL (p k) / (2 * (1 - 2 * p k) ^ 2)) atTop (nhds 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhigh_lim
      (Eventually.of_forall fun k ↦ ?_) (Eventually.of_forall fun k ↦ ?_)
    · have h12 : 0 < 1 - 2 * p k := by linarith [hp12 k]
      exact (one_le_div (by positivity)).mpr (bscKL_sandwich_near_half (hp0 k) (hp12 k)).left
    · have h12 : 0 < 1 - 2 * p k := by linarith [hp12 k]
      exact (div_le_iff₀ (by positivity)).mpr (bscKL_sandwich_near_half (hp0 k) (hp12 k)).right
  exact ⟨hmain, hmain.congr fun k ↦ by congr 1; ring⟩

/-- For every $p \in (0, 1/2)$, $D_{\mathsf{KL}}(p \| 1-p) \le \log(1/p)$. -/
theorem bscKL_le_log_one_div {p : ℝ} (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    bscKL p ≤ Real.log (1 / p) := by
  have h12 : 0 < 1 - 2 * p := by linarith
  have hlog_le : Real.log ((1 - p) / p) ≤ Real.log (1 / p) :=
    Real.log_le_log (div_pos (by linarith) hp0)
      (div_le_div_of_nonneg_right (by linarith) hp0.le)
  have hlog_nn : 0 ≤ Real.log (1 / p) := Real.log_nonneg ((one_le_div hp0).mpr (by linarith))
  rw [bscKL_def]
  exact (mul_le_mul_of_nonneg_left hlog_le h12.le).trans
    (mul_le_of_le_one_left hlog_nn (by linarith))

/-- **KL divergence equivalence as $p_k \to 0^+$** (Section 5, line 705):
$D_{\mathsf{KL}}(p_k \| 1 - p_k) \sim \log(1 / p_k)$. -/
theorem bscKL_ratio_near_zero_tendsto_one {p : ℕ → ℝ}
    (hp0 : ∀ k, 0 < p k) (hp12 : ∀ k, p k < 1 / 2) (hp_lim : Tendsto p atTop (nhds 0)) :
    Tendsto (fun k ↦ bscKL (p k) / Real.log (1 / p k)) atTop (nhds 1) := by
  have h12 : Tendsto (fun k ↦ 1 - 2 * p k) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hp_lim.const_mul 2)
  have h1p : Tendsto (fun k ↦ Real.log (1 - p k)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log (by norm_num)).tendsto.comp
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim)
  have hquot := h1p.div_atTop (tendsto_log_one_div_atTop_ext hp0 hp_lim)
  have hprod : Tendsto (fun k ↦ (1 - 2 * p k) * (1 + Real.log (1 - p k) / Real.log (1 / p k)))
      atTop (nhds 1) := by simpa using h12.mul ((tendsto_const_nhds (x := (1 : ℝ))).add hquot)
  refine hprod.congr fun k ↦ ?_
  have hlog_p : Real.log (1 / p k) ≠ 0 :=
    (Real.log_pos ((one_lt_div (hp0 k)).mpr (by linarith [hp12 k]))).ne'
  have hlog_eq : Real.log ((1 - p k) / p k) = Real.log (1 - p k) + Real.log (1 / p k) := by
    rw [show (1 - p k) / p k = (1 - p k) * (1 / p k) by ring,
      Real.log_mul (by linarith [hp12 k]) (one_div_pos.mpr (hp0 k)).ne']
  rw [bscKL_def, hlog_eq]; field_simp [hlog_p]; ring

/-! ### Varying-`p` Guarantees for Actual `noisyOrRescaledPolicy` -/

/-- **Varying-$p$ Error Probability and Finite-Query Guarantee for `noisyOrRescaledPolicy`**:
for any sequences $n_k \to \infty$, $\delta_k \in (0, 1/2)$ with $\delta_k \to 0^+$, and arbitrary
$p_k \in (0, 1/2)$, `noisyOrRescaledPolicy (n k) (δ k) (p k)` achieves worst-case error at most
$\delta_k$ (for all $k$ when $\mathsf{OR}(\mathbf{x}) = 1$, and eventually across all
$\mathbf{x} \in \{0, 1\}^{n_k}$), finite `ennrealExpectedTotalQueries`, and expected query count
bounded by `noisyOrRepairedExpectedQueriesBound (n k) (δ k / 2) (p k)`. -/
theorem noisyOrRescaledPolicy_varyingP_errorProb_and_queries {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_lim : Tendsto n atTop atTop) (hδ0 : ∀ k, 0 < δ k) (hδ12 : ∀ k, δ k < 1 / 2)
    (hp0 : ∀ k, 0 < p k) (hp12 : ∀ k, p k < 1 / 2) (hδ_lim : Tendsto δ atTop (nhds 0)) :
    (∀ k (x : Fin (n k) → Bool), noisyOrFun x = true →
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).errorProb (orQueryEnv (p k) x)
        (noisyOrFun x) ≤ δ k) ∧
    (∀ᶠ k in atTop, ∀ x : Fin (n k) → Bool,
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).errorProb (orQueryEnv (p k) x)
        (noisyOrFun x) ≤ δ k) ∧
    (∀ k (x : Fin (n k) → Bool),
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).ennrealExpectedTotalQueries
          (orQueryEnv (p k) x) ≠ ⊤ ∧
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).expectedTotalQueries (orQueryEnv (p k) x) ≤
        noisyOrRepairedExpectedQueriesBound (n k) (δ k / 2) (p k)) := by
  have hδ2_pos : ∀ k, 0 < δ k / 2 := fun k ↦ div_pos (hδ0 k) (by norm_num)
  have hδ2_lt : ∀ k, δ k / 2 < 1 / 2 := fun k ↦ by linarith [hδ12 k]
  have hδ2_lim : Tendsto (fun k ↦ δ k / 2) atTop (nhds 0) := by
    simpa using hδ_lim.div_const (2 : ℝ)
  have htrue : ∀ k (x : Fin (n k) → Bool), noisyOrFun x = true →
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).errorProb (orQueryEnv (p k) x)
        (noisyOrFun x) ≤ δ k := fun k x hx ↦ by
    rw [noisyOrRescaledPolicy_def, RandSeqPolicy.deterministic_errorProb,
      noisyOrRescaledSeq_def, hx]
    have ht :=
      (noisyOrRepairedSeq_errorProb_true_le (hδ2_pos k) (hδ2_lt k) (hp0 k) (hp12 k) hx).right
    linarith
  have hloglog_δ := Real.tendsto_log_atTop.comp (tendsto_log_one_div_atTop_ext hδ2_pos hδ2_lim)
  have hlog_n := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hn_lim)
  have hloglog_n := Real.tendsto_log_atTop.comp hlog_n
  have hev_δ_exp := hδ2_lim.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / Real.exp 1))
  refine ⟨htrue, ?_, fun k x ↦ ?_⟩
  · filter_upwards [hn_lim.eventually_ge_atTop 3, hlog_n.eventually_ge_atTop 1,
      hloglog_n.eventually_ge_atTop 2, hloglog_δ.eventually_ge_atTop 2, hev_δ_exp] with
      k hn3 hlogn1 hloglogn hloglogδ hδ_exp x
    by_cases hor : noisyOrFun x = true
    · exact htrue k x hor
    · have hfx : noisyOrFun x = false := Bool.eq_false_iff.mpr hor
      rw [noisyOrRescaledPolicy_def, RandSeqPolicy.deterministic_errorProb, noisyOrRescaledSeq_def,
        hfx]
      let δ_ui : unitInterval := ⟨δ k / 2, (hδ2_pos k).le, (hδ2_lt k).le.trans (by norm_num)⟩
      let p_ui : unitInterval := ⟨p k, (hp0 k).le, (hp12 k).le.trans (by norm_num)⟩
      have hδ1 : δ k / 2 < 1 := (hδ2_lt k).trans (by norm_num)
      have htail : Bin(n k, δ_ui).real
          {m : ℕ | noisyOrStage1Cutoff (n k) (δ k / 2) ≤ (m : ℝ)} ≤ δ k / 2 := by
        by_cases hnδ : 1 ≤ (n k : ℝ) * (δ k / 2)
        · obtain ⟨h1a, h1b⟩ := noisyOr_allZero_tail_regime1 (n k) δ_ui (hδ2_pos k) hδ_exp
          exact (h1a.trans h1b).trans
            (noisyOr_regime1_exp_neg_kl_le_delta (hδ2_pos k) hδ1 hnδ hloglogδ).right
        · push Not at hnδ; have hn_pos : (0 : ℝ) < (n k : ℝ) := by positivity
          have hδ_le_inv : δ k / 2 ≤ 1 / (n k : ℝ) := (le_div_iff₀ hn_pos).mpr (by linarith)
          obtain ⟨h1a, h1b⟩ := noisyOr_allZero_tail_regime2 (by omega : 1 ≤ n k) δ_ui (hδ2_pos k)
            hδ1 (hδ_le_inv.trans (div_le_div_of_nonneg_right hlogn1 hn_pos.le))
          exact (h1a.trans h1b).trans
            (noisyOr_regime2_exp_neg_kl_le_delta hn3 (hδ2_pos k) hδ_le_inv hloglogn).right
      have h1 := noisyOrRepairedSeq_errorProb_false_le (n k) δ_ui p_ui (hδ2_pos k) (hδ2_lt k)
        (hp0 k) (hp12 k) hfx
      have h2 := (noisyOrZeroErrorBound_le_two_mul_delta (n k) δ_ui p_ui (hδ2_pos k) (hδ2_lt k)
        (hp0 k) (hp12 k) htail).right
      dsimp only [δ_ui, p_ui] at h1 h2; linarith [h1.trans h2]
  · rw [noisyOrRescaledPolicy_def, RandSeqPolicy.deterministic_ennrealExpectedTotalQueries,
      RandSeqPolicy.deterministic_expectedTotalQueries]
    exact noisyOrRescaledSeq_expectedTotalQueries_le (n k) (hδ0 k) (hδ12 k) (hp0 k) (hp12 k) x

private lemma log_one_div_half_eq {δ : ℝ} (hδ0 : 0 < δ) :
    Real.log (1 / (δ / 2)) = Real.log (1 / δ) + Real.log 2 := by
  rw [show 1 / (δ / 2) = (1 / δ) * 2 by ring,
    Real.log_mul (one_div_pos.mpr hδ0).ne' (by norm_num)]

private lemma noisyOrStage2_factor_le {n : ℕ} (hn : 1 ≤ n) {δ' p : ℝ}
    (hδ'0 : 0 < δ') (hδ'1 : δ' < 1) (hp0 : 0 < p) (hp12 : p < 1 / 2) :
    2 * tournamentConst *
        (noisyOrStage1Cutoff n δ' / (1 - Real.binEntropy p) +
          noisyOrStage1Cutoff n δ' * Real.log (1 / δ') / bscKL p) ≤
      2 * tournamentConst * (noisyOrStage1Cutoff n δ' / (n : ℝ)) *
        ((1 - Real.log 2)⁻¹ + Real.log (1 / δ') / bscKL p) * (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hkl_pos : 0 < bscKL p := bscKL_pos hp0 hp12
  have hent_pos : 0 < 1 - Real.binEntropy p := one_sub_binEntropy_pos p
  have h1log2 : 0 < 1 - Real.log 2 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  have hinv_ent : (1 - Real.binEntropy p)⁻¹ ≤ (1 - Real.log 2)⁻¹ :=
    inv_anti₀ h1log2 (sub_le_sub_left Real.binEntropy_le_log_two 1)
  have hcut_nn : 0 ≤ noisyOrStage1Cutoff n δ' := noisyOrStage1Cutoff_nonneg n hδ'0.le hδ'1.le
  have hC_nn : 0 ≤ tournamentConst := tournamentConst_pos.le
  have hid :
      2 * tournamentConst *
          (noisyOrStage1Cutoff n δ' / (1 - Real.binEntropy p) +
            noisyOrStage1Cutoff n δ' * Real.log (1 / δ') / bscKL p) =
        2 * tournamentConst * (noisyOrStage1Cutoff n δ' / (n : ℝ)) *
          ((1 - Real.binEntropy p)⁻¹ + Real.log (1 / δ') / bscKL p) * (n : ℝ) := by
    field_simp [hn_pos.ne', hkl_pos.ne', hent_pos.ne']
  rw [hid]; gcongr

/-- **Unified Section 5 Asymptotic $(1 + o(1))$ Query Bound for
`noisyOrRepairedExpectedQueriesBound`** (covering both $p_k \to 1/2^-$ and $p_k \to 0^+$ with
$\frac{\log(1/\delta_k)}{\log(1/p_k)} \to \infty$): whenever $n_k \to \infty$, $\delta_k \in
(0, 1/2)$ with $\delta_k \to 0^+$, $p_k \in (0, 1/2)$, and
$\frac{\log((1 - p_k)/p_k)}{\log(1/\delta_k)} \to 0$,
$$\lim_{k \to \infty}
  \frac{\mathrm{noisyOrRepairedExpectedQueriesBound}(n_k, \delta_k / 2, p_k)}
       {n_k \log(1 / \delta_k) / D_{\mathsf{KL}}(p_k \| 1 - p_k)} = 1.$$ -/
theorem noisyOrRepairedExpectedQueriesBound_omega_ratio_tendsto_one
    {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_lim : Tendsto n atTop atTop) (hδ0 : ∀ k, 0 < δ k) (hδ12 : ∀ k, δ k < 1 / 2)
    (hp0 : ∀ k, 0 < p k) (hp12 : ∀ k, p k < 1 / 2) (hδ_lim : Tendsto δ atTop (nhds 0))
    (hratio_zero :
      Tendsto (fun k ↦ Real.log ((1 - p k) / p k) / Real.log (1 / δ k)) atTop (nhds 0)) :
    Tendsto
      (fun k ↦
        noisyOrRepairedExpectedQueriesBound (n k) (δ k / 2) (p k) /
          ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)))
      atTop (nhds 1) := by
  have hδ2_pos : ∀ k, 0 < δ k / 2 := fun k ↦ div_pos (hδ0 k) (by norm_num)
  have hδ2_lt : ∀ k, δ k / 2 < 1 / 2 := fun k ↦ by linarith [hδ12 k]
  have hδ2_lt1 : ∀ k, δ k / 2 < 1 := fun k ↦ (hδ2_lt k).trans (by norm_num)
  have hlog_top := tendsto_log_one_div_atTop_ext hδ0 hδ_lim
  have hinv_log : Tendsto (fun k ↦ (Real.log (1 / δ k))⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hlog_top
  have hcut := tendsto_noisyOrStage1Cutoff_div_zero_ext hn_lim hδ2_pos hδ2_lt1
    (by simpa using hδ_lim.div_const (2 : ℝ))
  have h1log2 : 0 < 1 - Real.log 2 := by
    linarith [Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num)]
  let high : ℕ → ℝ := fun k ↦
    1 + Real.log 2 * (Real.log (1 / δ k))⁻¹ +
      Real.log ((1 - p k) / p k) / Real.log (1 / δ k) +
      2 * tournamentConst * (noisyOrStage1Cutoff (n k) (δ k / 2) / (n k : ℝ)) *
        ((1 - Real.log 2)⁻¹ * (Real.log ((1 - p k) / p k) / Real.log (1 / δ k)) +
          (1 + Real.log 2 * (Real.log (1 / δ k))⁻¹))
  have hlow_lim : Tendsto (fun k ↦ 1 - δ k) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hδ_lim
  have hhigh_lim : Tendsto high atTop (nhds 1) := by
    have hlog_rat : Tendsto (fun k ↦ 1 + Real.log 2 * (Real.log (1 / δ k))⁻¹) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (hinv_log.const_mul (Real.log 2))
    simpa [high] using (hlog_rat.add hratio_zero).add
      ((hcut.const_mul (2 * tournamentConst)).mul
        ((hratio_zero.const_mul (1 - Real.log 2)⁻¹).add hlog_rat))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hhigh_lim ?_ ?_
  · filter_upwards [hn_lim.eventually_ge_atTop 1, hlog_top.eventually_gt_atTop 0] with
      k hk1 hlog_pos
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hk1
    have hkl_pos : 0 < bscKL (p k) := bscKL_pos (hp0 k) (hp12 k)
    have hent_pos : 0 < 1 - Real.binEntropy (p k) := one_sub_binEntropy_pos (p k)
    have hcut_nn := noisyOrStage1Cutoff_nonneg (n k) (hδ2_pos k).le (hδ2_lt1 k).le
    have hlog2_nn : 0 ≤ Real.log (1 / (δ k / 2)) :=
      (Real.log_pos ((one_lt_div (hδ2_pos k)).mpr (hδ2_lt1 k))).le
    have hC_nn : 0 ≤ tournamentConst := tournamentConst_pos.le
    have hsw := (checkBitExpectedQueries_sandwich (hδ2_pos k) (hδ2_lt k) (hp0 k) (hp12 k)).left
    rw [log_one_div_half_eq (hδ0 k), show Real.log (1 / δ k) + Real.log 2 - Real.log 2 =
      Real.log (1 / δ k) by ring, show 1 - 2 * (δ k / 2) = 1 - δ k by ring] at hsw
    have hden_pos : 0 < (n k : ℝ) * Real.log (1 / δ k) / bscKL (p k) := by positivity
    rw [le_div_iff₀ hden_pos, noisyOrRepairedExpectedQueriesBound_def]
    have hmul := mul_le_mul_of_nonneg_left hsw hn_pos.le
    have hmul_eq : (n k : ℝ) * ((1 - δ k) * (Real.log (1 / δ k) / bscKL (p k))) =
        (1 - δ k) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) := by ring
    linarith [show 0 ≤ 2 * tournamentConst *
      (noisyOrStage1Cutoff (n k) (δ k / 2) / (1 - Real.binEntropy (p k)) +
        noisyOrStage1Cutoff (n k) (δ k / 2) * Real.log (1 / (δ k / 2)) / bscKL (p k)) by
      positivity]
  · filter_upwards [hn_lim.eventually_ge_atTop 1, hlog_top.eventually_gt_atTop 0] with
      k hk1 hlog_pos
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hk1
    have hkl_pos : 0 < bscKL (p k) := bscKL_pos (hp0 k) (hp12 k)
    have h12 : 0 < 1 - 2 * p k := by linarith [hp12 k]
    have hlog_p_pos : 0 < Real.log ((1 - p k) / p k) :=
      Real.log_pos ((one_lt_div (hp0 k)).mpr (by linarith [hp12 k]))
    obtain ⟨_, _, _, hcb_low, hcb_high, _⟩ :=
      checkBit_error_and_queries_bounds (hδ2_pos k) (hδ2_lt k) (hp0 k) (hp12 k)
    have hcb_le := hcb_low.trans hcb_high
    have hinv12 : 1 / (1 - 2 * p k) = Real.log ((1 - p k) / p k) / bscKL (p k) := by
      rw [bscKL_def]; field_simp [h12.ne', hlog_p_pos.ne']
    have hkl_le_log : bscKL (p k) ≤ Real.log ((1 - p k) / p k) := by
      rw [bscKL_def]; exact mul_le_of_le_one_left hlog_p_pos.le (by linarith [hp0 k])
    have hlog_eq := log_one_div_half_eq (hδ0 k)
    have hcut_nn := noisyOrStage1Cutoff_nonneg (n k) (hδ2_pos k).le (hδ2_lt1 k).le
    have hC_nn : 0 ≤ tournamentConst := tournamentConst_pos.le
    have hden_pos : 0 < (n k : ℝ) * Real.log (1 / δ k) / bscKL (p k) := by positivity
    rw [div_le_iff₀ hden_pos, noisyOrRepairedExpectedQueriesBound_def]
    have h1 := mul_le_mul_of_nonneg_left hcb_le hn_pos.le
    rw [hinv12, hlog_eq] at h1
    have hs2 := noisyOrStage2_factor_le hk1 (hδ2_pos k) (hδ2_lt1 k) (hp0 k) (hp12 k)
    have h2_id :
        2 * tournamentConst * (noisyOrStage1Cutoff (n k) (δ k / 2) / (n k : ℝ)) *
            ((1 - Real.log 2)⁻¹ + Real.log (1 / (δ k / 2)) / bscKL (p k)) * (n k : ℝ) =
          (2 * tournamentConst * (noisyOrStage1Cutoff (n k) (δ k / 2) / (n k : ℝ)) *
            ((1 - Real.log 2)⁻¹ * (bscKL (p k) / Real.log (1 / δ k)) +
              (1 + Real.log 2 * (Real.log (1 / δ k))⁻¹))) *
            ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) := by
      rw [hlog_eq]; field_simp [hn_pos.ne', hkl_pos.ne', hlog_pos.ne']
    rw [h2_id] at hs2
    have h2_le :
        (2 * tournamentConst * (noisyOrStage1Cutoff (n k) (δ k / 2) / (n k : ℝ)) *
            ((1 - Real.log 2)⁻¹ * (bscKL (p k) / Real.log (1 / δ k)) +
              (1 + Real.log 2 * (Real.log (1 / δ k))⁻¹))) *
            ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) ≤
          (2 * tournamentConst * (noisyOrStage1Cutoff (n k) (δ k / 2) / (n k : ℝ)) *
            ((1 - Real.log 2)⁻¹ * (Real.log ((1 - p k) / p k) / Real.log (1 / δ k)) +
              (1 + Real.log 2 * (Real.log (1 / δ k))⁻¹))) *
            ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) := by gcongr
    have hstage1_id :
        (n k : ℝ) * ((Real.log (1 / δ k) + Real.log 2) / bscKL (p k) +
            Real.log ((1 - p k) / p k) / bscKL (p k)) =
          (1 + Real.log 2 * (Real.log (1 / δ k))⁻¹ +
              Real.log ((1 - p k) / p k) / Real.log (1 / δ k)) *
            ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) := by
      field_simp [hn_pos.ne', hkl_pos.ne', hlog_pos.ne']
    dsimp only [high]; linarith [h1, hs2.trans h2_le, hstage1_id]

/-! ### Section 5 Regimes: $p \to 1/2^-$ and $p \to 0^+$ with $\omega(1)$ Ratio -/

private lemma tendsto_log_one_div_four_mul_ratio {δ : ℕ → ℝ}
    (hδ0 : ∀ k, 0 < δ k) (hδ_lim : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun k ↦ Real.log (1 / (4 * δ k)) / Real.log (1 / δ k)) atTop (nhds 1) := by
  have hlog_top := tendsto_log_one_div_atTop_ext hδ0 hδ_lim
  have hinv : Tendsto (fun k ↦ 1 - Real.log 4 / Real.log (1 / δ k)) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_const_nhds.div_atTop hlog_top)
  refine hinv.congr' ((hlog_top.eventually_gt_atTop 0).mono fun k hlog_pos ↦ ?_)
  have hlog4 : Real.log (1 / (4 * δ k)) = Real.log (1 / δ k) - Real.log 4 := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (hδ0 k).ne', one_div, Real.log_inv]; ring
  dsimp only; rw [hlog4, sub_div, div_self hlog_pos.ne']

private lemma noisyOr_omega_upper_of_ratio_and_kl {n : ℕ → ℕ} {δ p g : ℕ → ℝ}
    (hn_lim : Tendsto n atTop atTop) (hδ0 : ∀ k, 0 < δ k) (hδ12 : ∀ k, δ k < 1 / 2)
    (hp0 : ∀ k, 0 < p k) (hp12 : ∀ k, p k < 1 / 2) (hδ_lim : Tendsto δ atTop (nhds 0))
    (hg_pos : ∀ k, 0 < g k)
    (hratio :
      Tendsto
        (fun k ↦
          noisyOrRepairedExpectedQueriesBound (n k) (δ k / 2) (p k) /
            ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)))
        atTop (nhds 1))
    (hkl_g : Tendsto (fun k ↦ bscKL (p k) / g k) atTop (nhds 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x : Fin (n k) → Bool,
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).errorProb (orQueryEnv (p k) x)
          (noisyOrFun x) ≤ δ k ∧
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).ennrealExpectedTotalQueries
          (orQueryEnv (p k) x) ≠ ⊤ ∧
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).expectedTotalQueries (orQueryEnv (p k) x) ≤
        (1 + ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) ∧
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).expectedTotalQueries (orQueryEnv (p k) x) ≤
        (1 + ε) * ((n k : ℝ) * Real.log (1 / δ k) / g k) := by
  obtain ⟨_, herr_ev, hq_all⟩ :=
    noisyOrRescaledPolicy_varyingP_errorProb_and_queries hn_lim hδ0 hδ12 hp0 hp12 hδ_lim
  have hrat_g :
      Tendsto
        (fun k ↦
          noisyOrRepairedExpectedQueriesBound (n k) (δ k / 2) (p k) /
            ((n k : ℝ) * Real.log (1 / δ k) / g k))
        atTop (nhds 1) := by
    have hdiv := hratio.div hkl_g one_ne_zero; rw [div_one] at hdiv
    refine hdiv.congr' ((hn_lim.eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hn_ne : (n k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hlog_ne : Real.log (1 / δ k) ≠ 0 :=
      (Real.log_pos ((one_lt_div (hδ0 k)).mpr (by linarith [hδ12 k]))).ne'
    rw [Pi.div_apply]; field_simp [hn_ne, (bscKL_pos (hp0 k) (hp12 k)).ne', (hg_pos k).ne', hlog_ne]
  filter_upwards [hn_lim.eventually_ge_atTop 1, herr_ev,
    hratio.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)),
    hrat_g.eventually (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))] with
    k hk1 herr_k h1_k h2_k x
  have hlog_pos : 0 < Real.log (1 / δ k) :=
    Real.log_pos ((one_lt_div (hδ0 k)).mpr (by linarith [hδ12 k]))
  have hden1 : 0 < (n k : ℝ) * Real.log (1 / δ k) / bscKL (p k) :=
    div_pos (mul_pos (Nat.cast_pos.mpr hk1) hlog_pos) (bscKL_pos (hp0 k) (hp12 k))
  have hden2 : 0 < (n k : ℝ) * Real.log (1 / δ k) / g k :=
    div_pos (mul_pos (Nat.cast_pos.mpr hk1) hlog_pos) (hg_pos k)
  obtain ⟨hq_fin, hq_le⟩ := hq_all k x
  exact ⟨herr_k x, hq_fin,
    hq_le.trans ((div_lt_iff₀ hden1).mp h1_k).le,
    hq_le.trans ((div_lt_iff₀ hden2).mp h2_k).le⟩

private lemma noisyOr_omega_lower_of_kl {Ω : Type*} {n : ℕ → ℕ} {δ p g : ℕ → ℝ}
    (hn_lim : Tendsto n atTop atTop) (hδ0 : ∀ k, 0 < δ k) (hδ12 : ∀ k, δ k < 1 / 2)
    (hp0 : ∀ k, 0 < p k) (hp12 : ∀ k, p k < 1 / 2) (hδ_lim : Tendsto δ atTop (nhds 0))
    (hg_pos : ∀ k, 0 < g k)
    (hkl_g : Tendsto (fun k ↦ bscKL (p k) / g k) atTop (nhds 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ [NeZero (n k)] [MeasurableSpace Ω]
      (pol : RandSeqPolicy Ω (Fin (n k)) Bool),
      (∀ x : Fin (n k) → Bool, pol.errorProb (orQueryEnv (p k) x) (noisyOrFun x) ≤ δ k) →
      ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k))) ≤
          pol.ennrealExpectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) ∧
      ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / g k)) ≤
          pol.ennrealExpectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) ∧
      (pol.ennrealExpectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) ≠ ⊤ →
        (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) ≤
            pol.expectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) ∧
        (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / g k) ≤
            pol.expectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k)))) := by
  have hlog4 := tendsto_log_one_div_four_mul_ratio hδ0 hδ_lim
  have hlog4_g :
      Tendsto
        (fun k ↦ (Real.log (1 / (4 * δ k)) / Real.log (1 / δ k)) / (bscKL (p k) / g k))
        atTop (nhds 1) := by
    have hdiv := hlog4.div hkl_g one_ne_zero; rwa [div_one] at hdiv
  filter_upwards [hn_lim.eventually_ge_atTop 1,
    hlog4.eventually (lt_mem_nhds (by linarith : 1 - ε < (1 : ℝ))),
    hlog4_g.eventually (lt_mem_nhds (by linarith : 1 - ε < (1 : ℝ)))] with
    k hk1 h1_k h2_k _ _ pol herr
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hk1
  have hkl_pos : 0 < bscKL (p k) := bscKL_pos (hp0 k) (hp12 k)
  have hlog_pos : 0 < Real.log (1 / δ k) :=
    Real.log_pos ((one_lt_div (hδ0 k)).mpr (by linarith [hδ12 k]))
  have hlow_e := noisyOr_ennreal_query_complexity_lower_bound_seq pol (hp0 k) (hp12 k) (hδ0 k) herr
  have hmul1 : (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) ≤
      (n k : ℝ) * Real.log (1 / (4 * δ k)) / bscKL (p k) := by
    have hdiv := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((lt_div_iff₀ hlog_pos).mp h1_k).le hn_pos.le) hkl_pos.le
    refine le_trans (le_of_eq ?_) hdiv; ring
  have hmul2 : (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / g k) ≤
      (n k : ℝ) * Real.log (1 / (4 * δ k)) / bscKL (p k) := by
    have h := ((lt_div_iff₀ (div_pos hkl_pos (hg_pos k))).mp h2_k).le
    have hle : (1 - ε) * Real.log (1 / δ k) * (bscKL (p k) / g k) ≤ Real.log (1 / (4 * δ k)) := by
      have hm := mul_le_mul_of_nonneg_right h hlog_pos.le
      rwa [div_mul_cancel₀ _ hlog_pos.ne', mul_right_comm] at hm
    have hdiv := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle hn_pos.le) hkl_pos.le
    refine le_trans (le_of_eq ?_) hdiv; field_simp [hkl_pos.ne', (hg_pos k).ne']
  have he1 := (ENNReal.ofReal_le_ofReal hmul1).trans hlow_e
  have he2 := (ENNReal.ofReal_le_ofReal hmul2).trans hlow_e
  refine ⟨he1, he2, fun hfin ↦ ⟨?_, ?_⟩⟩
  · rw [RandSeqPolicy.expectedTotalQueries_def]; exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp he1
  · rw [RandSeqPolicy.expectedTotalQueries_def]; exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp he2

/-- **Section 5, Case 1 ($p \to 1/2^-$) Achievability for `noisyOrRescaledPolicy`**
(line 701 of `.tex`): for any $n_k \to \infty$, $\delta_k \in (0, 1/2)$ with $\delta_k \to 0^+$,
$p_k \in (0, 1/2)$ with $p_k \to 1/2^-$, and any $\varepsilon > 0$, eventually
`noisyOrRescaledPolicy` achieves error $\le \delta_k$ and expected total queries at most
$(1 + \varepsilon) \frac{n_k \log(1/\delta_k)}{D_{\mathsf{KL}}(p_k \| 1 - p_k)} \sim
(1 + \varepsilon) \frac{n_k \log(1/\delta_k)}{2(1 - 2 p_k)^2}$. -/
theorem noisyOrRescaledPolicy_near_half_upper {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_lim : Tendsto n atTop atTop) (hδ0 : ∀ k, 0 < δ k) (hδ12 : ∀ k, δ k < 1 / 2)
    (hp0 : ∀ k, 0 < p k) (hp12 : ∀ k, p k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0)) (hp_lim : Tendsto p atTop (nhds (1 / 2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x : Fin (n k) → Bool,
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).errorProb (orQueryEnv (p k) x)
          (noisyOrFun x) ≤ δ k ∧
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).ennrealExpectedTotalQueries
          (orQueryEnv (p k) x) ≠ ⊤ ∧
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).expectedTotalQueries (orQueryEnv (p k) x) ≤
        (1 + ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) ∧
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).expectedTotalQueries (orQueryEnv (p k) x) ≤
        (1 + ε) * ((n k : ℝ) * Real.log (1 / δ k) / (2 * (1 - 2 * p k) ^ 2)) := by
  have hquot : Tendsto (fun k ↦ (1 - p k) / p k) atTop (nhds 1) := by
    have hq := ((tendsto_const_nhds (x := (1 : ℝ))).sub hp_lim).div hp_lim (by norm_num)
    rwa [show (1 - (1 : ℝ) / 2) / (1 / 2) = 1 by norm_num] at hq
  have hlogp_lim : Tendsto (fun k ↦ Real.log ((1 - p k) / p k)) atTop (nhds 0) := by
    simpa [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
  have hbound_rat := noisyOrRepairedExpectedQueriesBound_omega_ratio_tendsto_one hn_lim hδ0 hδ12
    hp0 hp12 hδ_lim (hlogp_lim.div_atTop (tendsto_log_one_div_atTop_ext hδ0 hδ_lim))
  exact noisyOr_omega_upper_of_ratio_and_kl hn_lim hδ0 hδ12 hp0 hp12 hδ_lim
    (fun k ↦ mul_pos two_pos (sq_pos_of_pos (sub_pos.mpr (by linarith [hp12 k]))))
    hbound_rat (bscKL_ratio_near_half_tendsto_one hp0 hp12 hp_lim).left hε

/-- **Section 5, Case 1 ($p \to 1/2^-$) Converse Lower Bound for Unbounded `RandSeqPolicy`**
(line 701 of `.tex`): eventually as $k \to \infty$, every unbounded randomized policy
`pol : RandSeqPolicy Ω (Fin (n k)) Bool` with worst-case error $\le \delta_k$ requires at least
$(1 - \varepsilon)\frac{n_k \log(1/\delta_k)}{D_{\mathsf{KL}}(p_k \| 1 - p_k)}$ and
$(1 - \varepsilon)\frac{n_k \log(1/\delta_k)}{2(1 - 2 p_k)^2}$ expected queries under
$\mathbf{x}_0$. -/
theorem noisyOr_near_half_lower_seq {Ω : Type*} {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_lim : Tendsto n atTop atTop) (hδ0 : ∀ k, 0 < δ k) (hδ12 : ∀ k, δ k < 1 / 2)
    (hp0 : ∀ k, 0 < p k) (hp12 : ∀ k, p k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0)) (hp_lim : Tendsto p atTop (nhds (1 / 2)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ [NeZero (n k)] [MeasurableSpace Ω]
      (pol : RandSeqPolicy Ω (Fin (n k)) Bool),
      (∀ x : Fin (n k) → Bool, pol.errorProb (orQueryEnv (p k) x) (noisyOrFun x) ≤ δ k) →
      ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k))) ≤
          pol.ennrealExpectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) ∧
      ENNReal.ofReal
          ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / (2 * (1 - 2 * p k) ^ 2))) ≤
          pol.ennrealExpectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) ∧
      (pol.ennrealExpectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) ≠ ⊤ →
        (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) ≤
            pol.expectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) ∧
        (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / (2 * (1 - 2 * p k) ^ 2)) ≤
            pol.expectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k)))) := by
  filter_upwards [noisyOr_omega_lower_of_kl hn_lim hδ0 hδ12 hp0 hp12 hδ_lim
    (fun k ↦ mul_pos two_pos (sq_pos_of_pos (sub_pos.mpr (by linarith [hp12 k]))))
    (bscKL_ratio_near_half_tendsto_one hp0 hp12 hp_lim).left hε] with k hk
  intro _ _ pol hpol
  exact hk pol hpol

/-- **Section 5, Case 2a ($p \to 0^+$ with $\frac{\log(1/\delta)}{\log(1/p)} = \omega(1)$)
Achievability for `noisyOrRescaledPolicy`** (line 705 of `.tex`): eventually as $k \to \infty$,
`noisyOrRescaledPolicy (n k) (δ k) (p k)` achieves error $\le \delta_k$ and expected total queries
at most $(1 + \varepsilon)\frac{n_k \log(1/\delta_k)}{D_{\mathsf{KL}}(p_k \| 1 - p_k)}$ and
$(1 + \varepsilon)\frac{n_k \log(1/\delta_k)}{\log(1/p_k)}$. -/
theorem noisyOrRescaledPolicy_small_p_omega_upper {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_lim : Tendsto n atTop atTop) (hδ0 : ∀ k, 0 < δ k) (hδ12 : ∀ k, δ k < 1 / 2)
    (hp0 : ∀ k, 0 < p k) (hp12 : ∀ k, p k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0)) (hp_lim : Tendsto p atTop (nhds 0))
    (homega : Tendsto (fun k ↦ Real.log (1 / δ k) / Real.log (1 / p k)) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x : Fin (n k) → Bool,
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).errorProb (orQueryEnv (p k) x)
          (noisyOrFun x) ≤ δ k ∧
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).ennrealExpectedTotalQueries
          (orQueryEnv (p k) x) ≠ ⊤ ∧
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).expectedTotalQueries (orQueryEnv (p k) x) ≤
        (1 + ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) ∧
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).expectedTotalQueries (orQueryEnv (p k) x) ≤
        (1 + ε) * ((n k : ℝ) * Real.log (1 / δ k) / Real.log (1 / p k)) := by
  have hlogδ_top := tendsto_log_one_div_atTop_ext hδ0 hδ_lim
  have hinv_omega : Tendsto (fun k ↦ Real.log (1 / p k) / Real.log (1 / δ k)) atTop (nhds 0) :=
    (tendsto_inv_atTop_zero.comp homega).congr fun k ↦ inv_div _ _
  have hratio_zero :
      Tendsto (fun k ↦ Real.log ((1 - p k) / p k) / Real.log (1 / δ k)) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ hinv_omega <;>
      filter_upwards [hlogδ_top.eventually_gt_atTop 0] with k hlogδ
    · exact div_nonneg (Real.log_pos ((one_lt_div (hp0 k)).mpr (by linarith [hp12 k]))).le
        hlogδ.le
    · exact div_le_div_of_nonneg_right
        (Real.log_le_log (div_pos (by linarith [hp12 k]) (hp0 k))
          (div_le_div_of_nonneg_right (by linarith [hp0 k]) (hp0 k).le)) hlogδ.le
  have hbound_rat := noisyOrRepairedExpectedQueriesBound_omega_ratio_tendsto_one
    hn_lim hδ0 hδ12 hp0 hp12 hδ_lim hratio_zero
  exact noisyOr_omega_upper_of_ratio_and_kl hn_lim hδ0 hδ12 hp0 hp12 hδ_lim
    (fun k ↦ Real.log_pos ((one_lt_div (hp0 k)).mpr (by linarith [hp12 k])))
    hbound_rat (bscKL_ratio_near_zero_tendsto_one hp0 hp12 hp_lim) hε

/-- **Section 5, Case 2a ($p \to 0^+$ with $\frac{\log(1/\delta)}{\log(1/p)} = \omega(1)$)
Converse Lower Bound for Unbounded `RandSeqPolicy`** (line 705 of `.tex`): eventually as
$k \to \infty$, every unbounded randomized policy `pol` with worst-case error $\le \delta_k$
requires at least $(1 - \varepsilon)\frac{n_k \log(1/\delta_k)}{D_{\mathsf{KL}}(p_k \| 1 - p_k)}$
and $(1 - \varepsilon)\frac{n_k \log(1/\delta_k)}{\log(1/p_k)}$ expected queries under
$\mathbf{x}_0$. -/
theorem noisyOr_small_p_omega_lower_seq {Ω : Type*} {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_lim : Tendsto n atTop atTop) (hδ0 : ∀ k, 0 < δ k) (hδ12 : ∀ k, δ k < 1 / 2)
    (hp0 : ∀ k, 0 < p k) (hp12 : ∀ k, p k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0)) (hp_lim : Tendsto p atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ [NeZero (n k)] [MeasurableSpace Ω]
      (pol : RandSeqPolicy Ω (Fin (n k)) Bool),
      (∀ x : Fin (n k) → Bool, pol.errorProb (orQueryEnv (p k) x) (noisyOrFun x) ≤ δ k) →
      ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k))) ≤
          pol.ennrealExpectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) ∧
      ENNReal.ofReal ((1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / Real.log (1 / p k))) ≤
          pol.ennrealExpectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) ∧
      (pol.ennrealExpectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) ≠ ⊤ →
        (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / bscKL (p k)) ≤
            pol.expectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) ∧
        (1 - ε) * ((n k : ℝ) * Real.log (1 / δ k) / Real.log (1 / p k)) ≤
            pol.expectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k)))) := by
  filter_upwards [noisyOr_omega_lower_of_kl hn_lim hδ0 hδ12 hp0 hp12 hδ_lim
    (fun k ↦ Real.log_pos ((one_lt_div (hp0 k)).mpr (by linarith [hp12 k])))
    (bscKL_ratio_near_zero_tendsto_one hp0 hp12 hp_lim) hε] with k hk
  intro _ _ pol hpol
  exact hk pol hpol

/-! ### Section 5 Regimes: $p \to 0^+$ with $o(1)$ and $\Theta(1)$ Ratios -/

/-- When `checkBitThreshold δ p = 1` and $p \in (0, 1/2)$, `checkBitExpectedQueries δ p = 1`
identically (a single query is submitted and accepted/rejected immediately). -/
theorem checkBitExpectedQueries_eq_one_of_threshold_eq_one {δ p : ℝ}
    (hp0 : 0 < p) (hp12 : p < 1 / 2) (hK : checkBitThreshold δ p = 1) :
    checkBitExpectedQueries δ p = 1 := by
  have h12 : 1 - 2 * p ≠ 0 := by linarith
  have h1p : 0 < 1 - p := by linarith
  have hadd : (1 - p) / p + 1 ≠ 0 := by positivity
  rw [checkBitExpectedQueries_def, hK, Nat.cast_one, pow_one]
  field_simp [hp0.ne', h12, hadd]; ring

/-- **Section 5, Case 2b ($p \to 0^+$ with $\frac{\log(1/\delta)}{\log(1/p)} = o(1)$) Bound Ratio
Limit** (lines 707–715 of `.tex`): whenever $n_k \to \infty$, $\delta_k \in (0, 1/2)$ with
$\delta_k \to 0^+$, $p_k \in (0, 1/2)$ with $p_k \to 0^+$, and
$\frac{\log(1/\delta_k)}{\log(1/p_k)} \to 0$, eventually $p_k \le \delta_k / 2$ (so
`checkBitThreshold (δ k / 2) (p k) = 1` and `checkBitExpectedQueries (δ k / 2) (p k) = 1`), and
$$\lim_{k \to \infty}
  \frac{\mathrm{noisyOrRepairedExpectedQueriesBound}(n_k, \delta_k / 2, p_k)}{n_k} = 1.$$ -/
theorem noisyOrRepairedExpectedQueriesBound_small_p_ratio_tendsto_one
    {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_lim : Tendsto n atTop atTop) (hδ0 : ∀ k, 0 < δ k) (hδ12 : ∀ k, δ k < 1 / 2)
    (hp0 : ∀ k, 0 < p k) (hp12 : ∀ k, p k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0)) (hp_lim : Tendsto p atTop (nhds 0))
    (ho_one : Tendsto (fun k ↦ Real.log (1 / δ k) / Real.log (1 / p k)) atTop (nhds 0)) :
    (∀ᶠ k in atTop,
      p k ≤ δ k / 2 ∧
      checkBitThreshold (δ k / 2) (p k) = 1 ∧
      checkBitExpectedQueries (δ k / 2) (p k) = 1) ∧
    Tendsto
      (fun k ↦ noisyOrRepairedExpectedQueriesBound (n k) (δ k / 2) (p k) / (n k : ℝ))
      atTop (nhds 1) := by
  have hδ2_pos : ∀ k, 0 < δ k / 2 := fun k ↦ div_pos (hδ0 k) (by norm_num)
  have hδ2_lt : ∀ k, δ k / 2 < 1 / 2 := fun k ↦ by linarith [hδ12 k]
  have hδ2_lt1 : ∀ k, δ k / 2 < 1 := fun k ↦ (hδ2_lt k).trans (by norm_num)
  have hlogp_top := tendsto_log_one_div_atTop_ext hp0 hp_lim
  have hlog2_rat :
      Tendsto (fun k ↦ Real.log (1 / (δ k / 2)) / Real.log (1 / p k)) atTop (nhds 0) := by
    have hadd := ho_one.add (tendsto_const_nhds.div_atTop hlogp_top :
      Tendsto (fun k ↦ Real.log 2 / Real.log (1 / p k)) atTop (nhds 0))
    rw [add_zero] at hadd
    refine hadd.congr' ((hlogp_top.eventually_gt_atTop 0).mono fun k _ ↦ ?_)
    dsimp only; rw [log_one_div_half_eq (hδ0 k), add_div]
  have hcb_ev : ∀ᶠ k in atTop,
      p k ≤ δ k / 2 ∧ checkBitThreshold (δ k / 2) (p k) = 1 ∧
      checkBitExpectedQueries (δ k / 2) (p k) = 1 := by
    filter_upwards [hlogp_top.eventually_gt_atTop 0,
      hlog2_rat.eventually (gt_mem_nhds zero_lt_one)] with k hlogp hrat
    have hple : p k ≤ δ k / 2 := (one_div_le_one_div (hδ2_pos k) (hp0 k)).mp
      ((Real.log_le_log_iff (one_div_pos.mpr (hδ2_pos k)) (one_div_pos.mpr (hp0 k))).mp
        ((div_lt_one hlogp).mp hrat).le)
    have hK := checkBitThreshold_eq_one_of_le (hp0 k) hple (hδ2_lt k)
    exact ⟨hple, hK, checkBitExpectedQueries_eq_one_of_threshold_eq_one (hp0 k) (hp12 k) hK⟩
  have hcut := tendsto_noisyOrStage1Cutoff_div_zero_ext hn_lim hδ2_pos hδ2_lt1
    (by simpa using hδ_lim.div_const (2 : ℝ))
  have hlog2_kl : Tendsto (fun k ↦ Real.log (1 / (δ k / 2)) / bscKL (p k)) atTop (nhds 0) := by
    have hdiv := hlog2_rat.div (bscKL_ratio_near_zero_tendsto_one hp0 hp12 hp_lim) one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr' ((hlogp_top.eventually_gt_atTop 0).mono fun k hlogp ↦ ?_)
    rw [Pi.div_apply]; field_simp [hlogp.ne', (bscKL_pos (hp0 k) (hp12 k)).ne']
  let high : ℕ → ℝ := fun k ↦
    1 + 2 * tournamentConst * (noisyOrStage1Cutoff (n k) (δ k / 2) / (n k : ℝ)) *
      ((1 - Real.log 2)⁻¹ + Real.log (1 / (δ k / 2)) / bscKL (p k))
  have hhigh_lim : Tendsto high atTop (nhds 1) := by
    simpa [high] using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((hcut.const_mul (2 * tournamentConst)).mul (tendsto_const_nhds.add hlog2_kl))
  refine ⟨hcb_ev, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhigh_lim ?_ ?_⟩
  · filter_upwards [hn_lim.eventually_ge_atTop 1, hcb_ev] with k hk1 hcb_k
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hk1
    have hkl_pos : 0 < bscKL (p k) := bscKL_pos (hp0 k) (hp12 k)
    have hent_pos : 0 < 1 - Real.binEntropy (p k) := one_sub_binEntropy_pos (p k)
    have hcut_nn := noisyOrStage1Cutoff_nonneg (n k) (hδ2_pos k).le (hδ2_lt1 k).le
    have hlog2_nn : 0 ≤ Real.log (1 / (δ k / 2)) :=
      (Real.log_pos ((one_lt_div (hδ2_pos k)).mpr (hδ2_lt1 k))).le
    have hC_nn : 0 ≤ tournamentConst := tournamentConst_pos.le
    obtain ⟨_, _, hcb_q⟩ := hcb_k
    rw [one_le_div hn_pos, noisyOrRepairedExpectedQueriesBound_def, hcb_q, mul_one]
    linarith [show 0 ≤ 2 * tournamentConst *
      (noisyOrStage1Cutoff (n k) (δ k / 2) / (1 - Real.binEntropy (p k)) +
        noisyOrStage1Cutoff (n k) (δ k / 2) * Real.log (1 / (δ k / 2)) / bscKL (p k)) by
      positivity]
  · filter_upwards [hn_lim.eventually_ge_atTop 1, hcb_ev] with k hk1 hcb_k
    have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hk1
    obtain ⟨_, _, hcb_q⟩ := hcb_k
    rw [div_le_iff₀ hn_pos, noisyOrRepairedExpectedQueriesBound_def, hcb_q, mul_one]
    have hs2 := noisyOrStage2_factor_le hk1 (hδ2_pos k) (hδ2_lt1 k) (hp0 k) (hp12 k)
    dsimp only [high]; rw [add_mul, one_mul]; linarith

/-- **Section 5, Case 2b ($p \to 0^+$ with $\frac{\log(1/\delta)}{\log(1/p)} = o(1)$)
Achievability for `noisyOrRescaledPolicy`** (lines 707–715 of `.tex`): eventually as
$k \to \infty$, `noisyOrRescaledPolicy (n k) (δ k) (p k)` achieves worst-case error $\le \delta_k$
and expected total queries at most $(1 + \varepsilon) n_k$ uniformly across all inputs
$\mathbf{x} \in \{0, 1\}^{n_k}$. -/
theorem noisyOrRescaledPolicy_small_p_o_one_upper {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_lim : Tendsto n atTop atTop) (hδ0 : ∀ k, 0 < δ k) (hδ12 : ∀ k, δ k < 1 / 2)
    (hp0 : ∀ k, 0 < p k) (hp12 : ∀ k, p k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0)) (hp_lim : Tendsto p atTop (nhds 0))
    (ho_one : Tendsto (fun k ↦ Real.log (1 / δ k) / Real.log (1 / p k)) atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ x : Fin (n k) → Bool,
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).errorProb (orQueryEnv (p k) x)
          (noisyOrFun x) ≤ δ k ∧
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).ennrealExpectedTotalQueries
          (orQueryEnv (p k) x) ≠ ⊤ ∧
      (noisyOrRescaledPolicy (n k) (δ k) (p k)).expectedTotalQueries (orQueryEnv (p k) x) ≤
        (1 + ε) * (n k : ℝ) := by
  obtain ⟨_, herr_ev, hq_all⟩ :=
    noisyOrRescaledPolicy_varyingP_errorProb_and_queries hn_lim hδ0 hδ12 hp0 hp12 hδ_lim
  have hrat_ev := (noisyOrRepairedExpectedQueriesBound_small_p_ratio_tendsto_one
    hn_lim hδ0 hδ12 hp0 hp12 hδ_lim hp_lim ho_one).right.eventually
    (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + ε))
  filter_upwards [hn_lim.eventually_ge_atTop 1, herr_ev, hrat_ev] with k hk1 herr_k hrat_k x
  have hbd := ((div_lt_iff₀ (Nat.cast_pos.mpr hk1 : (0 : ℝ) < (n k : ℝ))).mp hrat_k).le
  obtain ⟨hq_fin, hq_le⟩ := hq_all k x
  exact ⟨herr_k x, hq_fin, hq_le.trans hbd⟩

/-- **Section 5, Case 2b ($p \to 0^+$ with $\frac{\log(1/\delta)}{\log(1/p)} = o(1)$) Converse
Lower Bound for Unbounded `RandSeqPolicy`** (line 707 of `.tex`): for any $\delta_k \to 0^+$ and
$p_k \in [0, 1]$, eventually as $k \to \infty$ every unbounded randomized policy `pol` with
worst-case error $\le \delta_k$ requires at least $(1 - \varepsilon) n_k$ expected queries under
$\mathbf{x}_0$. -/
theorem noisyOr_small_p_o_one_lower_seq {Ω : Type*} {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∀ k, p k ≤ 1) (hδ_lim : Tendsto δ atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ [MeasurableSpace Ω] (pol : RandSeqPolicy Ω (Fin (n k)) Bool),
      (∀ x : Fin (n k) → Bool, pol.errorProb (orQueryEnv (p k) x) (noisyOrFun x) ≤ δ k) →
      ENNReal.ofReal ((1 - ε) * (n k : ℝ)) ≤
          pol.ennrealExpectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) ∧
      (pol.ennrealExpectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) ≠ ⊤ →
        (1 - ε) * (n k : ℝ) ≤
          pol.expectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k)))) := by
  have h12δ : Tendsto (fun k ↦ 1 - 2 * δ k) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hδ_lim.const_mul 2)
  filter_upwards [h12δ.eventually (lt_mem_nhds (by linarith : 1 - ε < (1 : ℝ)))] with
    k hk _ pol herr
  have he := (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hk.le (Nat.cast_nonneg _))).trans
    (noisyOr_all_bits_queried_lower_bound_ennreal_seq pol (hp0 k) (hp1 k) herr).right
  exact ⟨he, fun hfin ↦ by
    rw [RandSeqPolicy.expectedTotalQueries_def]; exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp he⟩

/-- **Section 5, Case 2c ($p \to 0^+$ with $\frac{\log(1/\delta)}{\log(1/p)} = \Theta(1)$)
Asymptotic $\Theta(n)$ Two-Sided Bounds for Unbounded `RandSeqPolicy` and Actual
`noisyOrRescaledPolicy`** (line 717 of `.tex`): whenever $n_k \to \infty$, $\delta_k \to 0^+$,
$p_k \to 0^+$, and $0 < c_1 \le \frac{\log(1/\delta_k)}{\log(1/p_k)} \le c_2$, there exist
constants $c_{\mathrm{low}} = \max(1/2, c_1/2) > 0$ and $c_{\mathrm{high}} = 2 c_2 + 3 > 0$ such
that eventually:
1. every unbounded randomized policy `pol` with worst-case error $\le \delta_k$ requires at least
   $c_{\mathrm{low}} n_k$ expected queries under $\mathbf{x}_0$; and
2. `noisyOrRescaledPolicy (n k) (δ k) (p k)` achieves worst-case error $\le \delta_k$, finite
   expected queries, and expected query count at most both
   $(1 + \varepsilon)\frac{n_k \lceil \log((1 - \delta_k/2)/(\delta_k/2)) /
   \log((1 - p_k)/p_k) \rceil_+}{1 - 2 p_k}$ and $c_{\mathrm{high}} n_k$. -/
theorem noisyOr_small_p_theta_one_asymptotic_seq {Ω : Type*} {n : ℕ → ℕ} {δ p : ℕ → ℝ}
    (hn_lim : Tendsto n atTop atTop) (hδ0 : ∀ k, 0 < δ k) (hδ12 : ∀ k, δ k < 1 / 2)
    (hp0 : ∀ k, 0 < p k) (hp12 : ∀ k, p k < 1 / 2)
    (hδ_lim : Tendsto δ atTop (nhds 0)) (hp_lim : Tendsto p atTop (nhds 0))
    {c₁ c₂ : ℝ} (hc₁_pos : 0 < c₁)
    (hc₁ : ∀ k, c₁ ≤ Real.log (1 / δ k) / Real.log (1 / p k))
    (hc₂ : ∀ k, Real.log (1 / δ k) / Real.log (1 / p k) ≤ c₂)
    {ε : ℝ} (hε : 0 < ε) :
    let c_low : ℝ := max (1 / 2) (c₁ / 2)
    let c_high : ℝ := 2 * c₂ + 3
    0 < c_low ∧ 0 < c_high ∧
    ∀ᶠ k in atTop,
      (∀ [NeZero (n k)] [MeasurableSpace Ω] (pol : RandSeqPolicy Ω (Fin (n k)) Bool),
        (∀ x : Fin (n k) → Bool, pol.errorProb (orQueryEnv (p k) x) (noisyOrFun x) ≤ δ k) →
        ENNReal.ofReal (c_low * (n k : ℝ)) ≤
            pol.ennrealExpectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) ∧
        (pol.ennrealExpectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))) ≠ ⊤ →
          c_low * (n k : ℝ) ≤
            pol.expectedTotalQueries (orQueryEnv (p k) (orZeroVec (n k))))) ∧
      (∀ x : Fin (n k) → Bool,
        (noisyOrRescaledPolicy (n k) (δ k) (p k)).errorProb (orQueryEnv (p k) x)
            (noisyOrFun x) ≤ δ k ∧
        (noisyOrRescaledPolicy (n k) (δ k) (p k)).ennrealExpectedTotalQueries
            (orQueryEnv (p k) x) ≠ ⊤ ∧
        (noisyOrRescaledPolicy (n k) (δ k) (p k)).expectedTotalQueries (orQueryEnv (p k) x) ≤
          (1 + ε) * ((n k : ℝ) * (checkBitThreshold (δ k / 2) (p k) : ℝ) / (1 - 2 * p k)) ∧
        (noisyOrRescaledPolicy (n k) (δ k) (p k)).expectedTotalQueries (orQueryEnv (p k) x) ≤
          c_high * (n k : ℝ)) := by
  dsimp only
  have hc₂_nn : 0 ≤ c₂ := hc₁_pos.le.trans ((hc₁ 0).trans (hc₂ 0))
  refine ⟨by positivity, by linarith, ?_⟩
  have hδ2_pos : ∀ k, 0 < δ k / 2 := fun k ↦ div_pos (hδ0 k) (by norm_num)
  have hδ2_lt : ∀ k, δ k / 2 < 1 / 2 := fun k ↦ by linarith [hδ12 k]
  have hδ2_lt1 : ∀ k, δ k / 2 < 1 := fun k ↦ (hδ2_lt k).trans (by norm_num)
  obtain ⟨_, herr_ev, hq_all⟩ :=
    noisyOrRescaledPolicy_varyingP_errorProb_and_queries hn_lim hδ0 hδ12 hp0 hp12 hδ_lim
  have hlogp_top := tendsto_log_one_div_atTop_ext hp0 hp_lim
  have hkl_rat := bscKL_ratio_near_zero_tendsto_one hp0 hp12 hp_lim
  have hcomb_low : Tendsto (fun k ↦ (Real.log (1 / (4 * δ k)) / Real.log (1 / δ k)) /
      (bscKL (p k) / Real.log (1 / p k))) atTop (nhds 1) := by
    have hdiv := (tendsto_log_one_div_four_mul_ratio hδ0 hδ_lim).div hkl_rat one_ne_zero
    rwa [div_one] at hdiv
  have h12_lim : Tendsto (fun k ↦ 1 - 2 * p k) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (hp_lim.const_mul 2)
  have hlogp_rat : Tendsto (fun k ↦ Real.log ((1 - p k) / p k) / Real.log (1 / p k))
      atTop (nhds 1) := by
    have hdiv := hkl_rat.div h12_lim one_ne_zero; rw [div_one] at hdiv
    refine hdiv.congr fun k ↦ ?_
    rw [Pi.div_apply, bscKL_def]
    field_simp [(sub_pos.mpr (by linarith [hp12 k] : 2 * p k < 1)).ne']
  have hcut := tendsto_noisyOrStage1Cutoff_div_zero_ext hn_lim hδ2_pos hδ2_lt1
    (by simpa using hδ_lim.div_const (2 : ℝ))
  have hcut_lim : Tendsto (fun k ↦ 2 * tournamentConst *
      (noisyOrStage1Cutoff (n k) (δ k / 2) / (n k : ℝ)) *
      ((1 - Real.log 2)⁻¹ + (2 * c₂ + 1))) atTop (nhds 0) := by
    simpa using (hcut.const_mul (2 * tournamentConst)).mul_const ((1 - Real.log 2)⁻¹ + (2 * c₂ + 1))
  filter_upwards [hn_lim.eventually_ge_atTop 1, herr_ev,
    hδ_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    hp_lim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 8)),
    hlogp_top.eventually_gt_atTop (4 * Real.log 2),
    hcomb_low.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hkl_rat.eventually (lt_mem_nhds (by norm_num : (2 / 3 : ℝ) < 1)),
    hlogp_rat.eventually (lt_mem_nhds (by norm_num : (3 / 4 : ℝ) < 1)),
    hcut_lim.eventually (gt_mem_nhds (lt_min hε zero_lt_one))] with
    k hk1 herr_k hδ_14 hp_18 hlogp_4 hlow_k hkl_k hlogp_k hcut_k
  have hn_pos : (0 : ℝ) < (n k : ℝ) := Nat.cast_pos.mpr hk1
  have hkl_pos : 0 < bscKL (p k) := bscKL_pos (hp0 k) (hp12 k)
  have hlogp_pos : 0 < Real.log (1 / p k) :=
    Real.log_pos ((one_lt_div (hp0 k)).mpr (by linarith [hp12 k]))
  have hlogδ_pos : 0 < Real.log (1 / δ k) :=
    Real.log_pos ((one_lt_div (hδ0 k)).mpr (by linarith [hδ12 k]))
  have h12 : 0 < 1 - 2 * p k := by linarith [hp12 k]
  have h12_ge : (3 / 4 : ℝ) ≤ 1 - 2 * p k := by linarith
  have hlog_rp_pos : 0 < Real.log ((1 - p k) / p k) :=
    Real.log_pos ((one_lt_div (hp0 k)).mpr (by linarith [hp12 k]))
  refine ⟨fun [NeZero (n k)] [MeasurableSpace Ω] pol herr ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hs_lb, _⟩ :=
      varyingP_theta_one_sandwich_ennreal_seq pol (hp0 k) (hp12 k) (hδ0 k) (hδ12 k) herr
    have hlow2 : (c₁ / 2) * (n k : ℝ) ≤ (n k : ℝ) * Real.log (1 / (4 * δ k)) / bscKL (p k) := by
      have hid : (Real.log (1 / (4 * δ k)) / Real.log (1 / δ k)) /
          (bscKL (p k) / Real.log (1 / p k)) =
          (Real.log (1 / (4 * δ k)) / bscKL (p k)) / (Real.log (1 / δ k) / Real.log (1 / p k)) := by
        field_simp [hlogδ_pos.ne', hlogp_pos.ne', hkl_pos.ne']
      have h1 : (1 / 2 : ℝ) * (Real.log (1 / δ k) / Real.log (1 / p k)) ≤
          Real.log (1 / (4 * δ k)) / bscKL (p k) := by
        rw [hid] at hlow_k; exact ((lt_div_iff₀ (div_pos hlogδ_pos hlogp_pos)).mp hlow_k).le
      have hc1_div : c₁ / 2 ≤ Real.log (1 / (4 * δ k)) / bscKL (p k) := by linarith [hc₁ k]
      exact (mul_le_mul_of_nonneg_right hc1_div hn_pos.le).trans_eq (by ring)
    have hmax : max (1 / 2 : ℝ) (c₁ / 2) * (n k : ℝ) ≤
        max ((1 - 2 * δ k) * (n k : ℝ)) ((n k : ℝ) * Real.log (1 / (4 * δ k)) / bscKL (p k)) := by
      rw [max_mul_of_nonneg _ _ hn_pos.le]
      exact max_le_max (mul_le_mul_of_nonneg_right (by linarith) hn_pos.le) hlow2
    have he := (ENNReal.ofReal_le_ofReal hmax).trans hs_lb
    refine ⟨he, fun hfin ↦ ?_⟩
    rw [RandSeqPolicy.expectedTotalQueries_def]; exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp he
  · obtain ⟨hq_fin, hq_le⟩ := hq_all k x
    have hnum_le : Real.log (1 / (δ k / 2)) ≤ (c₂ + 1 / 4) * Real.log (1 / p k) := by
      have h1 : Real.log (1 / δ k) ≤ c₂ * Real.log (1 / p k) := (div_le_iff₀ hlogp_pos).mp (hc₂ k)
      rw [log_one_div_half_eq (hδ0 k)]; linarith
    have hlog2_le : Real.log (1 / (δ k / 2)) / bscKL (p k) ≤ 2 * c₂ + 1 := by
      have hkl_ge := ((lt_div_iff₀ hlogp_pos).mp hkl_k).le
      have h1 : Real.log (1 / (δ k / 2)) / bscKL (p k) ≤
          ((c₂ + 1 / 4) * Real.log (1 / p k)) / ((2 / 3 : ℝ) * Real.log (1 / p k)) :=
        (div_le_div_of_nonneg_right hnum_le (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hkl_ge)
      rw [show ((c₂ + 1 / 4) * Real.log (1 / p k)) / ((2 / 3 : ℝ) * Real.log (1 / p k)) =
        (3 / 2) * (c₂ + 1 / 4) by field_simp [hlogp_pos.ne']] at h1
      linarith
    have hstage2_le :
        2 * tournamentConst * (noisyOrStage1Cutoff (n k) (δ k / 2) / (1 - Real.binEntropy (p k)) +
          noisyOrStage1Cutoff (n k) (δ k / 2) * Real.log (1 / (δ k / 2)) / bscKL (p k)) ≤
          min ε 1 * (n k : ℝ) := by
      refine (noisyOrStage2_factor_le hk1 (hδ2_pos k) (hδ2_lt1 k) (hp0 k) (hp12 k)).trans ?_
      have hcut_nn := noisyOrStage1Cutoff_nonneg (n k) (hδ2_pos k).le (hδ2_lt1 k).le
      have hC_nn := tournamentConst_pos.le
      have hfac : 2 * tournamentConst * (noisyOrStage1Cutoff (n k) (δ k / 2) / (n k : ℝ)) *
          ((1 - Real.log 2)⁻¹ + Real.log (1 / (δ k / 2)) / bscKL (p k)) ≤ min ε 1 :=
        le_trans (by gcongr) hcut_k.le
      exact mul_le_mul_of_nonneg_right hfac hn_pos.le
    obtain ⟨_, _, _, hcb, _⟩ :=
      checkBit_error_and_queries_bounds (hδ2_pos k) (hδ2_lt k) (hp0 k) (hp12 k)
    have hK_ge1 : (1 : ℝ) ≤ (checkBitThreshold (δ k / 2) (p k) : ℝ) := by
      exact_mod_cast checkBitThreshold_pos (hδ2_pos k) (hδ2_lt k) (hp0 k) (hp12 k)
    have hS1_ge : (n k : ℝ) ≤
      (n k : ℝ) * (checkBitThreshold (δ k / 2) (p k) : ℝ) / (1 - 2 * p k) := by
      rw [le_div_iff₀ h12]
      exact (mul_le_mul_of_nonneg_left (by linarith [hp0 k] : 1 - 2 * p k ≤ 1) hn_pos.le).trans
        (mul_le_mul_of_nonneg_left hK_ge1 hn_pos.le)
    have hbound_eps : noisyOrRepairedExpectedQueriesBound (n k) (δ k / 2) (p k) ≤
        (1 + ε) * ((n k : ℝ) * (checkBitThreshold (δ k / 2) (p k) : ℝ) / (1 - 2 * p k)) := by
      rw [noisyOrRepairedExpectedQueriesBound_def]
      have h1 := mul_le_mul_of_nonneg_left hcb hn_pos.le
      have h2 := mul_le_mul (min_le_left ε 1) hS1_ge hn_pos.le hε.le
      linarith [show (n k : ℝ) * ((checkBitThreshold (δ k / 2) (p k) : ℝ) / (1 - 2 * p k)) =
        (n k : ℝ) * (checkBitThreshold (δ k / 2) (p k) : ℝ) / (1 - 2 * p k) by ring]
    have hK_le : (checkBitThreshold (δ k / 2) (p k) : ℝ) ≤ (4 / 3) * c₂ + 4 / 3 := by
      rw [checkBitThreshold_def]
      have hrat_δ : 1 < (1 - δ k / 2) / (δ k / 2) := (one_lt_div (hδ2_pos k)).mpr (by linarith)
      have hlog_lt : Real.log ((1 - δ k / 2) / (δ k / 2)) ≤ Real.log (1 / (δ k / 2)) :=
        Real.log_le_log (zero_lt_one.trans hrat_δ)
          (div_le_div_of_nonneg_right (by linarith [hδ2_pos k] : 1 - δ k / 2 ≤ 1) (hδ2_pos k).le)
      have hden_ge := ((lt_div_iff₀ hlogp_pos).mp hlogp_k).le
      have hdiv_le : Real.log ((1 - δ k / 2) / (δ k / 2)) / Real.log ((1 - p k) / p k) ≤
          (4 / 3) * c₂ + 1 / 3 := by
        have h1 : Real.log ((1 - δ k / 2) / (δ k / 2)) / Real.log ((1 - p k) / p k) ≤
            ((c₂ + 1 / 4) * Real.log (1 / p k)) / ((3 / 4 : ℝ) * Real.log (1 / p k)) :=
          (div_le_div_of_nonneg_right hlog_lt hlog_rp_pos.le).trans
            ((div_le_div_of_nonneg_right hnum_le hlog_rp_pos.le).trans
              (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge))
        rw [show ((c₂ + 1 / 4) * Real.log (1 / p k)) / ((3 / 4 : ℝ) * Real.log (1 / p k)) =
          (4 / 3) * c₂ + 1 / 3 by field_simp [hlogp_pos.ne']] at h1
        exact h1
      linarith [Nat.ceil_lt_add_one (div_nonneg (Real.log_pos hrat_δ).le hlog_rp_pos.le)]
    have hbound_high :
        noisyOrRepairedExpectedQueriesBound (n k) (δ k / 2) (p k) ≤ (2 * c₂ + 3) * (n k : ℝ) := by
      rw [noisyOrRepairedExpectedQueriesBound_def]
      have h1 := mul_le_mul_of_nonneg_left hcb hn_pos.le
      have hdiv : (checkBitThreshold (δ k / 2) (p k) : ℝ) / (1 - 2 * p k) ≤ 2 * c₂ + 2 := by
        have h' : (checkBitThreshold (δ k / 2) (p k) : ℝ) / (1 - 2 * p k) ≤
            ((4 / 3) * c₂ + 4 / 3) / (3 / 4 : ℝ) :=
          (div_le_div_of_nonneg_right hK_le h12.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) h12_ge)
        linarith
      have hm := mul_le_mul_of_nonneg_left hdiv hn_pos.le
      have h2 := mul_le_mul_of_nonneg_right (min_le_right ε 1) hn_pos.le
      linarith
    exact ⟨herr_k x, hq_fin, hq_le.trans hbound_eps, hq_le.trans hbound_high⟩

/-! ### Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- **Concrete intended-domain sanity check at $n = 8, p = 1/4, \delta = 1/16$**:
verifies joint satisfiability of the standing noisy $\mathsf{OR}$ hypotheses, strict positivity of
`bscKL (1/4)`, exact threshold evaluations `checkBitThreshold (1/16) (1/32) = 1`, and the error
and query bounds of Lemmas 3.1–3.4. -/
theorem exists_noisyOr_intended_domain_witness :
    ∃ (n : ℕ) (δ p : ℝ),
      n = 8 ∧ δ = 1 / 16 ∧ p = 1 / 4 ∧ 0 < δ ∧ δ < 1 / 2 ∧ 0 < p ∧ p < 1 / 2 ∧ 0 < bscKL p ∧
      noisyOrFun (orZeroVec 8) = false ∧ noisyOrFun (orUnitVec (0 : Fin 8)) = true ∧
      checkBitThreshold (1 / 16) (1 / 32) = 1 ∧ noisyOrOneErrorBound 2 δ p ≤ 2 * δ ∧
      (n : ℝ) * checkBitExpectedQueries δ p + tournamentOrExpectedQueries 1 δ p ≤
        noisyOrExpectedQueriesBound n δ p := by
  refine ⟨8, 1 / 16, 1 / 4, rfl, rfl, rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    bscKL_pos (by norm_num) (by norm_num), noisyOrFun_orZeroVec 8,
    noisyOrFun_orUnitVec (0 : Fin 8),
    checkBitThreshold_eq_one_of_lt (by norm_num) (by norm_num) (by norm_num),
    (noisyOrOneErrorBound_le_two_mul_delta 2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).right, ?_⟩
  refine noisyOrExpectedQueries_le_bound 8 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ?_
  refine le_trans ?_ (le_noisyOrStage1Cutoff_left 8 (1 / 16))
  have hlog := Real.log_le_log (Real.exp_pos 1) (by linarith [exp_one_lt_three] : Real.exp 1 ≤ 8)
  rw [Real.log_exp] at hlog; exact_mod_cast hlog

/-- **Concrete Section 5 intended-domain witness for `noisyOrRescaledSeq` on a uniform `Fin 2`
`RandSeqPolicy` at $n = 192, \delta = 1/32, p = 1/128$** (verifying joint satisfiability of the
small-$p$ regime $p \le \delta/2$, `checkBitThreshold (δ/2) p = 1`, `checkBitExpectedQueries (δ/2) p
= 1`, worst-case error $\le \delta$, finite expected queries, and both `(1 - 2δ)n` and KL converse
lower bounds). -/
theorem exists_noisyOrExtension_intended_domain_witness :
    let n : ℕ := 192
    let δ : ℝ := 1 / 32
    let p : ℝ := 1 / 128
    let pol : RandSeqPolicy (Fin 2) (Fin n) Bool :=
      { μ := (PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ℝ≥0∞))
          (by simp [ENNReal.mul_inv_cancel])).toMeasure
        isProb := PMF.toMeasure.isProbabilityMeasure _
        strategy := fun _ ↦ noisyOrRescaledSeq n δ p
        measurable_step := fun _ _ ↦ MeasurableSet.of_discrete }
    2 ≤ n ∧ 0 < δ ∧ δ < 1 / 2 ∧ 0 < p ∧ p ≤ δ / 2 ∧
      checkBitThreshold (δ / 2) p = 1 ∧ checkBitExpectedQueries (δ / 2) p = 1 ∧
      2 * (1 - 2 * p) ^ 2 ≤ bscKL p ∧ bscKL p ≤ Real.log (1 / p) ∧
      (∀ x : Fin n → Bool,
        pol.errorProb (orQueryEnv p x) (noisyOrFun x) ≤ δ ∧
        pol.ennrealExpectedTotalQueries (orQueryEnv p x) ≠ ⊤ ∧
        pol.expectedTotalQueries (orQueryEnv p x) ≤
          noisyOrRepairedExpectedQueriesBound n (δ / 2) p) ∧
      (1 - 2 * δ) * (n : ℝ) ≤ pol.expectedTotalQueries (orQueryEnv p (orZeroVec n)) ∧
      (n : ℝ) * Real.log (1 / (4 * δ)) / bscKL p ≤
        pol.expectedTotalQueries (orQueryEnv p (orZeroVec n)) := by
  let pol : RandSeqPolicy (Fin 2) (Fin 192) Bool :=
    { μ := (PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ℝ≥0∞))
        (by simp [ENNReal.mul_inv_cancel])).toMeasure
      isProb := PMF.toMeasure.isProbabilityMeasure _
      strategy := fun _ ↦ noisyOrRescaledSeq 192 (1 / 32) (1 / 128)
      measurable_step := fun _ _ ↦ MeasurableSet.of_discrete }
  dsimp only
  have henn (ν : Fin 192 → ℝ) : pol.ennrealExpectedTotalQueries ν =
      (noisyOrRescaledSeq 192 (1 / 32) (1 / 128)).ennrealExpectedTotalQueries ν := by
    rw [RandSeqPolicy.ennrealExpectedTotalQueries_def]; dsimp only [pol]
    rw [lintegral_const, measure_univ, mul_one]
  have herr_eq (ν : Fin 192 → ℝ) (a : Bool) : pol.errorProb ν a =
      (noisyOrRescaledSeq 192 (1 / 32) (1 / 128)).errorProb ν a := by
    rw [RandSeqPolicy.errorProb_def, RandSeqPolicy.outputProb_def,
      RandSeqPolicy.ennrealOutputProb_def, SeqStrategy.errorProb_def, SeqStrategy.outputProb_def]
    dsimp only [pol]; rw [lintegral_const, measure_univ, mul_one]
  have hδ0 : (0 : ℝ) < 1 / 32 := by norm_num
  have hδ12 : (1 / 32 : ℝ) < 1 / 2 := by norm_num
  have hδ2_pos : (0 : ℝ) < (1 / 32 : ℝ) / 2 := by norm_num
  have hδ2_lt : (1 / 32 : ℝ) / 2 < 1 / 2 := by norm_num
  have hp0 : (0 : ℝ) < 1 / 128 := by norm_num
  have hp12 : (1 / 128 : ℝ) < 1 / 2 := by norm_num
  have hK1 := checkBitThreshold_eq_one_of_le hp0 (by norm_num : (1 / 128 : ℝ) ≤ (1 / 32) / 2) hδ2_lt
  have hcb1 := checkBitExpectedQueries_eq_one_of_threshold_eq_one hp0 hp12 hK1
  have hδ_exp : (1 / 32 : ℝ) / 2 ≤ Real.exp (-3) := by
    have hpow := pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (by norm_num : 3 ≠ 0)
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos 3)]; linarith
  have herr_all : ∀ x : Fin 192 → Bool,
      pol.errorProb (orQueryEnv (1 / 128) x) (noisyOrFun x) ≤ 1 / 32 := fun x ↦ by
    rw [herr_eq, noisyOrRescaledSeq_def]
    by_cases hor : noisyOrFun x = true
    · obtain ⟨ht1, ht2⟩ := noisyOrRepairedSeq_errorProb_true_le hδ2_pos hδ2_lt hp0 hp12 hor
      rw [hor]; linarith
    · have hfx : noisyOrFun x = false := Bool.eq_false_iff.mpr hor
      have hδ2_exp1 : (1 / 32 : ℝ) / 2 ≤ 1 / Real.exp 1 := by
        rw [show (1 : ℝ) / Real.exp 1 = Real.exp (-1) by rw [Real.exp_neg, one_div]]
        exact hδ_exp.trans (Real.exp_le_exp.mpr (by norm_num))
      let δ_ui : unitInterval := ⟨(1 / 32 : ℝ) / 2, hδ2_pos.le, by norm_num⟩
      let p_ui : unitInterval := ⟨1 / 128, hp0.le, by norm_num⟩
      obtain ⟨ht1, ht2⟩ := noisyOr_allZero_tail_regime1 192 δ_ui hδ2_pos hδ2_exp1
      have htail := ht1.trans (ht2.trans
        (noisyOr_regime1_exp_neg_kl_le_delta_of_exp_neg_three hδ2_pos hδ_exp (by norm_num)))
      have herr := noisyOrRepairedSeq_errorProb_false_le 192 δ_ui p_ui hδ2_pos hδ2_lt hp0 hp12 hfx
      have hbd :=
        (noisyOrZeroErrorBound_le_two_mul_delta 192 δ_ui p_ui hδ2_pos hδ2_lt hp0 hp12 htail).right
      dsimp only [δ_ui, p_ui] at herr hbd; rw [hfx]; linarith [herr.trans hbd]
  have hq_all : ∀ x : Fin 192 → Bool,
      pol.ennrealExpectedTotalQueries (orQueryEnv (1 / 128) x) ≠ ⊤ ∧
      pol.expectedTotalQueries (orQueryEnv (1 / 128) x) ≤
        noisyOrRepairedExpectedQueriesBound 192 ((1 / 32) / 2) (1 / 128) := fun x ↦ by
    rw [RandSeqPolicy.expectedTotalQueries_def, henn, ← SeqStrategy.expectedTotalQueries_def]
    exact noisyOrRescaledSeq_expectedTotalQueries_le 192 hδ0 hδ12 hp0 hp12 x
  have hsw :=
    varyingP_theta_one_sandwich_seq pol hp0 hp12 hδ0 hδ12 herr_all
      (hq_all (orZeroVec 192)).left le_rfl
  refine ⟨by decide, hδ0, hδ12, hp0, by norm_num, hK1, hcb1,
    (bscKL_sandwich_near_half hp0 hp12).left, bscKL_le_log_one_div hp0 hp12,
    fun x ↦ ⟨herr_all x, (hq_all x).left, (hq_all x).right⟩,
    (le_max_left _ _).trans hsw.left, (le_max_right _ _).trans hsw.left⟩

end Papers.arxiv_2309_03986
