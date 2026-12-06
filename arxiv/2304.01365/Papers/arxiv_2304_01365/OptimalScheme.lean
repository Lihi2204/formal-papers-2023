module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Han Li, Ryan Gabrys, Jin Sima, Ilan
   Shomorony, Olgica Milenkovic, "Finding a Burst of Positives via Nonadaptive Semiquantitative
   Group Testing", arXiv:2304.01365 (v1), https://arxiv.org/abs/2304.01365v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2304_01365.BoundedBurst
public import Papers.arxiv_2304_01365.GeneralRefinement
public import Papers.arxiv_2304_01365.GeneralSketch
import Mathlib.Tactic

/-!
# Combined Sketch-and-Refine Optimal SQGT Scheme, Remark 1, and Real-Logarithm Bridges

This module completes Section IV-A of Yun-Han Li, Ryan Gabrys, Jin Sima, Ilan Shomorony, and
Olgica Milenkovic, *"Finding a Burst of Positives via Nonadaptive Semiquantitative Group Testing"*
(`arXiv:2304.01365v1`), under standard Lean axioms, together with real-valued `Real.logb` bridges
for Theorem 1 and Theorem 7 and joint non-vacuity benchmarks.

## Main declarations

* Combined Sketch-and-Refine scheme (Theorem 4):
  - `solvesFixedBurst_vcat_of_distinguishes`: vertical concatenation of a matrix distinguishing
    bursts at distance $> d_1$ with a matrix distinguishing bursts at distance $< d_2$ ($d_1 < d_2$)
    solves $B(n, \ell, \underline{\eta})$.
  - `optimalSQGTMatrix`: concrete measurement matrix
    $[\mathbf{K}^\intercal, \mathbf{R}^\intercal]^\intercal$ combining `generalSketchMatrix` of
    Theorem 2 and `generalRefinementMatrix` of Theorem 3.
  - `theorem_Optimal_SQGT_scheme_solves`, `theorem_Optimal_SQGT_scheme`,
    `theorem_Optimal_SQGT_scheme_real`: proof that `optimalSQGTMatrix` solves $B(n, \ell,
    \underline{\eta})$ and achieves the order-optimal bound against Theorem 1 (`minMeasFixed`).
* Single-threshold reduction and regime comparison (Remark 1):
  - `singleThresholdSQGTMatrix`: single-threshold measurement matrix depending only on $\eta_s$.
  - `remark_single_largest_threshold`, `remark_single_largest_threshold_regime`: proof that
    `singleThresholdSQGTMatrix` solves both $B(n, \ell, (\eta_s))$ and
    $B(n, \ell, \underline{\eta})$ and matches the multi-threshold scheme up to a constant factor
    when $\ell \ge 2\eta_s \lceil \log_2(n) \rceil$.
* Real-valued `Real.logb` bridges for Theorem 1 and
  Theorem 7:
  - `theorem_LB_fix_real`, `theorem_LB_variable_real`, `theorem_changes_colbourn_code_real`:
    real-valued logarithm bounds $\max(\log_{s+1}(n - \ell + 1), \frac{\ell}{2\eta_s})$,
    $\max(\log_2(n), \frac{\ell}{\eta_s})$, and $\frac{2\ell}{s} + 2\log_2(n) + 3$.
* Concrete joint non-vacuity benchmarks:
  - `benchmarkThresholds120`, `benchmark_optimalSQGT_120_29`, `benchmark_colbourn_16_5`:
    simultaneous verification of lower and upper bounds on $(n, s, h, c, \ell) = (120, 3, 2, 7, 29)$
    and $(n, s, \ell) = (16, 2, 5)$.
-/

public section

namespace Papers.arxiv_2304_01365

/-! ### Private Real-Logarithm and Ceiling Division Helpers -/

private theorem real_logb_le_of_le_pow {b m k : ℕ} (hb : 1 < b) (hm : 0 < m) (h : m ≤ b ^ k) :
    Real.logb (b : ℝ) (m : ℝ) ≤ (k : ℝ) := by
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine (Real.logb_le_iff_le_rpow hbR hmR).mpr ?_
  rw [Real.rpow_natCast]
  exact_mod_cast h

private theorem nat_log_le_real_logb {b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    (Nat.log b n : ℝ) ≤ Real.logb (b : ℝ) (n : ℝ) := by
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  refine (Real.le_logb_iff_rpow_le hbR hnR).mpr ?_
  rw [Real.rpow_natCast]
  exact_mod_cast Nat.pow_log_le_self b (by omega)

private theorem nat_clog_lt_real_logb_add_one {b n : ℕ} (hb : 1 < b) (hn : 0 < n) :
    (Nat.clog b n : ℝ) < Real.logb (b : ℝ) (n : ℝ) + 1 := by
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rcases Nat.eq_zero_or_pos (Nat.clog b n) with h0 | hk
  · rw [h0, Nat.cast_zero]
    have hnonneg : 0 ≤ Real.logb (b : ℝ) (n : ℝ) :=
      Real.logb_nonneg hbR (by exact_mod_cast hn)
    linarith
  · have hpow_lt : b ^ (Nat.clog b n - 1) < n := by
      by_contra hle
      have hge : n ≤ b ^ (Nat.clog b n - 1) := Nat.le_of_not_lt hle
      have hclog : Nat.clog b n ≤ Nat.clog b n - 1 := (Nat.clog_le_iff_le_pow hb).mpr hge
      omega
    have hltR : ((Nat.clog b n - 1 : ℕ) : ℝ) < Real.logb (b : ℝ) (n : ℝ) := by
      refine (Real.lt_logb_iff_rpow_lt hbR hnR).mpr ?_
      rw [Real.rpow_natCast]
      exact_mod_cast hpow_lt
    have hcast : ((Nat.clog b n - 1 : ℕ) : ℝ) = (Nat.clog b n : ℝ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_one]
    linarith

private theorem nat_clog_ceil_div_lt_real_logb_add_one {b m ℓ : ℕ}
    (hb : 1 < b) (hℓ : 0 < ℓ) (hℓm : ℓ < m) :
    (Nat.clog b ((m + ℓ - 1) / ℓ) : ℝ) < Real.logb (b : ℝ) ((m : ℝ) / (ℓ : ℝ)) + 1 := by
  have hbR : (1 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hℓR : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  have hm_pos : (0 : ℝ) < (m : ℝ) / (ℓ : ℝ) := div_pos (by exact_mod_cast (by omega : 0 < m)) hℓR
  have hquot_gt_one : 1 < (m + ℓ - 1) / ℓ := by
    have h2le : 2 ≤ (m + ℓ - 1) / ℓ := (Nat.le_div_iff_mul_le hℓ).mpr (by omega)
    exact Nat.lt_of_lt_of_le Nat.one_lt_two h2le
  have hk_pos : 0 < Nat.clog b ((m + ℓ - 1) / ℓ) :=
    (Nat.lt_clog_iff_pow_lt hb).mpr (by simpa using hquot_gt_one)
  have hpow_lt_quot : b ^ (Nat.clog b ((m + ℓ - 1) / ℓ) - 1) < (m + ℓ - 1) / ℓ := by
    by_contra hle
    have hge : (m + ℓ - 1) / ℓ ≤ b ^ (Nat.clog b ((m + ℓ - 1) / ℓ) - 1) := Nat.le_of_not_lt hle
    have hclog : Nat.clog b ((m + ℓ - 1) / ℓ) ≤ Nat.clog b ((m + ℓ - 1) / ℓ) - 1 :=
      (Nat.clog_le_iff_le_pow hb).mpr hge
    omega
  have hmul_lt_m : b ^ (Nat.clog b ((m + ℓ - 1) / ℓ) - 1) * ℓ < m := by
    by_contra hle
    have hm_le : m ≤ b ^ (Nat.clog b ((m + ℓ - 1) / ℓ) - 1) * ℓ := Nat.le_of_not_lt hle
    have hdiv_le : (m + ℓ - 1) / ℓ ≤ b ^ (Nat.clog b ((m + ℓ - 1) / ℓ) - 1) := by
      refine (Nat.div_le_iff_le_mul_add_pred hℓ).mpr ?_
      rw [Nat.mul_comm ℓ _]
      omega
    omega
  have hrpow_lt : (b : ℝ) ^ ((Nat.clog b ((m + ℓ - 1) / ℓ) - 1 : ℕ) : ℝ) <
      (m : ℝ) / (ℓ : ℝ) := by
    rw [Real.rpow_natCast, lt_div_iff₀ hℓR]
    exact_mod_cast hmul_lt_m
  have hlog_lt := (Real.lt_logb_iff_rpow_lt hbR hm_pos).mpr hrpow_lt
  have hcast : ((Nat.clog b ((m + ℓ - 1) / ℓ) - 1 : ℕ) : ℝ) =
      (Nat.clog b ((m + ℓ - 1) / ℓ) : ℝ) - 1 := by
    rw [Nat.cast_sub hk_pos, Nat.cast_one]
  linarith

private theorem ceil_div_le_self_of_pos {m ℓ : ℕ} (hℓ : 0 < ℓ) : (m + ℓ - 1) / ℓ ≤ m := by
  refine (Nat.div_le_iff_le_mul_add_pred hℓ).mpr ?_
  have h1 : m ≤ ℓ * m := Nat.le_mul_of_pos_left m hℓ
  omega

private theorem ceil_sub_div_le_of_le {n ℓ : ℕ} (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    ((n - ℓ + 1) + ℓ - 1) / ℓ ≤ n := by
  by_cases hℓn : ℓ ≤ n
  · have heq : (n - ℓ + 1) + ℓ - 1 = n := by omega
    rw [heq]
    exact Nat.div_le_self n ℓ
  · have heq : (n - ℓ + 1) + ℓ - 1 = ℓ := by omega
    rw [heq, Nat.div_self hℓ]
    exact hn

private theorem real_div_le_of_nat_le_mul {a b m : ℕ} (hb : 0 < b) (h : a ≤ m * b) :
    (a : ℝ) / (b : ℝ) ≤ (m : ℝ) := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  rw [div_le_iff₀ hbR]
  exact_mod_cast h

private theorem real_ceil_div_lt_div_add_one {a b : ℕ} (hb : 0 < b) :
    (((a + b - 1) / b : ℕ) : ℝ) < (a : ℝ) / (b : ℝ) + 1 := by
  have hbR : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb
  have hdiv : ((a + b - 1) / b) * b < a + b := by
    have h1 := Nat.div_mul_le_self (a + b - 1) b
    omega
  have hR : (((a + b - 1) / b : ℕ) : ℝ) * (b : ℝ) < (a : ℝ) + (b : ℝ) := by
    exact_mod_cast hdiv
  have hsub : (((a + b - 1) / b : ℕ) : ℝ) < ((a : ℝ) + (b : ℝ)) / (b : ℝ) :=
    (lt_div_iff₀ hbR).mpr hR
  rwa [add_div, div_self (ne_of_gt hbR)] at hsub

private theorem le_mul_of_ceil_div_le {a b m : ℕ} (hb : 0 < b) (h : (a + b - 1) / b ≤ m) :
    a ≤ m * b := by
  have hdiv := Nat.div_add_mod (a + b - 1) b
  have hmod := Nat.mod_lt (a + b - 1) hb
  have hmul : b * ((a + b - 1) / b) ≤ m * b :=
    (Nat.mul_le_mul_left b h).trans_eq (Nat.mul_comm b m)
  omega

/-! ### Combined Sketch-and-Refine Optimal SQGT Scheme (Theorem 4) -/

/-- Vertically stacking a binary sketch matrix $\mathbf{K}$ distinguishing bursts at distance
$> d_1$ and a refinement matrix $\mathbf{R}$ distinguishing bursts at distance $< d_2$ ($d_1 < d_2$)
yields a binary measurement matrix $[\mathbf{K}^\intercal, \mathbf{R}^\intercal]^\intercal$ solving
$B(n, \ell, \underline{\eta})$. -/
theorem solvesFixedBurst_vcat_of_distinguishes {d₁ d₂ n ℓ s hK hR : ℕ}
    {T : Thresholds s n} {K : Fin hK → Fin n → ℕ} {R : Fin hR → Fin n → ℕ}
    (hd : d₁ < d₂) (hK_dist : DistinguishesBurstsGt d₁ n ℓ T K)
    (hR_dist : DistinguishesBurstsLt d₂ n ℓ T R) :
    SolvesFixedBurst n ℓ T (vcat K R) := by
  refine ⟨hK_dist.1.vcat hR_dist.1, fun i j hi hj hij hEq ↦ ?_⟩
  by_cases hlt : burstDist i j < d₂
  · apply hR_dist.2 i j hi hj hij hlt
    ext r
    have hr := congrFun hEq ⟨hK + r.1, by omega⟩
    rw [measOutcome_vcat_bot, measOutcome_vcat_bot] at hr
    exact hr
  · apply hK_dist.2 i j hi hj (by omega)
    ext r
    have hr := congrFun hEq ⟨r.1, by omega⟩
    rw [measOutcome_vcat_top, measOutcome_vcat_top] at hr
    exact hr

/-- The combined Sketch-and-Refine measurement matrix
$[\mathbf{K}^\intercal, \mathbf{R}^\intercal]^\intercal$ of Theorem 4 for burst length
$\ell = c 2^h + 1$, stacking `generalSketchMatrix` from Theorem 2 with
`generalRefinementMatrix` from Theorem 3. -/
def optimalSQGTMatrix (n s c h : ℕ) (T : Thresholds s n) :
    Fin (Nat.clog (s + 1) (((n - (c * 2 ^ h + 1) + 1) + (c * 2 ^ h + 1) - 1) /
      (c * 2 ^ h + 1)) + c) → Fin n → ℕ :=
  vcat
    (generalSketchMatrix n (c * 2 ^ h + 1) T
      (Nat.clog (s + 1) (((n - (c * 2 ^ h + 1) + 1) + (c * 2 ^ h + 1) - 1) /
        (c * 2 ^ h + 1))))
    (generalRefinementMatrix n c h)

theorem isBinaryMatrix_optimalSQGTMatrix (n s c h : ℕ) (T : Thresholds s n) :
    IsBinaryMatrix (optimalSQGTMatrix n s c h T) :=
  (isBinaryMatrix_generalSketchMatrix _ _ T _).vcat
    (isBinaryMatrix_generalRefinementMatrix _ _ _)

private theorem lastThreshold_le_burstLen {s n c h : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hh : 0 < h) (hc : 2 * (h + 1) < c)
    (hηs : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 2 ^ (h - 1) + 2) :
    T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ c * 2 ^ h + 1 := by
  have hpow : 2 ^ (h - 1) ≤ 2 ^ h := Nat.pow_le_pow_right Nat.two_pos (by omega)
  have hpow2 : 2 ≤ 2 ^ h := by
    have : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right Nat.two_pos hh
    simpa using this
  have hcmul : 2 * 2 ^ h ≤ c * 2 ^ h := Nat.mul_le_mul_right (2 ^ h) (by omega)
  rw [hηs]
  omega

/-- Soundness and row-bound summary for `optimalSQGTMatrix`: for $h \ge 1$, $c > 2(h + 1)$,
$\ell = c 2^h + 1$, and $\eta_s = 2^{h - 1} + 2$, `optimalSQGTMatrix n s c h T` solves
$B(n, \ell, \underline{\eta})$ with sketch height at most $\lceil \log_{s+1}(n - \ell + 1) \rceil$
and refinement height $c$ satisfying $c(2\eta_s - 4) = \ell - 1$. -/
theorem theorem_Optimal_SQGT_scheme_solves {s n c h : ℕ} (T : Thresholds s n) (hs : 0 < s)
    (hh : 0 < h) (hc : 2 * (h + 1) < c)
    (hηs : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 2 ^ (h - 1) + 2) :
    let ℓ := c * 2 ^ h + 1
    let hK := Nat.clog (s + 1) (((n - ℓ + 1) + ℓ - 1) / ℓ)
    SolvesFixedBurst n ℓ T (optimalSQGTMatrix n s c h T) ∧
    minMeasFixed n ℓ T ≤ hK + c ∧
    hK ≤ Nat.clog (s + 1) (n - ℓ + 1) ∧
    c * (2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 4) = c * 2 ^ h := by
  dsimp only
  set ℓ := c * 2 ^ h + 1
  set hK := Nat.clog (s + 1) (((n - ℓ + 1) + ℓ - 1) / ℓ)
  have hη_le : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ ℓ :=
    lastThreshold_le_burstLen T hs hh hc hηs
  have hSketch := theorem_General_Sketch_ceil (n := n) (ℓ := ℓ) T hs (Nat.succ_pos _) hη_le
  have hRef := theorem_General_Refined (n := n) (c := c) (h := h) T hs hh hc hηs
  have hpow : 2 ≤ 2 ^ h := by
    have : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right Nat.two_pos hh
    simpa using this
  have hcmul : 2 ≤ c * 2 ^ h := by
    have : 1 * 2 ≤ c * 2 ^ h := Nat.mul_le_mul (by omega) hpow
    omega
  have hd : ℓ + 1 < 2 * ℓ := by omega
  have hSol : SolvesFixedBurst n ℓ T (optimalSQGTMatrix n s c h T) :=
    solvesFixedBurst_vcat_of_distinguishes hd hSketch hRef.1
  have hclog_le : hK ≤ Nat.clog (s + 1) (n - ℓ + 1) :=
    Nat.clog_mono_right (s + 1) (ceil_div_le_self_of_pos (Nat.succ_pos _))
  exact ⟨hSol, minMeasFixed_le_of_solves hSol, hclog_le, hRef.2⟩

private lemma optimalSQGT_le_minMeas_mul {s n c h : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hh : 0 < h) (hc : 2 * (h + 1) < c)
    (hηs : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 2 ^ (h - 1) + 2)
    (h2ℓ : 2 * (c * 2 ^ h + 1) ≤ n) :
    let ℓ := c * 2 ^ h + 1
    let ηs := T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
    Nat.clog (s + 1) (n - ℓ + 1) ≤ minMeasFixed n ℓ T ∧
    (ℓ + 2 * ηs - 1) / (2 * ηs) ≤ minMeasFixed n ℓ T ∧
    ℓ ≤ minMeasFixed n ℓ T * (2 * ηs) ∧
    ℓ ≤ minMeasFixed n ℓ T * (2 ^ h + 4) := by
  dsimp only
  have hη1 : T.η ⟨0, hs⟩ ≤ c * 2 ^ h + 1 :=
    (T.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans
      (lastThreshold_le_burstLen T hs hh hc hηs)
  have hLB := minMeasFixed_ge_max T hs hη1 h2ℓ
  have hLB_log : Nat.clog (s + 1) (n - (c * 2 ^ h + 1) + 1) ≤
      minMeasFixed n (c * 2 ^ h + 1) T :=
    (le_max_left _ _).trans hLB
  have hLB_sat :
      ((c * 2 ^ h + 1) + 2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 1) /
        (2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) ≤
        minMeasFixed n (c * 2 ^ h + 1) T :=
    (le_max_right _ _).trans hLB
  have hηs_pos : 0 < T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ :=
    T.pos ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  have h_ell_le_sat :
      c * 2 ^ h + 1 ≤
        minMeasFixed n (c * 2 ^ h + 1) T * (2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) :=
    le_mul_of_ceil_div_le (by omega) hLB_sat
  have hpow_split : 2 ^ h = 2 * 2 ^ (h - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hh, pow_succ']
  have h2eta_eq : 2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 2 ^ h + 4 := by
    rw [hηs]; omega
  have h_ell_le_pow : c * 2 ^ h + 1 ≤ minMeasFixed n (c * 2 ^ h + 1) T * (2 ^ h + 4) := by
    rwa [h2eta_eq] at h_ell_le_sat
  exact ⟨hLB_log, hLB_sat, h_ell_le_sat, h_ell_le_pow⟩

private lemma optimalSQGT_height_bounds {c h hK M : ℕ} (hh : 0 < h)
    (hhK_le : hK ≤ M) (h_ell_le : c * 2 ^ h + 1 ≤ M * (2 ^ h + 4)) :
    2 ^ (h - 1) * (hK + c) ≤ (2 ^ h + 2) * M ∧ (2 ≤ h → hK + c < 3 * M) := by
  have hpow_split : 2 ^ h = 2 * 2 ^ (h - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hh, pow_succ']
  have hcmul_lt : 2 ^ (h - 1) * c < (2 ^ (h - 1) + 2) * M := by
    have hc2 : 2 * (2 ^ (h - 1) * c) < 2 * ((2 ^ (h - 1) + 2) * M) := by
      have h1 : 2 * (2 ^ (h - 1) * c) = c * 2 ^ h := by rw [hpow_split]; ring
      have h2 : 2 * ((2 ^ (h - 1) + 2) * M) = M * (2 ^ h + 4) := by rw [hpow_split]; ring
      omega
    omega
  have hpow_opt : 2 ^ (h - 1) * (hK + c) ≤ (2 ^ h + 2) * M := by
    have hmulK := Nat.mul_le_mul_left (2 ^ (h - 1)) hhK_le
    have hadd1 : 2 ^ (h - 1) * (hK + c) = 2 ^ (h - 1) * hK + 2 ^ (h - 1) * c := by ring
    have hadd2 : (2 ^ h + 2) * M = 2 ^ (h - 1) * M + (2 ^ (h - 1) + 2) * M := by
      rw [hpow_split]; ring
    omega
  have h2_bound : 2 ≤ h → hK + c < 3 * M := by
    intro hh2
    have h4_le : 4 ≤ 2 ^ h := by
      have : 2 ^ 2 ≤ 2 ^ h := Nat.pow_le_pow_right Nat.two_pos hh2
      simpa using this
    have hc_lt : c * 2 ^ h < (2 * M) * 2 ^ h := by
      have h1 : M * (2 ^ h + 4) ≤ M * (2 * 2 ^ h) := Nat.mul_le_mul_left _ (by omega)
      have h2 : M * (2 * 2 ^ h) = (2 * M) * 2 ^ h := by ring
      omega
    have hc_lt' : c < 2 * M := Nat.lt_of_mul_lt_mul_right hc_lt
    omega
  exact ⟨hpow_opt, h2_bound⟩

/-- **Theorem 4**: Under the assumptions of Theorems 2 and 3
together with $2\ell \le n$ (the non-degeneracy regime of Theorem 1), `optimalSQGTMatrix n s c h T`
solves $B(n, \ell, \underline{\eta})$ using
$h_{\mathbf{K}} + c = \lceil \log_{s+1} \lceil \frac{n - \ell + 1}{\ell} \rceil \rceil + c$
measurements. Comparing directly against Theorem 1's lower bound
$\mathrm{LB}_{\text{Thm 1}} = \max(\lceil \log_{s+1}(n - \ell + 1) \rceil,
\lceil \frac{\ell}{2\eta_s} \rceil) \le m^*_{B(n, \ell, \underline{\eta})}$:
1. $c(2\eta_s - 4) = \ell - 1$,
2. $h_{\mathbf{K}} + \lceil \frac{\ell}{2\eta_s} \rceil \le 2 \, \mathrm{LB}_{\text{Thm 1}}
   \le 2 \, m^*_{B(n, \ell, \underline{\eta})}$,
3. $2^{h - 1}(h_{\mathbf{K}} + c) \le (2^h + 2) \, \mathrm{LB}_{\text{Thm 1}}
   \le (2^h + 2) \, m^*_{B(n, \ell, \underline{\eta})}$, and
4. for $h \ge 2$, $h_{\mathbf{K}} + c < 3 \, \mathrm{LB}_{\text{Thm 1}}
   \le 3 \, m^*_{B(n, \ell, \underline{\eta})}$. -/
theorem theorem_Optimal_SQGT_scheme {s n c h : ℕ} (T : Thresholds s n) (hs : 0 < s)
    (hh : 0 < h) (hc : 2 * (h + 1) < c)
    (hηs : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 2 ^ (h - 1) + 2)
    (h2ℓ : 2 * (c * 2 ^ h + 1) ≤ n) :
    let ℓ := c * 2 ^ h + 1
    let ηs := T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
    let hK := Nat.clog (s + 1) (((n - ℓ + 1) + ℓ - 1) / ℓ)
    let lb := max (Nat.clog (s + 1) (n - ℓ + 1)) ((ℓ + 2 * ηs - 1) / (2 * ηs))
    SolvesFixedBurst n ℓ T (optimalSQGTMatrix n s c h T) ∧
    minMeasFixed n ℓ T ≤ hK + c ∧
    c * (2 * ηs - 4) = ℓ - 1 ∧
    hK + (ℓ + 2 * ηs - 1) / (2 * ηs) ≤ 2 * lb ∧
    2 ^ (h - 1) * (hK + c) ≤ (2 ^ h + 2) * lb ∧
    (2 ≤ h → hK + c < 3 * lb) ∧
    hK + (ℓ + 2 * ηs - 1) / (2 * ηs) ≤ 2 * minMeasFixed n ℓ T ∧
    2 ^ (h - 1) * (hK + c) ≤ (2 ^ h + 2) * minMeasFixed n ℓ T ∧
    (2 ≤ h → hK + c < 3 * minMeasFixed n ℓ T) := by
  dsimp only
  set ℓ := c * 2 ^ h + 1
  set ηs := T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  set hK := Nat.clog (s + 1) (((n - ℓ + 1) + ℓ - 1) / ℓ)
  set lb := max (Nat.clog (s + 1) (n - ℓ + 1)) ((ℓ + 2 * ηs - 1) / (2 * ηs))
  have hS := theorem_Optimal_SQGT_scheme_solves T hs hh hc hηs
  dsimp only at hS
  have hη1 : T.η ⟨0, hs⟩ ≤ ℓ :=
    (T.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans
      (lastThreshold_le_burstLen T hs hh hc hηs)
  have hLB : lb ≤ minMeasFixed n ℓ T := minMeasFixed_ge_max T hs hη1 h2ℓ
  have hhK_le_lb : hK ≤ lb := hS.2.2.1.trans (le_max_left _ _)
  have hsat_le_lb : (ℓ + 2 * ηs - 1) / (2 * ηs) ≤ lb := le_max_right _ _
  have hηs_pos : 0 < ηs := T.pos ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  have h_ell_le_sat : ℓ ≤ lb * (2 * ηs) := le_mul_of_ceil_div_le (by omega) hsat_le_lb
  have h2eta_eq : 2 * ηs = 2 ^ h + 4 := by
    have hηs' : ηs = 2 ^ (h - 1) + 2 := hηs
    have hpow_split : 2 ^ h = 2 * 2 ^ (h - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hh, pow_succ']
    omega
  have h_ell_le_pow : c * 2 ^ h + 1 ≤ lb * (2 ^ h + 4) := by
    change ℓ ≤ lb * (2 ^ h + 4)
    rwa [h2eta_eq] at h_ell_le_sat
  have hHb := optimalSQGT_height_bounds hh hhK_le_lb h_ell_le_pow
  have h2_le_M : 2 * lb ≤ 2 * minMeasFixed n ℓ T := Nat.mul_le_mul_left 2 hLB
  have hpow_le_M : (2 ^ h + 2) * lb ≤ (2 ^ h + 2) * minMeasFixed n ℓ T :=
    Nat.mul_le_mul_left (2 ^ h + 2) hLB
  have h3_le_M : 3 * lb ≤ 3 * minMeasFixed n ℓ T := Nat.mul_le_mul_left 3 hLB
  have hsub_eq : c * (2 * ηs - 4) = ℓ - 1 := by
    have hsub := hS.2.2.2
    change c * (2 * ηs - 4) = c * 2 ^ h at hsub
    dsimp [ℓ]
    omega
  have hsum_le_lb : hK + (ℓ + 2 * ηs - 1) / (2 * ηs) ≤ 2 * lb := by
    have := Nat.add_le_add hhK_le_lb hsat_le_lb
    omega
  refine ⟨hS.1, hS.2.1, hsub_eq, hsum_le_lb, hHb.1, hHb.2, hsum_le_lb.trans h2_le_M,
    hHb.1.trans hpow_le_M, fun hh2 ↦ lt_of_lt_of_le (hHb.2 hh2) h3_le_M⟩

/-- Real-valued comparison for Theorem 4 against Theorem 1's
real-valued lower bound
$\mathrm{LB}_{\mathbb{R}} = \max(\log_{s+1}(n - \ell + 1), \frac{\ell}{2\eta_s}) \le
m^*_{B(n, \ell, \underline{\eta})}$:
$h_{\mathbf{K}} < \log_{s+1}(\frac{n - \ell + 1}{\ell}) + 1$,
$h_{\mathbf{K}} + \frac{\ell}{2\eta_s} \le 2 \, \mathrm{LB}_{\mathbb{R}}
\le 2 \, m^*_{B(n, \ell, \underline{\eta})}$, and
$h_{\mathbf{K}} + c < (2 + \frac{4}{2^h}) \, \mathrm{LB}_{\mathbb{R}}
\le (2 + \frac{4}{2^h}) \, m^*_{B(n, \ell, \underline{\eta})}$. -/
theorem theorem_Optimal_SQGT_scheme_real {s n c h : ℕ} (T : Thresholds s n) (hs : 0 < s)
    (hh : 0 < h) (hc : 2 * (h + 1) < c)
    (hηs : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 2 ^ (h - 1) + 2)
    (h2ℓ : 2 * (c * 2 ^ h + 1) ≤ n) :
    let ℓ := c * 2 ^ h + 1
    let ηs := T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
    let hK := Nat.clog (s + 1) (((n - ℓ + 1) + ℓ - 1) / ℓ)
    let lbReal := max (Real.logb ((s + 1 : ℕ) : ℝ) ((n - ℓ + 1 : ℕ) : ℝ))
      ((ℓ : ℝ) / (2 * (ηs : ℝ)))
    (hK : ℝ) < Real.logb ((s + 1 : ℕ) : ℝ) (((n - ℓ + 1 : ℕ) : ℝ) / (ℓ : ℝ)) + 1 ∧
    (hK : ℝ) + (ℓ : ℝ) / (2 * (ηs : ℝ)) ≤ 2 * lbReal ∧
    ((hK + c : ℕ) : ℝ) < (2 + 4 / (2 : ℝ) ^ h) * lbReal ∧
    (hK : ℝ) + (ℓ : ℝ) / (2 * (ηs : ℝ)) ≤ 2 * (minMeasFixed n ℓ T : ℝ) ∧
    ((hK + c : ℕ) : ℝ) < (2 + 4 / (2 : ℝ) ^ h) * (minMeasFixed n ℓ T : ℝ) := by
  dsimp only
  set ℓ := c * 2 ^ h + 1
  set ηs := T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  set hK := Nat.clog (s + 1) (((n - ℓ + 1) + ℓ - 1) / ℓ)
  set lbReal := max (Real.logb ((s + 1 : ℕ) : ℝ) ((n - ℓ + 1 : ℕ) : ℝ))
    ((ℓ : ℝ) / (2 * (ηs : ℝ)))
  have hS := theorem_Optimal_SQGT_scheme_solves T hs hh hc hηs
  dsimp only at hS
  have hη1 : T.η ⟨0, hs⟩ ≤ ℓ :=
    (T.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))).trans
      (lastThreshold_le_burstLen T hs hh hc hηs)
  have hLB_nat := minMeasFixed_ge_max T hs hη1 h2ℓ
  have h_log :
      (hK : ℝ) < Real.logb ((s + 1 : ℕ) : ℝ) (((n - ℓ + 1 : ℕ) : ℝ) / (ℓ : ℝ)) + 1 :=
    nat_clog_ceil_div_lt_real_logb_add_one (by omega : 1 < s + 1) (Nat.succ_pos _) (by omega)
  have h_div_le_lb : (ℓ : ℝ) / (2 * (ηs : ℝ)) ≤ lbReal := le_max_right _ _
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ h := by positivity
  have hηs_pos : (0 : ℝ) < (ηs : ℝ) := by exact_mod_cast T.pos ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  have h2eta_eq : 2 * ηs = 2 ^ h + 4 := by
    have hηs' : ηs = 2 ^ (h - 1) + 2 := hηs
    have hpow_split : 2 ^ h = 2 * 2 ^ (h - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hh, pow_succ']
    omega
  have h2eta_R : 2 * (ηs : ℝ) = (2 : ℝ) ^ h + 4 := by exact_mod_cast h2eta_eq
  have h_one_lt_div : (1 : ℝ) < (ℓ : ℝ) / (2 * (ηs : ℝ)) := by
    rw [one_lt_div (by positivity)]
    have h2pow_ge : 2 ≤ 2 ^ h := by
      have : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right Nat.two_pos hh
      simpa using this
    have h5_mul : 5 * 2 ^ h ≤ c * 2 ^ h := Nat.mul_le_mul_right (2 ^ h) (by omega)
    have h_nat : 2 * ηs < ℓ := by dsimp [ℓ]; omega
    exact_mod_cast h_nat
  have hK_le_lbReal : (hK : ℝ) ≤ lbReal := by
    rcases le_or_gt hK 1 with hk1 | hk2
    · have hk1R : (hK : ℝ) ≤ 1 := by exact_mod_cast hk1
      exact hk1R.trans ((le_of_lt h_one_lt_div).trans h_div_le_lb)
    · have hpow_lt_quot : (s + 1) ^ (hK - 1) < ((n - ℓ + 1) + ℓ - 1) / ℓ := by
        by_contra hle
        have hge : ((n - ℓ + 1) + ℓ - 1) / ℓ ≤ (s + 1) ^ (hK - 1) := Nat.le_of_not_lt hle
        have hclog : hK ≤ hK - 1 := (Nat.clog_le_iff_le_pow (by omega : 1 < s + 1)).mpr hge
        omega
      have hmul_lt : (s + 1) ^ (hK - 1) * ℓ < n - ℓ + 1 := by
        by_contra hle
        have hm_le : n - ℓ + 1 ≤ (s + 1) ^ (hK - 1) * ℓ := Nat.le_of_not_lt hle
        have hdiv_le : ((n - ℓ + 1) + ℓ - 1) / ℓ ≤ (s + 1) ^ (hK - 1) := by
          refine (Nat.div_le_iff_le_mul_add_pred (Nat.succ_pos _)).mpr ?_
          rw [Nat.mul_comm ℓ _]
          omega
        omega
      have hs_lt_ℓ : s + 1 ≤ ℓ := by
        have hs_le_η : s ≤ 2 ^ (h - 1) + 2 := by
          have hidx : s - 1 + 1 ≤ ηs := T.idx_add_one_le ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
          omega
        have hpow_le : 2 ^ (h - 1) ≤ 2 ^ h := Nat.pow_le_pow_right Nat.two_pos (by omega)
        have h2pow_ge : 2 ≤ 2 ^ h := by
          have : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right Nat.two_pos hh
          simpa using this
        have h5_mul : 5 * 2 ^ h ≤ c * 2 ^ h := Nat.mul_le_mul_right (2 ^ h) (by omega)
        dsimp [ℓ]; omega
      have hpow_lt : (s + 1) ^ hK < n - ℓ + 1 := by
        calc
          (s + 1) ^ hK = (s + 1) ^ ((hK - 1) + 1) := by congr 1; omega
          _ = (s + 1) ^ (hK - 1) * (s + 1) := pow_succ _ _
          _ ≤ (s + 1) ^ (hK - 1) * ℓ := Nat.mul_le_mul_left _ hs_lt_ℓ
          _ < n - ℓ + 1 := hmul_lt
      have hK_lt_log : (hK : ℝ) < Real.logb ((s + 1 : ℕ) : ℝ) ((n - ℓ + 1 : ℕ) : ℝ) := by
        refine (Real.lt_logb_iff_rpow_lt (by exact_mod_cast (by omega : 1 < s + 1))
          (by exact_mod_cast (Nat.succ_pos (n - ℓ)))).mpr ?_
        rw [Real.rpow_natCast]
        exact_mod_cast hpow_lt
      exact (le_of_lt hK_lt_log).trans (le_max_left _ _)
  have h_c_lt : (c : ℝ) < (1 + 4 / (2 : ℝ) ^ h) * lbReal := by
    have h1 : (ℓ : ℝ) ≤ lbReal * (2 * (ηs : ℝ)) := (div_le_iff₀ (by positivity)).mp h_div_le_lb
    have h2 : (ℓ : ℝ) = (c : ℝ) * (2 : ℝ) ^ h + 1 := by dsimp [ℓ]; push_cast; ring
    rw [h2, h2eta_R] at h1
    have h3 : (c : ℝ) * (2 : ℝ) ^ h < lbReal * ((2 : ℝ) ^ h + 4) := by linarith
    have h4 : lbReal * ((2 : ℝ) ^ h + 4) = ((1 + 4 / (2 : ℝ) ^ h) * lbReal) * (2 : ℝ) ^ h := by
      field_simp [ne_of_gt h2pow_pos]
    rw [h4] at h3
    exact lt_of_mul_lt_mul_right h3 (le_of_lt h2pow_pos)
  have h_lb_le_M : lbReal ≤ (minMeasFixed n ℓ T : ℝ) := by
    have hlog_le_M : Real.logb ((s + 1 : ℕ) : ℝ) ((n - ℓ + 1 : ℕ) : ℝ) ≤
        (minMeasFixed n ℓ T : ℝ) := by
      have hclog_le : Nat.clog (s + 1) (n - ℓ + 1) ≤ minMeasFixed n ℓ T :=
        (le_max_left _ _).trans hLB_nat
      have hpow : n - ℓ + 1 ≤ (s + 1) ^ minMeasFixed n ℓ T :=
        (Nat.le_pow_clog (by omega : 1 < s + 1) (n - ℓ + 1)).trans
          (Nat.pow_le_pow_right (by omega : 1 ≤ s + 1) hclog_le)
      exact real_logb_le_of_le_pow (by omega) (Nat.succ_pos _) hpow
    have hdiv_le_M : (ℓ : ℝ) / (2 * (ηs : ℝ)) ≤ (minMeasFixed n ℓ T : ℝ) := by
      have hsat : (ℓ + 2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 1) /
          (2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) ≤ minMeasFixed n ℓ T :=
        (le_max_right _ _).trans hLB_nat
      have hηs_nat_pos : 0 < T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ :=
        T.pos ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
      have hmul : ℓ ≤ minMeasFixed n ℓ T * (2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) :=
        le_mul_of_ceil_div_le (by omega) hsat
      have h := real_div_le_of_nat_le_mul (by omega) hmul
      rw [Nat.cast_mul, Nat.cast_ofNat] at h
      exact h
    exact max_le hlog_le_M hdiv_le_M
  have h_factor_pos : (0 : ℝ) < 2 + 4 / (2 : ℝ) ^ h := by positivity
  refine ⟨h_log, by linarith, ?_, by linarith, ?_⟩
  · push_cast
    linarith
  · push_cast
    nlinarith

/-! ### Single-Largest-Threshold Reduction and Regime Comparison (Remark 1) -/

/-- The single-threshold Sketch-and-Refine matrix depending only on the largest threshold $\eta_s$,
instantiating `optimalSQGTMatrix` on `singleLargestThreshold T hs : Thresholds 1 n`. -/
def singleThresholdSQGTMatrix (n s c h : ℕ) (T : Thresholds s n) (hs : 0 < s) :
    Fin (Nat.clog 2 (((n - (c * 2 ^ h + 1) + 1) + (c * 2 ^ h + 1) - 1) /
      (c * 2 ^ h + 1)) + c) → Fin n → ℕ :=
  optimalSQGTMatrix n 1 c h (singleLargestThreshold T hs)

theorem isBinaryMatrix_singleThresholdSQGTMatrix (n s c h : ℕ) (T : Thresholds s n)
    (hs : 0 < s) :
    IsBinaryMatrix (singleThresholdSQGTMatrix n s c h T hs) :=
  isBinaryMatrix_optimalSQGTMatrix n 1 c h (singleLargestThreshold T hs)

/-- **Remark 1 (Single-Threshold Correctness)**: Both the
refinement component `generalRefinementMatrix n c h` and the combined matrix
`singleThresholdSQGTMatrix n s c h T hs` depend only on $\eta_s$: `singleThresholdSQGTMatrix`
solves both the single-threshold problem $B(n, \ell, (\eta_s))$ and the full multi-threshold
problem $B(n, \ell, \underline{\eta})$, yielding $m^*_{B(n, \ell, \underline{\eta})} \le
\lceil \log_2 \lceil \frac{n - \ell + 1}{\ell} \rceil \rceil + c$. -/
theorem remark_single_largest_threshold {s n c h : ℕ} (T : Thresholds s n) (hs : 0 < s)
    (hh : 0 < h) (hc : 2 * (h + 1) < c)
    (hηs : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 2 ^ (h - 1) + 2) :
    let ℓ := c * 2 ^ h + 1
    let hK₁ := Nat.clog 2 (((n - ℓ + 1) + ℓ - 1) / ℓ)
    DistinguishesBurstsLt (2 * ℓ) n ℓ (singleLargestThreshold T hs)
      (generalRefinementMatrix n c h) ∧
    SolvesFixedBurst n ℓ (singleLargestThreshold T hs)
      (singleThresholdSQGTMatrix n s c h T hs) ∧
    SolvesFixedBurst n ℓ T (singleThresholdSQGTMatrix n s c h T hs) ∧
    minMeasFixed n ℓ T ≤ hK₁ + c := by
  dsimp only
  set ℓ := c * 2 ^ h + 1
  have hRef1 := (theorem_General_Refined (n := n) (c := c) (h := h)
    (singleLargestThreshold T hs) Nat.one_pos hh hc hηs).1
  have hSol1 := (theorem_Optimal_SQGT_scheme_solves (n := n) (c := c) (h := h)
    (singleLargestThreshold T hs) Nat.one_pos hh hc hηs).1
  have hSolFull := solvesFixedBurst_of_singleLargestThreshold hs hSol1
  exact ⟨hRef1, hSol1, hSolFull, minMeasFixed_le_of_solves hSolFull⟩

/-- **Remark 1 (Parameter Regime Comparison)**: When
$\ell \ge 2\eta_s \lceil \log_2(n) \rceil$ and $2\ell \le n$, the single-threshold height
$h_{\mathbf{K}_1} + c$ satisfies $h_{\mathbf{K}_1} \le \lceil \log_2(n) \rceil < c$,
$m^*_{B(n, \ell, \underline{\eta})} \ge \lceil \log_2(n) \rceil$, and the same constant-factor
optimality bounds relative to both the multi-threshold lower bound
$m^*_{B(n, \ell, \underline{\eta})}$ and the multi-threshold scheme height $h_{\mathbf{K}} + c$:
1. $h_{\mathbf{K}_1} + c < 2c \le 2(h_{\mathbf{K}} + c)$,
2. $2^{h - 1}(h_{\mathbf{K}_1} + c) \le (2^h + 2) \, m^*_{B(n, \ell, \underline{\eta})}$, and
3. for $h \ge 2$, $h_{\mathbf{K}_1} + c < 3 \, m^*_{B(n, \ell, \underline{\eta})}$. -/
theorem remark_single_largest_threshold_regime {s n c h : ℕ} (T : Thresholds s n) (hs : 0 < s)
    (hh : 0 < h) (hc : 2 * (h + 1) < c)
    (hηs : T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 2 ^ (h - 1) + 2)
    (h2ℓ : 2 * (c * 2 ^ h + 1) ≤ n)
    (hreg : 2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ * Nat.clog 2 n ≤ c * 2 ^ h + 1) :
    let ℓ := c * 2 ^ h + 1
    let hK := Nat.clog (s + 1) (((n - ℓ + 1) + ℓ - 1) / ℓ)
    let hK₁ := Nat.clog 2 (((n - ℓ + 1) + ℓ - 1) / ℓ)
    hK₁ ≤ Nat.clog 2 n ∧
    Nat.clog 2 n < c ∧
    Nat.clog 2 n ≤ minMeasFixed n ℓ T ∧
    hK₁ + c < 2 * (hK + c) ∧
    2 ^ (h - 1) * (hK₁ + c) ≤ (2 ^ h + 2) * minMeasFixed n ℓ T ∧
    (2 ≤ h → hK₁ + c < 3 * minMeasFixed n ℓ T) := by
  dsimp only
  have hM := optimalSQGT_le_minMeas_mul T hs hh hc hηs h2ℓ
  dsimp only at hM
  have hηs_pos : 0 < T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ :=
    T.pos ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  have hclog2_le_sat :
      Nat.clog 2 n ≤
        (c * 2 ^ h + 1) / (2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) :=
    (Nat.le_div_iff_mul_le (by omega : 0 < 2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩)).mpr
      (by rw [Nat.mul_comm]; exact hreg)
  have hdiv_le_ceil :
      (c * 2 ^ h + 1) / (2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) ≤
        ((c * 2 ^ h + 1) + 2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 1) /
          (2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) :=
    Nat.div_le_div_right (by omega)
  have hclog2_le_M : Nat.clog 2 n ≤ minMeasFixed n (c * 2 ^ h + 1) T :=
    (hclog2_le_sat.trans hdiv_le_ceil).trans hM.2.1
  have hhK₁_le_clog2 :
      Nat.clog 2 (((n - (c * 2 ^ h + 1) + 1) + (c * 2 ^ h + 1) - 1) /
        (c * 2 ^ h + 1)) ≤ Nat.clog 2 n :=
    Nat.clog_mono_right 2 (ceil_sub_div_le_of_le (by omega) (Nat.succ_pos _))
  have hhK₁_le_M :
      Nat.clog 2 (((n - (c * 2 ^ h + 1) + 1) + (c * 2 ^ h + 1) - 1) /
        (c * 2 ^ h + 1)) ≤ minMeasFixed n (c * 2 ^ h + 1) T :=
    hhK₁_le_clog2.trans hclog2_le_M
  have hpow_split : 2 ^ h = 2 * 2 ^ (h - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hh, pow_succ']
  have h2eta_eq : 2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 2 ^ h + 4 := by
    rw [hηs]; omega
  have hclog2_lt_c : Nat.clog 2 n < c := by
    have hmul1 : (2 ^ h + 4) * Nat.clog 2 n ≤ c * 2 ^ h + 1 := by
      simpa [h2eta_eq] using hreg
    have hlt_pow : Nat.clog 2 n * 2 ^ h < c * 2 ^ h := by
      have : (2 ^ h + 4) * Nat.clog 2 n = Nat.clog 2 n * 2 ^ h + 4 * Nat.clog 2 n := by ring
      have hK2_pos : 1 ≤ Nat.clog 2 n :=
        (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by simpa using (by omega : 1 < n))
      omega
    exact Nat.lt_of_mul_lt_mul_right hlt_pow
  have hHb := optimalSQGT_height_bounds hh hhK₁_le_M hM.2.2.2
  exact ⟨hhK₁_le_clog2, hclog2_lt_c, hclog2_le_M, by omega, hHb.1, hHb.2⟩

/-! ### Real-Valued `Real.logb` Bridges for Theorems 1 and 7 -/

/-- Real-valued fixed-length lower bound of Theorem 1:
$\max\left(\log_{s+1}(n - \ell + 1), \frac{\ell}{2\eta_s}\right) \le
m^*_{B(n, \ell, \underline{\eta})}$. -/
theorem theorem_LB_fix_real {n ℓ s : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hη : T.η ⟨0, hs⟩ ≤ ℓ) (h2ℓ : 2 * ℓ ≤ n) :
    max (Real.logb ((s + 1 : ℕ) : ℝ) ((n - ℓ + 1 : ℕ) : ℝ))
      ((ℓ : ℝ) / (2 * (T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ : ℝ))) ≤
      (minMeasFixed n ℓ T : ℝ) := by
  have hLB := minMeasFixed_ge_max T hs hη h2ℓ
  have hLB_log : Nat.clog (s + 1) (n - ℓ + 1) ≤ minMeasFixed n ℓ T := (le_max_left _ _).trans hLB
  have hLB_sat : (ℓ + 2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 1) /
      (2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) ≤ minMeasFixed n ℓ T :=
    (le_max_right _ _).trans hLB
  have hpow : n - ℓ + 1 ≤ (s + 1) ^ minMeasFixed n ℓ T :=
    (Nat.le_pow_clog (by omega : 1 < s + 1) (n - ℓ + 1)).trans
      (Nat.pow_le_pow_right (by omega : 1 ≤ s + 1) hLB_log)
  have h1 : Real.logb ((s + 1 : ℕ) : ℝ) ((n - ℓ + 1 : ℕ) : ℝ) ≤ (minMeasFixed n ℓ T : ℝ) :=
    real_logb_le_of_le_pow (by omega) (Nat.succ_pos _) hpow
  have hηs_pos : 0 < T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ :=
    T.pos ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  have hmul : ℓ ≤ minMeasFixed n ℓ T * (2 * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩) :=
    le_mul_of_ceil_div_le (by omega) hLB_sat
  have h2 := real_div_le_of_nat_le_mul (by omega) hmul
  push_cast at h2
  exact max_le h1 h2

/-- Real-valued bounded-length lower bound of Theorem 1:
$\max\left(\log_2(n), \frac{\ell}{\eta_s}\right) \le m^*_{B(n, \le \ell, \underline{\eta})}$. -/
theorem theorem_LB_variable_real {n ℓ s : ℕ} (T : Thresholds s n)
    (hs : 0 < s) (hη : T.η ⟨0, hs⟩ = 1) (hℓ : 0 < ℓ) (hℓn : ℓ ≤ n) (hn2 : 2 ≤ n) :
    max (Real.logb 2 (n : ℝ))
      ((ℓ : ℝ) / (T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ : ℝ)) ≤
      (minMeasBounded n ℓ T : ℝ) := by
  have hLB := minMeasBounded_ge_max T hs hη hℓ hℓn hn2
  have hLB_log : Nat.clog 2 n ≤ minMeasBounded n ℓ T := (le_max_left _ _).trans hLB
  have hLB_sat : (ℓ + T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ - 1) /
      T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ ≤ minMeasBounded n ℓ T :=
    (le_max_right _ _).trans hLB
  have hpow : n ≤ 2 ^ minMeasBounded n ℓ T :=
    (Nat.le_pow_clog Nat.one_lt_two n).trans (Nat.pow_le_pow_right Nat.two_pos hLB_log)
  have h1 : Real.logb 2 (n : ℝ) ≤ (minMeasBounded n ℓ T : ℝ) := by
    simpa using real_logb_le_of_le_pow Nat.one_lt_two (by omega) hpow
  have hηs_pos : 0 < T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ :=
    T.pos ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩
  have hmul : ℓ ≤ minMeasBounded n ℓ T * T.η ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ :=
    le_mul_of_ceil_div_le hηs_pos hLB_sat
  have h2 := real_div_le_of_nat_le_mul hηs_pos hmul
  exact max_le h1 h2

/-- Real-valued measurement bound of Theorem 7:
for $0 < s < \ell \le n$, the Colbourn saturation matrix $\mathbf{C}$ has strictly fewer than
$\frac{2\ell}{s} + 2\log_2(n) + 3$ rows and at most
$4 \max(\lceil \log_2(n) \rceil, \lceil \ell / s \rceil)$ rows. -/
theorem theorem_changes_colbourn_code_real {n ℓ s : ℕ} (hs : 0 < s) (hsl : s < ℓ) (hℓn : ℓ ≤ n) :
    let hsn := Nat.le_of_lt (Nat.lt_of_lt_of_le hsl hℓn)
    let rows := Nat.clog 2 ((n + ℓ - 1) / ℓ) + ((2 * ℓ + s - 1) / s + (Nat.clog 2 n + 1))
    SolvesBoundedBurst n ℓ (saturationThresholds s n hsn) (colbournSaturationMatrix n ℓ s) ∧
    (rows : ℝ) < (2 * (ℓ : ℝ)) / (s : ℝ) + 2 * Real.logb 2 (n : ℝ) + 3 ∧
    (minMeasBounded n ℓ (saturationThresholds s n hsn) : ℝ) <
      (2 * (ℓ : ℝ)) / (s : ℝ) + 2 * Real.logb 2 (n : ℝ) + 3 ∧
    rows ≤ 4 * max (Nat.clog 2 n) ((ℓ + s - 1) / s) := by
  dsimp only
  have hn_pos : 0 < n := by omega
  have h1 : (Nat.clog 2 ((n + ℓ - 1) / ℓ) : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have hle : (Nat.clog 2 ((n + ℓ - 1) / ℓ) : ℝ) ≤ (Nat.log 2 n : ℝ) := by
      exact_mod_cast clog_ceil_div_le_log (n := n) (by omega)
    exact hle.trans (by simpa using nat_log_le_real_logb Nat.one_lt_two hn_pos)
  have h2 : (((2 * ℓ + s - 1) / s : ℕ) : ℝ) < (2 * (ℓ : ℝ)) / (s : ℝ) + 1 := by
    simpa using real_ceil_div_lt_div_add_one (a := 2 * ℓ) (b := s) hs
  have h3 : (Nat.clog 2 n : ℝ) < Real.logb 2 (n : ℝ) + 1 := by
    simpa using nat_clog_lt_real_logb_add_one Nat.one_lt_two hn_pos
  have hrows_real :
      ((Nat.clog 2 ((n + ℓ - 1) / ℓ) + ((2 * ℓ + s - 1) / s + (Nat.clog 2 n + 1)) : ℕ) : ℝ) <
        (2 * (ℓ : ℝ)) / (s : ℝ) + 2 * Real.logb 2 (n : ℝ) + 3 := by
    push_cast
    linarith
  have hmin_le :
      (minMeasBounded n ℓ
        (saturationThresholds s n (Nat.le_of_lt (Nat.lt_of_lt_of_le hsl hℓn))) : ℝ) ≤
      ((Nat.clog 2 ((n + ℓ - 1) / ℓ) + ((2 * ℓ + s - 1) / s + (Nat.clog 2 n + 1)) : ℕ) : ℝ) := by
    exact_mod_cast minMeasBounded_saturation_le_of_lt hs hsl hℓn
  refine ⟨theorem_changes_colbourn_code hs hsl hℓn, hrows_real, lt_of_le_of_lt hmin_le hrows_real,
    colbournSaturationMatrix_rows_le_four_mul_max hs hsl hℓn⟩

/-! ### Concrete Joint Non-Vacuity Benchmarks -/

/-- Benchmark threshold sequence $\underline{\eta} = (1, 2, 4)$ for $s = 3$ and $n = 120$. -/
def benchmarkThresholds120 : Thresholds 3 120 where
  η i := if i.1 = 0 then 1 else if i.1 = 1 then 2 else 4
  pos i := by fin_cases i <;> decide
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> revert hij <;> decide
  le_n i := by fin_cases i <;> decide

/-- Concrete non-vacuity verification of Theorems 1, 2, 3, 4, and Remark 1 on
$n = 120$, $s = 3$, $h = 2$, $c = 7$, $\ell = 29$, and $\underline{\eta} = (1, 2, 4)$:
- `optimalSQGTMatrix 120 3 7 2 benchmarkThresholds120` has height $1 + 7 = 8$ and solves
  $B(120, 29, (1, 2, 4))$,
- `singleThresholdSQGTMatrix 120 3 7 2 benchmarkThresholds120 _` has height $2 + 7 = 9$ and
  solves both $B(120, 29, (4))$ and $B(120, 29, (1, 2, 4))$, and
- $4 \le m^*_{B(120, 29, (1, 2, 4))} \le 8 = 2 \cdot 4$. -/
theorem benchmark_optimalSQGT_120_29 :
    SolvesFixedBurst 120 29 benchmarkThresholds120
      (optimalSQGTMatrix 120 3 7 2 benchmarkThresholds120) ∧
    SolvesFixedBurst 120 29 (singleLargestThreshold benchmarkThresholds120 (by decide))
      (singleThresholdSQGTMatrix 120 3 7 2 benchmarkThresholds120 (by decide)) ∧
    SolvesFixedBurst 120 29 benchmarkThresholds120
      (singleThresholdSQGTMatrix 120 3 7 2 benchmarkThresholds120 (by decide)) ∧
    4 ≤ minMeasFixed 120 29 benchmarkThresholds120 ∧
    minMeasFixed 120 29 benchmarkThresholds120 ≤ 8 := by
  have hT4 := theorem_Optimal_SQGT_scheme (n := 120) (c := 7) (h := 2) benchmarkThresholds120
    (by decide) (by decide) (by decide) rfl (by decide)
  have hRem := remark_single_largest_threshold (n := 120) (c := 7) (h := 2)
    benchmarkThresholds120 (by decide) (by decide) (by decide) rfl
  have hLB := minMeasFixed_ge_max (n := 120) (ℓ := 29) benchmarkThresholds120
    (by decide) (by decide) (by decide)
  have hLB_val :
      max (Nat.clog (3 + 1) (120 - 29 + 1))
        ((29 + 2 * benchmarkThresholds120.η ⟨3 - 1, by decide⟩ - 1) /
          (2 * benchmarkThresholds120.η ⟨3 - 1, by decide⟩)) = 4 := by
    decide
  have h4 : 4 ≤ minMeasFixed 120 29 benchmarkThresholds120 := hLB_val ▸ hLB
  have hK_val :
      Nat.clog (3 + 1) (((120 - (7 * 2 ^ 2 + 1) + 1) + (7 * 2 ^ 2 + 1) - 1) /
        (7 * 2 ^ 2 + 1)) + 7 = 8 := by
    decide
  exact ⟨hT4.1, hRem.2.1, hRem.2.2.1, h4, hK_val ▸ hT4.2.1⟩

/-- Benchmark threshold sequence $\underline{\eta} = (1, 2, 4)$ for $s = 3$ and $n = 128$. -/
def benchmarkThresholds128 : Thresholds 3 128 where
  η i := if i.1 = 0 then 1 else if i.1 = 1 then 2 else 4
  pos i := by fin_cases i <;> decide
  strictMono i j hij := by fin_cases i <;> fin_cases j <;> revert hij <;> decide
  le_n i := by fin_cases i <;> decide

/-- Concrete non-vacuity verification of the Remark 1 parameter regime
$\ell \ge 2\eta_s \lceil \log_2 n \rceil$ on $n = 128$, $s = 3$, $h = 2$, $c = 15$,
$\ell = 61$, and $\underline{\eta} = (1, 2, 4)$:
`singleThresholdSQGTMatrix` has height $1 + 15 = 16$ and solves $B(128, 61, (1, 2, 4))$, with
$7 \le m^*_{B(128, 61, (1, 2, 4))} \le 16$. -/
theorem benchmark_remark_128_61 :
    SolvesFixedBurst 128 61 benchmarkThresholds128
      (singleThresholdSQGTMatrix 128 3 15 2 benchmarkThresholds128 (by decide)) ∧
    7 ≤ minMeasFixed 128 61 benchmarkThresholds128 ∧
    minMeasFixed 128 61 benchmarkThresholds128 ≤ 16 := by
  have hRem := remark_single_largest_threshold (n := 128) (c := 15) (h := 2)
    benchmarkThresholds128 (by decide) (by decide) (by decide) rfl
  have hReg := remark_single_largest_threshold_regime (n := 128) (c := 15) (h := 2)
    benchmarkThresholds128 (by decide) (by decide) (by decide) rfl (by decide) (by decide)
  have hK₁_val :
      Nat.clog 2 (((128 - (15 * 2 ^ 2 + 1) + 1) + (15 * 2 ^ 2 + 1) - 1) /
        (15 * 2 ^ 2 + 1)) + 15 = 16 := by
    decide
  have hclog_val : Nat.clog 2 128 = 7 := by decide
  exact ⟨hRem.2.2.1, hclog_val ▸ hReg.2.2.1, hK₁_val ▸ hRem.2.2.2⟩

/-- Concrete non-vacuity verification of Theorems 1 and 7 on $n = 16$, $s = 2$, and $\ell = 5$:
`colbournSaturationMatrix 16 5 2` has height $2 + 5 + 5 = 12$ and solves
$B(16, \le 5, (1, 2))$, with $4 \le m^*_{B(16, \le 5, (1, 2))} \le 12 \le 4 \cdot 4$. -/
theorem benchmark_colbourn_16_5 :
    SolvesBoundedBurst 16 5 (saturationThresholds 2 16 (by decide))
      (colbournSaturationMatrix 16 5 2) ∧
    4 ≤ minMeasBounded 16 5 (saturationThresholds 2 16 (by decide)) ∧
    minMeasBounded 16 5 (saturationThresholds 2 16 (by decide)) ≤ 12 := by
  have hC := theorem_changes_colbourn_code (n := 16) (ℓ := 5) (s := 2)
    (by decide) (by decide) (by decide)
  have hLB := minMeasBounded_ge_max (n := 16) (ℓ := 5) (saturationThresholds 2 16 (by decide))
    (by decide) rfl (by decide) (by decide) (by decide)
  have hLB_val :
      max (Nat.clog 2 16)
        ((5 + (saturationThresholds 2 16 (by decide)).η ⟨2 - 1, by decide⟩ - 1) /
          (saturationThresholds 2 16 (by decide)).η ⟨2 - 1, by decide⟩) = 4 := by
    decide
  have hRows :
      Nat.clog 2 ((16 + 5 - 1) / 5) + ((2 * 5 + 2 - 1) / 2 + (Nat.clog 2 16 + 1)) = 12 := by
    decide
  exact ⟨hC, hLB_val ▸ hLB, hRows ▸ minMeasBounded_le_of_solves hC⟩

attribute [nolint defsWithUnderscore] optimalSQGTMatrix singleThresholdSQGTMatrix
  benchmarkThresholds120 benchmarkThresholds128

end Papers.arxiv_2304_01365
