module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaoyu Li, Zhongquan Tan, "The limit
   theorems on extreme order statistics and partial sums of i.i.d. random variables",
   arXiv:2312.09499v1, https://arxiv.org/abs/2312.09499v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09499.Defs

import PaperLib.Probability.SelfNormalized.BoundedTail
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.ConditionalProbability

/-!
# Auxiliary Almost-Sure and Anti-Concentration Bounds (Lemmas 3.2–3.3)

Supporting results for Section 3 of Li and Tan (`arXiv:2312.09499`):

1. `Papers.«arxiv-2312.09499».lemma_3_2_csaki_gonchigdanzan`: the Csáki–Gonchigdanzan almost-sure
   logarithmic law of large numbers (Lemma 3.2, citing Csáki and Gonchigdanzan 2002, Lemma 3.1).
2. `Papers.«arxiv-2312.09499».kthMaxRange_lt_kthMax_prob_le` and
   `Papers.«arxiv-2312.09499».lemma_3_3_kth_max_block_prob`: the block order-statistic comparison
   bound `P(M_m^{(k)} > M_{m,n}^{(k)}) ≤ k m / n` (Lemma 3.3, citing Peng et al. 2009, Lemma 1).
3. `Papers.«arxiv-2312.09499».prob_abs_partialSumRange_sub_le`: unconditional $L^2$ i.i.d.
   partial-sum interval anti-concentration bound via symmetrization, truncation conditioning, and
   Berry–Esseen (`ProbabilityTheory.pi_interval_prob_le_berryEsseen`).

## Source correspondence

- `main.tex` (`arXiv:2312.09499`, Section 3):
  - Lemma 3.2 (lines 478–494): `lemma_3_2_csaki_gonchigdanzan`.
  - Lemma 3.3 (lines 496–500): `kthMaxRange_lt_kthMax_prob_le`,
    `lemma_3_3_kth_max_block_prob`.
  - Section 3 partial-sum small-ball control (lines 553–559):
    `prob_abs_partialSumRange_sub_le`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set Topology TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2312_09499

/-! ### 1. Lemma 3.2: Csáki–Gonchigdanzan Almost-Sure Logarithmic LLN -/

/-- Harmonic step upper bound `1 / n ≤ log n - log (n - 1)` for `n ≥ 2`. -/
private lemma one_div_le_log_sub_log_pred {n : ℕ} (hn : 2 ≤ n) :
    (1 : ℝ) / (n : ℝ) ≤ Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpred_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by simp [Nat.cast_sub (by omega : 1 ≤ n)]
  have hexp : ((n - 1 : ℕ) : ℝ) / (n : ℝ) ≤ Real.exp (-((1 : ℝ) / (n : ℝ))) := by
    rw [hcast, sub_div, div_self hn_pos.ne']
    linarith [Real.add_one_le_exp (-((1 : ℝ) / (n : ℝ)))]
  have hlog := (Real.log_le_iff_le_exp (div_pos hpred_pos hn_pos)).mpr hexp
  rw [Real.log_div hpred_pos.ne' hn_pos.ne'] at hlog; linarith

/-- Telescoping harmonic tail bound `∑_{n ∈ Ioc a b} 1 / n ≤ log b - log a` for `1 ≤ a ≤ b`. -/
private lemma sum_Ioc_one_div_le_log_sub {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Ioc a b, (1 : ℝ) / (n : ℝ) ≤ Real.log (b : ℝ) - Real.log (a : ℝ) := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hunion : Finset.Ioc a b ∪ {b + 1} = Finset.Ioc a (b + 1) := by
        ext x; simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_singleton]; omega
      rw [← hunion, Finset.sum_union (by simp), Finset.sum_singleton]
      have hstep := one_div_le_log_sub_log_pred (by omega : 2 ≤ b + 1)
      have hpred : (b + 1 - 1 : ℕ) = b := by omega
      rw [hpred] at hstep; linarith [ih (Nat.lt_succ_iff.mp hlt)]

/-- Locating an integer `N ≥ f K` inside a step `[f k, f (k + 1)]` of a monotone divergent
sequence `f : ℕ → ℕ`. -/
private lemma exists_nat_step_between {f : ℕ → ℕ}
    (htop : Tendsto f atTop atTop) {K N : ℕ} (hKN : f K ≤ N) :
    ∃ k : ℕ, K ≤ k ∧ f k ≤ N ∧ N ≤ f (k + 1) := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htop.eventually_gt_atTop N)
  let S := (Finset.Icc K (max K M)).filter (fun k ↦ f k ≤ N)
  have hK_mem : K ∈ S := Finset.mem_filter.mpr ⟨Finset.left_mem_Icc.mpr (le_max_left K M), hKN⟩
  let k := S.max' ⟨K, hK_mem⟩
  obtain ⟨hk_icc, hfk_le⟩ := Finset.mem_filter.mp (Finset.max'_mem S ⟨K, hK_mem⟩)
  obtain ⟨hKk, _⟩ := Finset.mem_Icc.mp hk_icc
  have hk_lt_M : k < M := by
    by_contra hge; exact not_lt.mpr hfk_le (hM k (not_lt.mp hge))
  refine ⟨k, hKk, hfk_le, ?_⟩
  by_contra hgt
  exact Nat.not_succ_le_self k (Finset.le_max' S (k + 1) (Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_max_of_le_right (by omega)⟩, le_of_not_ge hgt⟩))

/-- Double-exponential subsequence `N_k = ⌈exp(exp(k^β))⌉₊` used in Lemma 3.2. -/
private def csakiSubseq (β : ℝ) (k : ℕ) : ℕ :=
  ⌈Real.exp (Real.exp ((k : ℝ) ^ β))⌉₊

private lemma csakiSubseq_monotone {β : ℝ} (hβ : 0 < β) : Monotone (csakiSubseq β) := fun j _ hjk ↦
  Nat.ceil_mono (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr
    (Real.rpow_le_rpow (Nat.cast_nonneg j) (Nat.cast_le.mpr hjk) hβ.le)))

private lemma tendsto_csakiSubseq {β : ℝ} (hβ : 0 < β) :
    Tendsto (csakiSubseq β) atTop atTop :=
  tendsto_nat_ceil_atTop.comp (Real.tendsto_exp_atTop.comp
    (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hβ).comp tendsto_natCast_atTop_atTop)))

private lemma csakiSubseq_lower_bounds {β : ℝ} (hβ : 0 < β) {k : ℕ} (hk : 2 ≤ k) :
    4 ≤ csakiSubseq β k ∧
      Real.exp ((k : ℝ) ^ β) ≤ Real.log (csakiSubseq β k : ℝ) ∧
      (k : ℝ) ^ β ≤ Real.log (Real.log (csakiSubseq β k : ℝ)) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hexp2 : Real.exp (Real.exp 1) ≤ Real.exp (Real.exp ((k : ℝ) ^ β)) :=
    Real.exp_le_exp.mpr (Real.exp_le_exp.mpr (Real.one_le_rpow hk1 hβ.le))
  have hceil : Real.exp (Real.exp ((k : ℝ) ^ β)) ≤ (csakiSubseq β k : ℝ) := Nat.le_ceil _
  have hfour_real : (4 : ℝ) < (csakiSubseq β k : ℝ) := by
    have he1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have h4 : (4 : ℝ) < Real.exp 2 := by
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      linarith [mul_self_lt_mul_self (by norm_num : (0 : ℝ) ≤ 2) he1]
    exact lt_of_lt_of_le (h4.trans (Real.exp_lt_exp.mpr he1)) (hexp2.trans hceil)
  have hfour : 4 ≤ csakiSubseq β k := by
    by_contra hlt
    have : (csakiSubseq β k : ℝ) ≤ 3 := by exact_mod_cast (by omega : csakiSubseq β k ≤ 3)
    linarith
  have hlog1 : Real.exp ((k : ℝ) ^ β) ≤ Real.log (csakiSubseq β k : ℝ) :=
    (Real.le_log_iff_exp_le (by positivity)).mpr hceil
  exact ⟨hfour, hlog1,
    (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hlog1)).mpr hlog1⟩

private lemma tendsto_log_csakiSubseq_ratio {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Tendsto (fun k : ℕ ↦
      Real.log (csakiSubseq β (k + 1) : ℝ) / Real.log (csakiSubseq β k : ℝ))
      atTop (𝓝 1) := by
  have hdiff : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ β - (k : ℝ) ^ β) atTop (𝓝 0) := by
    have hupper : Tendsto (fun k : ℕ ↦ β * (k : ℝ) ^ (β - 1)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ β * (k : ℝ) ^ (-(1 - β))) atTop (𝓝 0) := by
        simpa using ((tendsto_rpow_neg_atTop (show 0 < 1 - β by linarith)).comp
          tendsto_natCast_atTop_atTop).const_mul β
      exact h0.congr fun k ↦ by congr 1; ring_nf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun k ↦ sub_nonneg.mpr
        (Real.rpow_le_rpow (Nat.cast_nonneg k) (by exact_mod_cast Nat.le_succ k) hβ0.le))
      ((eventually_ge_atTop 1).mono fun k hk ↦ ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlt : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
    have hderiv : ∀ x ∈ Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ),
        HasDerivAt (fun t : ℝ ↦ t ^ β) (β * x ^ (β - 1)) x := fun x hx ↦
      Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hk_pos hx.1).ne')
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ β)
      (fun x ↦ β * x ^ (β - 1)) hlt
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ hderiv x (Set.Ioo_subset_Icc_self hx))
    have hsub1 : ((k + 1 : ℕ) : ℝ) - (k : ℝ) = 1 := by push_cast; ring
    rw [hsub1, div_one] at hslope; rw [← hslope]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hk_pos hc.1.le (by linarith)) hβ0.le
  have hexp_diff : Tendsto (fun k : ℕ ↦
      Real.exp (((k + 1 : ℕ) : ℝ) ^ β - (k : ℝ) ^ β)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hdiff
  have hlog2_term : Tendsto (fun k : ℕ ↦ Real.log 2 / Real.exp ((k : ℝ) ^ β)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop hβ0).comp tendsto_natCast_atTop_atTop))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_add] using hlog2_term.add hexp_diff)
    ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
    ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
  · obtain ⟨_, hlog1, _⟩ := csakiSubseq_lower_bounds hβ0 hk
    exact (one_le_div (lt_of_lt_of_le (Real.exp_pos _) hlog1)).mpr
      (Real.log_le_log (by positivity) (Nat.cast_le.mpr (csakiSubseq_monotone hβ0 (Nat.le_succ k))))
  · obtain ⟨_, hlogk, _⟩ := csakiSubseq_lower_bounds hβ0 hk
    have hexpk_pos : 0 < Real.exp ((k : ℝ) ^ β) := Real.exp_pos _
    have hlogk_pos : 0 < Real.log (csakiSubseq β k : ℝ) := lt_of_lt_of_le hexpk_pos hlogk
    have hceil1 : (csakiSubseq β (k + 1) : ℝ) ≤
        2 * Real.exp (Real.exp (((k + 1 : ℕ) : ℝ) ^ β)) := by
      dsimp only [csakiSubseq]
      have hlt := Nat.ceil_lt_add_one (Real.exp_pos (Real.exp (((k + 1 : ℕ) : ℝ) ^ β))).le
      have h1le := Real.one_le_exp (Real.exp_pos (((k + 1 : ℕ) : ℝ) ^ β)).le
      linarith
    have hnum_pos : (0 : ℝ) < (csakiSubseq β (k + 1) : ℝ) :=
      Nat.cast_pos.mpr (by have := (csakiSubseq_lower_bounds hβ0 (by omega : 2 ≤ k + 1)).1; omega)
    have hlog_num : Real.log (csakiSubseq β (k + 1) : ℝ) ≤
        Real.log 2 + Real.exp (((k + 1 : ℕ) : ℝ) ^ β) := by
      calc Real.log (csakiSubseq β (k + 1) : ℝ)
          ≤ Real.log (2 * Real.exp (Real.exp (((k + 1 : ℕ) : ℝ) ^ β))) :=
            Real.log_le_log hnum_pos hceil1
        _ = Real.log 2 + Real.exp (((k + 1 : ℕ) : ℝ) ^ β) := by
            rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
    calc Real.log (csakiSubseq β (k + 1) : ℝ) / Real.log (csakiSubseq β k : ℝ)
        ≤ (Real.log 2 + Real.exp (((k + 1 : ℕ) : ℝ) ^ β)) / Real.log (csakiSubseq β k : ℝ) :=
          div_le_div_of_nonneg_right hlog_num hlogk_pos.le
      _ ≤ (Real.log 2 + Real.exp (((k + 1 : ℕ) : ℝ) ^ β)) / Real.exp ((k : ℝ) ^ β) :=
          div_le_div_of_nonneg_left
            (add_nonneg (Real.log_nonneg (by norm_num)) (Real.exp_pos _).le) hexpk_pos hlogk
      _ = Real.log 2 / Real.exp ((k : ℝ) ^ β) +
            Real.exp (((k + 1 : ℕ) : ℝ) ^ β - (k : ℝ) ^ β) := by rw [add_div, ← Real.exp_sub]

/-- **Lemma 3.2** (Csáki and Gonchigdanzan 2002, Lemma 3.1): if `(ξ_n)_{n ≥ 1}` is uniformly
a.s. bounded and `Var(∑_{n=1}^N ξ_n / n) ≪ (log N)^2 (log log N)^{-(1 + ε)}` for some `ε > 0`,
then `(1 / log N) ∑_{n=1}^N (ξ_n - E[ξ_n]) / n → 0` almost surely. -/
theorem lemma_3_2_csaki_gonchigdanzan {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : ℕ → Ω → ℝ} (hmeas : ∀ n : ℕ, Measurable (ξ n))
    {M : ℝ} (hM_pos : 0 < M) (hbd : ∀ n : ℕ, 1 ≤ n → ∀ᵐ ω ∂P, |ξ n ω| ≤ M)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) {N₀ : ℕ}
    (hvar : ∀ N : ℕ, N₀ ≤ N →
      ∫ ω, (∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * (ξ n ω - ∫ ω', ξ n ω' ∂P)) ^ 2 ∂P ≤
        C * Real.log (N : ℝ) ^ 2 * Real.log (Real.log (N : ℝ)) ^ (-(1 + ε))) :
    ∀ᵐ ω ∂P, Tendsto
      (fun N : ℕ ↦ (1 / Real.log (N : ℝ)) *
        ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * (ξ n ω - ∫ ω', ξ n ω' ∂P))
      atTop (𝓝 0) := by
  let ζ : ℕ → Ω → ℝ := fun n ω ↦ ξ n ω - ∫ ω', ξ n ω' ∂P
  let S : ℕ → Ω → ℝ := fun N ω ↦ ∑ n ∈ Finset.Icc 1 N, (1 / (n : ℝ)) * ζ n ω
  let A : ℕ → Ω → ℝ := fun N ω ↦ (1 / Real.log (N : ℝ)) * S N ω
  have hζ_meas : ∀ n : ℕ, Measurable (ζ n) := fun n ↦ (hmeas n).sub measurable_const
  have hζ_bd_all : ∀ᵐ ω ∂P, ∀ n : ℕ, 1 ≤ n → |ζ n ω| ≤ 2 * M := by
    rw [ae_all_iff]; intro n
    by_cases hn : 1 ≤ n
    · have hint : Integrable (ξ n) P :=
        Integrable.of_bound (hmeas n).aestronglyMeasurable M (hbd n hn)
      have hmean_le : |∫ ω', ξ n ω' ∂P| ≤ M :=
        abs_integral_le_integral_abs.trans
          ((integral_mono_ae hint.abs (integrable_const M) (hbd n hn)).trans_eq (by simp))
      exact (hbd n hn).mono fun ω hω _ ↦ by linarith [abs_sub (ξ n ω) (∫ ω', ξ n ω' ∂P)]
    · exact Eventually.of_forall fun _ h ↦ absurd h hn
  have hS_int_sq : ∀ N : ℕ, Integrable (fun ω ↦ (S N ω) ^ 2) P := fun N ↦ by
    refine Integrable.of_bound
      ((Finset.measurable_fun_sum _ fun n _ ↦ measurable_const.mul (hζ_meas n)).pow_const
        2).aestronglyMeasurable ((∑ _ ∈ Finset.Icc 1 N, 2 * M) ^ 2) ?_
    filter_upwards [hζ_bd_all] with ω hω
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hS_le : |S N ω| ≤ ∑ _ ∈ Finset.Icc 1 N, 2 * M :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [abs_mul, abs_of_nonneg (by positivity)]
        have hdiv : (1 : ℝ) / (n : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; exact_mod_cast hn1
        nlinarith [hω n hn1, abs_nonneg (ζ n ω)])
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (S N ω)) hS_le 2
  let β : ℝ := 1 / (1 + ε / 2)
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 := by dsimp only [β]; rw [div_lt_one (by linarith)]; linarith
  have hexp_gt_one : 1 < (1 + ε) * β := by
    dsimp only [β]; rw [mul_one_div, lt_div_iff₀ (by linarith)]; linarith
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp ((tendsto_csakiSubseq hβ0).eventually_ge_atTop N₀)
  let K₀ := max 2 K₁
  have hsub_rat : ∀ q : {q : ℚ // 0 < q},
      ∀ᵐ ω ∂P, ∀ᶠ k in atTop, |A (csakiSubseq β k) ω| < (q.1 : ℝ) := by
    rintro ⟨q, hq⟩
    let δ : ℝ := (q : ℝ)
    have hδ : 0 < δ := Rat.cast_pos.mpr hq
    let E : ℕ → Set Ω := fun k ↦ {ω | δ ≤ |A (csakiSubseq β k) ω|}
    have hE_bound : ∀ k ≥ K₀, P.real (E k) ≤ (C / δ ^ 2) * (k : ℝ) ^ (-(1 + ε) * β) := by
      intro k hk
      have hk2 : 2 ≤ k := le_trans (le_max_left 2 K₁) hk
      have hkN₀ : N₀ ≤ csakiSubseq β k := hK₁ k (le_trans (le_max_right 2 K₁) hk)
      obtain ⟨_, hlog1, hlog2⟩ := csakiSubseq_lower_bounds hβ0 hk2
      have hlog1_pos : 0 < Real.log (csakiSubseq β k : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlog1
      have hsub_set : E k ⊆ {ω | δ ^ 2 ≤ (A (csakiSubseq β k) ω) ^ 2} := fun ω hω ↦ by
        have hsq := pow_le_pow_left₀ hδ.le hω 2; rwa [sq_abs] at hsq
      have hrew : (fun ω ↦ (A (csakiSubseq β k) ω) ^ 2) =
          fun ω ↦ (1 / Real.log (csakiSubseq β k : ℝ)) ^ 2 * (S (csakiSubseq β k) ω) ^ 2 := by
        ext ω; dsimp only [A]; ring
      have hmarkov : δ ^ 2 * P.real (E k) ≤ ∫ ω, (A (csakiSubseq β k) ω) ^ 2 ∂P :=
        (mul_le_mul_of_nonneg_left (measureReal_mono hsub_set) (sq_nonneg δ)).trans
          (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
            (hrew ▸ (hS_int_sq _).const_mul _) _)
      have hint_A : ∫ ω, (A (csakiSubseq β k) ω) ^ 2 ∂P ≤ C * (k : ℝ) ^ (-(1 + ε) * β) := by
        rw [hrew, integral_const_mul]
        calc (1 / Real.log (csakiSubseq β k : ℝ)) ^ 2 * ∫ ω, (S (csakiSubseq β k) ω) ^ 2 ∂P
            ≤ (1 / Real.log (csakiSubseq β k : ℝ)) ^ 2 *
                (C * Real.log (csakiSubseq β k : ℝ) ^ 2 *
                  Real.log (Real.log (csakiSubseq β k : ℝ)) ^ (-(1 + ε))) :=
              mul_le_mul_of_nonneg_left (hvar _ hkN₀) (sq_nonneg _)
          _ = C * Real.log (Real.log (csakiSubseq β k : ℝ)) ^ (-(1 + ε)) := by
              field_simp [hlog1_pos.ne']
          _ ≤ C * ((k : ℝ) ^ β) ^ (-(1 + ε)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos
                (Real.rpow_pos_of_pos (by positivity) _) hlog2 (by linarith)) hC.le
          _ = C * (k : ℝ) ^ (-(1 + ε) * β) := by
              rw [← Real.rpow_mul (Nat.cast_nonneg k)]; ring_nf
      calc P.real (E k)
          = (δ ^ 2 * P.real (E k)) / δ ^ 2 := by field_simp [(sq_pos_of_pos hδ).ne']
        _ ≤ (C * (k : ℝ) ^ (-(1 + ε) * β)) / δ ^ 2 :=
            div_le_div_of_nonneg_right (hmarkov.trans hint_A) (sq_nonneg δ)
        _ = (C / δ ^ 2) * (k : ℝ) ^ (-(1 + ε) * β) := by ring
    have hsum_real : Summable (fun k : ℕ ↦ P.real (E k)) := by
      have hbase : Summable (fun k : ℕ ↦ (C / δ ^ 2) * (k : ℝ) ^ (-(1 + ε) * β)) :=
        (Real.summable_nat_rpow.mpr (by linarith)).mul_left (C / δ ^ 2)
      exact (summable_nat_add_iff K₀).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
        (fun k ↦ hE_bound (k + K₀) (Nat.le_add_left K₀ k))
        (hbase.comp_injective (add_left_injective K₀)))
    have hsum_enn : (∑' k : ℕ, P (E k)) ≠ ∞ := by
      have hrew : (fun k : ℕ ↦ P (E k)) = fun k : ℕ ↦ ENNReal.ofReal (P.real (E k)) := by
        ext k; exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm
      rw [hrew, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) hsum_real]
      exact ENNReal.ofReal_ne_top
    exact (ae_eventually_notMem hsum_enn).mono fun ω hω ↦ hω.mono fun k hk ↦ by
      simpa only [E, Set.mem_ofPred_eq, not_le] using hk
  have hsub_tendsto : ∀ᵐ ω ∂P, Tendsto (fun k : ℕ ↦ A (csakiSubseq β k) ω) atTop (𝓝 0) := by
    filter_upwards [ae_all_iff.mpr hsub_rat] with ω hω
    rw [Metric.tendsto_atTop]; intro η hη
    obtain ⟨q, hq0, hqη⟩ := exists_rat_btwn hη
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hω ⟨q, Rat.cast_pos.mp hq0⟩)
    exact ⟨K, fun k hk ↦ by rw [Real.dist_eq, sub_zero]; exact lt_trans (hK k hk) hqη⟩
  have hratio := tendsto_log_csakiSubseq_ratio hβ0 hβ1
  filter_upwards [hζ_bd_all, hsub_tendsto] with ω hω_bd hω_sub
  rw [Metric.tendsto_atTop]; intro η hη
  obtain ⟨K_sub, hK_sub⟩ := (Metric.tendsto_atTop.mp hω_sub) (η / 2) (half_pos hη)
  have hratio_sub : Tendsto (fun k : ℕ ↦ (2 * M) *
      (Real.log (csakiSubseq β (k + 1) : ℝ) / Real.log (csakiSubseq β k : ℝ) - 1)) atTop (𝓝 0) := by
    simpa using (hratio.sub_const 1).const_mul (2 * M)
  obtain ⟨K_rat, hK_rat⟩ := (Metric.tendsto_atTop.mp hratio_sub) (η / 2) (half_pos hη)
  refine ⟨csakiSubseq β (max 2 (max K_sub K_rat)), fun N hN ↦ ?_⟩
  obtain ⟨k, hKk, hNk_le, hle_Nk1⟩ := exists_nat_step_between (tendsto_csakiSubseq hβ0) hN
  have hk2 : 2 ≤ k := le_trans (le_max_left 2 _) hKk
  obtain ⟨hNk4, hlogk1, _⟩ := csakiSubseq_lower_bounds hβ0 hk2
  have hNk_pos : (0 : ℝ) < (csakiSubseq β k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le hNk_pos (Nat.cast_le.mpr hNk_le)
  have hlogk_pos : 0 < Real.log (csakiSubseq β k : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hlogk1
  have hlogN_ge : Real.log (csakiSubseq β k : ℝ) ≤ Real.log (N : ℝ) :=
    Real.log_le_log hNk_pos (Nat.cast_le.mpr hNk_le)
  have hlogN_pos : 0 < Real.log (N : ℝ) := lt_of_lt_of_le hlogk_pos hlogN_ge
  have hsplit : S N ω = S (csakiSubseq β k) ω +
      ∑ n ∈ Finset.Ioc (csakiSubseq β k) N, (1 / (n : ℝ)) * ζ n ω := by
    dsimp only [S]
    have hunion : Finset.Icc 1 (csakiSubseq β k) ∪ Finset.Ioc (csakiSubseq β k) N =
        Finset.Icc 1 N := by
      ext x; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [← hunion, Finset.sum_union (Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      not_lt.mpr (Finset.mem_Icc.mp hx1).2 (Finset.mem_Ioc.mp hx2).1)]
  have htail_bd : |∑ n ∈ Finset.Ioc (csakiSubseq β k) N, (1 / (n : ℝ)) * ζ n ω| ≤
      (2 * M) * (Real.log (csakiSubseq β (k + 1) : ℝ) - Real.log (csakiSubseq β k : ℝ)) := by
    calc |∑ n ∈ Finset.Ioc (csakiSubseq β k) N, (1 / (n : ℝ)) * ζ n ω|
        ≤ ∑ n ∈ Finset.Ioc (csakiSubseq β k) N, (1 / (n : ℝ)) * (2 * M) :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n hn ↦ by
            have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
            rw [abs_mul, abs_of_nonneg (by positivity)]
            exact mul_le_mul_of_nonneg_left (hω_bd n hn1) (by positivity))
      _ = (2 * M) * ∑ n ∈ Finset.Ioc (csakiSubseq β k) N, (1 / (n : ℝ)) := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ (2 * M) * (Real.log (N : ℝ) - Real.log (csakiSubseq β k : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_Ioc_one_div_le_log_sub (by omega) hNk_le) (by positivity)
      _ ≤ (2 * M) * (Real.log (csakiSubseq β (k + 1) : ℝ) - Real.log (csakiSubseq β k : ℝ)) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right
            (Real.log_le_log hN_pos (Nat.cast_le.mpr hle_Nk1)) _) (by positivity)
  have h3 : (1 / Real.log (N : ℝ)) *
      |∑ n ∈ Finset.Ioc (csakiSubseq β k) N, (1 / (n : ℝ)) * ζ n ω| ≤
      (2 * M) * (Real.log (csakiSubseq β (k + 1) : ℝ) / Real.log (csakiSubseq β k : ℝ) - 1) := by
    calc (1 / Real.log (N : ℝ)) * |∑ n ∈ Finset.Ioc (csakiSubseq β k) N, (1 / (n : ℝ)) * ζ n ω|
        ≤ (1 / Real.log (csakiSubseq β k : ℝ)) *
            ((2 * M) * (Real.log (csakiSubseq β (k + 1) : ℝ) - Real.log (csakiSubseq β k : ℝ))) :=
          mul_le_mul (one_div_le_one_div_of_le hlogk_pos hlogN_ge) htail_bd
            (abs_nonneg _) (by positivity)
      _ = (2 * M) *
            (Real.log (csakiSubseq β (k + 1) : ℝ) / Real.log (csakiSubseq β k : ℝ) - 1) := by
          field_simp [hlogk_pos.ne']
  have hA_split : |A N ω| ≤ |A (csakiSubseq β k) ω| +
      (2 * M) * (Real.log (csakiSubseq β (k + 1) : ℝ) / Real.log (csakiSubseq β k : ℝ) - 1) := by
    dsimp only [A]
    rw [hsplit, abs_mul, abs_of_nonneg (one_div_nonneg.mpr hlogN_pos.le),
      abs_mul, abs_of_nonneg (one_div_nonneg.mpr hlogk_pos.le)]
    have h1 := mul_le_mul_of_nonneg_left
      (abs_add_le (S (csakiSubseq β k) ω)
        (∑ n ∈ Finset.Ioc (csakiSubseq β k) N, (1 / (n : ℝ)) * ζ n ω))
      (one_div_nonneg.mpr hlogN_pos.le)
    have h2 := mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le hlogk_pos hlogN_ge) (abs_nonneg (S (csakiSubseq β k) ω))
    linarith
  have hsub_term : |A (csakiSubseq β k) ω| < η / 2 := by
    simpa [Real.dist_eq] using hK_sub k
      (le_trans (le_trans (le_max_left K_sub K_rat) (le_max_right 2 _)) hKk)
  have hrat_term : (2 * M) * (Real.log (csakiSubseq β (k + 1) : ℝ) /
      Real.log (csakiSubseq β k : ℝ) - 1) < η / 2 := by
    have h := hK_rat k (le_trans (le_trans (le_max_right K_sub K_rat) (le_max_right 2 _)) hKk)
    rw [Real.dist_eq, sub_zero] at h; exact lt_of_le_of_lt (le_abs_self _) h
  rw [Real.dist_eq, sub_zero]; linarith

/-! ### 2. Lemma 3.3: Block Order-Statistic Comparison `P(M_m^{(k)} > M_{m,n}^{(k)}) ≤ k m / n` -/

/-- The top-`k` index set of a lexicographically tie-broken tuple `y : Fin n → ℝ ×ₗ ℝ`: all
indices `r` having strictly fewer than `k` indices `s` with `y r < y s`. -/
private def topKSet {n : ℕ} (k : ℕ) (y : Fin n → ℝ ×ₗ ℝ) : Finset (Fin n) :=
  Finset.univ.filter (fun r : Fin n ↦ (Finset.univ.filter (fun s : Fin n ↦ y r < y s)).card < k)

private lemma mem_topKSet_comp_perm {n : ℕ} (k : ℕ) (y : Fin n → ℝ ×ₗ ℝ)
    (σ : Equiv.Perm (Fin n)) (idx : Fin n) :
    idx ∈ topKSet k (y ∘ σ) ↔ σ idx ∈ topKSet k y := by
  simp only [topKSet, Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  have hcard : (Finset.univ.filter (fun s : Fin n ↦ y (σ idx) < y (σ s))).card =
      (Finset.univ.filter (fun s : Fin n ↦ y (σ idx) < y s)).card :=
    Finset.card_equiv σ (fun s ↦ by simp)
  rw [hcard]

private lemma card_topKSet_of_injective {n k : ℕ} (hkn : k ≤ n) {y : Fin n → ℝ ×ₗ ℝ}
    (hy : Function.Injective y) : (topKSet k y).card = k := by
  let τ : Equiv.Perm (Fin n) := Tuple.sort y
  have hstrict : StrictMono (y ∘ τ) :=
    (Tuple.monotone_sort y).strictMono_of_injective (hy.comp τ.injective)
  have hcard_sort : (topKSet k y).card =
      (Finset.univ.filter (fun j : Fin n ↦ n - k ≤ j.1)).card := by
    refine (Finset.card_equiv τ fun j ↦ ?_).symm
    simp only [topKSet, Finset.mem_filter, Finset.mem_univ, true_and]
    have hgt : (Finset.univ.filter (fun s : Fin n ↦ y (τ j) < y s)).card =
        (Finset.univ.filter (fun l : Fin n ↦ j < l)).card :=
      (Finset.card_equiv τ fun l ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (hstrict.lt_iff_lt (a := j) (b := l)).symm).symm
    have hgt_val : (Finset.univ.filter (fun l : Fin n ↦ j < l)).card = n - 1 - j.1 := by
      have hj_lt : j.1 < n := j.2
      let f : Fin (n - 1 - j.1) → Fin n := fun d ↦ ⟨j.1 + 1 + d.1, by omega⟩
      have hfinj : Function.Injective f := fun d₁ d₂ h ↦
        Fin.ext (by have := congrArg Fin.val h; dsimp [f] at this; omega)
      have himg : Finset.univ.image f = Finset.univ.filter (fun l : Fin n ↦ j < l) := by
        ext l
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter, Fin.lt_def]
        exact ⟨by rintro ⟨d, rfl⟩; dsimp [f]; omega,
          fun hjl ↦ ⟨⟨l.1 - (j.1 + 1), by omega⟩, Fin.ext (by dsimp [f]; omega)⟩⟩
      rw [← himg, Finset.card_image_of_injective _ hfinj, Finset.card_fin]
    rw [hgt, hgt_val]; have hj_lt : j.1 < n := j.2; omega
  rw [hcard_sort]
  let g : Fin k → Fin n := fun d ↦ ⟨n - k + d.1, by omega⟩
  have hginj : Function.Injective g := fun d₁ d₂ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp [g] at this; omega)
  have himg_g : Finset.univ.image g = Finset.univ.filter (fun j : Fin n ↦ n - k ≤ j.1) := by
    ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    exact ⟨by rintro ⟨d, rfl⟩; dsimp [g]; omega,
      fun hnk ↦ ⟨⟨j.1 - (n - k), by omega⟩, Fin.ext (by dsimp [g]; omega)⟩⟩
  rw [← himg_g, Finset.card_image_of_injective _ hginj, Finset.card_fin]

private lemma kthMaxRange_lt_kthMax_imp_exists_mem_topKSet {Ω : Type*} (X : ℕ → Ω → ℝ)
    {m n k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hmkn : m + k ≤ n) {u : Fin n → ℝ}
    {ω : Ω} (hlt : kthMaxRange X m n k ω < kthMax X m k ω) :
    ∃ i : Fin m, ⟨i.1, by omega⟩ ∈
      topKSet k (fun r : Fin n ↦ toLex (X r.1 ω, u r)) := by
  let y : Fin n → ℝ ×ₗ ℝ := fun r ↦ toLex (X r.1 ω, u r)
  have hm_ne : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (by omega))
  obtain ⟨imax, _, himax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Fin m)) (fun i : Fin m ↦ y ⟨i.1, by omega⟩) hm_ne
  have hgt_cnt :
      k - 1 < (Finset.univ.filter (fun i : Fin m ↦ kthMaxRange X m n k ω < X i.1 ω)).card := by
    by_contra hle
    exact not_lt.mpr ((kthMax_le_iff_card_gt_le X hk1 hkm (kthMaxRange X m n k ω) ω).mpr
      (not_lt.mp hle)) hlt
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega :
    0 < (Finset.univ.filter (fun i : Fin m ↦ kthMaxRange X m n k ω < X i.1 ω)).card)
  have himax_ge : X i₀.1 ω ≤ X imax.1 ω := by
    rcases Prod.Lex.le_iff.mp (himax i₀ (Finset.mem_univ i₀)) with hlt1 | ⟨heq1, _⟩
    · exact hlt1.le
    · exact heq1.le
  have himax_gt : kthMaxRange X m n k ω < X imax.1 ω :=
    lt_of_lt_of_le (Finset.mem_filter.mp hi₀).2 himax_ge
  let G := Finset.univ.filter (fun r : Fin n ↦ y ⟨imax.1, by omega⟩ < y r)
  have hG_card : G.card ≤ k - 1 := by
    have hsub_card : G.card ≤ (Finset.univ.filter
        (fun s : Fin (n - m) ↦ kthMaxRange X m n k ω < X (m + s.1) ω)).card := by
      refine Finset.card_le_card_of_injOn (fun r ↦ (⟨r.1 - m, by omega⟩ : Fin (n - m)))
        (fun r hr ↦ ?_) (fun r₁ hr₁ r₂ hr₂ h ↦ ?_)
      · have hyr : y ⟨imax.1, by omega⟩ < y r := (Finset.mem_filter.mp hr).2
        have hrm : m ≤ r.1 := by
          by_contra hlt_m
          exact not_lt.mpr (himax ⟨r.1, not_le.mp hlt_m⟩ (Finset.mem_univ _)) hyr
        have hXr : kthMaxRange X m n k ω < X r.1 ω := by
          rcases Prod.Lex.lt_iff.mp hyr with hlt1 | ⟨heq1, _⟩
          · exact lt_trans himax_gt hlt1
          · have heq1' : X imax.1 ω = X r.1 ω := heq1; rwa [← heq1']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp; rwa [show m + (r.1 - m) = r.1 by omega]⟩
      · have hrm₁ : m ≤ r₁.1 := by
          by_contra hlt_m
          exact not_lt.mpr (himax ⟨r₁.1, not_le.mp hlt_m⟩ (Finset.mem_univ _))
            (Finset.mem_filter.mp hr₁).2
        have hrm₂ : m ≤ r₂.1 := by
          by_contra hlt_m
          exact not_lt.mpr (himax ⟨r₂.1, not_le.mp hlt_m⟩ (Finset.mem_univ _))
            (Finset.mem_filter.mp hr₂).2
        have hval := congrArg Fin.val h; dsimp at hval; exact Fin.ext (by omega)
    exact hsub_card.trans ((kthMaxRange_le_iff_card_gt_le X hk1 (by omega : k ≤ n - m)
      (kthMaxRange X m n k ω) ω).mp le_rfl)
  refine ⟨imax, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  change G.card < k; omega

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s' ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s'))
      (integrable_finset_sum_real μ s' f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def uniformIocMeasure : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

private instance instIsProbabilityMeasureUniformIocMeasure :
    IsProbabilityMeasure uniformIocMeasure :=
  ⟨by rw [uniformIocMeasure, Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num⟩

private def iidTieBreakerProdMeasure (n : ℕ) (μ : Measure ℝ) :
    Measure ((Fin n → ℝ) × (Fin n → ℝ)) :=
  (Measure.pi (fun _ : Fin n ↦ μ)).prod (Measure.pi (fun _ : Fin n ↦ uniformIocMeasure))

private instance instIsProbabilityMeasureIidTieBreakerProdMeasure (n : ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (iidTieBreakerProdMeasure n μ) := by
  dsimp only [iidTieBreakerProdMeasure]; infer_instance

private lemma uniform_pi_injective_ae (n : ℕ) :
    ∀ᵐ u ∂(Measure.pi (fun _ : Fin n ↦ uniformIocMeasure)), Function.Injective u := by
  have hU_null : NullSingletonClass uniformIocMeasure := ⟨fun x ↦ by simp [uniformIocMeasure]⟩
  let P_U : Measure (Fin n → ℝ) := Measure.pi (fun _ : Fin n ↦ uniformIocMeasure)
  have hpair : ∀ i j : Fin n, i ≠ j → ∀ᵐ u ∂P_U, u i ≠ u j := fun i j hij ↦ by
    have hmap_ij : P_U.map (fun u : Fin n → ℝ ↦ (u i, u j)) =
        uniformIocMeasure.prod uniformIocMeasure := by
      rw [((iIndepFun_pi (fun _ ↦ aemeasurable_id)).indepFun hij).map_prod_eq_prod_map_map
        (measurable_pi_apply i).aemeasurable (measurable_pi_apply j).aemeasurable,
        (measurePreserving_eval _ i).map_eq, (measurePreserving_eval _ j).map_eq]
    have hpre : P_U {u : Fin n → ℝ | u i = u j} = 0 := by
      change P_U ((fun u : Fin n → ℝ ↦ (u i, u j)) ⁻¹' {q : ℝ × ℝ | q.1 = q.2}) = 0
      rw [← Measure.map_apply ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
        (measurableSet_eq_fun measurable_fst measurable_snd), hmap_ij,
        Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
      simp
    exact ae_iff.mpr (by simpa [ne_eq, not_not] using hpre)
  have hall : ∀ᵐ u ∂P_U, ∀ i j : Fin n, i ≠ j → u i ≠ u j :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ by
      by_cases hij : i = j
      · exact Eventually.of_forall fun _ h ↦ absurd hij h
      · exact (hpair i j hij).mono fun _ h _ ↦ h
  filter_upwards [hall] with u hu i j heq
  by_contra hne; exact hu i j hne heq

private def topKCoordEvent {n : ℕ} (k : ℕ) (idx : Fin n) :
    Set ((Fin n → ℝ) × (Fin n → ℝ)) :=
  {p | idx ∈ topKSet k (fun r : Fin n ↦ toLex (p.1 r, p.2 r))}

private lemma measurableSet_topKCoordEvent {n : ℕ} (k : ℕ) (idx : Fin n) :
    MeasurableSet (topKCoordEvent k idx) := by
  have heq : topKCoordEvent k idx =
      {p : (Fin n → ℝ) × (Fin n → ℝ) |
        (∑ s : Fin n, if p.1 idx < p.1 s ∨ (p.1 idx = p.1 s ∧ p.2 idx < p.2 s)
          then (1 : ℕ) else 0) < k} := by
    ext p
    simp only [topKCoordEvent, topKSet, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, Prod.Lex.lt_iff, ofLex_toLex, Finset.sum_boole, Nat.cast_id]
  rw [heq]
  refine measurableSet_lt (Finset.measurable_fun_sum Finset.univ fun s _ ↦ ?_) measurable_const
  exact measurable_const.ite
    ((measurableSet_lt ((measurable_pi_apply idx).comp measurable_fst)
        ((measurable_pi_apply s).comp measurable_fst)).union
      ((measurableSet_eq_fun ((measurable_pi_apply idx).comp measurable_fst)
          ((measurable_pi_apply s).comp measurable_fst)).inter
        (measurableSet_lt ((measurable_pi_apply idx).comp measurable_snd)
          ((measurable_pi_apply s).comp measurable_snd))))
    measurable_const

private lemma topK_coord_prob_eq_div {n k : ℕ} (hn : 0 < n) (hkn : k ≤ n) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (idx : Fin n) :
    (iidTieBreakerProdMeasure n μ).real (topKCoordEvent k idx) = (k : ℝ) / (n : ℝ) := by
  have htopEv_meas : ∀ r : Fin n, MeasurableSet (topKCoordEvent k r) :=
    measurableSet_topKCoordEvent k
  have hinj_ae : ∀ᵐ p ∂(iidTieBreakerProdMeasure n μ), Function.Injective p.2 :=
    (measurePreserving_snd (μ := Measure.pi (fun _ : Fin n ↦ μ))
      (ν := Measure.pi (fun _ : Fin n ↦ uniformIocMeasure))).quasiMeasurePreserving.ae
      (uniform_pi_injective_ae n)
  have hperm_inv : ∀ (σ : Equiv.Perm (Fin n)) (r : Fin n),
      (iidTieBreakerProdMeasure n μ).real (topKCoordEvent k (σ r)) =
        (iidTieBreakerProdMeasure n μ).real (topKCoordEvent k r) := by
    intro σ r
    let e : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : Fin n ↦ ℝ) σ
    have hmp : MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (e p.1, e p.2))
        (iidTieBreakerProdMeasure n μ) (iidTieBreakerProdMeasure n μ) :=
      (measurePreserving_piCongrLeft (fun _ : Fin n ↦ μ) σ).prod
        (measurePreserving_piCongrLeft (fun _ : Fin n ↦ uniformIocMeasure) σ)
    have he_comp : ∀ z : Fin n → ℝ, e z = z ∘ σ.symm := fun z ↦ by
      ext s; simpa [e, MeasurableEquiv.coe_piCongrLeft] using
        Equiv.piCongrLeft_apply_apply (fun _ : Fin n ↦ ℝ) σ z (σ.symm s)
    have hpre : (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ (e p.1, e p.2)) ⁻¹'
        topKCoordEvent k (σ r) = topKCoordEvent k r := by
      ext p; simp only [Set.mem_preimage, topKCoordEvent, Set.mem_ofPred_eq, he_comp]
      change σ r ∈ topKSet k ((fun s : Fin n ↦ toLex (p.1 s, p.2 s)) ∘ σ.symm) ↔
        r ∈ topKSet k (fun s : Fin n ↦ toLex (p.1 s, p.2 s))
      rw [mem_topKSet_comp_perm, Equiv.symm_apply_apply]
    rw [← hpre, hmp.measureReal_preimage (htopEv_meas (σ r)).nullMeasurableSet]
  have hsum : ∑ r : Fin n, (iidTieBreakerProdMeasure n μ).real (topKCoordEvent k r) = (k : ℝ) := by
    have h_ind : ∀ r : Fin n, (iidTieBreakerProdMeasure n μ).real (topKCoordEvent k r) =
        ∫ p, (topKCoordEvent k r).indicator (fun _ ↦ (1 : ℝ)) p
          ∂(iidTieBreakerProdMeasure n μ) := fun r ↦
      (integral_indicator_one (htopEv_meas r)).symm
    simp_rw [h_ind]
    rw [← integral_finset_sum_real (iidTieBreakerProdMeasure n μ) Finset.univ _ (fun r _ ↦
      (integrable_const (1 : ℝ)).indicator (htopEv_meas r))]
    have hae : (fun p ↦ ∑ r : Fin n, (topKCoordEvent k r).indicator (fun _ ↦ (1 : ℝ)) p)
        =ᵐ[iidTieBreakerProdMeasure n μ] fun _ ↦ (k : ℝ) := by
      filter_upwards [hinj_ae] with p hp
      have hlex_inj : Function.Injective (fun r : Fin n ↦ toLex (p.1 r, p.2 r)) := by
        intro r₁ r₂ h
        exact hp (Prod.ext_iff.mp (toLex.injective h)).2
      have hsum_card : ∑ r : Fin n, (topKCoordEvent k r).indicator (fun _ ↦ (1 : ℝ)) p =
          ((topKSet k (fun r : Fin n ↦ toLex (p.1 r, p.2 r))).card : ℝ) := by
        simp only [topKCoordEvent, Set.indicator_apply, Set.mem_ofPred_eq, Finset.sum_boole,
          Finset.filter_univ_mem]
      rw [hsum_card, card_topKSet_of_injective hkn hlex_inj]
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hconst : ∑ r : Fin n, (iidTieBreakerProdMeasure n μ).real (topKCoordEvent k r) =
      (n : ℝ) * (iidTieBreakerProdMeasure n μ).real (topKCoordEvent k idx) := by
    have hall : ∀ r : Fin n, (iidTieBreakerProdMeasure n μ).real (topKCoordEvent k r) =
        (iidTieBreakerProdMeasure n μ).real (topKCoordEvent k idx) := fun r ↦ by
      simpa using hperm_inv (Equiv.swap idx r) idx
    simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [hconst] at hsum
  exact (eq_div_iff hn_pos.ne').mpr (by linarith)

private def coordKthMaxExceeds (m n k : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    kthMaxRange (fun i _ ↦ if h : i < n then x ⟨i, h⟩ else 0) m n k () <
      kthMax (fun i _ ↦ if h : i < n then x ⟨i, h⟩ else 0) m k ()}

/-- General i.i.d. version of **Lemma 3.3** (Peng et al. 2009, Lemma 1): for any i.i.d. sequence
`X` and `1 ≤ k ≤ m`, `m + k ≤ n`, `P(M_m^{(k)} > M_{m,n}^{(k)}) ≤ k m / n`. -/
theorem kthMaxRange_lt_kthMax_prob_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hmeas : ∀ i : ℕ, Measurable (X i))
    {μ : Measure ℝ} (hident : ∀ i : ℕ, HasLaw (X i) μ P) (hind : iIndepFun X P)
    {m n k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) (hmkn : m + k ≤ n) :
    P.real {ω | kthMaxRange X m n k ω < kthMax X m k ω} ≤ (k : ℝ) * (m : ℝ) / (n : ℝ) := by
  have hμ_prob : IsProbabilityMeasure μ := ((hident 0).isProbabilityMeasure_iff).mp ‹_›
  have hX_map : P.map (fun ω (r : Fin n) ↦ X r.1 ω) = Measure.pi (fun _ : Fin n ↦ μ) := by
    have hind_fin : iIndepFun (fun (r : Fin n) ω ↦ X r.1 ω) P :=
      hind.precomp (g := fun r : Fin n ↦ r.1) (fun _ _ h ↦ Fin.ext h)
    rw [hind_fin.map_fun_eq_pi_map (fun r : Fin n ↦ (hmeas r.1).aemeasurable)]
    congr 1; funext r; exact (hident r.1).map_eq
  have hE_pi_meas : MeasurableSet (coordKthMaxExceeds m n k) := by
    rw [coordKthMaxExceeds]
    have hm1 : Measurable (fun x : Fin n → ℝ ↦
        kthMaxRange (fun i _ ↦ if h : i < n then x ⟨i, h⟩ else 0) m n k ()) := by
      simp only [kthMaxRange_def, hk1, show k ≤ n - m by omega, and_self, ↓reduceDIte]
      refine (TauCeti.measurable_orderStatistic _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
      have hi : m + i.1 < n := by omega
      simp only [hi, ↓reduceDIte]
      exact measurable_pi_apply _
    have hm2 : Measurable (fun x : Fin n → ℝ ↦
        kthMax (fun i _ ↦ if h : i < n then x ⟨i, h⟩ else 0) m k ()) := by
      simp only [kthMax_def, hk1, hkm, and_self, ↓reduceDIte]
      refine (TauCeti.measurable_orderStatistic _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
      have hi : i.1 < n := by omega
      simp only [hi, ↓reduceDIte]
      exact measurable_pi_apply _
    exact measurableSet_lt hm1 hm2
  have hQ_pull : P.real {ω | kthMaxRange X m n k ω < kthMax X m k ω} =
      (iidTieBreakerProdMeasure n μ).real (Prod.fst ⁻¹' coordKthMaxExceeds m n k) := by
    have hmp_proj : MeasurePreserving
        (Prod.fst : (Fin n → ℝ) × (Fin n → ℝ) → Fin n → ℝ)
        (iidTieBreakerProdMeasure n μ) (Measure.pi (fun _ : Fin n ↦ μ)) :=
      measurePreserving_fst
    have hmp_X : MeasurePreserving (fun ω (r : Fin n) ↦ X r.1 ω) P
        (Measure.pi (fun _ : Fin n ↦ μ)) :=
      ⟨measurable_pi_iff.mpr fun r ↦ hmeas r.1, hX_map⟩
    have hpre1 : (fun ω (r : Fin n) ↦ X r.1 ω) ⁻¹' coordKthMaxExceeds m n k =
        {ω | kthMaxRange X m n k ω < kthMax X m k ω} := by
      ext ω
      simp only [Set.mem_preimage, coordKthMaxExceeds, Set.mem_ofPred_eq,
        kthMaxRange_def, kthMax_def, hk1, hkm, show k ≤ n - m by omega, and_self, ↓reduceDIte]
      have heq1 : (fun i : Fin (n - m) ↦
          if h : m + i.1 < n then X (⟨m + i.1, h⟩ : Fin n).1 ω else 0) =
          fun i : Fin (n - m) ↦ X (m + i.1) ω := by
        ext i; dsimp only; rw [dite_eq_left (by omega)]
      have heq2 : (fun i : Fin m ↦ if h : i.1 < n then X (⟨i.1, h⟩ : Fin n).1 ω else 0) =
          fun i : Fin m ↦ X i.1 ω := by
        ext i; dsimp only; rw [dite_eq_left (by omega)]
      rw [heq1, heq2]
    rw [← hpre1, hmp_X.measureReal_preimage hE_pi_meas.nullMeasurableSet,
      hmp_proj.measureReal_preimage hE_pi_meas.nullMeasurableSet]
  rw [hQ_pull]
  have hsub : Prod.fst ⁻¹' coordKthMaxExceeds m n k ⊆
      ⋃ i : Fin m, topKCoordEvent k ⟨i.1, by omega⟩ := by
    intro p hp
    rw [Set.mem_preimage, coordKthMaxExceeds, Set.mem_ofPred_eq] at hp
    let Y : ℕ → Unit → ℝ := fun i _ ↦ if h : i < n then p.1 ⟨i, h⟩ else 0
    obtain ⟨i, hi⟩ := kthMaxRange_lt_kthMax_imp_exists_mem_topKSet Y hk1 hkm hmkn hp
    refine Set.mem_iUnion.mpr ⟨i, ?_⟩
    have hY_eq : (fun r : Fin n ↦ toLex (Y r.1 (), p.2 r)) =
        fun r : Fin n ↦ toLex (p.1 r, p.2 r) := by ext r; simp [Y, r.2]
    rw [topKCoordEvent, Set.mem_ofPred_eq, ← hY_eq]; exact hi
  calc (iidTieBreakerProdMeasure n μ).real (Prod.fst ⁻¹' coordKthMaxExceeds m n k)
      ≤ (iidTieBreakerProdMeasure n μ).real (⋃ i : Fin m, topKCoordEvent k ⟨i.1, by omega⟩) :=
        measureReal_mono hsub
    _ ≤ ∑ i : Fin m, (iidTieBreakerProdMeasure n μ).real (topKCoordEvent k ⟨i.1, by omega⟩) :=
        measureReal_iUnion_fintype_le _
    _ = ∑ _ : Fin m, (k : ℝ) / (n : ℝ) :=
        Finset.sum_congr rfl fun i _ ↦
          topK_coord_prob_eq_div (by omega : 0 < n) (by omega : k ≤ n) μ _
    _ = (k : ℝ) * (m : ℝ) / (n : ℝ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- **Lemma 3.3** (Peng et al. 2009, Lemma 1): under `IsStandardIIDMaxDomain`, for any `1 ≤ k ≤ m`
and `m + k ≤ n`, `P(M_m^{(k)} > M_{m,n}^{(k)}) ≤ k m / n`. -/
theorem lemma_3_3_kth_max_block_prob {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) {m n k : ℕ}
    (hk1 : 1 ≤ k) (hkm : k ≤ m) (hmkn : m + k ≤ n) :
    P.real {ω | kthMaxRange X m n k ω < kthMax X m k ω} ≤ (k : ℝ) * (m : ℝ) / (n : ℝ) := by
  have : IsProbabilityMeasure P := h.isProbabilityMeasure
  exact kthMaxRange_lt_kthMax_prob_le h.measurable h.hasLaw h.indep hk1 hkm hmkn

/-! ### 3. Unconditional `L^2` Partial-Sum Interval Anti-Concentration -/

private def subPair (q : ℝ × ℝ) : ℝ := q.1 - q.2

private lemma measurable_subPair : Measurable subPair := measurable_fst.sub measurable_snd

private noncomputable def symmDiffLaw (μ : Measure ℝ) : Measure ℝ := (μ.prod μ).map subPair

private instance instIsProbabilityMeasureSymmDiffLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (symmDiffLaw μ) :=
  ⟨by
    rw [symmDiffLaw, Measure.map_apply measurable_subPair MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

private lemma symmDiffLaw_map_neg (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    (symmDiffLaw μ).map Neg.neg = symmDiffLaw μ := by
  rw [symmDiffLaw, Measure.map_map measurable_neg measurable_subPair]
  have hcomp : Neg.neg ∘ subPair = subPair ∘ Prod.swap := by
    ext q; simp [subPair, sub_eq_add_neg]
  rw [hcomp, ← Measure.map_map measurable_subPair measurable_swap, Measure.prod_swap]

private lemma symmDiffLaw_integrable_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmem : MemLp id 2 μ) : Integrable (fun y : ℝ ↦ y ^ 2) (symmDiffLaw μ) := by
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp hmem
  have hid_int : Integrable id μ := hmem.integrable one_le_two
  have hsq_meas : Measurable (fun y : ℝ ↦ y ^ 2) := measurable_id.pow_const 2
  rw [symmDiffLaw, integrable_map_measure hsq_meas.aestronglyMeasurable
    measurable_subPair.aemeasurable]
  have heq : (fun q : ℝ × ℝ ↦ (subPair q) ^ 2) =
      fun q : ℝ × ℝ ↦ q.1 ^ 2 * (1 : ℝ) - 2 * (q.1 * q.2) + (1 : ℝ) * q.2 ^ 2 := by
    ext q; simp only [subPair]; ring
  change Integrable (fun q : ℝ × ℝ ↦ subPair q ^ 2) (μ.prod μ)
  rw [heq]
  exact ((hsq_int.mul_prod (integrable_const (1 : ℝ))).sub
    ((hid_int.mul_prod hid_int).const_mul 2)).add
    ((integrable_const (1 : ℝ)).mul_prod hsq_int)

private lemma symmDiffLaw_integral_sq_eq_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmem : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0) (hsq : ∫ x, x ^ 2 ∂μ = 1) :
    ∫ y, y ^ 2 ∂(symmDiffLaw μ) = 2 := by
  have hsq_meas : Measurable (fun y : ℝ ↦ y ^ 2) := measurable_id.pow_const 2
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) μ :=
    (memLp_two_iff_integrable_sq aestronglyMeasurable_id).mp hmem
  have hid_int : Integrable id μ := hmem.integrable one_le_two
  have hint_prod : Integrable (fun q : ℝ × ℝ ↦ subPair q ^ 2) (μ.prod μ) := by
    have h := symmDiffLaw_integrable_sq hmem
    rwa [symmDiffLaw, integrable_map_measure hsq_meas.aestronglyMeasurable
      measurable_subPair.aemeasurable] at h
  rw [symmDiffLaw, integral_map measurable_subPair.aemeasurable hsq_meas.aestronglyMeasurable]
  change ∫ q : ℝ × ℝ, subPair q ^ 2 ∂(μ.prod μ) = 2
  rw [integral_prod _ hint_prod]
  have hinner : ∀ x : ℝ, ∫ y : ℝ, subPair (x, y) ^ 2 ∂μ = x ^ 2 + 1 := fun x ↦ by
    have heq : (fun y : ℝ ↦ subPair (x, y) ^ 2) = fun y : ℝ ↦ (x ^ 2 + -(2 * x) * y) + y ^ 2 := by
      ext y; simp only [subPair]; ring
    rw [heq,
      integral_add (f := fun y ↦ x ^ 2 + -(2 * x) * y) (g := fun y ↦ y ^ 2)
        ((integrable_const _).add (hid_int.const_mul _)) hsq_int,
      integral_add (f := fun _ ↦ x ^ 2) (g := fun y ↦ -(2 * x) * y)
        (integrable_const _) (hid_int.const_mul _),
      integral_const_mul]
    simp [hmean, hsq]
  simp_rw [hinner]
  rw [integral_add hsq_int (integrable_const (1 : ℝ))]
  simp [hsq]; norm_num

private lemma integral_id_eq_zero_of_map_neg {ρ : Measure ℝ}
    (hsym : ρ.map Neg.neg = ρ) : ∫ u, u ∂ρ = 0 := by
  have h1 : ∫ u, u ∂ρ = ∫ u, (-u) ∂ρ := by
    conv_lhs => rw [← hsym]
    exact integral_map measurable_neg.aemeasurable aestronglyMeasurable_id
  rw [integral_neg] at h1; linarith

private lemma symmDiffLaw_exists_truncation_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmem : MemLp id 2 μ) (hmean : ∫ x, x ∂μ = 0) (hsq : ∫ x, x ^ 2 ∂μ = 1) :
    ∃ B : ℝ, 1 ≤ B ∧ 1 ≤ ∫ y in Set.Icc (-B) B, y ^ 2 ∂(symmDiffLaw μ) := by
  let ν := symmDiffLaw μ
  let F : ℕ → ℝ → ℝ := fun n y ↦ (Set.Icc (-(n : ℝ)) (n : ℝ)).indicator (fun z : ℝ ↦ z ^ 2) y
  have htendsto : Tendsto (fun n : ℕ ↦ ∫ y, F n y ∂ν) atTop (𝓝 (∫ y, y ^ 2 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun y : ℝ ↦ y ^ 2)
      (fun n ↦ ((measurable_id.pow_const 2).indicator measurableSet_Icc).aestronglyMeasurable)
      (symmDiffLaw_integrable_sq hmem)
      (fun n ↦ Filter.Eventually.of_forall fun y ↦ by
        dsimp only [F]; rw [Real.norm_eq_abs, Set.indicator_apply]
        split_ifs
        · exact (abs_of_nonneg (sq_nonneg y)).le
        · rw [abs_zero]; exact sq_nonneg y)
      (Filter.Eventually.of_forall fun y ↦ ?_)
    obtain ⟨N, hN⟩ := exists_nat_ge |y|
    exact tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ by
      simp [F, abs_le.mp (hN.trans (Nat.cast_le.mpr hn))]
  rw [symmDiffLaw_integral_sq_eq_two hmem hmean hsq] at htendsto
  obtain ⟨N, hN1, hN_int⟩ := ((Filter.eventually_ge_atTop 1).and
    (htendsto.eventually_const_le (by norm_num : (1 : ℝ) < 2))).exists
  exact ⟨(N : ℝ), Nat.one_le_cast.mpr hN1,
    by simpa [F, ν, integral_indicator measurableSet_Icc] using hN_int⟩

private lemma symmDiffLaw_cond_properties {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {B : ℝ} (htrunc : 1 ≤ ∫ y in Set.Icc (-B) B, y ^ 2 ∂(symmDiffLaw μ)) :
    let ν := symmDiffLaw μ
    let p := ν.real (Set.Icc (-B) B)
    let ν₁ := ProbabilityTheory.cond ν (Set.Icc (-B) B)
    0 < p ∧ p ≤ 1 ∧ IsProbabilityMeasure ν₁ ∧ (∀ᵐ u ∂ν₁, |u| ≤ B) ∧
      ν₁[id] = 0 ∧ 1 ≤ Var[id; ν₁] ∧ ∫ u, |u - ν₁[id]| ^ 3 ∂ν₁ ≤ B ^ 3 := by
  intro ν p ν₁
  have hp_le_one : p ≤ 1 := by
    rw [← probReal_univ (μ := ν)]; exact measureReal_mono (Set.subset_univ _)
  have hp_pos : 0 < p := by
    by_contra hp_nonpos
    have hmeas_zero : ν (Set.Icc (-B) B) = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top ν _)).mp
        (le_antisymm (not_lt.mp hp_nonpos) measureReal_nonneg)
    have hint_zero : ∫ y in Set.Icc (-B) B, y ^ 2 ∂ν = 0 := by
      rw [Measure.restrict_eq_zero.mpr hmeas_zero, integral_zero_measure]
    linarith
  have hν_pos : ν (Set.Icc (-B) B) ≠ 0 := fun h0 ↦ by
    have hp0 : p = 0 := by simp [p, Measure.real, h0]
    linarith
  have hν₁_prob : IsProbabilityMeasure ν₁ := cond_isProbabilityMeasure hν_pos
  have hae_bd : ∀ᵐ u ∂ν₁, |u| ≤ B := by
    rw [ae_iff, show {u : ℝ | ¬ |u| ≤ B} = (Set.Icc (-B) B)ᶜ by ext u; simp [abs_le],
      cond_apply measurableSet_Icc, Set.inter_compl_self, measure_empty, mul_zero]
  have hν₁_sym : ν₁.map Neg.neg = ν₁ := by
    ext A hA
    rw [Measure.map_apply measurable_neg hA, cond_apply measurableSet_Icc,
      cond_apply measurableSet_Icc]
    have hpre : Set.Icc (-B) B ∩ Neg.neg ⁻¹' A = Neg.neg ⁻¹' (Set.Icc (-B) B ∩ A) := by
      ext u; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_preimage]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩,
        fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, h3⟩⟩
    rw [hpre, ← Measure.map_apply measurable_neg (measurableSet_Icc.inter hA),
      symmDiffLaw_map_neg μ]
  have hmean_zero : ν₁[id] = 0 := integral_id_eq_zero_of_map_neg hν₁_sym
  have hvar_ge_one : 1 ≤ Var[id; ν₁] := by
    rw [variance_eq_integral aemeasurable_id]
    simp only [id_eq, show ∫ x, x ∂ν₁ = 0 from hmean_zero, sub_zero]
    have hcond_int : ∫ u, u ^ 2 ∂ν₁ = p⁻¹ * ∫ y in Set.Icc (-B) B, y ^ 2 ∂ν := by
      dsimp only [ν₁, ProbabilityTheory.cond, p]
      rw [integral_smul_measure, ENNReal.toReal_inv, Measure.real_def, smul_eq_mul]
    rw [hcond_int]
    have hp_inv_ge : 1 ≤ p⁻¹ := (one_le_inv₀ hp_pos).mpr hp_le_one
    nlinarith
  have hthird_le : ∫ u, |u - ν₁[id]| ^ 3 ∂ν₁ ≤ B ^ 3 := by
    simp only [hmean_zero, sub_zero]
    have hint_cube : Integrable (fun u : ℝ ↦ |u| ^ 3) ν₁ :=
      Integrable.of_bound (measurable_norm.pow_const 3).aestronglyMeasurable (B ^ 3)
        (hae_bd.mono fun u hu ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg u) 3)]
          exact pow_le_pow_left₀ (abs_nonneg u) hu 3)
    exact (integral_mono_ae hint_cube (integrable_const (B ^ 3))
      (hae_bd.mono fun u hu ↦ pow_le_pow_left₀ (abs_nonneg u) hu 3)).trans_eq (by simp)
  exact ⟨hp_pos, hp_le_one, hν₁_prob, hae_bd, hmean_zero, hvar_ge_one, hthird_le⟩

private lemma symmetrization_partialSumRange_sq_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hmeas : ∀ i : ℕ, Measurable (X i)) {μ : Measure ℝ}
    (hident : ∀ i : ℕ, HasLaw (X i) μ P) (hind : iIndepFun X P)
    (m r : ℕ) (u δ : ℝ) :
    (P.real {ω | |partialSumRange X m (m + r) ω - u| ≤ δ * Real.sqrt (r : ℝ)}) ^ 2 ≤
      (Measure.pi fun _ : Fin r ↦ symmDiffLaw μ).real
        {y : Fin r → ℝ | |∑ j : Fin r, y j| ≤ 2 * δ * Real.sqrt (r : ℝ)} := by
  have hμ_prob : IsProbabilityMeasure μ := ((hident 0).isProbabilityMeasure_iff).mp ‹_›
  let f : Ω → (Fin r → ℝ) := fun ω (j : Fin r) ↦ X (m + j.1) ω
  have hf_meas : Measurable f := measurable_pi_iff.mpr fun j ↦ hmeas (m + j.1)
  have hf_map : P.map f = Measure.pi (fun _ : Fin r ↦ μ) := by
    have hind_fin : iIndepFun (fun (j : Fin r) ω ↦ X (m + j.1) ω) P :=
      hind.precomp (g := fun j : Fin r ↦ m + j.1)
        (fun i j (h : m + i.1 = m + j.1) ↦ Fin.ext (by omega))
    rw [hind_fin.map_fun_eq_pi_map (fun j : Fin r ↦ (hmeas (m + j.1)).aemeasurable)]
    congr 1; funext j; exact (hident (m + j.1)).map_eq
  let subPi : (Fin r → ℝ) × (Fin r → ℝ) → (Fin r → ℝ) := fun q j ↦ q.1 j - q.2 j
  have hsubPi_meas : Measurable subPi :=
    measurable_pi_iff.mpr fun j ↦
      ((measurable_pi_apply j).comp measurable_fst).sub
        ((measurable_pi_apply j).comp measurable_snd)
  let g : Ω × Ω → (Fin r → ℝ) := subPi ∘ Prod.map f f
  have hg_meas : Measurable g := hsubPi_meas.comp (hf_meas.prodMap hf_meas)
  have hg_map : (P.prod P).map g = Measure.pi (fun _ : Fin r ↦ symmDiffLaw μ) := by
    have hprod_map : (P.prod P).map (Prod.map f f) = (P.map f).prod (P.map f) := by
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      have hpre : Prod.map f f ⁻¹' (s ×ˢ t) = (f ⁻¹' s) ×ˢ (f ⁻¹' t) := by ext ⟨x, y⟩; simp
      rw [Measure.map_apply (hf_meas.prodMap hf_meas) (hs.prod ht),
        hpre, Measure.prod_prod, Measure.map_apply hf_meas hs, Measure.map_apply hf_meas ht]
    rw [← Measure.map_map hsubPi_meas (hf_meas.prodMap hf_meas), hprod_map, hf_map]
    have hcomp : subPi = (fun z : Fin r → ℝ × ℝ ↦ fun j : Fin r ↦ subPair (z j)) ∘
        (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin r)).symm := by ext q j; rfl
    have hdiff_meas : Measurable (fun z : Fin r → ℝ × ℝ ↦ fun j : Fin r ↦ subPair (z j)) :=
      measurable_pi_iff.mpr fun j ↦ measurable_subPair.comp (measurable_pi_apply j)
    rw [hcomp, ← Measure.map_map hdiff_meas
      (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin r)).symm.measurable,
      (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin r)
        (fun _ ↦ μ) (fun _ ↦ μ)).symm.map_eq,
      Measure.pi_map_pi (fun _ ↦ measurable_subPair.aemeasurable)]
    rfl
  let A : Set Ω := {ω | |partialSumRange X m (m + r) ω - u| ≤ δ * Real.sqrt (r : ℝ)}
  let B_set : Set (Fin r → ℝ) :=
    {y : Fin r → ℝ | |∑ j : Fin r, y j| ≤ 2 * δ * Real.sqrt (r : ℝ)}
  have hB_meas : MeasurableSet B_set :=
    measurableSet_le (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).norm
      measurable_const
  have hsub : A ×ˢ A ⊆ g ⁻¹' B_set := by
    intro p ⟨hp1, hp2⟩
    simp only [A, Set.mem_ofPred_eq] at hp1 hp2
    simp only [Set.mem_preimage, B_set, Set.mem_ofPred_eq, g, Function.comp_apply, subPi, f]
    have hsum_eq : ∀ ω : Ω, ∑ j : Fin r, X (m + j.1) ω = partialSumRange X m (m + r) ω := fun ω ↦ by
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ X (m + k) ω) r, partialSumRange_def,
        Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    rw [Finset.sum_sub_distrib]
    change |∑ j : Fin r, X (m + j.1) p.1 - ∑ j : Fin r, X (m + j.1) p.2| ≤ _
    rw [hsum_eq p.1, hsum_eq p.2]
    linarith [abs_sub_le (partialSumRange X m (m + r) p.1) u (partialSumRange X m (m + r) p.2),
      abs_sub_comm u (partialSumRange X m (m + r) p.2)]
  have hsq_eq : (P.real A) ^ 2 = (P.prod P).real (A ×ˢ A) := by
    rw [sq, Measure.real_def, Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
  rw [hsq_eq, ← hg_map]
  simp only [Measure.real_def]
  rw [Measure.map_apply hg_meas hB_meas]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

private lemma bounded_symm_pi_interval_prob_le {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {B : ℝ} (hae_bd : ∀ᵐ u ∂ρ, |u| ≤ B)
    (hvar_ge : 1 ≤ Var[id; ρ]) (hthird_le : ∫ u, |u - ρ[id]| ^ 3 ∂ρ ≤ B ^ 3)
    {k : ℕ} (hk : 1 ≤ k) {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 < δ) (c₀ : ℝ) :
    (Measure.pi fun _ : Fin k ↦ ρ).real
      {y : Fin k → ℝ | |(∑ j : Fin k, y j) + c₀| ≤ 2 * δ * R} ≤
      (4 * R / Real.sqrt (k : ℝ)) * δ + (1 + 54 * B ^ 3) / Real.sqrt (k : ℝ) := by
  let Pρ := Measure.pi (fun _ : Fin k ↦ ρ)
  let σρ := Real.sqrt ((k : ℝ) * Var[id; ρ])
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hσρ_ge : Real.sqrt (k : ℝ) ≤ σρ :=
    Real.sqrt_le_sqrt (le_mul_of_one_le_right hk_pos.le hvar_ge)
  have hsub : {y : Fin k → ℝ | |(∑ j : Fin k, y j) + c₀| ≤ 2 * δ * R} ⊆
      {y : Fin k → ℝ | -2 * δ * R - c₀ ≤ ∑ j : Fin k, y j ∧
        ∑ j : Fin k, y j < (-2 * δ * R - c₀) + (4 * δ * R + 1)} := fun y hy ↦ by
    simp only [Set.mem_ofPred_eq, abs_le] at hy ⊢; exact ⟨by linarith, by linarith⟩
  have hmono : Pρ.real {y : Fin k → ℝ | |(∑ j : Fin k, y j) + c₀| ≤ 2 * δ * R} ≤
      (4 * δ * R + 1) / σρ + 54 * ((k : ℝ) * ∫ u, |u - ρ[id]| ^ 3 ∂ρ) / σρ ^ 3 :=
    (measureReal_mono hsub).trans (ProbabilityTheory.pi_interval_prob_le_berryEsseen (ν := ρ) hk
      hae_bd (by linarith) (by positivity : 0 < 4 * δ * R + 1) (-2 * δ * R - c₀))
  have hint_nonneg : 0 ≤ ∫ u, |u - ρ[id]| ^ 3 ∂ρ :=
    integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3
  have hterm1 : (4 * δ * R + 1) / σρ ≤ (4 * δ * R + 1) / Real.sqrt (k : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) hsqrt_k_pos hσρ_ge
  have hterm2 : 54 * ((k : ℝ) * ∫ u, |u - ρ[id]| ^ 3 ∂ρ) / σρ ^ 3 ≤
      54 * B ^ 3 / Real.sqrt (k : ℝ) := by
    have hcube : (Real.sqrt (k : ℝ)) ^ 3 = (k : ℝ) * Real.sqrt (k : ℝ) := by
      rw [show (Real.sqrt (k : ℝ)) ^ 3 = (Real.sqrt (k : ℝ)) ^ 2 * Real.sqrt (k : ℝ) by ring,
        Real.sq_sqrt hk_pos.le]
    have hkne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have hsqne : Real.sqrt (k : ℝ) ≠ 0 := hsqrt_k_pos.ne'
    calc 54 * ((k : ℝ) * ∫ u, |u - ρ[id]| ^ 3 ∂ρ) / σρ ^ 3
        ≤ 54 * ((k : ℝ) * ∫ u, |u - ρ[id]| ^ 3 ∂ρ) / (Real.sqrt (k : ℝ)) ^ 3 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hsqrt_k_pos 3)
            (pow_le_pow_left₀ hsqrt_k_pos.le hσρ_ge 3)
      _ ≤ 54 * ((k : ℝ) * B ^ 3) / (Real.sqrt (k : ℝ)) ^ 3 := by gcongr
      _ = 54 * B ^ 3 / Real.sqrt (k : ℝ) := by rw [hcube]; field_simp
  calc Pρ.real {y : Fin k → ℝ | |(∑ j : Fin k, y j) + c₀| ≤ 2 * δ * R}
      ≤ (4 * δ * R + 1) / σρ + 54 * ((k : ℝ) * ∫ u, |u - ρ[id]| ^ 3 ∂ρ) / σρ ^ 3 := hmono
    _ ≤ (4 * δ * R + 1) / Real.sqrt (k : ℝ) + 54 * B ^ 3 / Real.sqrt (k : ℝ) :=
          add_le_add hterm1 hterm2
    _ = (4 * R / Real.sqrt (k : ℝ)) * δ + (1 + 54 * B ^ 3) / Real.sqrt (k : ℝ) := by ring

private noncomputable def bernoulliMeasure (p : ℝ) : Measure Bool :=
  ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false

private lemma isProbabilityMeasure_bernoulliMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (bernoulliMeasure p) :=
  ⟨by simp [bernoulliMeasure, ← ENNReal.ofReal_add hp0 (sub_nonneg.mpr hp1)]⟩

private lemma bernoulli_sum_lower_tail_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {r : ℕ} (hr : 1 ≤ r) :
    (Measure.pi fun _ : Fin r ↦ bernoulliMeasure p).real
      {b : Fin r → Bool |
        ((Finset.univ.filter (fun j : Fin r ↦ b j = true)).card : ℝ) < (p / 2) * (r : ℝ)} ≤
      (4 / p ^ 2) * (r : ℝ)⁻¹ := by
  have : IsProbabilityMeasure (bernoulliMeasure p) :=
    isProbabilityMeasure_bernoulliMeasure hp0.le hp1
  let Pβ := Measure.pi (fun _ : Fin r ↦ bernoulliMeasure p)
  let Z : Fin r → (Fin r → Bool) → ℝ := fun j b ↦ (if b j then (1 : ℝ) else 0) - p
  have hZ_meas : ∀ j : Fin r, Measurable (Z j) := fun _ ↦ Measurable.of_discrete
  have hZ_bd : ∀ (j : Fin r) (b : Fin r → Bool), |Z j b| ≤ 2 := fun j b ↦ by
    dsimp only [Z]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hZ_int : ∀ j : Fin r, Integrable (Z j) Pβ := fun j ↦
    Integrable.of_bound (hZ_meas j).aestronglyMeasurable 2
      (Filter.Eventually.of_forall fun b ↦ by simpa [Real.norm_eq_abs] using hZ_bd j b)
  have hZ_mean : ∀ j : Fin r, ∫ b, Z j b ∂Pβ = 0 := fun j ↦ by
    dsimp only [Z]
    have h1 := (integral_map (μ := Pβ) (φ := fun b : Fin r → Bool ↦ b j)
      (f := fun u : Bool ↦ (if u then (1 : ℝ) else 0) - p)
      (measurable_pi_apply j).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable).symm
    rw [h1, (measurePreserving_eval (fun _ : Fin r ↦ bernoulliMeasure p) j).map_eq]
    dsimp only [bernoulliMeasure]
    rw [integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
    simp only [smul_eq_mul, ↓reduceIte, Bool.false_eq_true]; ring
  have hZ_second : ∀ j : Fin r, ∫ b, Z j b ^ 2 ∂Pβ ≤ 1 := fun j ↦ by
    dsimp only [Z]
    have h1 := (integral_map (μ := Pβ) (φ := fun b : Fin r → Bool ↦ b j)
      (f := fun u : Bool ↦ ((if u then (1 : ℝ) else 0) - p) ^ 2)
      (measurable_pi_apply j).aemeasurable
      Measurable.of_discrete.aestronglyMeasurable).symm
    rw [h1, (measurePreserving_eval (fun _ : Fin r ↦ bernoulliMeasure p) j).map_eq]
    dsimp only [bernoulliMeasure]
    rw [integral_add_measure
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
        ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal hp0.le, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1)]
    simp only [smul_eq_mul, ↓reduceIte, Bool.false_eq_true]; nlinarith
  have hZ_ind : iIndepFun Z Pβ :=
    iIndepFun_pi (X := fun _ (u : Bool) ↦ (if u then (1 : ℝ) else 0) - p)
      (fun _ ↦ Measurable.aemeasurable .of_discrete)
  have hprod_int : ∀ i j : Fin r, Integrable (fun b ↦ Z i b * Z j b) Pβ := fun i j ↦
    (hZ_int j).bdd_mul (hZ_meas i).aestronglyMeasurable
      (Filter.Eventually.of_forall fun b ↦ by simpa [Real.norm_eq_abs] using hZ_bd i b)
  have hexp : ∀ b : Fin r → Bool,
      (∑ j : Fin r, Z j b) ^ 2 = ∑ i : Fin r, ∑ j : Fin r, Z i b * Z j b := fun b ↦ by
    rw [sq, Finset.sum_mul_sum]
  have hint_sq : Integrable (fun b : Fin r → Bool ↦ (∑ j : Fin r, Z j b) ^ 2) Pβ := by
    simp_rw [hexp]
    exact integrable_finset_sum_real Pβ Finset.univ _ fun i _ ↦
      integrable_finset_sum_real Pβ Finset.univ _ fun j _ ↦ hprod_int i j
  have hsum_sq_int : ∫ b, (∑ j : Fin r, Z j b) ^ 2 ∂Pβ ≤ (r : ℝ) := by
    simp_rw [hexp]
    rw [integral_finset_sum_real Pβ Finset.univ _ fun i _ ↦
      integrable_finset_sum_real Pβ Finset.univ _ fun j _ ↦ hprod_int i j]
    have hinner : ∀ i : Fin r,
        ∫ b, ∑ j : Fin r, Z i b * Z j b ∂Pβ = ∫ b, Z i b ^ 2 ∂Pβ := fun i ↦ by
      rw [integral_finset_sum_real Pβ Finset.univ _ fun j _ ↦ hprod_int i j,
        Finset.sum_eq_single i]
      · simp [sq]
      · intro j _ hji
        rw [(hZ_ind.indepFun hji.symm).integral_fun_mul_eq_mul_integral
          (hZ_meas i).aestronglyMeasurable (hZ_meas j).aestronglyMeasurable,
          hZ_mean i, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp_rw [hinner]
    exact (Finset.sum_le_sum fun i _ ↦ hZ_second i).trans_eq (by simp)
  let ε : ℝ := ((p / 2) * (r : ℝ)) ^ 2
  have hε_pos : 0 < ε := by positivity
  have hsub : {b : Fin r → Bool |
      ((Finset.univ.filter (fun j : Fin r ↦ b j = true)).card : ℝ) < (p / 2) * (r : ℝ)} ⊆
      {b : Fin r → Bool | ε ≤ (∑ j : Fin r, Z j b) ^ 2} := by
    intro b hb; simp only [Set.mem_ofPred_eq] at hb ⊢
    have hsumZ : ∑ j : Fin r, Z j b =
        ((Finset.univ.filter (fun j : Fin r ↦ b j = true)).card : ℝ) - p * (r : ℝ) := by
      simp only [Z, Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm (r : ℝ) p]
    rw [hsumZ]
    have hsq_le := pow_le_pow_left₀ (by positivity)
      (show (p / 2) * (r : ℝ) ≤ p * (r : ℝ) -
        ((Finset.univ.filter (fun j : Fin r ↦ b j = true)).card : ℝ) by linarith) 2
    rwa [show (p * (r : ℝ) - ((Finset.univ.filter (fun j : Fin r ↦ b j = true)).card : ℝ)) ^ 2 =
      (((Finset.univ.filter (fun j : Fin r ↦ b j = true)).card : ℝ) - p * (r : ℝ)) ^ 2 by ring]
      at hsq_le
  have hle : ε * Pβ.real {b : Fin r → Bool |
      ((Finset.univ.filter (fun j : Fin r ↦ b j = true)).card : ℝ) < (p / 2) * (r : ℝ)} ≤
      (r : ℝ) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub) hε_pos.le).trans
      ((mul_meas_ge_le_integral_of_nonneg
        (Filter.Eventually.of_forall fun b ↦ sq_nonneg _) hint_sq ε).trans hsum_sq_int)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  calc Pβ.real {b |
        ((Finset.univ.filter (fun j : Fin r ↦ b j = true)).card : ℝ) < (p / 2) * (r : ℝ)}
      ≤ (r : ℝ) / ε := (le_div_iff₀' hε_pos).mpr hle
    _ = (4 / p ^ 2) * (r : ℝ)⁻¹ := by
        dsimp only [ε]; have hp_ne : p ≠ 0 := hp0.ne'; have hr_ne : (r : ℝ) ≠ 0 := hr_pos.ne'
        field_simp; norm_num

private lemma mixture_pi_sum_interval_prob_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {B : ℝ} (hB1 : 1 ≤ B)
    (htrunc : 1 ≤ ∫ y in Set.Icc (-B) B, y ^ 2 ∂(symmDiffLaw μ))
    (hp_lt : (symmDiffLaw μ).real (Set.Icc (-B) B) < 1)
    {r : ℕ} (hr : 1 ≤ r) {δ : ℝ} (hδ : 0 < δ) :
    let p := (symmDiffLaw μ).real (Set.Icc (-B) B)
    (Measure.pi fun _ : Fin r ↦ symmDiffLaw μ).real
      {y : Fin r → ℝ | |∑ j : Fin r, y j| ≤ 2 * δ * Real.sqrt (r : ℝ)} ≤
      (4 * Real.sqrt (2 / p)) * δ +
        (Real.sqrt (2 / p) * (1 + 54 * B ^ 3) + 4 / p ^ 2) * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
  intro p
  let ν := symmDiffLaw μ
  let S := Set.Icc (-B) B
  let ν₁ := ProbabilityTheory.cond ν S
  let ν₀ := ProbabilityTheory.cond ν Sᶜ
  obtain ⟨hp_pos, hp_le, hν₁_prob, hae_bd, _, hvar_ge, hthird_le⟩ :=
    symmDiffLaw_cond_properties htrunc
  have hcompl_pos : ν Sᶜ ≠ 0 := fun h0 ↦ by
    have hsum := measure_add_measure_compl (μ := ν) (s := S) measurableSet_Icc
    rw [h0, add_zero, measure_univ] at hsum
    have hp1 : p = 1 := by dsimp only [p, S]; rw [Measure.real_def, hsum, ENNReal.toReal_one]
    linarith
  have hν₀_prob : IsProbabilityMeasure ν₀ := cond_isProbabilityMeasure hcompl_pos
  have hβ_prob : IsProbabilityMeasure (bernoulliMeasure p) :=
    isProbabilityMeasure_bernoulliMeasure hp_pos.le hp_le
  let Pβ := Measure.pi (fun _ : Fin r ↦ bernoulliMeasure p)
  let P₁ := Measure.pi (fun _ : Fin r ↦ ν₁)
  let P₀ := Measure.pi (fun _ : Fin r ↦ ν₀)
  let Pmix := Pβ.prod (P₁.prod P₀)
  let Φ : (Fin r → Bool) × (Fin r → ℝ) × (Fin r → ℝ) → (Fin r → ℝ) :=
    fun w j ↦ if w.1 j then w.2.1 j else w.2.2 j
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun j ↦ Measurable.ite
    (measurableSet_eq_fun ((measurable_pi_apply j).comp measurable_fst) measurable_const)
    ((measurable_pi_apply j).comp (measurable_fst.comp measurable_snd))
    ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd))
  have hmix_law : Pmix.map Φ = Measure.pi (fun _ : Fin r ↦ ν) := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hΦ_meas (MeasurableSet.univ_pi hs)]
    let s₁ : (Fin r → Bool) → Fin r → Set ℝ := fun b j ↦ if b j then s j else Set.univ
    let s₀ : (Fin r → Bool) → Fin r → Set ℝ := fun b j ↦ if b j then Set.univ else s j
    have hpre : Φ ⁻¹' (Set.pi Set.univ s) =
        ⋃ b : Fin r → Bool, ({b} ×ˢ ((Set.pi Set.univ (s₁ b)) ×ˢ (Set.pi Set.univ (s₀ b)))) := by
      ext ⟨b, y₁, y₀⟩
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Φ,
        Set.mem_iUnion, Set.mem_prod, Set.mem_singleton_iff, s₁, s₀]
      refine ⟨fun h ↦ ⟨b, rfl, fun j ↦ ?_, fun j ↦ ?_⟩, ?_⟩
      · cases hbj : b j <;> simp only [↓reduceIte, Bool.false_eq_true]
        · exact Set.mem_univ _
        · have hj := h j; rw [hbj] at hj; exact hj
      · cases hbj : b j <;> simp only [↓reduceIte, Bool.false_eq_true]
        · have hj := h j; rw [hbj] at hj; exact hj
        · exact Set.mem_univ _
      · rintro ⟨b', rfl, h1, h0⟩ j
        cases hbj : b j
        · have hj0 := h0 j; rw [hbj] at hj0; exact hj0
        · have hj1 := h1 j; rw [hbj] at hj1; exact hj1
    have hdisj : Pairwise (fun b₁ b₂ : Fin r → Bool ↦ Disjoint
        ({b₁} ×ˢ ((Set.pi Set.univ (s₁ b₁)) ×ˢ (Set.pi Set.univ (s₀ b₁))))
        ({b₂} ×ˢ ((Set.pi Set.univ (s₁ b₂)) ×ˢ (Set.pi Set.univ (s₀ b₂))))) :=
      fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hw1 hw2 ↦ hne (hw1.1.symm.trans hw2.1)
    have hmeas_piece : ∀ b : Fin r → Bool,
        MeasurableSet ({b} ×ˢ ((Set.pi Set.univ (s₁ b)) ×ˢ (Set.pi Set.univ (s₀ b)))) := fun b ↦
      (measurableSet_singleton b).prod ((MeasurableSet.univ_pi fun j ↦ by
        dsimp only [s₁]; split_ifs <;> [exact hs j; exact MeasurableSet.univ]).prod
        (MeasurableSet.univ_pi fun j ↦ by
          dsimp only [s₀]; split_ifs <;> [exact MeasurableSet.univ; exact hs j]))
    rw [hpre, measure_iUnion hdisj hmeas_piece, tsum_fintype]
    have hterm : ∀ b : Fin r → Bool,
        Pmix ({b} ×ˢ ((Set.pi Set.univ (s₁ b)) ×ˢ (Set.pi Set.univ (s₀ b)))) =
          ∏ j : Fin r, (bernoulliMeasure p {b j} * ν₁ (s₁ b j) * ν₀ (s₀ b j)) := fun b ↦ by
      have hsing : ({b} : Set (Fin r → Bool)) = Set.pi Set.univ (fun j ↦ {b j}) := by
        ext x; simp [funext_iff]
      dsimp only [Pmix, Pβ, P₁, P₀]
      rw [Measure.prod_prod, Measure.prod_prod, hsing,
        Measure.pi_pi, Measure.pi_pi, Measure.pi_pi,
        ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
    simp_rw [hterm]
    rw [← Fintype.prod_sum (fun (j : Fin r) (u : Bool) ↦
      bernoulliMeasure p {u} * ν₁ (if u then s j else Set.univ) * ν₀ (if u then Set.univ else s j))]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_bool]
    have hνS : ν S = ENNReal.ofReal p := by
      simp [p, S, Measure.real]; rfl
    have hνSc : ν Sᶜ = ENNReal.ofReal (1 - p) := by
      have h1 := measure_add_measure_compl (μ := ν) (s := S) measurableSet_Icc
      rw [measure_univ] at h1
      have hSc_eq : ν Sᶜ = 1 - ν S := by rw [← h1, ENNReal.add_sub_cancel_left (measure_ne_top ν _)]
      rw [hSc_eq, hνS, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hp_pos.le]
    have htrue : bernoulliMeasure p {true} * ν₁ (if true then s j else Set.univ) *
        ν₀ (if true then Set.univ else s j) = ν₁ (s j) * ν S := by
      simp [bernoulliMeasure, hνS, mul_comm]
    have hfalse : bernoulliMeasure p {false} * ν₁ (if false then s j else Set.univ) *
        ν₀ (if false then Set.univ else s j) = ν₀ (s j) * ν Sᶜ := by
      simp [bernoulliMeasure, hνSc, mul_comm]
    rw [htrue, hfalse]
    exact cond_add_cond_compl_eq (μ := ν) measurableSet_Icc (t := s j)
  let B_set : Set (Fin r → ℝ) :=
    {y : Fin r → ℝ | |∑ j : Fin r, y j| ≤ 2 * δ * Real.sqrt (r : ℝ)}
  have hB_meas : MeasurableSet B_set :=
    measurableSet_le (Finset.measurable_sum _ fun j _ ↦ measurable_pi_apply j).norm
      measurable_const
  rw [← hmix_law, Measure.real_def, Measure.map_apply hΦ_meas hB_meas, ← Measure.real_def]
  let slice : (Fin r → Bool) → Set ((Fin r → ℝ) × (Fin r → ℝ)) :=
    fun b ↦ {q | (b, q) ∈ Φ ⁻¹' B_set}
  have hslice_meas : ∀ b : Fin r → Bool, MeasurableSet (slice b) := fun b ↦
    (hΦ_meas hB_meas).preimage (measurable_const.prodMk measurable_id)
  have hsum_decomp : Pmix.real (Φ ⁻¹' B_set) =
      ∑ b : Fin r → Bool, Pβ.real {b} * (P₁.prod P₀).real (slice b) := by
    have hdecomp_set : Φ ⁻¹' B_set = ⋃ b : Fin r → Bool, ({b} ×ˢ slice b) := by
      ext ⟨b, q⟩; simp [slice]
    rw [hdecomp_set, Measure.real_def,
      measure_iUnion (fun _ _ hne ↦ Set.disjoint_left.mpr fun _ hw1 hw2 ↦
        hne ((Set.mem_singleton_iff.mp (Set.mem_prod.mp hw1).1).symm.trans
          (Set.mem_singleton_iff.mp (Set.mem_prod.mp hw2).1)))
        fun b ↦ (measurableSet_singleton b).prod (hslice_meas b),
      tsum_fintype, ENNReal.toReal_sum (fun b _ ↦ measure_ne_top Pmix _)]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    dsimp only [Pmix]
    rw [Measure.prod_prod, ENNReal.toReal_mul, Measure.real_def, Measure.real_def]
  rw [hsum_decomp]
  let K : (Fin r → Bool) → ℕ :=
    fun b ↦ (Finset.univ.filter (fun j : Fin r ↦ b j = true)).card
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun b : Fin r → Bool ↦ (K b : ℝ) < (p / 2) * (r : ℝ))]
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_rpow : (r : ℝ)⁻¹ ≤ (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_neg_one (r : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hr) (by norm_num)
  have hbad_le : ∑ b ∈ Finset.univ.filter (fun b : Fin r → Bool ↦ (K b : ℝ) < (p / 2) * (r : ℝ)),
      Pβ.real {b} * (P₁.prod P₀).real (slice b) ≤ (4 / p ^ 2) * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
    calc ∑ b ∈ Finset.univ.filter (fun b : Fin r → Bool ↦ (K b : ℝ) < (p / 2) * (r : ℝ)),
          Pβ.real {b} * (P₁.prod P₀).real (slice b)
        ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin r → Bool ↦ (K b : ℝ) < (p / 2) * (r : ℝ)),
            Pβ.real {b} * 1 :=
          Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left
            (by rw [← probReal_univ (μ := P₁.prod P₀)]; exact measureReal_mono (Set.subset_univ _))
            measureReal_nonneg
      _ = Pβ.real {b : Fin r → Bool | (K b : ℝ) < (p / 2) * (r : ℝ)} := by
          simp only [mul_one, Measure.real_def]
          rw [← ENNReal.toReal_sum (fun b _ ↦ measure_ne_top Pβ _)]
          congr 1
          have hset_eq : {b : Fin r → Bool | (K b : ℝ) < (p / 2) * (r : ℝ)} =
              ⋃ b ∈ Finset.univ.filter (fun b : Fin r → Bool ↦ (K b : ℝ) < (p / 2) * (r : ℝ)),
                ({b} : Set (Fin r → Bool)) := by ext b; simp
          rw [hset_eq, measure_biUnion_finset
            (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
            (fun b _ ↦ measurableSet_singleton b)]
      _ ≤ (4 / p ^ 2) * (r : ℝ)⁻¹ := bernoulli_sum_lower_tail_le hp_pos hp_le hr
      _ ≤ (4 / p ^ 2) * (r : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hr_rpow (by positivity)
  let M : ℝ := (4 * Real.sqrt (2 / p)) * δ +
    Real.sqrt (2 / p) * (1 + 54 * B ^ 3) * (r : ℝ) ^ (-(1 / 2 : ℝ))
  have hM_nonneg : 0 ≤ M := by positivity
  have hgood_each : ∀ b : Fin r → Bool, ¬ ((K b : ℝ) < (p / 2) * (r : ℝ)) →
      (P₁.prod P₀).real (slice b) ≤ M := by
    intro b hb_ge_not
    have hb_ge : (p / 2) * (r : ℝ) ≤ (K b : ℝ) := not_lt.mp hb_ge_not
    have hk_pos_real : (0 : ℝ) < (K b : ℝ) := lt_of_lt_of_le (by positivity) hb_ge
    have hk1 : 1 ≤ K b := Nat.cast_pos.mp hk_pos_real
    have hsqrt_prod : Real.sqrt (r : ℝ) * (r : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hr_pos]; norm_num
    have hinv_sqrt_k : 1 / Real.sqrt (K b : ℝ) ≤
        Real.sqrt (2 / p) * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
      refine (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt hb_ge)).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div hp_pos.le 2, Real.sqrt_div zero_le_two]
      have hsq2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hsqp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
      have hsqr : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
      have hinv_r : 1 / Real.sqrt (r : ℝ) = (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [div_eq_iff hsqr, mul_comm, hsqrt_prod]
      rw [← hinv_r]; field_simp; rfl
    have hratio_sqrt : Real.sqrt (r : ℝ) / Real.sqrt (K b : ℝ) ≤ Real.sqrt (2 / p) := by
      calc Real.sqrt (r : ℝ) / Real.sqrt (K b : ℝ)
          = Real.sqrt (r : ℝ) * (1 / Real.sqrt (K b : ℝ)) := by ring
        _ ≤ Real.sqrt (r : ℝ) * (Real.sqrt (2 / p) * (r : ℝ) ^ (-(1 / 2 : ℝ))) :=
            mul_le_mul_of_nonneg_left hinv_sqrt_k (Real.sqrt_nonneg _)
        _ = Real.sqrt (2 / p) * (Real.sqrt (r : ℝ) * (r : ℝ) ^ (-(1 / 2 : ℝ))) := by ring
        _ = Real.sqrt (2 / p) := by rw [hsqrt_prod, mul_one]
    have hslice_y0 : ∀ y₀ : Fin r → ℝ,
        P₁.real {y₁ : Fin r → ℝ | (y₁, y₀) ∈ slice b} ≤ M := by
      intro y₀
      let eSub : {j : Fin r // b j = true} ≃ Fin (K b) :=
        Fintype.equivFinOfCardEq (by simp [K, Fintype.card_subtype])
      let proj : (Fin r → ℝ) → (Fin (K b) → ℝ) := fun y₁ i ↦ y₁ (eSub.symm i).1
      have hproj_meas : Measurable proj :=
        measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (eSub.symm i).1
      have hproj_map : P₁.map proj = Measure.pi (fun _ : Fin (K b) ↦ ν₁) := by
        have hmp := (measurePreserving_piCongrLeft (fun _ : Fin (K b) ↦ ν₁) eSub).comp
          ((measurePreserving_fst
            (μ := Measure.pi fun _ : {j : Fin r // b j = true} ↦ ν₁)
            (ν := Measure.pi fun _ : {j : Fin r // ¬ b j = true} ↦ ν₁)).comp
            (measurePreserving_piEquivPiSubtypeProd
              (fun _ : Fin r ↦ ν₁) (fun j : Fin r ↦ b j = true)))
        have hfn : (MeasurableEquiv.piCongrLeft (fun _ : Fin (K b) ↦ ℝ) eSub ∘
            Prod.fst ∘ MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin r ↦ ℝ)
              (fun j : Fin r ↦ b j = true)) = proj := by
          ext y₁ i; simp [proj, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
        rw [← hfn]; exact hmp.map_eq
      let c₀ : ℝ := ∑ j : {j : Fin r // ¬ b j = true}, y₀ j.1
      have hpre_y1 : {y₁ : Fin r → ℝ | (y₁, y₀) ∈ slice b} =
          proj ⁻¹' {z : Fin (K b) → ℝ |
            |(∑ i : Fin (K b), z i) + c₀| ≤ 2 * δ * Real.sqrt (r : ℝ)} := by
        ext y₁; simp only [slice, Set.mem_preimage, Set.mem_ofPred_eq, B_set, Φ, proj, c₀]
        have hpos_sum : (∑ j : {j : Fin r // b j = true}, (if b j.1 then y₁ j.1 else y₀ j.1)) =
            ∑ i : Fin (K b), y₁ (eSub.symm i).1 :=
          (Finset.sum_congr rfl fun j _ ↦ by simp [j.2]).trans
            (Equiv.sum_comp eSub.symm (fun j : {j : Fin r // b j = true} ↦ y₁ j.1)).symm
        have hneg_sum : (∑ j : {j : Fin r // ¬ b j = true}, (if b j.1 then y₁ j.1 else y₀ j.1)) =
            ∑ j : {j : Fin r // ¬ b j = true}, y₀ j.1 :=
          Finset.sum_congr rfl fun j _ ↦ by simp [j.2]
        rw [← Fintype.sum_subtype_add_sum_subtype
          (fun j : Fin r ↦ b j = true) (fun j : Fin r ↦ if b j then y₁ j else y₀ j),
          hpos_sum, hneg_sum]
      have htarget_meas : MeasurableSet
          {z : Fin (K b) → ℝ | |(∑ i : Fin (K b), z i) + c₀| ≤ 2 * δ * Real.sqrt (r : ℝ)} :=
        measurableSet_le ((Finset.measurable_sum _ fun i _ ↦
          measurable_pi_apply i).add measurable_const).norm measurable_const
      rw [hpre_y1, Measure.real_def, ← Measure.map_apply hproj_meas htarget_meas,
        hproj_map, ← Measure.real_def]
      calc (Measure.pi fun _ : Fin (K b) ↦ ν₁).real
            {z | |(∑ i, z i) + c₀| ≤ 2 * δ * Real.sqrt (r : ℝ)}
          ≤ (4 * Real.sqrt (r : ℝ) / Real.sqrt (K b : ℝ)) * δ +
              (1 + 54 * B ^ 3) / Real.sqrt (K b : ℝ) :=
            bounded_symm_pi_interval_prob_le hae_bd hvar_ge hthird_le hk1
              (Real.sqrt_nonneg (r : ℝ)) hδ c₀
        _ ≤ (4 * Real.sqrt (2 / p)) * δ +
              (1 + 54 * B ^ 3) * (Real.sqrt (2 / p) * (r : ℝ) ^ (-(1 / 2 : ℝ))) :=
            add_le_add (mul_le_mul_of_nonneg_right
              (by nlinarith [hratio_sqrt, show 4 * Real.sqrt (r : ℝ) / Real.sqrt (K b : ℝ) =
                4 * (Real.sqrt (r : ℝ) / Real.sqrt (K b : ℝ)) by ring]) hδ.le)
              (by rw [div_eq_mul_one_div]
                  exact mul_le_mul_of_nonneg_left hinv_sqrt_k (by positivity))
        _ = M := by dsimp only [M]; ring
    rw [Measure.real_def, Measure.prod_apply_symm (hslice_meas b)]
    have hlint : ∫⁻ y₀, P₁ ((fun y₁ ↦ (y₁, y₀)) ⁻¹' slice b) ∂P₀ ≤ ENNReal.ofReal M := by
      calc ∫⁻ y₀, P₁ ((fun y₁ ↦ (y₁, y₀)) ⁻¹' slice b) ∂P₀
          ≤ ∫⁻ _, ENNReal.ofReal M ∂P₀ := lintegral_mono fun y₀ ↦ by
            have h1 := hslice_y0 y₀; rw [Measure.real_def] at h1
            exact (ENNReal.ofReal_toReal (measure_ne_top P₁ _)).symm.trans_le
              (ENNReal.ofReal_le_ofReal h1)
        _ = ENNReal.ofReal M := by rw [lintegral_const, measure_univ, mul_one]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hlint).trans_eq
      (ENNReal.toReal_ofReal hM_nonneg)
  have hgood_le :
      ∑ b ∈ Finset.univ.filter (fun b : Fin r → Bool ↦ ¬ ((K b : ℝ) < (p / 2) * (r : ℝ))),
        Pβ.real {b} * (P₁.prod P₀).real (slice b) ≤ M := by
    calc ∑ b ∈ Finset.univ.filter (fun b : Fin r → Bool ↦ ¬ ((K b : ℝ) < (p / 2) * (r : ℝ))),
          Pβ.real {b} * (P₁.prod P₀).real (slice b)
        ≤ ∑ b : Fin r → Bool, Pβ.real {b} * M :=
          (Finset.sum_le_sum fun b hb ↦ mul_le_mul_of_nonneg_left
            (hgood_each b (Finset.mem_filter.mp hb).2) measureReal_nonneg).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              mul_nonneg measureReal_nonneg hM_nonneg)
      _ = (∑ b : Fin r → Bool, Pβ.real {b}) * M := (Finset.sum_mul _ _ _).symm
      _ = M := by
          have huniv : (⋃ b ∈ (Finset.univ : Finset (Fin r → Bool)), ({b} : Set (Fin r → Bool))) =
              Set.univ := by ext b; simp
          simp only [Measure.real_def]
          rw [← ENNReal.toReal_sum (fun b _ ↦ measure_ne_top Pβ _),
            ← measure_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
              (fun b _ ↦ measurableSet_singleton b), huniv, measure_univ, ENNReal.toReal_one,
            one_mul]
  calc ∑ b ∈ Finset.univ.filter (fun b : Fin r → Bool ↦ (K b : ℝ) < (p / 2) * (r : ℝ)),
          Pβ.real {b} * (P₁.prod P₀).real (slice b) +
        ∑ b ∈ Finset.univ.filter (fun b : Fin r → Bool ↦ ¬ ((K b : ℝ) < (p / 2) * (r : ℝ))),
          Pβ.real {b} * (P₁.prod P₀).real (slice b)
      ≤ (4 / p ^ 2) * (r : ℝ) ^ (-(1 / 2 : ℝ)) + M := add_le_add hbad_le hgood_le
    _ = (4 * Real.sqrt (2 / p)) * δ +
          (Real.sqrt (2 / p) * (1 + 54 * B ^ 3) + 4 / p ^ 2) * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
        dsimp only [M]; ring

/-- Unconditional `L^2` i.i.d. partial-sum interval anti-concentration bound (Section 3 of Li and
Tan, `arXiv:2312.09499`): for an i.i.d. sequence `{X_n}` with finite second moment (`E[X_0] = 0`,
`E[X_0^2] = 1`), there exists `C > 0` depending only on the common law `μ` such that for all
`m ≥ 0`, `r ≥ 1`, `u ∈ ℝ`, and `δ > 0`,
`P(|S_{m,m+r} - u| ≤ δ √r) ≤ C (√δ + r^{-1/4})`. -/
theorem prob_abs_partialSumRange_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} {μ G : Measure ℝ} {a b : ℕ → ℝ}
    (h : IsStandardIIDMaxDomain P X μ G a b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (m r : ℕ), 1 ≤ r → ∀ (u δ : ℝ), 0 < δ →
      P.real {ω | |partialSumRange X m (m + r) ω - u| ≤ δ * Real.sqrt (r : ℝ)} ≤
        C * (Real.sqrt δ + (r : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have hP_prob : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hμ_prob : IsProbabilityMeasure μ := ((h.hasLaw 0).isProbabilityMeasure_iff).mp hP_prob
  have hμ_mem : MemLp id 2 μ := by
    rw [← (h.hasLaw 0).map_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id (h.measurable 0).aemeasurable).mpr
      h.memLp_two
  have hμ_mean : ∫ x, x ∂μ = 0 := by
    simpa [h.integral_eq_zero] using ((h.hasLaw 0).integral_eq).symm
  have hμ_sq : ∫ x, x ^ 2 ∂μ = 1 := by
    have hsq_meas : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
    have hsq_law : HasLaw (fun ω ↦ X 0 ω ^ 2) (μ.map (fun x : ℝ ↦ x ^ 2)) P :=
      { aemeasurable := (hsq_meas.comp (h.measurable 0)).aemeasurable
        map_eq := by rw [← (h.hasLaw 0).map_eq, Measure.map_map hsq_meas (h.measurable 0)]; rfl }
    have hint := hsq_law.integral_eq
    change ∫ x, X 0 x ^ 2 ∂P = ∫ y, id y ∂(μ.map (fun x : ℝ ↦ x ^ 2)) at hint
    rw [integral_map hsq_meas.aemeasurable aestronglyMeasurable_id] at hint
    simpa [h.integral_sq_eq_one] using hint.symm
  obtain ⟨B, hB1, htrunc⟩ := symmDiffLaw_exists_truncation_bound hμ_mem hμ_mean hμ_sq
  let p := (symmDiffLaw μ).real (Set.Icc (-B) B)
  obtain ⟨hp_pos, hp_le, _, _, _, _, _⟩ := symmDiffLaw_cond_properties htrunc
  let C₁ : ℝ := 4 * Real.sqrt (2 / p)
  let C₂ : ℝ := Real.sqrt (2 / p) * (1 + 54 * B ^ 3) + 4 / p ^ 2
  have hC₁_nonneg : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC₂_nonneg : 0 ≤ C₂ := by dsimp only [C₂]; positivity
  refine ⟨max 1 (Real.sqrt C₁ + Real.sqrt C₂), by positivity, fun m r hr u δ hδ ↦ ?_⟩
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  by_cases hδ_gt : 1 < δ
  · calc P.real {ω | |partialSumRange X m (m + r) ω - u| ≤ δ * Real.sqrt (r : ℝ)}
        ≤ 1 := by rw [← probReal_univ (μ := P)]; exact measureReal_mono (Set.subset_univ _)
      _ ≤ Real.sqrt δ := Real.one_le_sqrt.mpr hδ_gt.le
      _ ≤ 1 * (Real.sqrt δ + (r : ℝ) ^ (-(1 / 4 : ℝ))) := by
          linarith [Real.rpow_nonneg hr_pos.le (-(1 / 4 : ℝ))]
      _ ≤ max 1 (Real.sqrt C₁ + Real.sqrt C₂) * (Real.sqrt δ + (r : ℝ) ^ (-(1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · have hδ_le : δ ≤ 1 := not_lt.mp hδ_gt
    have hsym_sq := symmetrization_partialSumRange_sq_le h.measurable h.hasLaw h.indep m r u δ
    have hpi_le : (Measure.pi fun _ : Fin r ↦ symmDiffLaw μ).real
        {y : Fin r → ℝ | |∑ j : Fin r, y j| ≤ 2 * δ * Real.sqrt (r : ℝ)} ≤
        C₁ * δ + C₂ * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rcases lt_or_eq_of_le hp_le with hp_lt | hp_eq
      · exact mixture_pi_sum_interval_prob_le hB1 htrunc hp_lt hr hδ
      · have hS_one : (symmDiffLaw μ) (Set.Icc (-B) B) = 1 := by
          have hp_eq' : ((symmDiffLaw μ) (Set.Icc (-B) B)).toReal = 1 := hp_eq
          rwa [ENNReal.toReal_eq_one_iff] at hp_eq'
        have hae_bd : ∀ᵐ y ∂(symmDiffLaw μ), |y| ≤ B := by
          rw [ae_iff, show {y : ℝ | ¬ |y| ≤ B} = (Set.Icc (-B) B)ᶜ by ext y; simp [abs_le]]
          have hsum := measure_add_measure_compl (μ := symmDiffLaw μ)
            (s := Set.Icc (-B) B) measurableSet_Icc
          rw [measure_univ, hS_one] at hsum
          exact (ENNReal.add_right_inj ENNReal.one_ne_top).mp (hsum.trans (add_zero 1).symm)
        have hvar_two : Var[id; symmDiffLaw μ] = 2 := by
          rw [variance_eq_integral aemeasurable_id]
          simp only [id_eq, integral_id_eq_zero_of_map_neg (symmDiffLaw_map_neg μ), sub_zero]
          exact symmDiffLaw_integral_sq_eq_two hμ_mem hμ_mean hμ_sq
        have hthird_le : ∫ y, |y - (symmDiffLaw μ)[id]| ^ 3 ∂(symmDiffLaw μ) ≤ B ^ 3 := by
          simp only [id_eq, integral_id_eq_zero_of_map_neg (symmDiffLaw_map_neg μ), sub_zero]
          have hint_cube : Integrable (fun y : ℝ ↦ |y| ^ 3) (symmDiffLaw μ) :=
            Integrable.of_bound (measurable_norm.pow_const 3).aestronglyMeasurable (B ^ 3)
              (hae_bd.mono fun y hy ↦ by
                rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg y) 3)]
                exact pow_le_pow_left₀ (abs_nonneg y) hy 3)
          exact (integral_mono_ae hint_cube (integrable_const (B ^ 3))
            (hae_bd.mono fun y hy ↦ pow_le_pow_left₀ (abs_nonneg y) hy 3)).trans_eq (by simp)
        have hbe := bounded_symm_pi_interval_prob_le hae_bd
          (by linarith : 1 ≤ Var[id; symmDiffLaw μ])
          hthird_le hr (Real.sqrt_nonneg (r : ℝ)) hδ 0
        simp only [add_zero] at hbe
        have hsqrt2p : 1 ≤ Real.sqrt (2 / p) :=
          Real.one_le_sqrt.mpr (by dsimp only [p]; rw [hp_eq]; norm_num)
        have hsqr : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr_pos).ne'
        have hinv_sqrt : 1 / Real.sqrt (r : ℝ) = (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [div_eq_iff hsqr, mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_add hr_pos]; norm_num
        have hC₂_ge : 1 + 54 * B ^ 3 ≤ C₂ := by
          dsimp only [C₂]; nlinarith [show (0 : ℝ) ≤ 4 / p ^ 2 by positivity]
        calc (Measure.pi fun _ : Fin r ↦ symmDiffLaw μ).real
              {y | |∑ j, y j| ≤ 2 * δ * Real.sqrt (r : ℝ)}
            ≤ (4 * Real.sqrt (r : ℝ) / Real.sqrt (r : ℝ)) * δ +
                (1 + 54 * B ^ 3) / Real.sqrt (r : ℝ) := hbe
          _ = 4 * δ + (1 + 54 * B ^ 3) * (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [mul_div_cancel_right₀ 4 hsqr, div_eq_mul_one_div, hinv_sqrt]
          _ ≤ C₁ * δ + C₂ * (r : ℝ) ^ (-(1 / 2 : ℝ)) :=
              add_le_add (by dsimp only [C₁]; nlinarith)
                (mul_le_mul_of_nonneg_right hC₂_ge (by positivity))
    have hsqrt_quarter_sq : ((r : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 = (r : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]; norm_num
    have hsq_bound :
        (P.real {ω | |partialSumRange X m (m + r) ω - u| ≤ δ * Real.sqrt (r : ℝ)}) ^ 2 ≤
          (Real.sqrt C₁ * Real.sqrt δ + Real.sqrt C₂ * (r : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 := by
      have hnonneg :
          0 ≤ 2 * Real.sqrt C₁ * Real.sqrt C₂ * Real.sqrt δ * (r : ℝ) ^ (-(1 / 4 : ℝ)) := by
        positivity
      calc (P.real {ω | |partialSumRange X m (m + r) ω - u| ≤ δ * Real.sqrt (r : ℝ)}) ^ 2
          ≤ C₁ * δ + C₂ * (r : ℝ) ^ (-(1 / 2 : ℝ)) := hsym_sq.trans hpi_le
        _ ≤ (Real.sqrt C₁ * Real.sqrt δ + Real.sqrt C₂ * (r : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 := by
            nlinarith [Real.sq_sqrt hC₁_nonneg, Real.sq_sqrt hδ.le, Real.sq_sqrt hC₂_nonneg,
              hsqrt_quarter_sq]
    have hprod_ge : Real.sqrt C₁ * Real.sqrt δ + Real.sqrt C₂ * (r : ℝ) ^ (-(1 / 4 : ℝ)) ≤
        (Real.sqrt C₁ + Real.sqrt C₂) * (Real.sqrt δ + (r : ℝ) ^ (-(1 / 4 : ℝ))) := by
      nlinarith [Real.sqrt_nonneg C₁, Real.sqrt_nonneg C₂, Real.sqrt_nonneg δ,
        Real.rpow_nonneg hr_pos.le (-(1 / 4 : ℝ))]
    exact (((abs_le_of_sq_le_sq' hsq_bound (by positivity)).2).trans hprod_ge).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Papers.arxiv_2312_09499
