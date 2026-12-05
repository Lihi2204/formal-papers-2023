module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ambre Chabert, "Weakly turbulent solution
   to Schr\"odinger equation on the two-dimensional torus with real potential decaying at
   infinity", arXiv:2305.15939 (v2), https://arxiv.org/abs/2305.15939 (DOI:
   https://doi.org/10.2140/apde.2025.18.2061). Original paper copyright (c) 2023-2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_15939.Perturbation

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Normed.Lp.Basic

/-!
# Sobolev-Weighted Perturbation Bounds and Cauchy Difference Estimates

This module formalizes Sections 4.3–4.4 and Section 5.1 (`main.tex`, ll. 892–966) of
`main.tex`, establishing uniform unweighted and Sobolev-weighted
$\ell^1_r(\mathbb{Z}^2, \mathbb{C})$ Grönwall bounds and Cauchy difference estimates for the
backward-truncated perturbations `pertTrunc N`:

1. Continuity and stagewise integral bounds for the active potential amplitude
   `σ ↦ potR (activePotIdx σ) σ` (`continuous_potR_activePotIdx`,
   `integral_potR_activePotIdx_stage`, `integral_potR_activePotIdx_le`), together with compiling
   counterexamples documenting **Erratum 4** (`tendsto_betaSeq_sq_mul_stageTime_sub_atTop`,
   `tendsto_betaSeq_mul_stageTime_sub_atTop`).
2. Bundled Sobolev-weighted $\ell^1(\mathbb{Z}^2, \mathbb{C})$ perturbation curves
   `pertTruncWeightedLP N hr` with coordinate evaluation, exterior vanishing, negative-half-line
   constancy, and $\ell^1$ norm series identities (`norm_pertTruncWeightedLP_eq_tsum`,
   `norm_pertTruncWeightedLP_sub_eq_tsum`).
3. Uniform unweighted ($r = 0$) and tame Sobolev-weighted ($r \ge 0$) $\ell^1_r$ bounds on
   `pertTrunc N` across all truncation horizons `N : ℕ` and all times `t : ℝ` via Fubini-free
   finite-sum coupling inequalities and backward integral Grönwall estimates
   (`exists_norm_pertTruncWeightedLP_le`, `exists_tsum_sobolevWeight_norm_pertTrunc_le`).
4. Backward integral equation and Sobolev-weighted $\ell^1_r$ Cauchy difference bounds for
   `pertTrunc M - pertTrunc N` on `(-∞, stageTime N]` whenever `N ≤ M`
   (`pertTrunc_sub_eq_sub_integral`, `exists_norm_pertTruncWeightedLP_sub_le`,
   `exists_tsum_sobolevWeight_norm_pertTrunc_sub_le`).

## Main declarations

* Active-potential kernel & Erratum 4 counterexamples:
  `Papers.arxiv_2305_15939.continuous_potR_activePotIdx`,
  `Papers.arxiv_2305_15939.integral_potR_activePotIdx_stage`,
  `Papers.arxiv_2305_15939.integral_potR_activePotIdx_le`,
  `Papers.arxiv_2305_15939.tendsto_betaSeq_sq_mul_stageTime_sub_atTop`,
  `Papers.arxiv_2305_15939.tendsto_betaSeq_mul_stageTime_sub_atTop`.
* Bundled Sobolev-weighted $\ell^1$ curves:
  `Papers.arxiv_2305_15939.pertTruncWeightedLP`,
  `Papers.arxiv_2305_15939.continuous_pertTruncWeightedLP`,
  `Papers.arxiv_2305_15939.pertTruncWeightedLP_apply`,
  `Papers.arxiv_2305_15939.pertTruncWeightedLP_eq_zero_of_stageTime_le`,
  `Papers.arxiv_2305_15939.pertTruncWeightedLP_stageTime`,
  `Papers.arxiv_2305_15939.pertTruncWeightedLP_eq_of_nonpos`,
  `Papers.arxiv_2305_15939.summable_sobolevWeight_norm_pertTrunc`,
  `Papers.arxiv_2305_15939.norm_pertTruncWeightedLP_eq_tsum`,
  `Papers.arxiv_2305_15939.summable_sobolevWeight_norm_pertTrunc_sub`,
  `Papers.arxiv_2305_15939.norm_pertTruncWeightedLP_sub_eq_tsum`.
* Uniform Sobolev-weighted $\ell^1_r$ bounds:
  `Papers.arxiv_2305_15939.exists_norm_pertTruncWeightedLP_le`,
  `Papers.arxiv_2305_15939.exists_tsum_sobolevWeight_norm_pertTrunc_le`.
* Weighted $\ell^1_r$ Cauchy difference bounds:
  `Papers.arxiv_2305_15939.pertTrunc_sub_eq_sub_integral`,
  `Papers.arxiv_2305_15939.exists_norm_pertTruncWeightedLP_sub_le`,
  `Papers.arxiv_2305_15939.exists_tsum_sobolevWeight_norm_pertTrunc_sub_le`.

## Source correspondence

* `main.tex`:
  * Sec. 4.3 active-potential Grönwall kernel $\beta(t) = 4 r_{l(t)}(t)$ and integral bound
    $\int_t^s \beta(\sigma)\,d\sigma \le C (k(s) + 1)$ (ll. 892–908).
  * Sec. 4.4 uniform $\ell^1$ bounds on $c^N(t)$ via backward Grönwall and super-exponential tail
    summation (ll. 909–934), generalized to all Sobolev weights $r \ge 0$ via tame Peetre bounds.
  * Sec. 5.1 Cauchy difference equation and backward Grönwall estimate for $c^M - c^N$ on
    $(-\infty, T_N]$ (ll. 937–966), generalized to all Sobolev weights $r \ge 0$.

## Formalization Notes

* **Erratum 4 (`main.tex`, ll. 920–925)**: after bounding $r_{l(s)}(s) \le C \beta_{l(s)} \le
  C \beta_{k(s)}$ pointwise on l. 920, l. 923 asserts that $\{s : k(s) = k\}$ has length $l_k$
  with $l_k \beta_k$ constant. In fact $T_{k+1} - T_k = 6 + 2 t_k + t_{k+1} \ge
  (2 \beta_{k+1})^{-1}$, so both $\beta_k^2 (T_{k+1} - T_k) \to +\infty$
  (`tendsto_betaSeq_sq_mul_stageTime_sub_atTop`) and $\beta_k (T_{k+1} - T_k) \to +\infty$
  (`tendsto_betaSeq_mul_stageTime_sub_atTop`). Retaining the exact kernel $r_{l(s)}(s)$ inside the
  Grönwall integral and using $\int_{T_k}^{T_{k+1}} r_{l(\sigma)}(\sigma)\,d\sigma \le
  \frac{13\pi}{4\sqrt{2}}$ (`integral_potR_activePotIdx_stage`) directly yields l. 927 and l. 932.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_15939

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

/-! ### 1. Active-Potential Kernel and Erratum 4 Counterexamples (`main.tex`, ll. 892–925) -/

private lemma stageIdx_of_nonpos {t : ℝ} (ht : t ≤ 0) : stageIdx t = 0 := by
  rcases lt_or_eq_of_le ht with hlt | rfl
  · have hnot : ¬ (0 ≤ t) := not_le.mpr hlt
    simp [stageIdx_def, hnot]
  · exact (stageIdx_eq_iff le_rfl 0).mpr
      ⟨stageTime_zero.le, stageTime_zero ▸ stageTime_strictMono Nat.zero_lt_one⟩

private lemma stageIdx_stageTime (N : ℕ) : stageIdx (stageTime N) = N :=
  (stageIdx_eq_iff (stageTime_nonneg N) N).mpr ⟨le_rfl, stageTime_strictMono (Nat.lt_succ_self N)⟩

private lemma stageIdx_lt_of_lt_stageTime {N : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs : s < stageTime N) :
    stageIdx s < N :=
  stageTime_strictMono.lt_iff_lt.mp ((stageTime_stageIdx_mem hs0).1.trans_lt hs)

private lemma activePotIdx_lt_succ_succ_of_le_stageTime {M : ℕ} {s : ℝ} (hs : s ≤ stageTime M) :
    activePotIdx s < M + 2 := by
  have hlt : s < stageTime (M + 1) := hs.trans_lt (stageTime_strictMono (Nat.lt_succ_self M))
  have hidx : stageIdx s ≤ M := by
    by_cases hs0 : 0 ≤ s
    · exact Nat.lt_succ_iff.mp (stageIdx_lt_of_lt_stageTime hs0 hlt)
    · rw [stageIdx_of_nonpos (le_of_not_ge hs0)]; exact Nat.zero_le M
  have hact := (stageIdx_le_activePotIdx s).2
  omega

private lemma sobolevWeight_resL_activePotIdx_le {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    PeriodicBox.sobolevWeight torusLen r (resL (activePotIdx s)) ≤
      (60 : ℝ) ^ r * (normZ (resL (stageIdx s))) ^ (2 * r) := by
  have hact := stageIdx_le_activePotIdx s
  have hcases : activePotIdx s = stageIdx s ∨ activePotIdx s = stageIdx s + 1 := by omega
  rcases hcases with h | h <;> rw [h]
  · exact (sobolevWeight_resL_le hr (stageIdx s)).1
  · exact (sobolevWeight_resL_le hr (stageIdx s)).2

private lemma continuous_potR_activePotIdx_mul (φ : ℕ → ℝ) :
    Continuous fun σ : ℝ ↦ potR (activePotIdx σ) σ * φ (activePotIdx σ) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  let M := stageIdx s₀ + 1
  have hlt : s₀ < stageTime M := by
    by_cases hs0 : 0 ≤ s₀
    · exact (stageTime_stageIdx_mem hs0).2
    · linarith [stageTime_nonneg M]
  have hfin : Continuous fun s : ℝ ↦ ∑ k ∈ Finset.range (M + 2), potR k s * φ k :=
    continuous_finsetSum _ fun k _ ↦ (continuous_potR k).mul continuous_const
  refine hfin.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hlt] with s hs
  have hact := activePotIdx_lt_succ_succ_of_le_stageTime hs.le
  symm
  rw [Finset.sum_eq_single (activePotIdx s)]
  · intro k _ hk; simp [potR_eq_zero_of_ne_activePotIdx s hk]
  · exact fun hnot ↦ (hnot (Finset.mem_range.mpr hact)).elim

/-- Continuity of the active potential amplitude `σ ↦ potR (activePotIdx σ) σ` on `ℝ`. -/
@[fun_prop]
theorem continuous_potR_activePotIdx :
    Continuous (fun σ : ℝ ↦ potR (activePotIdx σ) σ) := by
  simpa only [mul_one] using continuous_potR_activePotIdx_mul (fun _ ↦ 1)

private lemma potR_activePotIdx_le_add_succ_of_mem_Icc {k : ℕ} {σ : ℝ}
    (hσ : σ ∈ Icc (stageTime k) (stageTime (k + 1))) :
    potR (activePotIdx σ) σ ≤ potR k σ + potR (k + 1) σ := by
  rcases lt_or_eq_of_le hσ.2 with hlt | rfl
  · have hσ0 : 0 ≤ σ := (stageTime_nonneg k).trans hσ.1
    have hidx : stageIdx σ = k := (stageIdx_eq_iff hσ0 k).mpr ⟨hσ.1, hlt⟩
    have hact := stageIdx_le_activePotIdx σ
    rw [hidx] at hact
    have hcases : activePotIdx σ = k ∨ activePotIdx σ = k + 1 := by omega
    rcases hcases with h | h
    · rw [h]; exact le_add_of_nonneg_right (potR_nonneg (k + 1) σ)
    · rw [h]; exact le_add_of_nonneg_left (potR_nonneg k σ)
  · rw [potR_stageTime]
    exact add_nonneg (potR_nonneg k _) (potR_nonneg (k + 1) _)

/-- Uniform stagewise integral bound on the active potential amplitude over
`[stageTime k, stageTime (k + 1)]`. -/
theorem integral_potR_activePotIdx_stage (k : ℕ) :
    ∫ σ in (stageTime k)..(stageTime (k + 1)), potR (activePotIdx σ) σ ≤
      13 * Real.pi / (4 * Real.sqrt 2) := by
  have hle : stageTime k ≤ stageTime (k + 1) := (stageTime_strictMono (Nat.lt_succ_self k)).le
  exact (intervalIntegral.integral_mono_on hle
    (continuous_potR_activePotIdx.intervalIntegrable _ _)
    (((continuous_potR k).add (continuous_potR (k + 1))).intervalIntegrable _ _)
    fun σ hσ ↦ potR_activePotIdx_le_add_succ_of_mem_Icc hσ).trans (integral_potR_add_succ_stage k)

private lemma integral_stageTime_Ico {f : ℝ → ℝ} {a b : ℕ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc (stageTime a) (stageTime b))) :
    ∫ σ in (stageTime a)..(stageTime b), f σ =
      ∑ k ∈ Finset.Ico a b, ∫ σ in (stageTime k)..(stageTime (k + 1)), f σ := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ih =>
      have hm1 : stageTime a ≤ stageTime m := stageTime_strictMono.monotone ham
      have hm2 : stageTime m ≤ stageTime (m + 1) := (stageTime_strictMono (Nat.lt_succ_self m)).le
      have hi1 : IntervalIntegrable f volume (stageTime a) (stageTime m) :=
        (hf.mono (by rw [uIcc_of_le hm1]; exact Icc_subset_Icc_right hm2)).intervalIntegrable
      have hi2 : IntervalIntegrable f volume (stageTime m) (stageTime (m + 1)) :=
        (hf.mono (by rw [uIcc_of_le hm2]; exact Icc_subset_Icc_left hm1)).intervalIntegrable
      rw [Finset.sum_Ico_succ_top ham, ← ih (hf.mono (Icc_subset_Icc_right hm2)),
        intervalIntegral.integral_add_adjacent_intervals hi1 hi2]

private lemma integral_subinterval_le_of_nonneg {f : ℝ → ℝ} {a t s b : ℝ}
    (hat : a ≤ t) (hts : t ≤ s) (hsb : s ≤ b)
    (hf : ContinuousOn f (Icc a b)) (hf_nn : ∀ σ ∈ Icc a b, 0 ≤ f σ) :
    ∫ σ in t..s, f σ ≤ ∫ σ in a..b, f σ := by
  have hi_at : IntervalIntegrable f volume a t :=
    (hf.mono (by
      rw [uIcc_of_le hat]; exact Icc_subset_Icc_right (hts.trans hsb))).intervalIntegrable
  have hi_ts : IntervalIntegrable f volume t s :=
    (hf.mono (by rw [uIcc_of_le hts]; exact Icc_subset_Icc hat hsb)).intervalIntegrable
  have hi_sb : IntervalIntegrable f volume s b :=
    (hf.mono (by
      rw [uIcc_of_le hsb]; exact Icc_subset_Icc_left (hat.trans hts))).intervalIntegrable
  have hi_ab : IntervalIntegrable f volume a s :=
    (hf.mono (by
      rw [uIcc_of_le (hat.trans hts)]; exact Icc_subset_Icc_right hsb)).intervalIntegrable
  have h1 : 0 ≤ ∫ σ in a..t, f σ :=
    intervalIntegral.integral_nonneg hat fun σ hσ ↦ hf_nn σ ⟨hσ.1, hσ.2.trans (hts.trans hsb)⟩
  have h2 : 0 ≤ ∫ σ in s..b, f σ :=
    intervalIntegral.integral_nonneg hsb fun σ hσ ↦ hf_nn σ ⟨(hat.trans hts).trans hσ.1, hσ.2⟩
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals hi_at hi_ts
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals hi_ab hi_sb
  linarith

/-- Linear-in-stage-index bound on the integral of the active potential amplitude over `[t, s]`
for `0 ≤ t ≤ s`. -/
theorem integral_potR_activePotIdx_le {t s : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) :
    ∫ σ in t..s, potR (activePotIdx σ) σ ≤
      (13 * Real.pi / (4 * Real.sqrt 2)) * ((stageIdx s + 1 : ℕ) : ℝ) := by
  let M := stageIdx s + 1
  have hsM : s ≤ stageTime M := (stageTime_stageIdx_mem (ht.trans hts)).2.le
  have ht0 : stageTime 0 ≤ t := by simpa only [stageTime_zero] using ht
  calc ∫ σ in t..s, potR (activePotIdx σ) σ
      ≤ ∫ σ in (stageTime 0)..(stageTime M), potR (activePotIdx σ) σ :=
        integral_subinterval_le_of_nonneg ht0 hts hsM continuous_potR_activePotIdx.continuousOn
          fun σ _ ↦ potR_nonneg (activePotIdx σ) σ
    _ = ∑ k ∈ Finset.Ico 0 M, ∫ σ in (stageTime k)..(stageTime (k + 1)),
          potR (activePotIdx σ) σ :=
        integral_stageTime_Ico (Nat.zero_le M) continuous_potR_activePotIdx.continuousOn
    _ ≤ ∑ _k ∈ Finset.Ico 0 M, (13 * Real.pi / (4 * Real.sqrt 2)) :=
        Finset.sum_le_sum fun k _ ↦ integral_potR_activePotIdx_stage k
    _ = (13 * Real.pi / (4 * Real.sqrt 2)) * ((M : ℕ) : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, Nat.sub_zero, nsmul_eq_mul, mul_comm]

/-- Divergence `(betaSeq k) ^ 2 * (stageTime (k + 1) - stageTime k) → +∞` as `k → ∞`. -/
theorem tendsto_betaSeq_sq_mul_stageTime_sub_atTop :
    Tendsto (fun k : ℕ ↦ (betaSeq k) ^ 2 * (stageTime (k + 1) - stageTime k)) atTop atTop := by
  have hu : Tendsto (fun k : ℕ ↦ (betaSeq (k + 1)) ^ (1 / 2 : ℝ) / betaSeq k) atTop (𝓝 0) :=
    tendsto_betaSeq_succ_rpow_div_betaSeq_zero (by norm_num : (0 : ℝ) < 1 / 2)
  have hv : Tendsto (fun k : ℕ ↦ 2 * ((betaSeq (k + 1)) ^ (1 / 2 : ℝ) / betaSeq k) ^ 2)
      atTop (𝓝 0) := by
    simpa using (hu.pow 2).const_mul 2
  have hv_eq (k : ℕ) :
      2 * ((betaSeq (k + 1)) ^ (1 / 2 : ℝ) / betaSeq k) ^ 2 =
        (2 * betaSeq (k + 1)) / (betaSeq k) ^ 2 := by
    rw [div_pow, ← Real.rpow_natCast ((betaSeq (k + 1)) ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul (betaSeq_nonneg (k + 1))]
    norm_num [mul_div_assoc]
  have hinv_top : Tendsto (fun k : ℕ ↦ (betaSeq k) ^ 2 / (2 * betaSeq (k + 1))) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    let B' := max B 1
    have hB' : 0 < B' := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
    filter_upwards [hv.eventually (gt_mem_nhds (inv_pos.mpr hB'))] with k hk
    rw [hv_eq k] at hk
    have hpos : 0 < (2 * betaSeq (k + 1)) / (betaSeq k) ^ 2 := by
      have := betaSeq_pos k; have := betaSeq_pos (k + 1); positivity
    have hle : B' ≤ ((2 * betaSeq (k + 1)) / (betaSeq k) ^ 2)⁻¹ :=
      (le_inv_comm₀ hB' hpos).mpr hk.le
    rw [inv_div] at hle
    exact (le_max_left B 1).trans hle
  refine tendsto_atTop_mono (fun k ↦ ?_) hinv_top
  have hsub : (2 * betaSeq (k + 1))⁻¹ ≤ stageTime (k + 1) - stageTime k := by
    rw [← one_add_holdTime (k + 1), stageTime_succ]
    linarith [holdTime_pos k]
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left hsub (sq_nonneg (betaSeq k))

/-- Divergence `betaSeq k * (stageTime (k + 1) - stageTime k) → +∞` as `k → ∞`. -/
theorem tendsto_betaSeq_mul_stageTime_sub_atTop :
    Tendsto (fun k : ℕ ↦ betaSeq k * (stageTime (k + 1) - stageTime k)) atTop atTop := by
  refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_betaSeq_sq_mul_stageTime_sub_atTop
  have hb_sq : (betaSeq k) ^ 2 ≤ betaSeq k := by
    nlinarith [betaSeq_pos k, betaSeq_lt_inv_thousand k]
  have hdt : 0 ≤ stageTime (k + 1) - stageTime k :=
    sub_nonneg.mpr (stageTime_strictMono (Nat.lt_succ_self k)).le
  exact mul_le_mul_of_nonneg_right hb_sq hdt

/-! ### 2. Bundled Sobolev-Weighted `ℓ¹` Perturbation Curves `pertTruncWeightedLP` -/

/-- Bundled `ℓ¹(ℤ², ℂ)` curve representing the Sobolev-weighted `N`-th truncated perturbation
`n ↦ sobolevWeight torusLen r n * pertTrunc N n t` for regularity `r ≥ 0`. -/
def pertTruncWeightedLP (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    ℝ → lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1 :=
  Classical.choose (exists_lp_sobolevWeight_pertTrunc N hr)

/-- Definitional expansion of `pertTruncWeightedLP`. -/
theorem pertTruncWeightedLP_def (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    pertTruncWeightedLP N hr = Classical.choose (exists_lp_sobolevWeight_pertTrunc N hr) := rfl

/-- Continuity of the Sobolev-weighted `ℓ¹` perturbation curve `pertTruncWeightedLP N hr`. -/
@[fun_prop]
theorem continuous_pertTruncWeightedLP (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    Continuous (pertTruncWeightedLP N hr) :=
  (Classical.choose_spec (exists_lp_sobolevWeight_pertTrunc N hr)).1

/-- Coordinate evaluation of `pertTruncWeightedLP N hr` at time `t` and lattice mode `n`. -/
@[simp, grind =]
theorem pertTruncWeightedLP_apply (N : ℕ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) (n : Fin 2 → ℤ) :
    (pertTruncWeightedLP N hr t : (Fin 2 → ℤ) → ℂ) n =
      (PeriodicBox.sobolevWeight torusLen r n : ℂ) * pertTrunc N n t :=
  (Classical.choose_spec (exists_lp_sobolevWeight_pertTrunc N hr)).2 t n

/-- Vanishing of `pertTruncWeightedLP N hr t` for all `t ≥ stageTime N`. -/
theorem pertTruncWeightedLP_eq_zero_of_stageTime_le {N : ℕ} {r : ℝ} (hr : 0 ≤ r) {t : ℝ}
    (ht : stageTime N ≤ t) : pertTruncWeightedLP N hr t = 0 := by
  ext n
  simp [pertTrunc_eq_zero_of_stageTime_le ht n]

/-- Terminal condition `pertTruncWeightedLP N hr (stageTime N) = 0`. -/
@[simp, grind =]
theorem pertTruncWeightedLP_stageTime (N : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    pertTruncWeightedLP N hr (stageTime N) = 0 :=
  pertTruncWeightedLP_eq_zero_of_stageTime_le hr le_rfl

/-- Constancy of `pertTruncWeightedLP N hr` on `(-∞, 0]`. -/
theorem pertTruncWeightedLP_eq_of_nonpos (N : ℕ) {r : ℝ} (hr : 0 ≤ r) {t : ℝ} (ht : t ≤ 0) :
    pertTruncWeightedLP N hr t = pertTruncWeightedLP N hr 0 := by
  ext n
  simp [pertTrunc_eq_of_nonpos N n ht]

private lemma hasSum_sobolevWeight_norm_pertTrunc (N : ℕ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    HasSum (fun n : Fin 2 → ℤ ↦
      PeriodicBox.sobolevWeight torusLen r n * ‖pertTrunc N n t‖)
      ‖pertTruncWeightedLP N hr t‖ := by
  refine (lp.hasSum_norm_one (pertTruncWeightedLP N hr t)).congr_fun fun n ↦ ?_
  rw [pertTruncWeightedLP_apply, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (PeriodicBox.sobolevWeight_nonneg torusLen r n)]

/-- Summability of the Sobolev-weighted mode norms `sobolevWeight torusLen r n * ‖pertTrunc N n t‖`
for every `N : ℕ`, `r ≥ 0`, and `t : ℝ`. -/
theorem summable_sobolevWeight_norm_pertTrunc (N : ℕ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    Summable (fun n : Fin 2 → ℤ ↦
      PeriodicBox.sobolevWeight torusLen r n * ‖pertTrunc N n t‖) :=
  (hasSum_sobolevWeight_norm_pertTrunc N hr t).summable

/-- Representation of `‖pertTruncWeightedLP N hr t‖` as the `tsum` of Sobolev-weighted mode
norms. -/
theorem norm_pertTruncWeightedLP_eq_tsum (N : ℕ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖pertTruncWeightedLP N hr t‖ =
      ∑' n : Fin 2 → ℤ, PeriodicBox.sobolevWeight torusLen r n * ‖pertTrunc N n t‖ :=
  (hasSum_sobolevWeight_norm_pertTrunc N hr t).tsum_eq.symm

private lemma hasSum_sobolevWeight_norm_pertTrunc_sub (M N : ℕ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    HasSum (fun n : Fin 2 → ℤ ↦
      PeriodicBox.sobolevWeight torusLen r n * ‖pertTrunc M n t - pertTrunc N n t‖)
      ‖pertTruncWeightedLP M hr t - pertTruncWeightedLP N hr t‖ := by
  refine (lp.hasSum_norm_one (pertTruncWeightedLP M hr t - pertTruncWeightedLP N hr t)).congr_fun
    fun n ↦ ?_
  rw [lp.coeFn_sub, Pi.sub_apply, pertTruncWeightedLP_apply, pertTruncWeightedLP_apply,
    ← mul_sub, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (PeriodicBox.sobolevWeight_nonneg torusLen r n)]

/-- Summability of the Sobolev-weighted difference norms
`sobolevWeight torusLen r n * ‖pertTrunc M n t - pertTrunc N n t‖` for all `M, N : ℕ`, `r ≥ 0`,
and `t : ℝ`. -/
theorem summable_sobolevWeight_norm_pertTrunc_sub (M N : ℕ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    Summable (fun n : Fin 2 → ℤ ↦
      PeriodicBox.sobolevWeight torusLen r n * ‖pertTrunc M n t - pertTrunc N n t‖) :=
  (hasSum_sobolevWeight_norm_pertTrunc_sub M N hr t).summable

/-- Representation of `‖pertTruncWeightedLP M hr t - pertTruncWeightedLP N hr t‖` as the `tsum` of
Sobolev-weighted mode differences. -/
theorem norm_pertTruncWeightedLP_sub_eq_tsum (M N : ℕ) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    ‖pertTruncWeightedLP M hr t - pertTruncWeightedLP N hr t‖ =
      ∑' n : Fin 2 → ℤ,
        PeriodicBox.sobolevWeight torusLen r n * ‖pertTrunc M n t - pertTrunc N n t‖ :=
  (hasSum_sobolevWeight_norm_pertTrunc_sub M N hr t).tsum_eq.symm

/-! ### 3. Uniform Sobolev-Weighted `ℓ¹_r` Grönwall Bounds (`main.tex`, ll. 909–934) -/

private abbrev L1Seq : Type := lp (fun _ : Fin 2 → ℤ ↦ ℂ) 1

private lemma continuous_integral_to_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : Continuous f) (T : ℝ) :
    Continuous fun t : ℝ ↦ ∫ σ in t..T, f σ :=
  ((intervalIntegral.continuous_primitive (fun a b ↦ hf.intervalIntegrable a b) T).neg).congr
    fun t ↦ neg_eq_iff_eq_neg.mpr (intervalIntegral.integral_symm t T)

private def pertCoupling (c : (Fin 2 → ℤ) → ℝ → ℂ) (n : Fin 2 → ℤ) (s : ℝ) : ℂ :=
  ∑ m ∈ ({n - resL (activePotIdx s), n + resL (activePotIdx s)} : Finset (Fin 2 → ℤ)),
    c m s * (potV (n - m) s : ℂ) *
      (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (s : ℂ)) -
        Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (s : ℂ)))

private lemma norm_exp_phase_sub_le (m n : Fin 2 → ℤ) (s : ℝ) :
    ‖Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (s : ℂ)) -
      Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (s : ℂ))‖ ≤ 2 := by
  have hexp (ω : ℤ) : ‖Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ))‖ = 1 := by
    rw [show -Complex.I * (ω : ℂ) * (s : ℂ) = ((-(ω : ℝ) * s : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  exact (norm_sub_le _ _).trans_eq (by rw [hexp, hexp]; norm_num)

private lemma pertCoupling_eq_potR_activePotIdx (c : (Fin 2 → ℤ) → ℝ → ℂ)
    (n : Fin 2 → ℤ) (s : ℝ) :
    pertCoupling c n s =
      (potR (activePotIdx s) s : ℂ) *
        (c (n - resL (activePotIdx s)) s *
            (Complex.exp (-Complex.I * (omegaPlus (n - resL (activePotIdx s)) n : ℂ) * (s : ℂ)) -
              Complex.exp (-Complex.I *
                (omegaMinus (n - resL (activePotIdx s)) n : ℂ) * (s : ℂ))) +
          c (n + resL (activePotIdx s)) s *
            (Complex.exp (-Complex.I * (omegaPlus (n + resL (activePotIdx s)) n : ℂ) * (s : ℂ)) -
              Complex.exp (-Complex.I *
                (omegaMinus (n + resL (activePotIdx s)) n : ℂ) * (s : ℂ)))) := by
  set k := activePotIdx s
  have hne : n - resL k ≠ n + resL k := fun h ↦
    resL_neg_ne k k (add_left_cancel (a := n) (by simpa [sub_eq_add_neg] using h)).symm
  rw [pertCoupling, Finset.sum_pair hne, sub_sub_cancel,
    show n - (n + resL k) = -resL k by abel, potV_resL, potV_neg_resL]
  ring

private lemma continuous_pertCoupling {c : (Fin 2 → ℤ) → ℝ → ℂ}
    (hc : ∀ m, Continuous (c m)) (n : Fin 2 → ℤ) :
    Continuous (pertCoupling c n) := by
  rw [continuous_iff_continuousAt]
  intro s₀
  let M := stageIdx s₀ + 1
  have hlt : s₀ < stageTime M := by
    by_cases hs0 : 0 ≤ s₀
    · exact (stageTime_stageIdx_mem hs0).2
    · linarith [stageTime_nonneg M]
  let term (m : Fin 2 → ℤ) (s : ℝ) : ℂ :=
    c m s * (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (s : ℂ)) -
      Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (s : ℂ)))
  have hterm_cont (m : Fin 2 → ℤ) : Continuous (term m) := by
    dsimp only [term]; fun_prop
  have hfin : Continuous fun s : ℝ ↦ ∑ k ∈ Finset.range (M + 2),
      (potR k s : ℂ) * (term (n - resL k) s + term (n + resL k) s) :=
    continuous_finsetSum _ fun k _ ↦
      (Complex.continuous_ofReal.comp (continuous_potR k)).mul
        ((hterm_cont _).add (hterm_cont _))
  refine hfin.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hlt] with s hs
  have hact := activePotIdx_lt_succ_succ_of_le_stageTime hs.le
  rw [pertCoupling_eq_potR_activePotIdx, Finset.sum_eq_single (activePotIdx s)]
  · intro k _ hk; simp [potR_eq_zero_of_ne_activePotIdx s hk]
  · exact fun hnot ↦ (hnot (Finset.mem_range.mpr hact)).elim

private lemma norm_pertCoupling_le (c : (Fin 2 → ℤ) → ℝ → ℂ) (n : Fin 2 → ℤ) (s : ℝ) :
    ‖pertCoupling c n s‖ ≤
      2 * potR (activePotIdx s) s *
        (‖c (n - resL (activePotIdx s)) s‖ + ‖c (n + resL (activePotIdx s)) s‖) := by
  rw [pertCoupling_eq_potR_activePotIdx, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (potR_nonneg _ s)]
  set l := resL (activePotIdx s)
  have h1 : ‖c (n - l) s *
      (Complex.exp (-Complex.I * (omegaPlus (n - l) n : ℂ) * (s : ℂ)) -
        Complex.exp (-Complex.I * (omegaMinus (n - l) n : ℂ) * (s : ℂ)))‖ ≤
      2 * ‖c (n - l) s‖ := by
    rw [norm_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (norm_exp_phase_sub_le _ n s) (norm_nonneg _)
  have h2 : ‖c (n + l) s *
      (Complex.exp (-Complex.I * (omegaPlus (n + l) n : ℂ) * (s : ℂ)) -
        Complex.exp (-Complex.I * (omegaMinus (n + l) n : ℂ) * (s : ℂ)))‖ ≤
      2 * ‖c (n + l) s‖ := by
    rw [norm_mul, mul_comm 2]
    exact mul_le_mul_of_nonneg_left (norm_exp_phase_sub_le _ n s) (norm_nonneg _)
  calc potR (activePotIdx s) s * ‖_ + _‖
      ≤ potR (activePotIdx s) s * (2 * ‖c (n - l) s‖ + 2 * ‖c (n + l) s‖) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2)) (potR_nonneg _ s)
    _ = 2 * potR (activePotIdx s) s * (‖c (n - l) s‖ + ‖c (n + l) s‖) := by ring

private lemma sum_sobolevWeight_norm_pertCoupling_le {r : ℝ} (hr : 0 ≤ r)
    {c : (Fin 2 → ℤ) → ℝ → ℂ} {Fr F0 : ℝ → L1Seq}
    (hFr : ∀ s m, ‖(Fr s : (Fin 2 → ℤ) → ℂ) m‖ =
      PeriodicBox.sobolevWeight torusLen r m * ‖c m s‖)
    (hF0 : ∀ s m, ‖(F0 s : (Fin 2 → ℤ) → ℂ) m‖ = ‖c m s‖)
    (S : Finset (Fin 2 → ℤ)) (s : ℝ) :
    (∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n * ‖pertCoupling c n s‖) ≤
      4 * (2 : ℝ) ^ r * potR (activePotIdx s) s *
        (‖Fr s‖ + PeriodicBox.sobolevWeight torusLen r (resL (activePotIdx s)) * ‖F0 s‖) := by
  set l := resL (activePotIdx s)
  have hshift_sub (F : L1Seq) : (∑ n ∈ S, ‖(F : (Fin 2 → ℤ) → ℂ) (n - l)‖) ≤ ‖F‖ := by
    have hs : HasSum (fun n : Fin 2 → ℤ ↦ ‖(F : (Fin 2 → ℤ) → ℂ) (n - l)‖) ‖F‖ :=
      (Equiv.subRight l).hasSum_iff.mpr (lp.hasSum_norm_one F)
    exact (hs.summable.sum_le_tsum S fun _ _ ↦ norm_nonneg _).trans_eq hs.tsum_eq
  have hshift_add (F : L1Seq) : (∑ n ∈ S, ‖(F : (Fin 2 → ℤ) → ℂ) (n + l)‖) ≤ ‖F‖ := by
    have hs : HasSum (fun n : Fin 2 → ℤ ↦ ‖(F : (Fin 2 → ℤ) → ℂ) (n + l)‖) ‖F‖ :=
      (Equiv.addRight l).hasSum_iff.mpr (lp.hasSum_norm_one F)
    exact (hs.summable.sum_le_tsum S fun _ _ ↦ norm_nonneg _).trans_eq hs.tsum_eq
  have hpt (n : Fin 2 → ℤ) :
      PeriodicBox.sobolevWeight torusLen r n * (‖c (n - l) s‖ + ‖c (n + l) s‖) ≤
        (2 : ℝ) ^ r *
          (‖(Fr s : (Fin 2 → ℤ) → ℂ) (n - l)‖ +
            PeriodicBox.sobolevWeight torusLen r l * ‖(F0 s : (Fin 2 → ℤ) → ℂ) (n - l)‖ +
            ‖(Fr s : (Fin 2 → ℤ) → ℂ) (n + l)‖ +
            PeriodicBox.sobolevWeight torusLen r l * ‖(F0 s : (Fin 2 → ℤ) → ℂ) (n + l)‖) := by
    have ht1 : PeriodicBox.sobolevWeight torusLen r n ≤
        (2 : ℝ) ^ r * (PeriodicBox.sobolevWeight torusLen r (n - l) +
          PeriodicBox.sobolevWeight torusLen r l) := by
      simpa only [sub_add_cancel] using sobolevWeight_add_le_tame hr (n - l) l
    have ht2 : PeriodicBox.sobolevWeight torusLen r n ≤
        (2 : ℝ) ^ r * (PeriodicBox.sobolevWeight torusLen r (n + l) +
          PeriodicBox.sobolevWeight torusLen r l) := by
      simpa only [add_neg_cancel_right, PeriodicBox.sobolevWeight_neg_right] using
        sobolevWeight_add_le_tame hr (n + l) (-l)
    have hm1 := mul_le_mul_of_nonneg_right ht1 (norm_nonneg (c (n - l) s))
    have hm2 := mul_le_mul_of_nonneg_right ht2 (norm_nonneg (c (n + l) s))
    rw [hFr, hF0, hFr, hF0]
    linarith
  have hsum_inner :
      (∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n * (‖c (n - l) s‖ + ‖c (n + l) s‖)) ≤
        2 * (2 : ℝ) ^ r * (‖Fr s‖ + PeriodicBox.sobolevWeight torusLen r l * ‖F0 s‖) := by
    calc (∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n * (‖c (n - l) s‖ + ‖c (n + l) s‖))
        ≤ ∑ n ∈ S, (2 : ℝ) ^ r *
            (‖(Fr s : (Fin 2 → ℤ) → ℂ) (n - l)‖ +
              PeriodicBox.sobolevWeight torusLen r l * ‖(F0 s : (Fin 2 → ℤ) → ℂ) (n - l)‖ +
              ‖(Fr s : (Fin 2 → ℤ) → ℂ) (n + l)‖ +
              PeriodicBox.sobolevWeight torusLen r l * ‖(F0 s : (Fin 2 → ℤ) → ℂ) (n + l)‖) :=
          Finset.sum_le_sum fun n _ ↦ hpt n
      _ = (2 : ℝ) ^ r *
            ((∑ n ∈ S, ‖(Fr s : (Fin 2 → ℤ) → ℂ) (n - l)‖) +
              PeriodicBox.sobolevWeight torusLen r l *
                (∑ n ∈ S, ‖(F0 s : (Fin 2 → ℤ) → ℂ) (n - l)‖) +
              (∑ n ∈ S, ‖(Fr s : (Fin 2 → ℤ) → ℂ) (n + l)‖) +
              PeriodicBox.sobolevWeight torusLen r l *
                (∑ n ∈ S, ‖(F0 s : (Fin 2 → ℤ) → ℂ) (n + l)‖)) := by
          rw [← Finset.mul_sum]; simp only [Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ (2 : ℝ) ^ r *
            (‖Fr s‖ + PeriodicBox.sobolevWeight torusLen r l * ‖F0 s‖ +
              ‖Fr s‖ + PeriodicBox.sobolevWeight torusLen r l * ‖F0 s‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hwl := PeriodicBox.sobolevWeight_nonneg torusLen r l
          linarith [hshift_sub (Fr s), hshift_add (Fr s),
            mul_le_mul_of_nonneg_left (hshift_sub (F0 s)) hwl,
            mul_le_mul_of_nonneg_left (hshift_add (F0 s)) hwl]
      _ = 2 * (2 : ℝ) ^ r * (‖Fr s‖ + PeriodicBox.sobolevWeight torusLen r l * ‖F0 s‖) := by ring
  calc (∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n * ‖pertCoupling c n s‖)
      ≤ ∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n *
          (2 * potR (activePotIdx s) s * (‖c (n - l) s‖ + ‖c (n + l) s‖)) :=
        Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (norm_pertCoupling_le c n s)
          (PeriodicBox.sobolevWeight_nonneg torusLen r n)
    _ = 2 * potR (activePotIdx s) s *
          ∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n * (‖c (n - l) s‖ + ‖c (n + l) s‖) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ ↦ by ring
    _ ≤ 2 * potR (activePotIdx s) s *
          (2 * (2 : ℝ) ^ r * (‖Fr s‖ + PeriodicBox.sobolevWeight torusLen r l * ‖F0 s‖)) :=
        mul_le_mul_of_nonneg_left hsum_inner (mul_nonneg zero_le_two (potR_nonneg _ s))
    _ = 4 * (2 : ℝ) ^ r * potR (activePotIdx s) s *
          (‖Fr s‖ + PeriodicBox.sobolevWeight torusLen r l * ‖F0 s‖) := by ring

private lemma sum_sobolevWeight_norm_integral_pertCoupling_le {r : ℝ} (hr : 0 ≤ r)
    {c : (Fin 2 → ℤ) → ℝ → ℂ} (hc : ∀ m, Continuous (c m))
    {Fr F0 : ℝ → L1Seq} (hFr_cont : Continuous Fr) (hF0_cont : Continuous F0)
    (hFr : ∀ s m, ‖(Fr s : (Fin 2 → ℤ) → ℂ) m‖ =
      PeriodicBox.sobolevWeight torusLen r m * ‖c m s‖)
    (hF0 : ∀ s m, ‖(F0 s : (Fin 2 → ℤ) → ℂ) m‖ = ‖c m s‖)
    {t T : ℝ} (htT : t ≤ T) (S : Finset (Fin 2 → ℤ)) :
    (∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n * ‖∫ s in t..T, pertCoupling c n s‖) ≤
      ∫ s in t..T, 4 * (2 : ℝ) ^ r * potR (activePotIdx s) s *
        (‖Fr s‖ + PeriodicBox.sobolevWeight torusLen r (resL (activePotIdx s)) * ‖F0 s‖) := by
  have hRHS_cont : Continuous fun s : ℝ ↦
      4 * (2 : ℝ) ^ r * potR (activePotIdx s) s *
        (‖Fr s‖ + PeriodicBox.sobolevWeight torusLen r (resL (activePotIdx s)) * ‖F0 s‖) := by
    have h1 : Continuous fun s : ℝ ↦ 4 * (2 : ℝ) ^ r * potR (activePotIdx s) s * ‖Fr s‖ :=
      (continuous_const.mul continuous_potR_activePotIdx).mul hFr_cont.norm
    have h2 : Continuous fun s : ℝ ↦ 4 * (2 : ℝ) ^ r *
        (potR (activePotIdx s) s *
          PeriodicBox.sobolevWeight torusLen r (resL (activePotIdx s))) * ‖F0 s‖ :=
      (continuous_const.mul (continuous_potR_activePotIdx_mul
        (fun k ↦ PeriodicBox.sobolevWeight torusLen r (resL k)))).mul hF0_cont.norm
    exact (h1.add h2).congr fun s ↦ by dsimp only [Pi.add_apply]; ring
  calc (∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n * ‖∫ s in t..T, pertCoupling c n s‖)
      ≤ ∑ n ∈ S, ∫ s in t..T, PeriodicBox.sobolevWeight torusLen r n * ‖pertCoupling c n s‖ := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm htT)
          (PeriodicBox.sobolevWeight_nonneg torusLen r n)
    _ = ∫ s in t..T, ∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n * ‖pertCoupling c n s‖ := by
        rw [intervalIntegral.integral_finsetSum]
        exact fun n _ ↦
          (continuous_const.mul (continuous_pertCoupling hc n).norm).intervalIntegrable t T
    _ ≤ ∫ s in t..T, 4 * (2 : ℝ) ^ r * potR (activePotIdx s) s *
          (‖Fr s‖ + PeriodicBox.sobolevWeight torusLen r (resL (activePotIdx s)) * ‖F0 s‖) :=
        intervalIntegral.integral_mono_on htT
          ((continuous_finsetSum _ fun n _ ↦
            continuous_const.mul (continuous_pertCoupling hc n).norm).intervalIntegrable t T)
          (hRHS_cont.intervalIntegrable t T)
          fun s _ ↦ sum_sobolevWeight_norm_pertCoupling_le hr hFr hF0 S s

private def pertForcingFinset (N : ℕ) : Finset (Fin 2 → ℤ) :=
  ((Finset.range (N + 1)).biUnion (finsetE resM resL)).biUnion fun m ↦
    (Finset.range (N + 2)).biUnion fun k ↦ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ))

private lemma pertForcing_eq_zero_of_notMem_pertForcingFinset {N : ℕ} {σ : ℝ}
    (hσ : σ ≤ stageTime N) {n : Fin 2 → ℤ} (hn : n ∉ pertForcingFinset N) :
    pertForcing n σ = 0 := by
  have hact := activePotIdx_lt_succ_succ_of_le_stageTime hσ
  have hidx : stageIdx σ < N + 1 := by
    by_cases h0 : 0 ≤ σ
    · exact stageIdx_lt_of_lt_stageTime h0
        (hσ.trans_lt (stageTime_strictMono (Nat.lt_succ_self N)))
    · rw [stageIdx_of_nonpos (le_of_not_ge h0)]; exact Nat.succ_pos N
  have hpotV_zero {m : Fin 2 → ℤ} (hm : m ∈ finsetE resM resL (stageIdx σ)) :
      potV (n - m) σ = 0 := by
    by_cases hex : ∃ k : ℕ, n - m = resL k ∨ n - m = -resL k
    · obtain ⟨k, hk⟩ := hex
      have hval : potV (n - m) σ = potR k σ := by
        rcases hk with h | h <;> [rw [h, potV_resL]; rw [h, potV_neg_resL]]
      rw [hval]
      by_cases hkN : k < N + 2
      · exfalso
        have hmem_pair : n ∈ ({m + resL k, m - resL k} : Finset (Fin 2 → ℤ)) :=
          (sub_mem_pair_neg_finset_iff n m (resL k)).mp
            (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hk)
        exact hn (Finset.mem_biUnion.mpr ⟨m,
          Finset.mem_biUnion.mpr ⟨stageIdx σ, Finset.mem_range.mpr hidx, hm⟩,
          Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkN, hmem_pair⟩⟩)
      · exact potR_eq_zero_of_ne_activePotIdx σ (by omega)
    · exact potV_eq_zero_of_forall_ne
        (fun k ↦ ⟨fun h ↦ hex ⟨k, Or.inl h⟩, fun h ↦ hex ⟨k, Or.inr h⟩⟩) σ
  rw [pertForcing_def,
    Finset.sum_eq_zero fun m hm ↦ by simp [hpotV_zero (Finset.mem_filter.mp hm).1],
    Finset.sum_eq_zero fun m hm ↦ by simp [hpotV_zero (Finset.mem_filter.mp hm).1],
    sub_self]

private def forcingNormSum (N : ℕ) (r : ℝ) (t : ℝ) : ℝ :=
  ∑ n ∈ pertForcingFinset N,
    PeriodicBox.sobolevWeight torusLen r n * ‖∫ σ in t..(stageTime N), pertForcing n σ‖

private lemma continuous_forcingNormSum (N : ℕ) (r : ℝ) :
    Continuous (forcingNormSum N r) :=
  continuous_finsetSum _ fun n _ ↦ continuous_const.mul
    (continuous_integral_to_const (continuous_pertForcing n) (stageTime N)).norm

private lemma forcingNormSum_eq_tsum_of_le_stageTime (N : ℕ) (r : ℝ) {t : ℝ}
    (ht : t ≤ stageTime N) :
    forcingNormSum N r t =
      ∑' n : Fin 2 → ℤ,
        PeriodicBox.sobolevWeight torusLen r n * ‖∫ σ in t..(stageTime N), pertForcing n σ‖ := by
  symm
  refine tsum_eq_sum fun n hn ↦ ?_
  have hint0 : (∫ σ in t..(stageTime N), pertForcing n σ) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun σ hσ ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le ht] at hσ
    exact pertForcing_eq_zero_of_notMem_pertForcingFinset hσ.2 hn
  simp [hint0]

private lemma norm_pertTruncWeightedLP_le_forcingNormSum_add_integral (N : ℕ) {r : ℝ} (hr : 0 ≤ r)
    {t : ℝ} (ht : t ≤ stageTime N) :
    ‖pertTruncWeightedLP N hr t‖ ≤
      forcingNormSum N r t +
        ∫ s in t..(stageTime N), 4 * (2 : ℝ) ^ r * potR (activePotIdx s) s *
          (‖pertTruncWeightedLP N hr s‖ +
            PeriodicBox.sobolevWeight torusLen r (resL (activePotIdx s)) *
              ‖pertTruncWeightedLP N (le_rfl : (0 : ℝ) ≤ 0) s‖) := by
  rw [norm_pertTruncWeightedLP_eq_tsum]
  refine (summable_sobolevWeight_norm_pertTrunc N hr t).tsum_le_of_sum_le fun S ↦ ?_
  have hpt_n (n : Fin 2 → ℤ) :
      ‖pertTrunc N n t‖ ≤
        ‖∫ σ in t..(stageTime N), pertForcing n σ‖ +
          ‖∫ s in t..(stageTime N), pertCoupling (pertTrunc N) n s‖ := by
    have heq := pertTrunc_eq_neg_integral N n ht
    have hi_c : IntervalIntegrable (pertCoupling (pertTrunc N) n) volume t (stageTime N) :=
      (continuous_pertCoupling (continuous_pertTrunc N) n).intervalIntegrable t (stageTime N)
    have hi_f : IntervalIntegrable (pertForcing n) volume t (stageTime N) :=
      (continuous_pertForcing n).intervalIntegrable t (stageTime N)
    change pertTrunc N n t =
      -∫ s in t..(stageTime N), (pertCoupling (pertTrunc N) n s + pertForcing n s) at heq
    rw [heq, intervalIntegral.integral_add hi_c hi_f, norm_neg, add_comm]
    exact norm_add_le _ _
  have hF_sum : (∑ n ∈ S,
      PeriodicBox.sobolevWeight torusLen r n * ‖∫ σ in t..(stageTime N), pertForcing n σ‖) ≤
      forcingNormSum N r t := by
    have hzero : ∀ n ∉ pertForcingFinset N,
        PeriodicBox.sobolevWeight torusLen r n * ‖∫ σ in t..(stageTime N), pertForcing n σ‖ =
          0 := fun n hn ↦ by
      have h0 : (∫ σ in t..(stageTime N), pertForcing n σ) = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun σ hσ ↦ ?_,
          intervalIntegral.integral_zero]
        rw [uIcc_of_le ht] at hσ
        exact pertForcing_eq_zero_of_notMem_pertForcingFinset hσ.2 hn
      simp [h0]
    rw [forcingNormSum_eq_tsum_of_le_stageTime N r ht]
    exact (summable_of_ne_finset_zero hzero).sum_le_tsum S fun n _ ↦
      mul_nonneg (PeriodicBox.sobolevWeight_nonneg torusLen r n) (norm_nonneg _)
  have hC_sum := sum_sobolevWeight_norm_integral_pertCoupling_le hr (continuous_pertTrunc N)
    (continuous_pertTruncWeightedLP N hr)
    (continuous_pertTruncWeightedLP N (le_rfl : (0 : ℝ) ≤ 0))
    (fun s m ↦ by
      rw [pertTruncWeightedLP_apply, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (PeriodicBox.sobolevWeight_nonneg torusLen r m)])
    (fun s m ↦ by
      rw [pertTruncWeightedLP_apply, PeriodicBox.sobolevWeight_zero_left,
        Complex.ofReal_one, one_mul])
    ht S
  calc (∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n * ‖pertTrunc N n t‖)
      ≤ ∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n *
          (‖∫ σ in t..(stageTime N), pertForcing n σ‖ +
            ‖∫ s in t..(stageTime N), pertCoupling (pertTrunc N) n s‖) :=
        Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hpt_n n)
          (PeriodicBox.sobolevWeight_nonneg torusLen r n)
    _ = (∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n *
            ‖∫ σ in t..(stageTime N), pertForcing n σ‖) +
          (∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n *
            ‖∫ s in t..(stageTime N), pertCoupling (pertTrunc N) n s‖) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add hF_sum hC_sum

private lemma integral_le_stage_tail_of_le_potR {M A C K_tail : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hK_nn : 0 ≤ K_tail)
    (hK_tail : ∀ n : ℕ,
      (∑' m : ℕ, (normZ (resL (n + m))) ^ M * betaSeq (n + m) *
        Real.exp (C * ((n + m : ℕ) : ℝ))) ≤
        K_tail * (normZ (resL n)) ^ (max M 0) * betaSeq n * Real.exp (C * (n : ℝ)))
    {N : ℕ} {t : ℝ} (ht0 : 0 ≤ t) (htN : t ≤ stageTime N) {g : ℝ → ℝ}
    (hg_cont : ContinuousOn g (Icc t (stageTime N)))
    (hg_stage : ∀ k : ℕ, stageTime (k + 1) ∈ Icc t (stageTime N) → g (stageTime (k + 1)) = 0)
    (hg_bound : ∀ (k : ℕ), ∀ s ∈ Icc t (stageTime N),
      s ∈ Ico (stageTime k) (stageTime (k + 1)) →
        g s ≤ A * (normZ (resL k)) ^ M * betaSeq k * Real.exp (C * (k : ℝ)) *
          potR (activePotIdx s) s) :
    ∫ s in t..(stageTime N), g s ≤
      A * (13 * Real.pi / (4 * Real.sqrt 2)) * K_tail *
        (normZ (resL (stageIdx t))) ^ M * betaSeq (stageIdx t) *
        Real.exp (C * (stageIdx t : ℝ)) := by
  let P : ℝ := 13 * Real.pi / (4 * Real.sqrt 2)
  let term (k : ℕ) : ℝ := A * (normZ (resL k)) ^ M * betaSeq k * Real.exp (C * (k : ℝ))
  have hterm_nn (k : ℕ) : 0 ≤ term k :=
    mul_nonneg (mul_nonneg (mul_nonneg hA (Real.rpow_nonneg (normZ_nonneg _) M))
      (betaSeq_nonneg k)) (Real.exp_pos _).le
  rcases eq_or_lt_of_le htN with rfl | hltN
  · rw [intervalIntegral.integral_same]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA (by positivity)) hK_nn)
      (Real.rpow_nonneg (normZ_nonneg _) M)) (betaSeq_nonneg _)) (Real.exp_pos _).le
  · set k₀ := stageIdx t
    have hk₀_mem := stageTime_stageIdx_mem ht0
    have hk₀N : k₀ < N := stageIdx_lt_of_lt_stageTime ht0 hltN
    have ht1_le_N : stageTime (k₀ + 1) ≤ stageTime N := stageTime_strictMono.monotone hk₀N
    have hpt_stage (k : ℕ) (s : ℝ) (hsI : s ∈ Icc t (stageTime N))
        (hsK : s ∈ Icc (stageTime k) (stageTime (k + 1))) :
        g s ≤ term k * potR (activePotIdx s) s := by
      rcases lt_or_eq_of_le hsK.2 with hlt | rfl
      · exact hg_bound k s hsI ⟨hsK.1, hlt⟩
      · rw [hg_stage k hsI, potR_stageTime, mul_zero]
    have hfirst : ∫ s in t..(stageTime (k₀ + 1)), g s ≤ term k₀ * P := by
      have hsub : Icc t (stageTime (k₀ + 1)) ⊆ Icc t (stageTime N) :=
        Icc_subset_Icc_right ht1_le_N
      have hmono : ∫ s in t..(stageTime (k₀ + 1)), g s ≤
          ∫ s in t..(stageTime (k₀ + 1)), term k₀ * potR (activePotIdx s) s :=
        intervalIntegral.integral_mono_on hk₀_mem.2.le
          ((hg_cont.mono (by rw [uIcc_of_le hk₀_mem.2.le]; exact hsub)).intervalIntegrable)
          ((continuous_const.mul continuous_potR_activePotIdx).intervalIntegrable _ _)
          fun s hs ↦ hpt_stage k₀ s (hsub hs) ⟨hk₀_mem.1.trans hs.1, hs.2⟩
      have hpot_le : ∫ s in t..(stageTime (k₀ + 1)), potR (activePotIdx s) s ≤ P :=
        (integral_subinterval_le_of_nonneg hk₀_mem.1 hk₀_mem.2.le le_rfl
          continuous_potR_activePotIdx.continuousOn fun σ _ ↦ potR_nonneg _ σ).trans
          (integral_potR_activePotIdx_stage k₀)
      rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left hpot_le (hterm_nn k₀))
    have hrest : ∀ k ∈ Finset.Ico (k₀ + 1) N,
        ∫ s in (stageTime k)..(stageTime (k + 1)), g s ≤ term k * P := fun k hk ↦ by
      obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.mp hk
      have hsub : Icc (stageTime k) (stageTime (k + 1)) ⊆ Icc t (stageTime N) :=
        Icc_subset_Icc (hk₀_mem.2.le.trans (stageTime_strictMono.monotone hk1))
          (stageTime_strictMono.monotone hk2)
      have hle_k : stageTime k ≤ stageTime (k + 1) := (stageTime_strictMono (Nat.lt_succ_self k)).le
      have hmono : ∫ s in (stageTime k)..(stageTime (k + 1)), g s ≤
          ∫ s in (stageTime k)..(stageTime (k + 1)), term k * potR (activePotIdx s) s :=
        intervalIntegral.integral_mono_on hle_k
          ((hg_cont.mono (by rw [uIcc_of_le hle_k]; exact hsub)).intervalIntegrable)
          ((continuous_const.mul continuous_potR_activePotIdx).intervalIntegrable _ _)
          fun s hs ↦ hpt_stage k s (hsub hs) hs
      rw [intervalIntegral.integral_const_mul] at hmono
      exact hmono.trans (mul_le_mul_of_nonneg_left (integral_potR_activePotIdx_stage k)
        (hterm_nn k))
    have hsplit : ∫ s in t..(stageTime N), g s =
        (∫ s in t..(stageTime (k₀ + 1)), g s) +
          ∑ k ∈ Finset.Ico (k₀ + 1) N, ∫ s in (stageTime k)..(stageTime (k + 1)), g s := by
      have hi1 : IntervalIntegrable g volume t (stageTime (k₀ + 1)) :=
        (hg_cont.mono (by
          rw [uIcc_of_le hk₀_mem.2.le]; exact Icc_subset_Icc_right ht1_le_N)).intervalIntegrable
      have hi2 : IntervalIntegrable g volume (stageTime (k₀ + 1)) (stageTime N) :=
        (hg_cont.mono (by
          rw [uIcc_of_le ht1_le_N]; exact Icc_subset_Icc_left hk₀_mem.2.le)).intervalIntegrable
      rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        integral_stageTime_Ico hk₀N (hg_cont.mono (Icc_subset_Icc_left hk₀_mem.2.le))]
    let f_tail (m : ℕ) : ℝ :=
      (normZ (resL (k₀ + m))) ^ M * betaSeq (k₀ + m) * Real.exp (C * ((k₀ + m : ℕ) : ℝ))
    have hf_nn (m : ℕ) : 0 ≤ f_tail m :=
      mul_nonneg (mul_nonneg (Real.rpow_nonneg (normZ_nonneg _) M) (betaSeq_nonneg _))
        (Real.exp_pos _).le
    have hf_sum : Summable f_tail :=
      (exists_tsum_rpow_mul_betaSeq_mul_exp_le M C).1.comp_injective (add_right_injective k₀)
    have hsum_Ico : (∑ k ∈ Finset.Ico k₀ N, term k * P) ≤ A * P * (∑' m : ℕ, f_tail m) := by
      have himg : Finset.Ico k₀ N = (Finset.range (N - k₀)).image (k₀ + ·) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨k - k₀, by omega, Nat.add_sub_of_le h1⟩,
          by rintro ⟨m, hm, rfl⟩; omega⟩
      rw [himg, Finset.sum_image (add_right_injective k₀).injOn]
      have heq : (∑ m ∈ Finset.range (N - k₀), term (k₀ + m) * P) =
          A * P * ∑ m ∈ Finset.range (N - k₀), f_tail m := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
        dsimp only [term, f_tail]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (hf_sum.sum_le_tsum _ fun m _ ↦ hf_nn m)
        (mul_nonneg hA (by positivity))
    calc ∫ s in t..(stageTime N), g s
        ≤ term k₀ * P + ∑ k ∈ Finset.Ico (k₀ + 1) N, term k * P :=
          hsplit.trans_le (add_le_add hfirst (Finset.sum_le_sum hrest))
      _ = ∑ k ∈ Finset.Ico k₀ N, term k * P :=
          (Finset.sum_eq_sum_Ico_succ_bot hk₀N (fun k ↦ term k * P)).symm
      _ ≤ A * P * (∑' m : ℕ, f_tail m) := hsum_Ico
      _ ≤ A * P *
            (K_tail * (normZ (resL k₀)) ^ (max M 0) * betaSeq k₀ * Real.exp (C * (k₀ : ℝ))) :=
          mul_le_mul_of_nonneg_left (hK_tail k₀) (mul_nonneg hA (by positivity))
      _ = A * P * K_tail * (normZ (resL k₀)) ^ M * betaSeq k₀ * Real.exp (C * (k₀ : ℝ)) := by
          rw [max_eq_left hM]; ring

private lemma le_stage_tail_of_backward_gronwall {M K_α C₀ c_β K_tail : ℝ}
    (hM : 0 ≤ M) (hK_α : 0 ≤ K_α) (hcβ : 0 ≤ c_β) (hK_nn : 0 ≤ K_tail)
    (hK_tail : ∀ n : ℕ,
      (∑' m : ℕ, (normZ (resL (n + m))) ^ M * betaSeq (n + m) *
        Real.exp ((C₀ + c_β * (13 * Real.pi / (4 * Real.sqrt 2))) * ((n + m : ℕ) : ℝ))) ≤
        K_tail * (normZ (resL n)) ^ (max M 0) * betaSeq n *
          Real.exp ((C₀ + c_β * (13 * Real.pi / (4 * Real.sqrt 2))) * (n : ℝ)))
    {N : ℕ} {u α : ℝ → ℝ} (hu_cont : Continuous u) (hα_cont : Continuous α)
    (hα_bound : ∀ s ∈ Icc 0 (stageTime N),
      α s ≤ K_α * (normZ (resL (stageIdx s))) ^ M * betaSeq (stageIdx s) *
        Real.exp (C₀ * (stageIdx s : ℝ)))
    (hineq : ∀ τ ∈ Icc 0 (stageTime N),
      u τ ≤ α τ + ∫ s in τ..(stageTime N), u s * (c_β * potR (activePotIdx s) s))
    {t : ℝ} (ht0 : 0 ≤ t) (htN : t ≤ stageTime N) :
    u t ≤ (K_α + K_α * c_β * Real.exp (c_β * (13 * Real.pi / (4 * Real.sqrt 2))) *
            (13 * Real.pi / (4 * Real.sqrt 2)) * K_tail) *
          (normZ (resL (stageIdx t))) ^ M * betaSeq (stageIdx t) *
          Real.exp ((C₀ + c_β * (13 * Real.pi / (4 * Real.sqrt 2))) * (stageIdx t : ℝ)) := by
  let P : ℝ := 13 * Real.pi / (4 * Real.sqrt 2)
  let B : ℝ := c_β * P
  have hB_nn : 0 ≤ B := mul_nonneg hcβ (by positivity)
  let C : ℝ := C₀ + B
  let A : ℝ := K_α * c_β * Real.exp B
  let β (s : ℝ) : ℝ := c_β * potR (activePotIdx s) s
  have hβ_cont : Continuous β := continuous_const.mul continuous_potR_activePotIdx
  have hβ_nn : ∀ s ∈ Icc 0 (stageTime N), 0 ≤ β s := fun s _ ↦ mul_nonneg hcβ (potR_nonneg _ s)
  have hgron := le_add_integral_exp_of_backward_gronwall hu_cont.continuousOn
    hα_cont.continuousOn hβ_cont.continuousOn hβ_nn hineq ⟨ht0, htN⟩
  have hα_t : α t ≤ K_α * (normZ (resL (stageIdx t))) ^ M *
      betaSeq (stageIdx t) * Real.exp (C * (stageIdx t : ℝ)) :=
    (hα_bound t ⟨ht0, htN⟩).trans (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith)
        (Nat.cast_nonneg _)))
      (mul_nonneg (mul_nonneg hK_α (Real.rpow_nonneg (normZ_nonneg _) M)) (betaSeq_nonneg _)))
  let g (s : ℝ) : ℝ := α s * β s * Real.exp (∫ σ in t..s, β σ)
  have hg_cont : Continuous g :=
    (hα_cont.mul hβ_cont).mul (Real.continuous_exp.comp
      (intervalIntegral.continuous_primitive (fun a b ↦ hβ_cont.intervalIntegrable a b) t))
  have hint_le : ∫ s in t..(stageTime N), g s ≤
      A * P * K_tail * (normZ (resL (stageIdx t))) ^ M *
        betaSeq (stageIdx t) * Real.exp (C * (stageIdx t : ℝ)) := by
    refine integral_le_stage_tail_of_le_potR hM (by positivity) hK_nn hK_tail ht0 htN
      hg_cont.continuousOn (fun k _ ↦ by dsimp only [g, β]; rw [potR_stageTime]; ring)
      fun k s hsI hsK ↦ ?_
    have hs0 : 0 ≤ s := ht0.trans hsI.1
    have hidx : stageIdx s = k := (stageIdx_eq_iff hs0 k).mpr hsK
    have hα_s : α s ≤ K_α * (normZ (resL k)) ^ M * betaSeq k * Real.exp (C₀ * (k : ℝ)) :=
      hidx ▸ hα_bound s ⟨hs0, hsI.2⟩
    have hexp_s : Real.exp (∫ σ in t..s, β σ) ≤ Real.exp B * Real.exp (B * (k : ℝ)) := by
      rw [← Real.exp_add, Real.exp_le_exp]
      have hpot := integral_potR_activePotIdx_le ht0 hsI.1
      rw [hidx] at hpot
      rw [show ∫ σ in t..s, β σ = c_β * ∫ σ in t..s, potR (activePotIdx σ) σ from
        intervalIntegral.integral_const_mul c_β _]
      calc c_β * ∫ σ in t..s, potR (activePotIdx σ) σ
          ≤ c_β * (P * ((k + 1 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hpot hcβ
        _ = B + B * (k : ℝ) := by dsimp only [B]; push_cast; ring
    calc g s
        = (α s * Real.exp (∫ σ in t..s, β σ)) * (c_β * potR (activePotIdx s) s) := by
          dsimp only [g, β]; ring
      _ ≤ ((K_α * (normZ (resL k)) ^ M * betaSeq k * Real.exp (C₀ * (k : ℝ))) *
            (Real.exp B * Real.exp (B * (k : ℝ)))) * (c_β * potR (activePotIdx s) s) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hα_s hexp_s (Real.exp_pos _).le
              (mul_nonneg (mul_nonneg (mul_nonneg hK_α (Real.rpow_nonneg (normZ_nonneg _) M))
                (betaSeq_nonneg k)) (Real.exp_pos _).le))
            (mul_nonneg hcβ (potR_nonneg _ s))
      _ = A * (normZ (resL k)) ^ M * betaSeq k * Real.exp (C * (k : ℝ)) *
            potR (activePotIdx s) s := by
          have hexp_add : Real.exp (C₀ * (k : ℝ)) * Real.exp (B * (k : ℝ)) =
              Real.exp (C * (k : ℝ)) := by rw [← Real.exp_add]; congr 1; dsimp only [C]; ring
          dsimp only [A]
          linear_combination K_α * c_β * Real.exp B * (normZ (resL k)) ^ M *
            betaSeq k * potR (activePotIdx s) s * hexp_add
  calc u t ≤ α t + ∫ s in t..(stageTime N), g s := hgron
    _ ≤ K_α * (normZ (resL (stageIdx t))) ^ M * betaSeq (stageIdx t) *
          Real.exp (C * (stageIdx t : ℝ)) +
        A * P * K_tail * (normZ (resL (stageIdx t))) ^ M * betaSeq (stageIdx t) *
          Real.exp (C * (stageIdx t : ℝ)) := add_le_add hα_t hint_le
    _ = (K_α + A * P * K_tail) * (normZ (resL (stageIdx t))) ^ M *
          betaSeq (stageIdx t) * Real.exp (C * (stageIdx t : ℝ)) := by ring

private lemma exists_norm_pertTruncWeightedLP_zero_le :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ (N : ℕ) (t : ℝ),
      ‖pertTruncWeightedLP N (le_rfl : (0 : ℝ) ≤ 0) t‖ ≤
        K * betaSeq (stageIdx t) * Real.exp (C * (stageIdx t : ℝ)) := by
  let hr0 : (0 : ℝ) ≤ 0 := le_rfl
  let P : ℝ := 13 * Real.pi / (4 * Real.sqrt 2)
  obtain ⟨C_F, hCF_pos, hCF⟩ := exists_tsum_sobolevWeight_integral_pertForcing_le hr0
  let B₀ : ℝ := 8 * P
  obtain ⟨_, K_tail, hK_tail_pos, hK_tail⟩ := exists_tsum_rpow_mul_betaSeq_mul_exp_le 0 (0 + B₀)
  let K₀ : ℝ := C_F + C_F * 8 * Real.exp B₀ * P * K_tail
  have hmain (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htN : t ≤ stageTime N) :
      ‖pertTruncWeightedLP N hr0 t‖ ≤
        K₀ * betaSeq (stageIdx t) * Real.exp (B₀ * (stageIdx t : ℝ)) := by
    have h := le_stage_tail_of_backward_gronwall (M := 0) (K_α := C_F) (C₀ := 0) (c_β := 8)
      le_rfl hCF_pos.le (by positivity) hK_tail_pos.le hK_tail
      (continuous_pertTruncWeightedLP N hr0).norm (continuous_forcingNormSum N 0)
      (fun s hs ↦ by
        simpa only [forcingNormSum_eq_tsum_of_le_stageTime N 0 hs.2, mul_zero, zero_mul,
          Real.rpow_zero, Real.exp_zero, mul_one] using (hCF N s hs.1 hs.2).2)
      (fun τ hτ ↦ by
        refine (norm_pertTruncWeightedLP_le_forcingNormSum_add_integral N hr0 hτ.2).trans_eq ?_
        congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
        simp only [Real.rpow_zero, mul_one, PeriodicBox.sobolevWeight_zero_left, one_mul]; ring)
      ht0 htN
    simpa only [Real.rpow_zero, mul_one, zero_add] using h
  refine ⟨K₀, B₀, by positivity, by positivity, fun N t ↦ ?_⟩
  by_cases htN : stageTime N ≤ t
  · rw [pertTruncWeightedLP_eq_zero_of_stageTime_le hr0 htN, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (betaSeq_nonneg _)) (Real.exp_pos _).le
  · push Not at htN
    by_cases ht0 : 0 ≤ t
    · exact hmain N ht0 htN.le
    · push Not at ht0
      have hidx_eq : stageIdx t = stageIdx 0 := by
        rw [stageIdx_of_nonpos ht0.le, stageIdx_of_nonpos le_rfl]
      rw [pertTruncWeightedLP_eq_of_nonpos N hr0 ht0.le, hidx_eq]
      exact hmain N le_rfl (stageTime_nonneg N)

/-- Uniform Sobolev-weighted `ℓ¹` bound on `pertTruncWeightedLP N hr t` across all truncation
horizons `N : ℕ` and all times `t : ℝ` for every regularity `r ≥ 0`. -/
theorem exists_norm_pertTruncWeightedLP_le {r : ℝ} (hr : 0 ≤ r) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ (N : ℕ) (t : ℝ),
      ‖pertTruncWeightedLP N hr t‖ ≤
        K * (normZ (resL (stageIdx t))) ^ (2 * r) *
          betaSeq (stageIdx t) * Real.exp (C * (stageIdx t : ℝ)) := by
  let P : ℝ := 13 * Real.pi / (4 * Real.sqrt 2)
  obtain ⟨K₀, C₀, hK₀_pos, hC₀_pos, h0⟩ := exists_norm_pertTruncWeightedLP_zero_le
  obtain ⟨C_F, hCF_pos, hCF⟩ := exists_tsum_sobolevWeight_integral_pertForcing_le hr
  obtain ⟨_, K_tail1, hK_tail1_pos, hK_tail1⟩ :=
    exists_tsum_rpow_mul_betaSeq_mul_exp_le (2 * r) C₀
  let c_β : ℝ := 4 * (2 : ℝ) ^ r
  let A₁ : ℝ := c_β * (60 : ℝ) ^ r * K₀
  have hA₁_pos : 0 < A₁ := by positivity
  let K_α : ℝ := C_F + A₁ * P * K_tail1
  let C : ℝ := C₀ + c_β * P
  obtain ⟨_, K_tail2, hK_tail2_pos, hK_tail2⟩ :=
    exists_tsum_rpow_mul_betaSeq_mul_exp_le (2 * r) C
  let K : ℝ := K_α + K_α * c_β * Real.exp (c_β * P) * P * K_tail2
  have hK_pos : 0 < K := by positivity
  have hmain (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (htN : t ≤ stageTime N) :
      ‖pertTruncWeightedLP N hr t‖ ≤
        K * (normZ (resL (stageIdx t))) ^ (2 * r) *
          betaSeq (stageIdx t) * Real.exp (C * (stageIdx t : ℝ)) := by
    let u (s : ℝ) : ℝ := ‖pertTruncWeightedLP N hr s‖
    let u₀ (s : ℝ) : ℝ := ‖pertTruncWeightedLP N (le_rfl : (0 : ℝ) ≤ 0) s‖
    let g₀ (s : ℝ) : ℝ := c_β *
      (potR (activePotIdx s) s *
        PeriodicBox.sobolevWeight torusLen r (resL (activePotIdx s))) * u₀ s
    let α (s : ℝ) : ℝ := forcingNormSum N r s + ∫ τ in s..(stageTime N), g₀ τ
    have hu_cont : Continuous u := (continuous_pertTruncWeightedLP N hr).norm
    have hg₀_cont : Continuous g₀ :=
      (continuous_const.mul (continuous_potR_activePotIdx_mul
        (fun k ↦ PeriodicBox.sobolevWeight torusLen r (resL k)))).mul
        (continuous_pertTruncWeightedLP N (le_rfl : (0 : ℝ) ≤ 0)).norm
    have hα_cont : Continuous α :=
      (continuous_forcingNormSum N r).add (continuous_integral_to_const hg₀_cont (stageTime N))
    have hβ_cont : Continuous (fun s ↦ c_β * potR (activePotIdx s) s) :=
      continuous_const.mul continuous_potR_activePotIdx
    have hineq : ∀ τ ∈ Icc 0 (stageTime N),
        u τ ≤ α τ + ∫ s in τ..(stageTime N), u s * (c_β * potR (activePotIdx s) s) := by
      intro τ hτ
      have hraw := norm_pertTruncWeightedLP_le_forcingNormSum_add_integral N hr hτ.2
      have hi_uβ : IntervalIntegrable (fun s ↦ u s * (c_β * potR (activePotIdx s) s))
          volume τ (stageTime N) := (hu_cont.mul hβ_cont).intervalIntegrable _ _
      have hcongr : (fun s ↦ 4 * (2 : ℝ) ^ r * potR (activePotIdx s) s *
            (u s + PeriodicBox.sobolevWeight torusLen r (resL (activePotIdx s)) * u₀ s)) =
          fun s ↦ g₀ s + u s * (c_β * potR (activePotIdx s) s) :=
        funext fun s ↦ by dsimp only [g₀, c_β]; ring
      change u τ ≤ forcingNormSum N r τ + _ at hraw
      rw [hcongr, intervalIntegral.integral_add (hg₀_cont.intervalIntegrable _ _) hi_uβ] at hraw
      dsimp only [α]; linarith
    have hα_bound : ∀ s ∈ Icc 0 (stageTime N),
        α s ≤ K_α * (normZ (resL (stageIdx s))) ^ (2 * r) *
          betaSeq (stageIdx s) * Real.exp (C₀ * (stageIdx s : ℝ)) := by
      intro s ⟨hs0, hsN⟩
      have hf_le : forcingNormSum N r s ≤
          C_F * (normZ (resL (stageIdx s))) ^ (2 * r) *
            betaSeq (stageIdx s) * Real.exp (C₀ * (stageIdx s : ℝ)) := by
        have hf0 := (hCF N s hs0 hsN).2
        rw [← forcingNormSum_eq_tsum_of_le_stageTime N r hsN] at hf0
        exact hf0.trans (le_mul_of_one_le_right
          (mul_nonneg (mul_nonneg hCF_pos.le (Real.rpow_nonneg (normZ_nonneg _) _))
            (betaSeq_nonneg _))
          (Real.one_le_exp (by positivity)))
      have hg₀_int : ∫ τ in s..(stageTime N), g₀ τ ≤
          A₁ * P * K_tail1 * (normZ (resL (stageIdx s))) ^ (2 * r) *
            betaSeq (stageIdx s) * Real.exp (C₀ * (stageIdx s : ℝ)) := by
        refine integral_le_stage_tail_of_le_potR (by positivity) hA₁_pos.le hK_tail1_pos.le
          hK_tail1 hs0 hsN hg₀_cont.continuousOn
          (fun k _ ↦ by dsimp only [g₀]; rw [potR_stageTime]; ring) fun k τ hτI hτK ↦ ?_
        have hτ0 : 0 ≤ τ := hs0.trans hτI.1
        have hidx : stageIdx τ = k := (stageIdx_eq_iff hτ0 k).mpr hτK
        have hw_le : PeriodicBox.sobolevWeight torusLen r (resL (activePotIdx τ)) ≤
            (60 : ℝ) ^ r * (normZ (resL k)) ^ (2 * r) :=
          hidx ▸ sobolevWeight_resL_activePotIdx_le hr τ
        have hu₀_le : u₀ τ ≤ K₀ * betaSeq k * Real.exp (C₀ * (k : ℝ)) := hidx ▸ h0 N τ
        have hL_nn : 0 ≤ normZ (resL k) := normZ_nonneg (resL k)
        calc g₀ τ
            = c_β * potR (activePotIdx τ) τ *
                (PeriodicBox.sobolevWeight torusLen r (resL (activePotIdx τ)) * u₀ τ) := by
              dsimp only [g₀]; ring
          _ ≤ c_β * potR (activePotIdx τ) τ *
                (((60 : ℝ) ^ r * (normZ (resL k)) ^ (2 * r)) *
                  (K₀ * betaSeq k * Real.exp (C₀ * (k : ℝ)))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul hw_le hu₀_le (norm_nonneg _) (by positivity))
                (mul_nonneg (by positivity) (potR_nonneg _ τ))
          _ = A₁ * (normZ (resL k)) ^ (2 * r) * betaSeq k * Real.exp (C₀ * (k : ℝ)) *
                potR (activePotIdx τ) τ := by dsimp only [A₁]; ring
      dsimp only [α, K_α]; linarith
    exact le_stage_tail_of_backward_gronwall (by positivity) (by positivity) (by positivity)
      hK_tail2_pos.le hK_tail2 hu_cont hα_cont hα_bound hineq ht0 htN
  refine ⟨K, C, hK_pos, by positivity, fun N t ↦ ?_⟩
  by_cases htN : stageTime N ≤ t
  · rw [pertTruncWeightedLP_eq_zero_of_stageTime_le hr htN, norm_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hK_pos.le
      (Real.rpow_nonneg (normZ_nonneg _) _)) (betaSeq_nonneg _)) (Real.exp_pos _).le
  · push Not at htN
    by_cases ht0 : 0 ≤ t
    · exact hmain N ht0 htN.le
    · push Not at ht0
      have hidx_eq : stageIdx t = stageIdx 0 := by
        rw [stageIdx_of_nonpos ht0.le, stageIdx_of_nonpos le_rfl]
      rw [pertTruncWeightedLP_eq_of_nonpos N hr ht0.le, hidx_eq]
      exact hmain N le_rfl (stageTime_nonneg N)

/-- Uniform Sobolev-weighted `ℓ¹` series bound on `pertTrunc N n t` across all truncation horizons
`N : ℕ` and all times `t : ℝ` for every regularity `r ≥ 0`. -/
theorem exists_tsum_sobolevWeight_norm_pertTrunc_le {r : ℝ} (hr : 0 ≤ r) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ (N : ℕ) (t : ℝ),
      Summable (fun n : Fin 2 → ℤ ↦
        PeriodicBox.sobolevWeight torusLen r n * ‖pertTrunc N n t‖) ∧
      (∑' n : Fin 2 → ℤ,
        PeriodicBox.sobolevWeight torusLen r n * ‖pertTrunc N n t‖) ≤
        K * (normZ (resL (stageIdx t))) ^ (2 * r) *
          betaSeq (stageIdx t) * Real.exp (C * (stageIdx t : ℝ)) := by
  obtain ⟨K, C, hK, hC, hbound⟩ := exists_norm_pertTruncWeightedLP_le hr
  exact ⟨K, C, hK, hC, fun N t ↦ ⟨summable_sobolevWeight_norm_pertTrunc N hr t,
    (norm_pertTruncWeightedLP_eq_tsum N hr t).symm.trans_le (hbound N t)⟩⟩

/-! ### 4. Weighted `ℓ¹_r` Cauchy Difference Bounds (`main.tex`, ll. 937–966) -/

/-- Backward integral equation for the difference `pertTrunc M n t - pertTrunc N n t` whenever
`N ≤ M` and `t ≤ stageTime N`, cancelling `pertForcing` identically on `(-∞, stageTime N]`. -/
theorem pertTrunc_sub_eq_sub_integral {N M : ℕ} (hNM : N ≤ M) (n : Fin 2 → ℤ)
    {t : ℝ} (ht : t ≤ stageTime N) :
    pertTrunc M n t - pertTrunc N n t =
      pertTrunc M n (stageTime N) -
        ∫ s in t..(stageTime N),
          ∑ m ∈ ({n - resL (activePotIdx s), n + resL (activePotIdx s)} : Finset (Fin 2 → ℤ)),
            (pertTrunc M m s - pertTrunc N m s) * (potV (n - m) s : ℂ) *
              (Complex.exp (-Complex.I * (omegaPlus m n : ℂ) * (s : ℂ)) -
                Complex.exp (-Complex.I * (omegaMinus m n : ℂ) * (s : ℂ))) := by
  let cDiff (m : Fin 2 → ℤ) (s : ℝ) : ℂ := pertTrunc M m s - pertTrunc N m s
  have hcDiff_cont (m : Fin 2 → ℤ) : Continuous (cDiff m) :=
    (continuous_pertTrunc M m).sub (continuous_pertTrunc N m)
  have hder : ∀ s ∈ uIcc t (stageTime N),
      HasDerivAt (cDiff n) (pertCoupling cDiff n s) s := by
    rw [uIcc_of_le ht]
    intro s hs
    have hsM : s ≤ stageTime M := hs.2.trans (stageTime_strictMono.monotone hNM)
    refine ((hasDerivAt_pertTrunc M n hsM).sub (hasDerivAt_pertTrunc N n hs.2)).congr_deriv ?_
    rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [cDiff]; ring
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((continuous_pertCoupling hcDiff_cont n).intervalIntegrable t (stageTime N))
  have hterm : cDiff n (stageTime N) = pertTrunc M n (stageTime N) := by
    simp [cDiff, pertTrunc_stageTime]
  rw [hterm] at hint
  change cDiff n t = pertTrunc M n (stageTime N) - ∫ s in t..(stageTime N), pertCoupling cDiff n s
  exact eq_sub_of_add_eq (by rw [hint]; ring)

private lemma norm_pertTruncWeightedLP_sub_le_add_integral {N M : ℕ} (hNM : N ≤ M)
    {r : ℝ} (hr : 0 ≤ r) {t : ℝ} (ht : t ≤ stageTime N) :
    ‖pertTruncWeightedLP M hr t - pertTruncWeightedLP N hr t‖ ≤
      ‖pertTruncWeightedLP M hr (stageTime N)‖ +
        ∫ s in t..(stageTime N), 4 * (2 : ℝ) ^ r * potR (activePotIdx s) s *
          (‖pertTruncWeightedLP M hr s - pertTruncWeightedLP N hr s‖ +
            PeriodicBox.sobolevWeight torusLen r (resL (activePotIdx s)) *
              ‖pertTruncWeightedLP M (le_rfl : (0 : ℝ) ≤ 0) s -
                pertTruncWeightedLP N (le_rfl : (0 : ℝ) ≤ 0) s‖) := by
  let cDiff (m : Fin 2 → ℤ) (s : ℝ) : ℂ := pertTrunc M m s - pertTrunc N m s
  have hcDiff_cont (m : Fin 2 → ℤ) : Continuous (cDiff m) :=
    (continuous_pertTrunc M m).sub (continuous_pertTrunc N m)
  rw [norm_pertTruncWeightedLP_sub_eq_tsum]
  refine (summable_sobolevWeight_norm_pertTrunc_sub M N hr t).tsum_le_of_sum_le fun S ↦ ?_
  have hpt_n (n : Fin 2 → ℤ) :
      ‖cDiff n t‖ ≤ ‖pertTrunc M n (stageTime N)‖ +
        ‖∫ s in t..(stageTime N), pertCoupling cDiff n s‖ := by
    have heq := pertTrunc_sub_eq_sub_integral hNM n ht
    change cDiff n t =
      pertTrunc M n (stageTime N) - ∫ s in t..(stageTime N), pertCoupling cDiff n s at heq
    rw [heq]; exact norm_sub_le _ _
  have hT_sum : (∑ n ∈ S,
      PeriodicBox.sobolevWeight torusLen r n * ‖pertTrunc M n (stageTime N)‖) ≤
      ‖pertTruncWeightedLP M hr (stageTime N)‖ := by
    rw [norm_pertTruncWeightedLP_eq_tsum]
    exact (summable_sobolevWeight_norm_pertTrunc M hr (stageTime N)).sum_le_tsum S fun n _ ↦
      mul_nonneg (PeriodicBox.sobolevWeight_nonneg torusLen r n) (norm_nonneg _)
  let hr0 : (0 : ℝ) ≤ 0 := le_rfl
  let Fr (s : ℝ) : L1Seq := pertTruncWeightedLP M hr s - pertTruncWeightedLP N hr s
  let F0 (s : ℝ) : L1Seq := pertTruncWeightedLP M hr0 s - pertTruncWeightedLP N hr0 s
  have hFr_cont : Continuous Fr :=
    (continuous_pertTruncWeightedLP M hr).sub (continuous_pertTruncWeightedLP N hr)
  have hF0_cont : Continuous F0 :=
    (continuous_pertTruncWeightedLP M hr0).sub (continuous_pertTruncWeightedLP N hr0)
  have hC_sum := sum_sobolevWeight_norm_integral_pertCoupling_le hr hcDiff_cont hFr_cont hF0_cont
    (fun s m ↦ by
      dsimp only [Fr]
      rw [lp.coeFn_sub, Pi.sub_apply, pertTruncWeightedLP_apply, pertTruncWeightedLP_apply,
        ← mul_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (PeriodicBox.sobolevWeight_nonneg torusLen r m)])
    (fun s m ↦ by
      dsimp only [F0]
      rw [lp.coeFn_sub, Pi.sub_apply, pertTruncWeightedLP_apply, pertTruncWeightedLP_apply,
        PeriodicBox.sobolevWeight_zero_left, Complex.ofReal_one, one_mul, one_mul])
    ht S
  calc (∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n * ‖cDiff n t‖)
      ≤ ∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n *
          (‖pertTrunc M n (stageTime N)‖ +
            ‖∫ s in t..(stageTime N), pertCoupling cDiff n s‖) :=
        Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hpt_n n)
          (PeriodicBox.sobolevWeight_nonneg torusLen r n)
    _ = (∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n * ‖pertTrunc M n (stageTime N)‖) +
          (∑ n ∈ S, PeriodicBox.sobolevWeight torusLen r n *
            ‖∫ s in t..(stageTime N), pertCoupling cDiff n s‖) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ _ := add_le_add hT_sum hC_sum

private lemma le_mul_exp_of_backward_gronwall_const {a T A : ℝ} {u β : ℝ → ℝ} (hA : 0 ≤ A)
    (hu : ContinuousOn u (Icc a T)) (hβ : ContinuousOn β (Icc a T))
    (hβ_nn : ∀ t ∈ Icc a T, 0 ≤ β t)
    (hineq : ∀ t ∈ Icc a T, u t ≤ A + ∫ s in t..T, u s * β s)
    {t : ℝ} (ht : t ∈ Icc a T) :
    u t ≤ A * Real.exp (2 * ∫ σ in a..T, β σ) := by
  have hgron := le_add_integral_exp_of_backward_gronwall hu continuousOn_const hβ hβ_nn hineq ht
  let X : ℝ := ∫ σ in a..T, β σ
  have hX_nn : 0 ≤ X := intervalIntegral.integral_nonneg (ht.1.trans ht.2) hβ_nn
  have hint_sub {p q : ℝ} (hap : a ≤ p) (hpq : p ≤ q) (hqT : q ≤ T) :
      ∫ σ in p..q, β σ ≤ X :=
    integral_subinterval_le_of_nonneg hap hpq hqT hβ hβ_nn
  have hint_le : ∫ s in t..T, A * β s * Real.exp (∫ σ in t..s, β σ) ≤ A * Real.exp X * X := by
    have hcont_lhs : ContinuousOn (fun s ↦ A * β s * Real.exp (∫ σ in t..s, β σ)) (Icc t T) := by
      have hβ_t : ContinuousOn β (uIcc t T) := by
        rw [uIcc_of_le ht.2]; exact hβ.mono (Icc_subset_Icc_left ht.1)
      have hprim : ContinuousOn (fun s ↦ ∫ σ in t..s, β σ) (Icc t T) := by
        simpa only [uIcc_of_le ht.2] using intervalIntegral.continuousOn_primitive_interval
          (hβ_t.integrableOn_compact isCompact_uIcc)
      exact (continuousOn_const.mul (hβ.mono (Icc_subset_Icc_left ht.1))).mul
        (Real.continuous_exp.comp_continuousOn hprim)
    have hmono : ∫ s in t..T, A * β s * Real.exp (∫ σ in t..s, β σ) ≤
        ∫ s in t..T, (A * Real.exp X) * β s :=
      intervalIntegral.integral_mono_on ht.2
        ((by rwa [uIcc_of_le ht.2] : ContinuousOn _ (uIcc t T)).intervalIntegrable)
        ((continuousOn_const.mul (by
          rw [uIcc_of_le ht.2]; exact hβ.mono (Icc_subset_Icc_left ht.1))).intervalIntegrable)
        fun s hs ↦ by
          rw [show A * β s * Real.exp (∫ σ in t..s, β σ) =
            A * Real.exp (∫ σ in t..s, β σ) * β s by ring]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hint_sub ht.1 hs.1 hs.2)) hA)
            (hβ_nn s ⟨ht.1.trans hs.1, hs.2⟩)
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_left (hint_sub ht.1 ht.2 le_rfl)
      (mul_nonneg hA (Real.exp_pos X).le))
  have hexp1 : 1 ≤ Real.exp X := Real.one_le_exp hX_nn
  have hexp_add1 : 1 + X ≤ Real.exp X := by linarith [Real.add_one_le_exp X]
  calc u t ≤ A + A * Real.exp X * X := by linarith [hgron, hint_le]
    _ ≤ A * ((1 + X) * Real.exp X) := by nlinarith
    _ ≤ A * (Real.exp X * Real.exp X) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hexp_add1 (Real.exp_pos X).le) hA
    _ = A * Real.exp (2 * X) := by rw [← Real.exp_add, two_mul]

private lemma exists_norm_pertTruncWeightedLP_sub_zero_le :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ {N M : ℕ}, N ≤ M → ∀ {t : ℝ}, t ≤ stageTime N →
      ‖pertTruncWeightedLP M (le_rfl : (0 : ℝ) ≤ 0) t -
        pertTruncWeightedLP N (le_rfl : (0 : ℝ) ≤ 0) t‖ ≤
        K * betaSeq N * Real.exp (C * (N : ℝ)) := by
  let hr0 : (0 : ℝ) ≤ 0 := le_rfl
  let P : ℝ := 13 * Real.pi / (4 * Real.sqrt 2)
  obtain ⟨K₁, C₁, hK₁_pos, hC₁_pos, hbound⟩ := exists_norm_pertTruncWeightedLP_zero_le
  let B₀ : ℝ := 8 * P
  have hB₀_pos : 0 < B₀ := by positivity
  let K : ℝ := K₁ * Real.exp (2 * B₀)
  let C : ℝ := C₁ + 2 * B₀
  have hmain {N M : ℕ} (hNM : N ≤ M) {t : ℝ} (ht0 : 0 ≤ t) (htN : t ≤ stageTime N) :
      ‖pertTruncWeightedLP M hr0 t - pertTruncWeightedLP N hr0 t‖ ≤
        K * betaSeq N * Real.exp (C * (N : ℝ)) := by
    let T := stageTime N
    let u (s : ℝ) : ℝ := ‖pertTruncWeightedLP M hr0 s - pertTruncWeightedLP N hr0 s‖
    let A : ℝ := ‖pertTruncWeightedLP M hr0 T‖
    let β (s : ℝ) : ℝ := 8 * potR (activePotIdx s) s
    have hu_cont : Continuous u :=
      ((continuous_pertTruncWeightedLP M hr0).sub (continuous_pertTruncWeightedLP N hr0)).norm
    have hβ_cont : Continuous β := continuous_const.mul continuous_potR_activePotIdx
    have hineq : ∀ τ ∈ Icc 0 T, u τ ≤ A + ∫ s in τ..T, u s * β s := by
      intro τ hτ
      refine (norm_pertTruncWeightedLP_sub_le_add_integral hNM hr0 hτ.2).trans_eq ?_
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      simp only [Real.rpow_zero, mul_one, PeriodicBox.sobolevWeight_zero_left, one_mul, u, β]
      ring
    have hu_le := le_mul_exp_of_backward_gronwall_const (norm_nonneg _) hu_cont.continuousOn
      hβ_cont.continuousOn (fun s _ ↦ mul_nonneg (by positivity) (potR_nonneg _ s))
      hineq ⟨ht0, htN⟩
    have hA_le : A ≤ K₁ * betaSeq N * Real.exp (C₁ * (N : ℝ)) := by
      simpa only [A, T, stageIdx_stageTime] using hbound M (stageTime N)
    have hX_le : 2 * (∫ σ in (0 : ℝ)..T, β σ) ≤ 2 * B₀ + 2 * B₀ * (N : ℝ) := by
      have hpot := integral_potR_activePotIdx_le le_rfl (stageTime_nonneg N)
      rw [stageIdx_stageTime] at hpot
      rw [show ∫ σ in (0 : ℝ)..T, β σ = 8 * ∫ σ in (0 : ℝ)..T, potR (activePotIdx σ) σ from
        intervalIntegral.integral_const_mul 8 _]
      calc 2 * (8 * ∫ σ in (0 : ℝ)..T, potR (activePotIdx σ) σ)
          ≤ 2 * (8 * (P * ((N + 1 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpot (by positivity)) zero_le_two
        _ = 2 * B₀ + 2 * B₀ * (N : ℝ) := by dsimp only [B₀]; push_cast; ring
    calc u t ≤ A * Real.exp (2 * ∫ σ in (0 : ℝ)..T, β σ) := hu_le
      _ ≤ (K₁ * betaSeq N * Real.exp (C₁ * (N : ℝ))) *
            Real.exp (2 * B₀ + 2 * B₀ * (N : ℝ)) :=
          mul_le_mul hA_le (Real.exp_le_exp.mpr hX_le) (Real.exp_pos _).le
            (mul_nonneg (mul_nonneg hK₁_pos.le (betaSeq_nonneg N)) (Real.exp_pos _).le)
      _ = K * betaSeq N * Real.exp (C * (N : ℝ)) := by
          rw [Real.exp_add]
          have hexp : Real.exp (C₁ * (N : ℝ)) * Real.exp (2 * B₀ * (N : ℝ)) =
              Real.exp (C * (N : ℝ)) := by rw [← Real.exp_add]; congr 1; dsimp only [C]; ring
          dsimp only [K]; linear_combination K₁ * Real.exp (2 * B₀) * betaSeq N * hexp
  refine ⟨K, C, by positivity, by positivity, fun {N M} hNM {t} htN ↦ ?_⟩
  by_cases ht0 : 0 ≤ t
  · exact hmain hNM ht0 htN
  · push Not at ht0
    rw [pertTruncWeightedLP_eq_of_nonpos M hr0 ht0.le,
      pertTruncWeightedLP_eq_of_nonpos N hr0 ht0.le]
    exact hmain hNM le_rfl (stageTime_nonneg N)

/-- Uniform Sobolev-weighted `ℓ¹` Cauchy difference bound on
`pertTruncWeightedLP M hr t - pertTruncWeightedLP N hr t` for all `N ≤ M` and `t ≤ stageTime N`
at every regularity `r ≥ 0`. -/
theorem exists_norm_pertTruncWeightedLP_sub_le {r : ℝ} (hr : 0 ≤ r) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ {N M : ℕ}, N ≤ M → ∀ {t : ℝ}, t ≤ stageTime N →
      ‖pertTruncWeightedLP M hr t - pertTruncWeightedLP N hr t‖ ≤
        K * (normZ (resL N)) ^ (2 * r) * betaSeq N * Real.exp (C * (N : ℝ)) := by
  let hr0 : (0 : ℝ) ≤ 0 := le_rfl
  let P : ℝ := 13 * Real.pi / (4 * Real.sqrt 2)
  obtain ⟨K₀, C₀, hK₀_pos, hC₀_pos, h0⟩ := exists_norm_pertTruncWeightedLP_sub_zero_le
  obtain ⟨K₁, C₁, hK₁_pos, hC₁_pos, h1⟩ := exists_norm_pertTruncWeightedLP_le hr
  let B_r : ℝ := 4 * (2 : ℝ) ^ r * P
  have hBr_pos : 0 < B_r := by positivity
  let C_mid : ℝ := max C₁ (C₀ + 1)
  have hC_mid_pos : 0 < C_mid := lt_max_of_lt_left hC₁_pos
  let K_A : ℝ := K₁ + (60 : ℝ) ^ r * K₀ * B_r
  have hK_A_pos : 0 < K_A := by positivity
  let K : ℝ := K_A * Real.exp (2 * B_r)
  let C : ℝ := C_mid + 2 * B_r
  have hmain {N M : ℕ} (hNM : N ≤ M) {t : ℝ} (ht0 : 0 ≤ t) (htN : t ≤ stageTime N) :
      ‖pertTruncWeightedLP M hr t - pertTruncWeightedLP N hr t‖ ≤
        K * (normZ (resL N)) ^ (2 * r) * betaSeq N * Real.exp (C * (N : ℝ)) := by
    let T := stageTime N
    have hLN_nn : 0 ≤ normZ (resL N) := normZ_nonneg (resL N)
    have hbN_nn : 0 ≤ betaSeq N := betaSeq_nonneg N
    let u (s : ℝ) : ℝ := ‖pertTruncWeightedLP M hr s - pertTruncWeightedLP N hr s‖
    let u₀ (s : ℝ) : ℝ := ‖pertTruncWeightedLP M hr0 s - pertTruncWeightedLP N hr0 s‖
    let β (s : ℝ) : ℝ := 4 * (2 : ℝ) ^ r * potR (activePotIdx s) s
    let g₀ (s : ℝ) : ℝ := 4 * (2 : ℝ) ^ r *
      (potR (activePotIdx s) s *
        PeriodicBox.sobolevWeight torusLen r (resL (activePotIdx s))) * u₀ s
    let A : ℝ := ‖pertTruncWeightedLP M hr T‖ + ∫ s in (0 : ℝ)..T, g₀ s
    have hu_cont : Continuous u :=
      ((continuous_pertTruncWeightedLP M hr).sub (continuous_pertTruncWeightedLP N hr)).norm
    have hβ_cont : Continuous β := continuous_const.mul continuous_potR_activePotIdx
    have hg₀_cont : Continuous g₀ :=
      (continuous_const.mul (continuous_potR_activePotIdx_mul
        (fun k ↦ PeriodicBox.sobolevWeight torusLen r (resL k)))).mul
        ((continuous_pertTruncWeightedLP M hr0).sub (continuous_pertTruncWeightedLP N hr0)).norm
    have hg₀_nn : ∀ s, 0 ≤ g₀ s := fun s ↦
      mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (potR_nonneg _ s) (PeriodicBox.sobolevWeight_nonneg torusLen r _)))
        (norm_nonneg _)
    have hA_nn : 0 ≤ A := add_nonneg (norm_nonneg _)
      (intervalIntegral.integral_nonneg (stageTime_nonneg N) fun s _ ↦ hg₀_nn s)
    have hineq : ∀ τ ∈ Icc 0 T, u τ ≤ A + ∫ s in τ..T, u s * β s := by
      intro τ hτ
      have hraw := norm_pertTruncWeightedLP_sub_le_add_integral hNM hr hτ.2
      have hi_uβ : IntervalIntegrable (fun s ↦ u s * β s) volume τ T :=
        (hu_cont.mul hβ_cont).intervalIntegrable _ _
      have hcongr : (fun s ↦ 4 * (2 : ℝ) ^ r * potR (activePotIdx s) s *
            (u s + PeriodicBox.sobolevWeight torusLen r (resL (activePotIdx s)) * u₀ s)) =
          fun s ↦ g₀ s + u s * β s := funext fun s ↦ by dsimp only [g₀, β]; ring
      change u τ ≤ ‖pertTruncWeightedLP M hr T‖ + _ at hraw
      rw [hcongr, intervalIntegral.integral_add (hg₀_cont.intervalIntegrable _ _) hi_uβ] at hraw
      have hg₀_sub : ∫ s in τ..T, g₀ s ≤ ∫ s in (0 : ℝ)..T, g₀ s :=
        integral_subinterval_le_of_nonneg hτ.1 hτ.2 le_rfl hg₀_cont.continuousOn
          fun s _ ↦ hg₀_nn s
      dsimp only [A]; linarith
    have hu_le := le_mul_exp_of_backward_gronwall_const hA_nn hu_cont.continuousOn
      hβ_cont.continuousOn (fun s _ ↦ mul_nonneg (by positivity) (potR_nonneg _ s))
      hineq ⟨ht0, htN⟩
    have hβ_int : ∫ σ in (0 : ℝ)..T, β σ ≤ B_r * ((N + 1 : ℕ) : ℝ) := by
      rw [intervalIntegral.integral_const_mul]
      have hpot := integral_potR_activePotIdx_le le_rfl (stageTime_nonneg N)
      rw [stageIdx_stageTime] at hpot
      calc 4 * (2 : ℝ) ^ r * ∫ σ in (0 : ℝ)..T, potR (activePotIdx σ) σ
          ≤ 4 * (2 : ℝ) ^ r * (P * ((N + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hpot (by positivity)
        _ = B_r * ((N + 1 : ℕ) : ℝ) := by dsimp only [B_r]; ring
    have hg₀_int : ∫ s in (0 : ℝ)..T, g₀ s ≤
        (60 : ℝ) ^ r * K₀ * B_r * (normZ (resL N)) ^ (2 * r) * betaSeq N *
          Real.exp ((C₀ + 1) * (N : ℝ)) := by
      let D : ℝ := (60 : ℝ) ^ r * (normZ (resL N)) ^ (2 * r) *
        (K₀ * betaSeq N * Real.exp (C₀ * (N : ℝ)))
      have hD_nn : 0 ≤ D := by positivity
      have hpt : ∀ s ∈ Icc 0 T, g₀ s ≤ D * β s := fun s hs ↦ by
        rcases lt_or_eq_of_le hs.2 with hlt | rfl
        · have hk : stageIdx s < N := stageIdx_lt_of_lt_stageTime hs.1 hlt
          have hw_s : PeriodicBox.sobolevWeight torusLen r (resL (activePotIdx s)) ≤
              (60 : ℝ) ^ r * (normZ (resL N)) ^ (2 * r) :=
            (sobolevWeight_resL_activePotIdx_le hr s).trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (normZ_nonneg _)
                (normZ_resL_strictMono.monotone hk.le) (by positivity)) (by positivity))
          calc g₀ s
              = (PeriodicBox.sobolevWeight torusLen r (resL (activePotIdx s)) * u₀ s) * β s := by
                dsimp only [g₀, β]; ring
            _ ≤ D * β s := mul_le_mul_of_nonneg_right
                (mul_le_mul hw_s (h0 hNM hs.2) (norm_nonneg _) (by positivity))
                (mul_nonneg (by positivity) (potR_nonneg _ s))
        · dsimp only [g₀, β, T]; rw [potR_stageTime]; ring_nf; rfl
      have hmono : ∫ s in (0 : ℝ)..T, g₀ s ≤ D * ∫ s in (0 : ℝ)..T, β s := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on (stageTime_nonneg N)
          (hg₀_cont.intervalIntegrable _ _) ((continuous_const.mul hβ_cont).intervalIntegrable _ _)
          hpt
      have hN1_exp : ((N + 1 : ℕ) : ℝ) ≤ Real.exp (N : ℝ) := by
        push_cast; linarith [Real.add_one_le_exp (N : ℝ)]
      calc ∫ s in (0 : ℝ)..T, g₀ s
          ≤ D * (B_r * ((N + 1 : ℕ) : ℝ)) :=
            hmono.trans (mul_le_mul_of_nonneg_left hβ_int hD_nn)
        _ ≤ D * (B_r * Real.exp (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN1_exp hBr_pos.le) hD_nn
        _ = (60 : ℝ) ^ r * K₀ * B_r * (normZ (resL N)) ^ (2 * r) * betaSeq N *
              Real.exp ((C₀ + 1) * (N : ℝ)) := by
            have hexp : Real.exp (C₀ * (N : ℝ)) * Real.exp (N : ℝ) =
                Real.exp ((C₀ + 1) * (N : ℝ)) := by rw [← Real.exp_add]; congr 1; ring
            dsimp only [D]
            linear_combination
              (60 : ℝ) ^ r * K₀ * B_r * (normZ (resL N)) ^ (2 * r) * betaSeq N * hexp
    have hA_le : A ≤ K_A * (normZ (resL N)) ^ (2 * r) * betaSeq N *
        Real.exp (C_mid * (N : ℝ)) := by
      have h1T := h1 M (stageTime N)
      rw [stageIdx_stageTime] at h1T
      have hT_le : ‖pertTruncWeightedLP M hr T‖ ≤
          K₁ * (normZ (resL N)) ^ (2 * r) * betaSeq N * Real.exp (C_mid * (N : ℝ)) :=
        h1T.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (le_max_left C₁ (C₀ + 1)) (Nat.cast_nonneg N)))
          (by positivity))
      have hg_le : ∫ s in (0 : ℝ)..T, g₀ s ≤
          (60 : ℝ) ^ r * K₀ * B_r * (normZ (resL N)) ^ (2 * r) * betaSeq N *
            Real.exp (C_mid * (N : ℝ)) :=
        hg₀_int.trans (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_right (le_max_right C₁ (C₀ + 1)) (Nat.cast_nonneg N)))
          (by positivity))
      dsimp only [A, K_A]; linarith
    have hX_le : 2 * (∫ σ in (0 : ℝ)..T, β σ) ≤ 2 * B_r + 2 * B_r * (N : ℝ) :=
      (mul_le_mul_of_nonneg_left hβ_int zero_le_two).trans_eq (by push_cast; ring)
    calc u t ≤ A * Real.exp (2 * ∫ σ in (0 : ℝ)..T, β σ) := hu_le
      _ ≤ (K_A * (normZ (resL N)) ^ (2 * r) * betaSeq N * Real.exp (C_mid * (N : ℝ))) *
            Real.exp (2 * B_r + 2 * B_r * (N : ℝ)) :=
          mul_le_mul hA_le (Real.exp_le_exp.mpr hX_le) (Real.exp_pos _).le (by positivity)
      _ = K * (normZ (resL N)) ^ (2 * r) * betaSeq N * Real.exp (C * (N : ℝ)) := by
          rw [Real.exp_add]
          have hexp : Real.exp (C_mid * (N : ℝ)) * Real.exp (2 * B_r * (N : ℝ)) =
              Real.exp (C * (N : ℝ)) := by rw [← Real.exp_add]; congr 1; dsimp only [C]; ring
          dsimp only [K]
          linear_combination
            K_A * Real.exp (2 * B_r) * (normZ (resL N)) ^ (2 * r) * betaSeq N * hexp
  refine ⟨K, C, by positivity, by positivity, fun {N M} hNM {t} htN ↦ ?_⟩
  by_cases ht0 : 0 ≤ t
  · exact hmain hNM ht0 htN
  · push Not at ht0
    rw [pertTruncWeightedLP_eq_of_nonpos M hr ht0.le,
      pertTruncWeightedLP_eq_of_nonpos N hr ht0.le]
    exact hmain hNM le_rfl (stageTime_nonneg N)

/-- Uniform Sobolev-weighted `ℓ¹` Cauchy difference series bound on
`pertTrunc M n t - pertTrunc N n t` for all `N ≤ M` and `t ≤ stageTime N` at every regularity
`r ≥ 0`. -/
theorem exists_tsum_sobolevWeight_norm_pertTrunc_sub_le {r : ℝ} (hr : 0 ≤ r) :
    ∃ K C : ℝ, 0 < K ∧ 0 < C ∧ ∀ {N M : ℕ}, N ≤ M → ∀ {t : ℝ}, t ≤ stageTime N →
      Summable (fun n : Fin 2 → ℤ ↦
        PeriodicBox.sobolevWeight torusLen r n * ‖pertTrunc M n t - pertTrunc N n t‖) ∧
      (∑' n : Fin 2 → ℤ,
        PeriodicBox.sobolevWeight torusLen r n * ‖pertTrunc M n t - pertTrunc N n t‖) ≤
        K * (normZ (resL N)) ^ (2 * r) * betaSeq N * Real.exp (C * (N : ℝ)) := by
  obtain ⟨K, C, hK, hC, hbound⟩ := exists_norm_pertTruncWeightedLP_sub_le hr
  exact ⟨K, C, hK, hC, fun {N M} hNM {t} htN ↦
    ⟨summable_sobolevWeight_norm_pertTrunc_sub M N hr t,
      (norm_pertTruncWeightedLP_sub_eq_tsum M N hr t).symm.trans_le (hbound hNM htN)⟩⟩

end Papers.arxiv_2305_15939
