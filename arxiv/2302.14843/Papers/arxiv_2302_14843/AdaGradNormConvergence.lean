module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Liu, Ta Duy Nguyen, Thien Hang
   Nguyen, Alina Ene, Huy Lê Nguyen, "High Probability Convergence of Stochastic Gradient
   Methods", arXiv:2302.14843, https://arxiv.org/abs/2302.14843. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14843.AdaGradNorm

import PaperLib.Optimization.FirstOrder.AdaptiveStepsize
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2302_14843.NonconvexSGD

/-!
# AdaGrad-Norm for Non-Convex Objectives: Erratum Repairs, Counterexamples, and Convergence

This module formalizes the three repaired helper lemmas (`lem:bound-on-eps-sq-by-bt`,
`lem:bound-on-eps-sq-by-bt-sq`, `lem:bound-on-bT`) together with explicit Rademacher
counterexamples showing why the paper's literal statements fail under all standing and local
hypotheses, proves the main non-asymptotic high-probability convergence theorem for
AdaGrad-Norm (`thm:adagrad-nonconvex`), and constructs a concrete Rademacher non-vacuity witness.

## Main declarations

- `Papers.arxiv_2302_14843.adagrad_bound_on_eps_sq_by_bt` and
  `Papers.arxiv_2302_14843.adagrad_bound_on_eps_sq_by_bt_literal_false`: repaired bound and
  counterexample for `lem:bound-on-eps-sq-by-bt`.
- `Papers.arxiv_2302_14843.adagrad_bound_on_eps_sq_by_bt_sq` and
  `Papers.arxiv_2302_14843.adagrad_bound_on_eps_sq_by_bt_sq_literal_false`: repaired bound and
  counterexample for `lem:bound-on-eps-sq-by-bt-sq`.
- `Papers.arxiv_2302_14843.adagrad_bound_on_bT` and
  `Papers.arxiv_2302_14843.adagrad_bound_on_bT_literal_false`: repaired bound and
  counterexample for `lem:bound-on-bT`.
- `Papers.arxiv_2302_14843.adaGradNormBUpper`,
  `Papers.arxiv_2302_14843.adaGradNormErrorSqUpper`,
  `Papers.arxiv_2302_14843.adaGradNormGradFactor`,
  `Papers.arxiv_2302_14843.adagrad_nonconvex`: explicit non-asymptotic convergence guarantee
  for AdaGrad-Norm (`thm:adagrad-nonconvex`).
- `Papers.arxiv_2302_14843.adagrad_nonconvex_rademacher_witness`: non-vacuity witness on
  `H = ℝ`, `f x = (L / 2) * x ^ 2` with Rademacher noise.

## Source correspondence

- `adagrad-norm-nonconvex-analysis.tex:228-268` (`lem:bound-on-eps-sq-by-bt`):
  `adagrad_bound_on_eps_sq_by_bt`, `adagrad_bound_on_eps_sq_by_bt_literal_false`.
- `adagrad-norm-nonconvex-analysis.tex:270-305` (`lem:bound-on-eps-sq-by-bt-sq`):
  `adagrad_bound_on_eps_sq_by_bt_sq`, `adagrad_bound_on_eps_sq_by_bt_sq_literal_false`.
- `adagrad-norm-nonconvex-analysis.tex:76-117` (`lem:bound-on-bT`):
  `adagrad_bound_on_bT`, `adagrad_bound_on_bT_literal_false`.
- `adagrad-nonconvex-main-body.tex:68-83`, `adagrad-norm-nonconvex-analysis.tex:121-136`
  (`thm:adagrad-nonconvex`): `adagrad_nonconvex`.

## Formalization Notes

Three statement discrepancies in `adagrad-norm-nonconvex-analysis.tex` are refuted on
`rademacherProdMeasure` under all standing and local hypotheses and sharply repaired:
1. `lem:bound-on-eps-sq-by-bt` (line 233): drops the invalid `- b0` subtraction.
2. `lem:bound-on-eps-sq-by-bt-sq` (line 276): restores factor `8` (from `2 * 4`) and scales the
   logarithmic argument by `1 / (2 * b0 ^ 2)`.
3. `lem:bound-on-bT` (line 81): drops the spurious `1 / η ^ 2` scaling on the `σ`-dependent terms
   and clamps `log (L * η / b0)` below at `0`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2302_14843

/-! ### Deterministic Splitting Helpers -/

section DeterministicHelpers

/-- Telescoping upper bound `∑ t ∈ Icc (τ + 1) T, a t / √(S t) ≤ 2 * √(S T)` whenever
`S t = ∑ s ∈ Icc 1 t, a s` has nonnegative increments and `0 < S t` for `τ < t ≤ T`. -/
private lemma sum_Icc_div_sqrt_partialSum_le {T τ : ℕ} (hτ : τ ≤ T) {a : ℕ → ℝ}
    (ha : ∀ t, 0 ≤ a t)
    (hpos : ∀ t ∈ Finset.Icc (τ + 1) T, 0 < ∑ s ∈ Finset.Icc 1 t, a s) :
    ∑ t ∈ Finset.Icc (τ + 1) T, a t / Real.sqrt (∑ s ∈ Finset.Icc 1 t, a s) ≤
      2 * Real.sqrt (∑ s ∈ Finset.Icc 1 T, a s) := by
  let S : ℕ → ℝ := fun t ↦ ∑ s ∈ Finset.Icc 1 t, a s
  have hS_nn : ∀ t, 0 ≤ S t := fun t ↦ Finset.sum_nonneg fun _ _ ↦ ha _
  have hterm : ∀ t ∈ Finset.Icc (τ + 1) T,
      a t / Real.sqrt (S t) ≤ 2 * (Real.sqrt (S t) - Real.sqrt (S (t - 1))) := by
    intro t ht
    have ht1 : 1 ≤ t := by rw [Finset.mem_Icc] at ht; omega
    have hSt_pos : 0 < S t := hpos t ht
    have hrt_pos : 0 < Real.sqrt (S t) := Real.sqrt_pos.mpr hSt_pos
    have hS_diff : a t = S t - S (t - 1) := by
      have hIcc : Finset.Icc 1 t = insert t (Finset.Icc 1 (t - 1)) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      have hnotmem : t ∉ Finset.Icc 1 (t - 1) := by simp only [Finset.mem_Icc]; omega
      dsimp only [S]
      rw [hIcc, Finset.sum_insert hnotmem]
      ring
    have hS_mono : Real.sqrt (S (t - 1)) ≤ Real.sqrt (S t) := by
      refine Real.sqrt_le_sqrt ?_
      linarith [ha t, hS_diff]
    rw [div_le_iff₀ hrt_pos]
    have hsq1 : Real.sqrt (S t) ^ 2 = S t := Real.sq_sqrt (hS_nn t)
    have hsq2 : Real.sqrt (S (t - 1)) ^ 2 = S (t - 1) := Real.sq_sqrt (hS_nn (t - 1))
    nlinarith [Real.sqrt_nonneg (S (t - 1))]
  have hsum := Finset.sum_le_sum hterm
  have htelesc : ∀ N : ℕ, τ ≤ N →
      ∑ t ∈ Finset.Icc (τ + 1) N, 2 * (Real.sqrt (S t) - Real.sqrt (S (t - 1))) =
        2 * (Real.sqrt (S N) - Real.sqrt (S τ)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp
    | succ k hk ih =>
      have hIcc : Finset.Icc (τ + 1) (k + 1) = insert (k + 1) (Finset.Icc (τ + 1) k) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring
  rw [htelesc T hτ] at hsum
  linarith [Real.sqrt_nonneg (S τ)]

/-- Split an `Icc 1 T` sum at `τ ≤ T`: `∑_{1..T} f = ∑_{1..τ} f + ∑_{τ+1..T} f`. -/
private lemma sum_Icc_split {T τ : ℕ} (hτ : τ ≤ T) (f : ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 T, f t =
      ∑ t ∈ Finset.Icc 1 τ, f t + ∑ t ∈ Finset.Icc (τ + 1) T, f t := by
  have hunion : Finset.Icc 1 T = Finset.Icc 1 τ ∪ Finset.Icc (τ + 1) T := by
    ext i; simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.Icc 1 τ) (Finset.Icc (τ + 1) T) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_Icc] at hi1 hi2
    omega
  rw [hunion, Finset.sum_union hdisj]

/-- Maximum threshold index `τ ≤ T` with `S τ ≤ thresh` (defaulting to `0`), for a monotone
nonnegative sequence `S` with `S 0 = 0 ≤ thresh`. -/
private lemma exists_max_prefix_le (T : ℕ) {S : ℕ → ℝ} {thresh : ℝ}
    (hS0 : S 0 ≤ thresh) :
    ∃ τ ≤ T, S τ ≤ thresh ∧ ∀ t ∈ Finset.Icc (τ + 1) T, thresh < S t := by
  classical
  let s : Finset ℕ := (Finset.range (T + 1)).filter (fun t ↦ S t ≤ thresh)
  have h0_mem : 0 ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos T), hS0⟩
  let τ : ℕ := s.max' ⟨0, h0_mem⟩
  have hτ_mem : τ ∈ s := Finset.max'_mem s ⟨0, h0_mem⟩
  have hτ_le : τ ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hτ_mem).1)
  have hτ_val : S τ ≤ thresh := (Finset.mem_filter.mp hτ_mem).2
  refine ⟨τ, hτ_le, hτ_val, fun t ht ↦ ?_⟩
  rw [Finset.mem_Icc] at ht
  by_contra hle
  push Not at hle
  have ht_mem : t ∈ s :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht.2), hle⟩
  have ht_le_τ : t ≤ τ := Finset.le_max' s t ht_mem
  omega

/-- Deterministic bound on the mixed stepsize sum
`∑_{t=1}^T (L η / (2 b_t^2) - 1 / (2 b_t)) ‖hn_t‖^2 ≤ L η * max 0 (log (L η / b0))`. -/
private lemma adagrad_mixed_stepsize_sum_le {Ω H : Type*} [NormedAddCommGroup H]
    {b0 η L : ℝ} (hb0 : 0 < b0) (hη : 0 < η) (hL : 0 < L)
    (hn : ℕ → Ω → H) (T : ℕ) (ω : Ω) :
    ∑ t ∈ Finset.Icc 1 T,
        (L * η / (2 * adaGradNormB b0 hn t ω ^ 2) - 1 / (2 * adaGradNormB b0 hn t ω)) *
          ‖hn t ω‖ ^ 2 ≤
      L * η * max 0 (Real.log (L * η / b0)) := by
  classical
  let b : ℕ → ℝ := fun t ↦ adaGradNormB b0 hn t ω
  let s : Finset ℕ := (Finset.Icc 1 T).filter (fun t ↦ b t ≤ L * η)
  by_cases hs : s.Nonempty
  · let τ : ℕ := s.max' hs
    have hτ_mem : τ ∈ s := Finset.max'_mem s hs
    have hτ_Icc : τ ∈ Finset.Icc 1 T := (Finset.mem_filter.mp hτ_mem).1
    have hτ_leT : τ ≤ T := (Finset.mem_Icc.mp hτ_Icc).2
    have hbτ_le : b τ ≤ L * η := (Finset.mem_filter.mp hτ_mem).2
    rw [sum_Icc_split hτ_leT]
    have htail : ∑ t ∈ Finset.Icc (τ + 1) T,
        (L * η / (2 * b t ^ 2) - 1 / (2 * b t)) * ‖hn t ω‖ ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun t ht ↦ ?_
      have ht_Icc : t ∈ Finset.Icc 1 T := by rw [Finset.mem_Icc] at ht ⊢; omega
      have hbt_gt : L * η < b t := by
        by_contra hle
        push Not at hle
        have hmem : t ∈ s := Finset.mem_filter.mpr ⟨ht_Icc, hle⟩
        have hle_τ : t ≤ τ := Finset.le_max' s t hmem
        rw [Finset.mem_Icc] at ht
        omega
      have hbt_pos : 0 < b t := adaGradNormB_pos hb0 hn t ω
      have hcoeff : L * η / (2 * b t ^ 2) - 1 / (2 * b t) ≤ 0 := by
        have h1 : L * η / (2 * b t ^ 2) ≤ 1 / (2 * b t) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg hcoeff (sq_nonneg _)
    have hhead : ∑ t ∈ Finset.Icc 1 τ,
        (L * η / (2 * b t ^ 2) - 1 / (2 * b t)) * ‖hn t ω‖ ^ 2 ≤
        L * η * Real.log (b τ / b0) := by
      have h1 : ∑ t ∈ Finset.Icc 1 τ,
          (L * η / (2 * b t ^ 2) - 1 / (2 * b t)) * ‖hn t ω‖ ^ 2 ≤
          ∑ t ∈ Finset.Icc 1 τ, (L * η / 2) * (‖hn t ω‖ ^ 2 / b t ^ 2) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        have hbt_pos : 0 < b t := adaGradNormB_pos hb0 hn t ω
        have hdrop : L * η / (2 * b t ^ 2) - 1 / (2 * b t) ≤ L * η / (2 * b t ^ 2) := by
          have : 0 ≤ 1 / (2 * b t) := by positivity
          linarith
        have hmul := mul_le_mul_of_nonneg_right hdrop (sq_nonneg ‖hn t ω‖)
        refine hmul.trans_eq ?_
        ring
      rw [← Finset.mul_sum] at h1
      have hlog := adagrad_sum_hn_sq_div_b_sq_le hb0 hn τ ω
      have hnn : 0 ≤ L * η / 2 := by positivity
      have h2 := mul_le_mul_of_nonneg_left hlog hnn
      linarith
    have hlog_mono : Real.log (b τ / b0) ≤ Real.log (L * η / b0) := by
      refine Real.log_le_log (div_pos (adaGradNormB_pos hb0 hn τ ω) hb0) ?_
      exact div_le_div_of_nonneg_right hbτ_le hb0.le
    have hmax : L * η * Real.log (b τ / b0) ≤ L * η * max 0 (Real.log (L * η / b0)) := by
      refine mul_le_mul_of_nonneg_left (hlog_mono.trans (le_max_right _ _)) (by positivity)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    have hnonpos : ∑ t ∈ Finset.Icc 1 T,
        (L * η / (2 * b t ^ 2) - 1 / (2 * b t)) * ‖hn t ω‖ ^ 2 ≤ 0 := by
      refine Finset.sum_nonpos fun t ht ↦ ?_
      have hbt_gt : L * η < b t := by
        by_contra hle
        push Not at hle
        have hmem : t ∈ s := Finset.mem_filter.mpr ⟨ht, hle⟩
        rw [hs] at hmem
        exact Finset.notMem_empty t hmem
      have hbt_pos : 0 < b t := adaGradNormB_pos hb0 hn t ω
      have hcoeff : L * η / (2 * b t ^ 2) - 1 / (2 * b t) ≤ 0 := by
        have h1 : L * η / (2 * b t ^ 2) ≤ 1 / (2 * b t) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        linarith
      exact mul_nonpos_of_nonpos_of_nonneg hcoeff (sq_nonneg _)
    have hrhs_nn : 0 ≤ L * η * max 0 (Real.log (L * η / b0)) :=
      mul_nonneg (by positivity) (le_max_left _ _)
    linarith

end DeterministicHelpers

/-! ### Repaired Lemmas (`lem:bound-on-eps-sq-by-bt`, `lem:bound-on-eps-sq-by-bt-sq`,
`lem:bound-on-bT`) -/

section RepairedLemmas

variable {Ω H : Type*} [m0 : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Combined high-probability event intersecting `adagrad_upperbound_on_error` and
`adagrad_sum_error_naive_bound` at confidence level `δ / 2`. -/
private lemma adagrad_error_pair_prob [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) (T : ℕ)
    {σ δ : ℝ} (hδ : 0 < δ) {g hn : ℕ → Ω → H}
    (hgm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hhnm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t))
    (hmean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - g t ω | ℱ t] =ᵐ[P] 0)
    (hsg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - g t ω‖) σ (ℱ t) P) :
    1 - δ ≤ P.real ({ω | ∀ t ≤ T,
      ∑ s ∈ Finset.Icc 1 t, ‖hn s ω - g s ω‖ ^ 2 ≤
        ∑ s ∈ Finset.Icc 1 t, ‖hn s ω‖ ^ 2 + 4 * σ ^ 2 * Real.log (2 / δ)} ∩
      {ω | ∑ t ∈ Finset.Icc 1 T, ‖hn t ω - g t ω‖ ^ 2 ≤
        σ ^ 2 * T + σ ^ 2 * Real.log (2 / δ)}) := by
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hlog_eq : 1 / (δ / 2) = 2 / δ := by field_simp [hδ.ne']
  have hξm : ∀ s ∈ Finset.Icc 1 T,
      StronglyMeasurable[m0] (fun ω ↦ ‖hn s ω - g s ω‖ ^ 2) := fun s hs ↦
    (((hhnm s hs).mono (ℱ.le (s + 1))).sub ((hgm s hs).mono (ℱ.le s))).norm.pow 2
  have hE1_meas : MeasurableSet {ω | ∀ t ≤ T,
      ∑ s ∈ Finset.Icc 1 t, ‖hn s ω - g s ω‖ ^ 2 ≤
        ∑ s ∈ Finset.Icc 1 t, ‖hn s ω‖ ^ 2 + 4 * σ ^ 2 * Real.log (2 / δ)} := by
    have heq : {ω | ∀ t ≤ T,
          ∑ s ∈ Finset.Icc 1 t, ‖hn s ω - g s ω‖ ^ 2 ≤
            ∑ s ∈ Finset.Icc 1 t, ‖hn s ω‖ ^ 2 + 4 * σ ^ 2 * Real.log (2 / δ)} =
        ⋂ t ∈ Finset.range (T + 1),
          {ω | ∑ s ∈ Finset.Icc 1 t, ‖hn s ω - g s ω‖ ^ 2 ≤
            ∑ s ∈ Finset.Icc 1 t, ‖hn s ω‖ ^ 2 + 4 * σ ^ 2 * Real.log (2 / δ)} := by
      ext ω; simp
    rw [heq]
    refine Finset.measurableSet_biInter _ fun t ht ↦ ?_
    have htT : t ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    have hm1 : StronglyMeasurable[m0]
        (fun ω ↦ ∑ s ∈ Finset.Icc 1 t, ‖hn s ω - g s ω‖ ^ 2) :=
      Finset.stronglyMeasurable_fun_sum _ fun s hs ↦
        hξm s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
          (Finset.mem_Icc.mp hs).2.trans htT⟩)
    have hm2 : StronglyMeasurable[m0]
        (fun ω ↦ ∑ s ∈ Finset.Icc 1 t, ‖hn s ω‖ ^ 2 + 4 * σ ^ 2 * Real.log (2 / δ)) :=
      (Finset.stronglyMeasurable_fun_sum _ fun s hs ↦
        ((hhnm s (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
          (Finset.mem_Icc.mp hs).2.trans htT⟩)).mono (ℱ.le (s + 1))).norm.pow 2).add
        stronglyMeasurable_const
    exact measurableSet_le hm1.measurable hm2.measurable
  have hE2_meas : MeasurableSet {ω | ∑ t ∈ Finset.Icc 1 T, ‖hn t ω - g t ω‖ ^ 2 ≤
      σ ^ 2 * T + σ ^ 2 * Real.log (2 / δ)} :=
    measurableSet_le (Finset.stronglyMeasurable_fun_sum _ hξm).measurable measurable_const
  have hE1_prob : 1 - δ / 2 ≤ P.real {ω | ∀ t ≤ T,
      ∑ s ∈ Finset.Icc 1 t, ‖hn s ω - g s ω‖ ^ 2 ≤
        ∑ s ∈ Finset.Icc 1 t, ‖hn s ω‖ ^ 2 + 4 * σ ^ 2 * Real.log (2 / δ)} := by
    simpa only [hlog_eq] using adagrad_upperbound_on_error ℱ T hδ2 hgm hhnm hmean hsg
  have hE2_prob : 1 - δ / 2 ≤ P.real {ω | ∑ t ∈ Finset.Icc 1 T, ‖hn t ω - g t ω‖ ^ 2 ≤
      σ ^ 2 * T + σ ^ 2 * Real.log (2 / δ)} := by
    simpa only [hlog_eq] using adagrad_sum_error_naive_bound ℱ T hδ2 hgm hhnm hsg
  have h := measureReal_inter_ge_of_measurableSet hE1_meas hE2_meas hE1_prob hE2_prob
  linarith

/-- **Repaired Lemma `lem:bound-on-eps-sq-by-bt`** (`adagrad-norm-nonconvex-analysis.tex:228-268`,
statement repair dropping the invalid `- b0` term): with probability at least `1 - δ`,
`∑_{t=1}^T ‖ξ_t‖ ^ 2 / b_t ≤ (8 / b0) * σ ^ 2 * log (2 / δ) + 4 * σ * √(T + log (2 / δ))`. -/
theorem adagrad_bound_on_eps_sq_by_bt [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) {T : ℕ}
    (hT : 1 ≤ T) {b0 σ δ : ℝ} (hb0 : 0 < b0) (hδ : 0 < δ) {g hn : ℕ → Ω → H}
    (hgm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hhnm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t))
    (hmean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - g t ω | ℱ t] =ᵐ[P] 0)
    (hsg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - g t ω‖) σ (ℱ t) P) :
    1 - δ ≤ P.real {ω |
      ∑ t ∈ Finset.Icc 1 T, ‖hn t ω - g t ω‖ ^ 2 / adaGradNormB b0 hn t ω ≤
        (8 / b0) * σ ^ 2 * Real.log (2 / δ) +
          4 * σ * Real.sqrt ((T : ℝ) + Real.log (2 / δ))} := by
  by_cases hδ1 : δ ≤ 1
  · have hσ : 0 < σ := (hsg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).pos
    have hlog_pos : 0 < Real.log (2 / δ) :=
      Real.log_pos ((one_lt_div hδ).mpr (by linarith))
    let C : ℝ := 4 * σ ^ 2 * Real.log (2 / δ)
    have hC_pos : 0 < C := by positivity
    have hinter := adagrad_error_pair_prob ℱ T hδ hgm hhnm hmean hsg
    refine hinter.trans (measureReal_mono fun ω ⟨hω1, hω2⟩ ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hω1 hω2 ⊢
    let a : ℕ → ℝ := fun t ↦ ‖hn t ω - g t ω‖ ^ 2
    let S : ℕ → ℝ := fun t ↦ ∑ s ∈ Finset.Icc 1 t, a s
    have hS0 : S 0 ≤ 2 * C := by
      dsimp [S]; simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty]
      linarith
    obtain ⟨τ, hτ_le, hSτ_le, hS_gt⟩ := exists_max_prefix_le T hS0
    rw [sum_Icc_split hτ_le]
    have hhead : ∑ t ∈ Finset.Icc 1 τ, a t / adaGradNormB b0 hn t ω ≤
        (8 / b0) * σ ^ 2 * Real.log (2 / δ) := by
      have h1 : ∑ t ∈ Finset.Icc 1 τ, a t / adaGradNormB b0 hn t ω ≤
          ∑ t ∈ Finset.Icc 1 τ, a t / b0 :=
        Finset.sum_le_sum fun t _ ↦
          div_le_div_of_nonneg_left (sq_nonneg _) hb0 (adaGradNormB_ge_b0 hb0.le hn t ω)
      rw [← Finset.sum_div] at h1
      have h2 : S τ / b0 ≤ (2 * C) / b0 := div_le_div_of_nonneg_right hSτ_le hb0.le
      have h3 : (2 * C) / b0 = (8 / b0) * σ ^ 2 * Real.log (2 / δ) := by
        dsimp [C]; ring
      linarith
    have htail : ∑ t ∈ Finset.Icc (τ + 1) T, a t / adaGradNormB b0 hn t ω ≤
        4 * σ * Real.sqrt ((T : ℝ) + Real.log (2 / δ)) := by
      have hpos_S : ∀ t ∈ Finset.Icc (τ + 1) T, 0 < S t := fun t ht ↦ by
        linarith [hS_gt t ht]
      have hterm : ∀ t ∈ Finset.Icc (τ + 1) T,
          a t / adaGradNormB b0 hn t ω ≤ 2 * (a t / Real.sqrt (S t)) := by
        intro t ht
        have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
        have hSt_gt : 2 * C < S t := hS_gt t ht
        have hSt_pos : 0 < S t := by linarith
        have hb_sq : S t / 2 ≤ adaGradNormB b0 hn t ω ^ 2 := by
          rw [adaGradNormB_sq]
          have h1 := hω1 t htT
          linarith [sq_nonneg b0]
        have hb_ge : Real.sqrt (S t) / 2 ≤ adaGradNormB b0 hn t ω := by
          have hrt_le : Real.sqrt (S t / 2) ≤ adaGradNormB b0 hn t ω := by
            rw [← Real.sqrt_sq (adaGradNormB_pos hb0 hn t ω).le]
            exact Real.sqrt_le_sqrt hb_sq
          have hhalf : Real.sqrt (S t) / 2 ≤ Real.sqrt (S t / 2) := by
            rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
            have hsq : Real.sqrt (S t) ≤ Real.sqrt (2 * S t) :=
              Real.sqrt_le_sqrt (by linarith)
            have h2 : 2 * Real.sqrt (S t / 2) = Real.sqrt (2 * S t) := by
              rw [show (2 : ℝ) * S t = 4 * (S t / 2) by ring,
                Real.sqrt_mul (by norm_num),
                show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
            linarith
          exact hhalf.trans hrt_le
        have hdiv := div_le_div_of_nonneg_left (sq_nonneg ‖hn t ω - g t ω‖)
          (div_pos (Real.sqrt_pos.mpr hSt_pos) (by norm_num)) hb_ge
        refine hdiv.trans_eq ?_
        dsimp only [a]
        field_simp [(Real.sqrt_pos.mpr hSt_pos).ne']
      have hsum1 := Finset.sum_le_sum hterm
      rw [← Finset.mul_sum] at hsum1
      have htel := sum_Icc_div_sqrt_partialSum_le hτ_le (fun _ ↦ sq_nonneg _) hpos_S
      have hST_sqrt : Real.sqrt (S T) ≤ σ * Real.sqrt ((T : ℝ) + Real.log (2 / δ)) := by
        have h1 : S T ≤ σ ^ 2 * ((T : ℝ) + Real.log (2 / δ)) := by
          dsimp [S, a]; linarith
        calc
          Real.sqrt (S T) ≤ Real.sqrt (σ ^ 2 * ((T : ℝ) + Real.log (2 / δ))) :=
            Real.sqrt_le_sqrt h1
          _ = σ * Real.sqrt ((T : ℝ) + Real.log (2 / δ)) := by
            rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
      linarith
    linarith
  · push Not at hδ1
    exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg

/-- **Repaired Lemma `lem:bound-on-eps-sq-by-bt-sq`**
(`adagrad-norm-nonconvex-analysis.tex:270-305`, statement repair restoring factor `8` and
scaling by `1 / (2 * b0 ^ 2)` inside the logarithm): with probability at least `1 - δ`,
`∑_{t=1}^T ‖ξ_t‖ ^ 2 / b_t ^ 2 ≤ (8 σ^2 / b0^2) log (2 / δ) +
2 log (1 + (σ^2 T + σ^2 log (2 / δ)) / (2 b0^2))`. -/
theorem adagrad_bound_on_eps_sq_by_bt_sq [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) {T : ℕ}
    (hT : 1 ≤ T) {b0 σ δ : ℝ} (hb0 : 0 < b0) (hδ : 0 < δ) {g hn : ℕ → Ω → H}
    (hgm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (g t))
    (hhnm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t))
    (hmean : ∀ t ∈ Finset.Icc 1 T, P[fun ω ↦ hn t ω - g t ω | ℱ t] =ᵐ[P] 0)
    (hsg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - g t ω‖) σ (ℱ t) P) :
    1 - δ ≤ P.real {ω |
      ∑ t ∈ Finset.Icc 1 T, ‖hn t ω - g t ω‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2 ≤
        (8 * σ ^ 2 / b0 ^ 2) * Real.log (2 / δ) +
          2 * Real.log (1 + (σ ^ 2 * T + σ ^ 2 * Real.log (2 / δ)) / (2 * b0 ^ 2))} := by
  by_cases hδ1 : δ ≤ 1
  · have hσ : 0 < σ := (hsg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).pos
    have hlog_pos : 0 < Real.log (2 / δ) :=
      Real.log_pos ((one_lt_div hδ).mpr (by linarith))
    let C : ℝ := 4 * σ ^ 2 * Real.log (2 / δ)
    have hC_pos : 0 < C := by positivity
    have hinter := adagrad_error_pair_prob ℱ T hδ hgm hhnm hmean hsg
    refine hinter.trans (measureReal_mono fun ω ⟨hω1, hω2⟩ ↦ ?_)
    simp only [Set.mem_ofPred_eq] at hω1 hω2 ⊢
    let a : ℕ → ℝ := fun t ↦ ‖hn t ω - g t ω‖ ^ 2
    let S : ℕ → ℝ := fun t ↦ ∑ s ∈ Finset.Icc 1 t, a s
    have hS0 : S 0 ≤ 2 * C := by
      dsimp [S]; simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.sum_empty]
      linarith
    obtain ⟨τ, hτ_le, hSτ_le, hS_gt⟩ := exists_max_prefix_le T hS0
    rw [sum_Icc_split hτ_le]
    have hhead : ∑ t ∈ Finset.Icc 1 τ, a t / adaGradNormB b0 hn t ω ^ 2 ≤
        (8 * σ ^ 2 / b0 ^ 2) * Real.log (2 / δ) := by
      have h1 : ∑ t ∈ Finset.Icc 1 τ, a t / adaGradNormB b0 hn t ω ^ 2 ≤
          ∑ t ∈ Finset.Icc 1 τ, a t / b0 ^ 2 := by
        refine Finset.sum_le_sum fun t _ ↦
          div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hb0) ?_
        have hge := adaGradNormB_ge_b0 hb0.le hn t ω
        nlinarith
      rw [← Finset.sum_div] at h1
      have h2 : S τ / b0 ^ 2 ≤ (2 * C) / b0 ^ 2 :=
        div_le_div_of_nonneg_right hSτ_le (sq_nonneg b0)
      have h3 : (2 * C) / b0 ^ 2 = (8 * σ ^ 2 / b0 ^ 2) * Real.log (2 / δ) := by
        dsimp [C]; ring
      linarith
    have htail : ∑ t ∈ Finset.Icc (τ + 1) T, a t / adaGradNormB b0 hn t ω ^ 2 ≤
        2 * Real.log (1 + (σ ^ 2 * T + σ ^ 2 * Real.log (2 / δ)) / (2 * b0 ^ 2)) := by
      have hterm : ∀ t ∈ Finset.Icc (τ + 1) T,
          a t / adaGradNormB b0 hn t ω ^ 2 ≤ 2 * (a t / (2 * b0 ^ 2 + S t)) := by
        intro t ht
        have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
        have hSt_gt : 2 * C < S t := hS_gt t ht
        have hden_ge : (2 * b0 ^ 2 + S t) / 2 ≤ adaGradNormB b0 hn t ω ^ 2 := by
          rw [adaGradNormB_sq]
          have h1 := hω1 t htT
          linarith
        have hden_pos : 0 < (2 * b0 ^ 2 + S t) / 2 := by
          have hS_nn : 0 ≤ S t := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          positivity
        have hdiv := div_le_div_of_nonneg_left (sq_nonneg ‖hn t ω - g t ω‖) hden_pos hden_ge
        refine hdiv.trans_eq ?_
        dsimp only [a]
        rw [div_div_eq_mul_div, mul_comm (‖hn t ω - g t ω‖ ^ 2), mul_div_assoc]
      have hsum1 : ∑ t ∈ Finset.Icc (τ + 1) T, a t / adaGradNormB b0 hn t ω ^ 2 ≤
          2 * ∑ t ∈ Finset.Icc 1 T, a t / (2 * b0 ^ 2 + S t) := by
        have h1 := Finset.sum_le_sum hterm
        rw [← Finset.mul_sum] at h1
        have hsub : Finset.Icc (τ + 1) T ⊆ Finset.Icc 1 T := by
          intro i hi; simp only [Finset.mem_Icc] at hi ⊢; omega
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun t ↦ a t / (2 * b0 ^ 2 + S t))
          hsub (fun t _ _ ↦ by
            have hS_nn : 0 ≤ S t := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            have ha_nn : 0 ≤ a t := sq_nonneg _
            positivity)
        linarith
      let aseq : ℕ → ℝ := fun i ↦ a (i + 1)
      have hS_eq : ∀ n : ℕ, S n = ∑ j ∈ Finset.range n, aseq j := by
        intro n
        induction n with
        | zero => simp [S]
        | succ k ih =>
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          dsimp only [S] at ih ⊢
          rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih]
          dsimp [aseq]; ring
      have hshift : ∀ N : ℕ, ∑ t ∈ Finset.Icc 1 N, a t / (2 * b0 ^ 2 + S t) =
          ∑ i ∈ Finset.range N,
            aseq i / (2 * b0 ^ 2 + ∑ j ∈ Finset.range (i + 1), aseq j) := by
        intro N
        induction N with
        | zero => simp
        | succ k ih =>
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, hS_eq (k + 1)]
          dsimp [aseq]; ring
      have hlog := Optimization.sum_range_div_add_partialSum_le_log (c := 2 * b0 ^ 2) (a := aseq)
        (by positivity) (fun _ ↦ sq_nonneg _) T
      rw [← hS_eq T] at hlog
      have hlog_mono : Real.log (1 + S T / (2 * b0 ^ 2)) ≤
          Real.log (1 + (σ ^ 2 * T + σ ^ 2 * Real.log (2 / δ)) / (2 * b0 ^ 2)) := by
        have hS_nn : 0 ≤ S T := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        refine Real.log_le_log (by positivity) ?_
        gcongr
      rw [hshift T] at hsum1
      linarith
    linarith
  · push Not at hδ1
    exact (by linarith : 1 - δ ≤ 0).trans measureReal_nonneg

/-- **Repaired Lemma `lem:bound-on-bT`** (`adagrad-norm-nonconvex-analysis.tex:76-117`,
statement repair removing the spurious `1 / η ^ 2` scaling on noise terms and clamping
`log (L η / b0)` at `0`): with probability at least `1 - δ`,
`b_T ≤ b0 + 4 Δ_1 / η + (32 / b0) σ ^ 2 log (2 / δ) + 16 σ √(T + log (2 / δ)) +
4 L η max 0 (log (L η / b0))`. -/
theorem adagrad_bound_on_bT [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) {T : ℕ}
    (hT : 1 ≤ T) {b0 η L σ fStar δ : ℝ} (hb0 : 0 < b0) (hη : 0 < η) (hL_pos : 0 < L)
    (hδ : 0 < δ) {f : H → ℝ} {gradf : H → H} {x hn : ℕ → Ω → H}
    (hf' : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hL : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    (hfStar : ∀ z, fStar ≤ f z)
    (hx1 : StronglyMeasurable[ℱ 1] (x 1))
    (hhnm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t))
    (hstep : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      x (t + 1) ω = x t ω - (η / adaGradNormB b0 hn t ω) • hn t ω)
    (hmean : ∀ t ∈ Finset.Icc 1 T,
      P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hsg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P) :
    1 - δ ≤ P.real {ω |
      adaGradNormB b0 hn T ω ≤
        b0 + 4 * (f (x 1 ω) - fStar) / η +
          (32 / b0) * σ ^ 2 * Real.log (2 / δ) +
          16 * σ * Real.sqrt ((T : ℝ) + Real.log (2 / δ)) +
          4 * L * η * max 0 (Real.log (L * η / b0))} := by
  let K : NNReal := ⟨L, hL_pos.le⟩
  have hcont_g : Continuous gradf :=
    (LipschitzWith.of_dist_le_mul (K := K) fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hL u v).continuous
  have hxm := stronglyMeasurable_adagrad_iter ℱ T hx1 hhnm hstep
  have hgm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (fun ω ↦ gradf (x t ω)) :=
    fun t ht ↦ hcont_g.comp_stronglyMeasurable (hxm t (by rw [Finset.mem_Icc] at ht ⊢; omega))
  have heps := adagrad_bound_on_eps_sq_by_bt ℱ hT hb0 hδ hgm hhnm hmean hsg
  refine heps.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  let b : ℕ → ℝ := fun t ↦ adaGradNormB b0 hn t ω
  have hstep_ineq : ∀ t ∈ Finset.Icc 1 T,
      f (x (t + 1) ω) - f (x t ω) ≤
        (η / b t) * ‖hn t ω - gradf (x t ω)‖ ^ 2 +
          η * ((L * η / (2 * b t ^ 2) - 1 / (2 * b t)) * ‖hn t ω‖ ^ 2) -
          (η / 4) * (‖hn t ω‖ ^ 2 / b t) := by
    intro t ht
    have hbt_pos : 0 < b t := adaGradNormB_pos hb0 hn t ω
    have hsmooth := sgd_smooth_quad_bound hf' hL (x t ω) (x (t + 1) ω)
    have hdiff : x (t + 1) ω - x t ω = -((η / b t) • hn t ω) := by
      rw [hstep t ht ω]; abel
    have hgrad_eq : gradf (x t ω) = hn t ω - (hn t ω - gradf (x t ω)) := by abel
    have hinner : ⟪gradf (x t ω), x (t + 1) ω - x t ω⟫_ℝ =
        -(η / b t) * ‖hn t ω‖ ^ 2 + (η / b t) * ⟪hn t ω - gradf (x t ω), hn t ω⟫_ℝ := by
      rw [hdiff, inner_neg_right, inner_smul_right]
      conv_lhs => rw [hgrad_eq]
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    have hnorm : ‖x (t + 1) ω - x t ω‖ ^ 2 = (η / b t) ^ 2 * ‖hn t ω‖ ^ 2 := by
      rw [hdiff, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hcs : ⟪hn t ω - gradf (x t ω), hn t ω⟫_ℝ ≤
        ‖hn t ω - gradf (x t ω)‖ ^ 2 + (1 / 4 : ℝ) * ‖hn t ω‖ ^ 2 := by
      have h1 : ⟪hn t ω - gradf (x t ω), hn t ω⟫_ℝ ≤
          ‖hn t ω - gradf (x t ω)‖ * ‖hn t ω‖ := real_inner_le_norm _ _
      nlinarith [sq_nonneg (‖hn t ω - gradf (x t ω)‖ - ‖hn t ω‖ / 2)]
    have hmul_cs := mul_le_mul_of_nonneg_left hcs (div_nonneg hη.le hbt_pos.le)
    rw [hinner, hnorm] at hsmooth
    have halg : L / 2 * ((η / b t) ^ 2 * ‖hn t ω‖ ^ 2) - (η / b t) * ‖hn t ω‖ ^ 2 +
          (η / b t) * (‖hn t ω - gradf (x t ω)‖ ^ 2 + 1 / 4 * ‖hn t ω‖ ^ 2) =
        (η / b t) * ‖hn t ω - gradf (x t ω)‖ ^ 2 +
          η * ((L * η / (2 * b t ^ 2) - 1 / (2 * b t)) * ‖hn t ω‖ ^ 2) -
          (η / 4) * (‖hn t ω‖ ^ 2 / b t) := by
      ring
    linarith
  have hsum := Finset.sum_le_sum hstep_ineq
  have htelesc : ∀ N : ℕ, 1 ≤ N →
      ∑ t ∈ Finset.Icc 1 N, (f (x (t + 1) ω) - f (x t ω)) = f (x (N + 1) ω) - f (x 1 ω) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      ring
  rw [htelesc T hT] at hsum
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  have hmix := adagrad_mixed_stepsize_sum_le hb0 hη hL_pos hn T ω
  have hmix_mul := mul_le_mul_of_nonneg_left hmix hη.le
  have hgap : f (x 1 ω) - f (x (T + 1) ω) ≤ f (x 1 ω) - fStar := by
    linarith [hfStar (x (T + 1) ω)]
  have heps_fac : ∑ t ∈ Finset.Icc 1 T, (η / b t) * ‖hn t ω - gradf (x t ω)‖ ^ 2 =
      η * ∑ t ∈ Finset.Icc 1 T, ‖hn t ω - gradf (x t ω)‖ ^ 2 / b t := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring
  rw [heps_fac] at hsum
  have hquarter : (η / 4) * ∑ t ∈ Finset.Icc 1 T, ‖hn t ω‖ ^ 2 / b t ≤
      (f (x 1 ω) - fStar) +
        η * ∑ t ∈ Finset.Icc 1 T, ‖hn t ω - gradf (x t ω)‖ ^ 2 / b t +
        η * (L * η * max 0 (Real.log (L * η / b0))) := by
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hquarter (div_nonneg (by norm_num : (0 : ℝ) ≤ 4) hη.le)
  have hl : 4 / η * ((η / 4) * ∑ t ∈ Finset.Icc 1 T, ‖hn t ω‖ ^ 2 / b t) =
      ∑ t ∈ Finset.Icc 1 T, ‖hn t ω‖ ^ 2 / b t := by field_simp [hη.ne']
  have hr : 4 / η * ((f (x 1 ω) - fStar) +
        η * ∑ t ∈ Finset.Icc 1 T, ‖hn t ω - gradf (x t ω)‖ ^ 2 / b t +
        η * (L * η * max 0 (Real.log (L * η / b0)))) =
      4 * (f (x 1 ω) - fStar) / η +
        4 * ∑ t ∈ Finset.Icc 1 T, ‖hn t ω - gradf (x t ω)‖ ^ 2 / b t +
        4 * L * η * max 0 (Real.log (L * η / b0)) := by
    field_simp [hη.ne']
  have hmul4 : 4 * ((8 / b0) * σ ^ 2 * Real.log (2 / δ) +
        4 * σ * Real.sqrt ((T : ℝ) + Real.log (2 / δ))) =
      (32 / b0) * σ ^ 2 * Real.log (2 / δ) +
        16 * σ * Real.sqrt ((T : ℝ) + Real.log (2 / δ)) := by
    ring
  have hbT_ge := adagrad_sum_hn_sq_div_b_ge hb0 hn T ω
  dsimp only [b] at hdiv hl hr
  linarith

end RepairedLemmas

/-! ### Concrete Rademacher Counterexamples to the Three Literal Paper Lemmas -/

section Counterexamples

/-- Recursive AdaGrad-Norm iterate sequence on `H = ℝ` for the identically-zero objective `f ≡ 0`
with Rademacher stochastic gradients `hn t = rademacherNoise T σ t`. -/
private noncomputable def rademacherZeroAdaGradIter (T : ℕ) (b0 η σ : ℝ) :
    ℕ → (Fin T → Bool) → ℝ
  | 0, _ => 0
  | 1, _ => 0
  | t + 1, ω =>
      rademacherZeroAdaGradIter T b0 η σ t ω -
        (η / adaGradNormB b0 (rademacherNoise T σ) t ω) * rademacherNoise T σ t ω

private lemma rademacherZeroAdaGradIter_one (T : ℕ) (b0 η σ : ℝ) (ω : Fin T → Bool) :
    rademacherZeroAdaGradIter T b0 η σ 1 ω = 0 := rfl

private lemma rademacherZeroAdaGradIter_succ (T : ℕ) (b0 η σ : ℝ) {t : ℕ} (ht : 1 ≤ t)
    (ω : Fin T → Bool) :
    rademacherZeroAdaGradIter T b0 η σ (t + 1) ω =
      rademacherZeroAdaGradIter T b0 η σ t ω -
        (η / adaGradNormB b0 (rademacherNoise T σ) t ω) • rademacherNoise T σ t ω := by
  cases t with
  | zero => omega
  | succ k => rfl

/-- Exact value of `adaGradNormB b0 (rademacherNoise T σ) t ω ^ 2` for `t ≤ T`:
`b0 ^ 2 + t * σ ^ 2`. -/
private lemma adaGradNormB_rademacherNoise_sq (T : ℕ) (b0 σ : ℝ) {t : ℕ} (ht : t ≤ T)
    (ω : Fin T → Bool) :
    adaGradNormB b0 (rademacherNoise T σ) t ω ^ 2 = b0 ^ 2 + (t : ℝ) * σ ^ 2 := by
  rw [adaGradNormB_sq]
  have hterm : ∀ s ∈ Finset.Icc 1 t, ‖rademacherNoise T σ s ω‖ ^ 2 = σ ^ 2 := by
    intro s hs
    rw [Real.norm_eq_abs, sq_abs]
    exact rademacherNoise_sq (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hs).1,
      (Finset.mem_Icc.mp hs).2.trans ht⟩) ω
  rw [Finset.sum_congr rfl hterm]
  simp [Nat.card_Icc]

/-- Bundled verification that `H = ℝ`, `f ≡ 0`, `gradf ≡ 0`, `fStar = 0`, `x₁ = 0`, and
`hn = rademacherNoise T σ` satisfy ALL standing and local AdaGrad-Norm hypotheses for any
`0 < b0`, `0 < η`, `0 < L`, `0 < σ`. -/
private lemma rademacherZeroSetup_valid (T : ℕ) {b0 η L σ : ℝ} (hL : 0 < L) (hσ : 0 < σ) :
    let f : ℝ → ℝ := fun _ ↦ 0
    let gradf : ℝ → ℝ := fun _ ↦ 0
    let x := rademacherZeroAdaGradIter T b0 η σ
    let hn := rademacherNoise T σ
    (∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z) ∧
    (∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖) ∧
    (∀ z, (0 : ℝ) ≤ f z) ∧
    (∀ ω, x 1 ω = 0) ∧
    (∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[rademacherFiltration T (t + 1)] (hn t)) ∧
    (∀ t ∈ Finset.Icc 1 T, ∀ ω,
      x (t + 1) ω = x t ω - (η / adaGradNormB b0 hn t ω) • hn t ω) ∧
    (∀ t ∈ Finset.Icc 1 T,
      (rademacherProdMeasure T)[fun ω ↦ hn t ω - gradf (x t ω) |
        rademacherFiltration T t] =ᵐ[rademacherProdMeasure T] 0) ∧
    (∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ
        (rademacherFiltration T t) (rademacherProdMeasure T)) := by
  refine ⟨fun z ↦ ?_, fun u v ↦ ?_, fun _ ↦ le_rfl,
    rademacherZeroAdaGradIter_one T b0 η σ,
    fun t ht ↦ stronglyMeasurable_rademacherNoise T σ ht,
    fun t ht ω ↦ rademacherZeroAdaGradIter_succ T b0 η σ (Finset.mem_Icc.mp ht).1 ω,
    fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · convert hasFDerivAt_const (0 : ℝ) z
    ext; simp
  · simp only [sub_self, norm_zero]
    positivity
  · simpa only [sub_zero] using (isCondSubgaussian_rademacherNoise hσ ht).2
  · have h := (isCondSubgaussian_rademacherNoise hσ ht).1
    simpa only [sub_zero, isCondSubgaussian_iff, Real.norm_eq_abs, sq_abs] using h

/-- **Counterexample to literal `lem:bound-on-eps-sq-by-bt`**
(`adagrad-norm-nonconvex-analysis.tex:233`): on `rademacherProdMeasure 1` with `H = ℝ`, `f ≡ 0`,
`L = 1`, `η = 1`, `b0 = 100`, `σ = 1`, `T = 1`, `δ = 1 / 2`, all standing and local hypotheses
hold, yet the literal event with `- b0` has probability `0 < 1 - δ = 1 / 2`. -/
theorem adagrad_bound_on_eps_sq_by_bt_literal_false :
    ∃ (x hn : ℕ → (Fin 1 → Bool) → ℝ),
      (∀ z : ℝ, HasFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (innerSL ℝ (0 : ℝ)) z) ∧
      (∀ u v : ℝ, ‖(0 : ℝ) - 0‖ ≤ (1 : ℝ) * ‖u - v‖) ∧
      (∀ _z : ℝ, (0 : ℝ) ≤ 0) ∧
      (∀ ω, x 1 ω = 0) ∧
      (∀ t ∈ Finset.Icc 1 1, StronglyMeasurable[rademacherFiltration 1 (t + 1)] (hn t)) ∧
      (∀ t ∈ Finset.Icc 1 1, ∀ ω,
        x (t + 1) ω = x t ω - (1 / adaGradNormB 100 hn t ω) • hn t ω) ∧
      (∀ t ∈ Finset.Icc 1 1,
        (rademacherProdMeasure 1)[fun ω ↦ hn t ω - 0 |
          rademacherFiltration 1 t] =ᵐ[rademacherProdMeasure 1] 0) ∧
      (∀ t ∈ Finset.Icc 1 1,
        IsCondSubgaussian (fun ω ↦ ‖hn t ω - 0‖) 1
          (rademacherFiltration 1 t) (rademacherProdMeasure 1)) ∧
      (rademacherProdMeasure 1).real {ω |
        ∑ t ∈ Finset.Icc 1 1, ‖hn t ω - 0‖ ^ 2 / adaGradNormB 100 hn t ω ≤
          (8 / 100) * (1 : ℝ) ^ 2 * Real.log (2 / (1 / 2)) - 100 +
            4 * 1 * Real.sqrt ((1 : ℝ) + Real.log (2 / (1 / 2)))} < 1 - 1 / 2 := by
  obtain ⟨hf', hL_lip, hfStar, hx1, hhnm, hstep, hmean, hsg⟩ :=
    rademacherZeroSetup_valid 1 (b0 := 100) (η := 1) (L := 1) (σ := 1) (by norm_num) (by norm_num)
  refine ⟨rademacherZeroAdaGradIter 1 100 1 1, rademacherNoise 1 1,
    hf', hL_lip, hfStar, hx1, hhnm, hstep, hmean, hsg, ?_⟩
  have hempty : {ω : Fin 1 → Bool |
      ∑ t ∈ Finset.Icc 1 1,
          ‖rademacherNoise 1 1 t ω - 0‖ ^ 2 / adaGradNormB 100 (rademacherNoise 1 1) t ω ≤
        (8 / 100) * (1 : ℝ) ^ 2 * Real.log (2 / (1 / 2)) - 100 +
          4 * 1 * Real.sqrt ((1 : ℝ) + Real.log (2 / (1 / 2)))} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hlhs_nn : 0 ≤ ∑ t ∈ Finset.Icc 1 1,
        ‖rademacherNoise 1 1 t ω - 0‖ ^ 2 / adaGradNormB 100 (rademacherNoise 1 1) t ω :=
      Finset.sum_nonneg fun t _ ↦
        div_nonneg (sq_nonneg _) (adaGradNormB_pos (by norm_num : (0 : ℝ) < 100) _ t ω).le
    have hlog4 : Real.log (2 / (1 / 2 : ℝ)) < 2 := by
      have h1 : (2 : ℝ) / (1 / 2 : ℝ) = 2 ^ 2 := by norm_num
      rw [h1, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have hsqrt_le : Real.sqrt ((1 : ℝ) + Real.log (2 / (1 / 2 : ℝ))) ≤ 2 := by
      conv_rhs =>
        rw [show (2 : ℝ) = Real.sqrt 4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    linarith
  rw [hempty, measureReal_empty]
  norm_num

/-- **Counterexample to literal `lem:bound-on-eps-sq-by-bt-sq`**
(`adagrad-norm-nonconvex-analysis.tex:276`): on `rademacherProdMeasure 1022` with `H = ℝ`,
`f ≡ 0`, `L = 1`, `η = 1`, `b0 = 10⁻⁴`, `σ = 10⁻⁴`, `T = 1022`, `δ = 1 / 2`, all standing and
local hypotheses hold, yet the literal event has probability `0 < 1 - δ = 1 / 2`. -/
theorem adagrad_bound_on_eps_sq_by_bt_sq_literal_false :
    ∃ (x hn : ℕ → (Fin 1022 → Bool) → ℝ),
      (∀ z : ℝ, HasFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (innerSL ℝ (0 : ℝ)) z) ∧
      (∀ u v : ℝ, ‖(0 : ℝ) - 0‖ ≤ (1 : ℝ) * ‖u - v‖) ∧
      (∀ _z : ℝ, (0 : ℝ) ≤ 0) ∧
      (∀ ω, x 1 ω = 0) ∧
      (∀ t ∈ Finset.Icc 1 1022,
        StronglyMeasurable[rademacherFiltration 1022 (t + 1)] (hn t)) ∧
      (∀ t ∈ Finset.Icc 1 1022, ∀ ω,
        x (t + 1) ω = x t ω - (1 / adaGradNormB (1 / 10000) hn t ω) • hn t ω) ∧
      (∀ t ∈ Finset.Icc 1 1022,
        (rademacherProdMeasure 1022)[fun ω ↦ hn t ω - 0 |
          rademacherFiltration 1022 t] =ᵐ[rademacherProdMeasure 1022] 0) ∧
      (∀ t ∈ Finset.Icc 1 1022,
        IsCondSubgaussian (fun ω ↦ ‖hn t ω - 0‖) (1 / 10000)
          (rademacherFiltration 1022 t) (rademacherProdMeasure 1022)) ∧
      (rademacherProdMeasure 1022).real {ω |
        ∑ t ∈ Finset.Icc 1 1022, ‖hn t ω - 0‖ ^ 2 / adaGradNormB (1 / 10000) hn t ω ^ 2 ≤
          (4 * (1 / 10000 : ℝ) ^ 2 / (1 / 10000) ^ 2) * Real.log (2 / (1 / 2)) +
            2 * Real.log (1 + (1 / 10000 : ℝ) ^ 2 * 1022 +
              (1 / 10000 : ℝ) ^ 2 * Real.log (2 / (1 / 2)))} < 1 - 1 / 2 := by
  obtain ⟨hf', hL_lip, hfStar, hx1, hhnm, hstep, hmean, hsg⟩ :=
    rademacherZeroSetup_valid 1022 (b0 := 1 / 10000) (η := 1) (L := 1) (σ := 1 / 10000)
      (by norm_num) (by norm_num)
  refine ⟨rademacherZeroAdaGradIter 1022 (1 / 10000) 1 (1 / 10000),
    rademacherNoise 1022 (1 / 10000), hf', hL_lip, hfStar, hx1, hhnm, hstep, hmean, hsg, ?_⟩
  have hempty : {ω : Fin 1022 → Bool |
      ∑ t ∈ Finset.Icc 1 1022,
          ‖rademacherNoise 1022 (1 / 10000) t ω - 0‖ ^ 2 /
            adaGradNormB (1 / 10000) (rademacherNoise 1022 (1 / 10000)) t ω ^ 2 ≤
        (4 * (1 / 10000 : ℝ) ^ 2 / (1 / 10000) ^ 2) * Real.log (2 / (1 / 2)) +
          2 * Real.log (1 + (1 / 10000 : ℝ) ^ 2 * 1022 +
            (1 / 10000 : ℝ) ^ 2 * Real.log (2 / (1 / 2)))} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    -- LHS = ∑_{t=1}^{1022} 1 / (t + 1) ≥ log(1024 / 2) = 9 * log 2
    have hlhs_eq : ∑ t ∈ Finset.Icc (1 : ℕ) 1022,
        ‖rademacherNoise 1022 (1 / 10000) t ω - 0‖ ^ 2 /
          adaGradNormB (1 / 10000) (rademacherNoise 1022 (1 / 10000)) t ω ^ 2 =
        ∑ t ∈ Finset.Icc (1 : ℕ) 1022, (1 : ℝ) / ((t : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have htT : t ≤ 1022 := (Finset.mem_Icc.mp ht).2
      rw [adaGradNormB_rademacherNoise_sq 1022 (1 / 10000) (1 / 10000) htT ω,
        sub_zero, Real.norm_eq_abs, sq_abs, rademacherNoise_sq ht ω]
      have ht_pos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
      field_simp [ht_pos.ne']
      ring
    have hlhs_ge : 9 * Real.log 2 ≤ ∑ t ∈ Finset.Icc (1 : ℕ) 1022, (1 : ℝ) / ((t : ℝ) + 1) := by
      have hterm : ∀ t ∈ Finset.Icc (1 : ℕ) 1022,
          Real.log ((t : ℝ) + 2) - Real.log ((t : ℝ) + 1) ≤ (1 : ℝ) / ((t : ℝ) + 1) := by
        intro t _
        have hpos1 : (0 : ℝ) < (t : ℝ) + 1 := by positivity
        have hpos2 : (0 : ℝ) < (t : ℝ) + 2 := by positivity
        rw [← Real.log_div hpos2.ne' hpos1.ne']
        refine (Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)).trans_eq ?_
        field_simp [hpos1.ne']
        ring
      have hsum := Finset.sum_le_sum hterm
      have htel : ∀ N : ℕ,
          ∑ t ∈ Finset.Icc 1 N, (Real.log ((t : ℝ) + 2) - Real.log ((t : ℝ) + 1)) =
            Real.log ((N : ℝ) + 2) - Real.log 2 := by
        intro N
        induction N with
        | zero => simp
        | succ k ih =>
          have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
            ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih, Nat.cast_succ,
            show ((k : ℝ) + 1) + 1 = (k : ℝ) + 2 by ring]
          ring
      rw [htel 1022] at hsum
      have h9 : Real.log (((1022 : ℕ) : ℝ) + 2) - Real.log 2 = 9 * Real.log 2 := by
        rw [← Real.log_div (by norm_num : (((1022 : ℕ) : ℝ) + 2) ≠ 0) (by norm_num : (2 : ℝ) ≠ 0)]
        have hpow : (((1022 : ℕ) : ℝ) + 2) / 2 = (2 : ℝ) ^ 9 := by norm_num
        rw [hpow, Real.log_pow]
        norm_num
      exact h9.symm.trans_le hsum
    have hlog_2d : Real.log (2 / (1 / 2 : ℝ)) = 2 * Real.log 2 := by
      have h1 : (2 : ℝ) / (1 / 2 : ℝ) = 2 ^ 2 := by norm_num
      rw [h1, Real.log_pow]; norm_num
    have hterm1 : (4 * (1 / 10000 : ℝ) ^ 2 / (1 / 10000) ^ 2) * Real.log (2 / (1 / 2)) =
        8 * Real.log 2 := by
      rw [hlog_2d]; ring
    have hterm2 : 2 * Real.log (1 + (1 / 10000 : ℝ) ^ 2 * 1022 +
        (1 / 10000 : ℝ) ^ 2 * Real.log (2 / (1 / 2))) < Real.log 2 := by
      have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have harg_pos : 0 < 1 + (1 / 10000 : ℝ) ^ 2 * 1022 +
          (1 / 10000 : ℝ) ^ 2 * Real.log (2 / (1 / 2)) := by
        rw [hlog_2d]; positivity
      have hlog_le := Real.log_le_sub_one_of_pos harg_pos
      have hlog2_lt : Real.log (2 / (1 / 2 : ℝ)) < 2 := by
        rw [hlog_2d]; linarith [Real.log_two_lt_d9]
      linarith [Real.log_two_gt_d9]
    rw [hlhs_eq, hterm1]
    linarith
  rw [hempty, measureReal_empty]
  norm_num

/-- **Counterexample to literal `lem:bound-on-bT`** (`adagrad-norm-nonconvex-analysis.tex:81`):
on `rademacherProdMeasure 10000` with `H = ℝ`, `f ≡ 0`, `L = 1 / 10`, `η = 10`, `b0 = 1`, `σ = 1`,
`T = 10000`, `δ = 1 / 2`, all standing and local hypotheses hold, yet the literal event with
`1 / η ^ 2`-scaled noise terms has probability `0 < 1 - δ = 1 / 2`. -/
theorem adagrad_bound_on_bT_literal_false :
    ∃ (x hn : ℕ → (Fin 10000 → Bool) → ℝ),
      (∀ z : ℝ, HasFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (innerSL ℝ (0 : ℝ)) z) ∧
      (∀ u v : ℝ, ‖(0 : ℝ) - 0‖ ≤ (1 / 10 : ℝ) * ‖u - v‖) ∧
      (∀ _z : ℝ, (0 : ℝ) ≤ 0) ∧
      (∀ ω, x 1 ω = 0) ∧
      (∀ t ∈ Finset.Icc 1 10000,
        StronglyMeasurable[rademacherFiltration 10000 (t + 1)] (hn t)) ∧
      (∀ t ∈ Finset.Icc 1 10000, ∀ ω,
        x (t + 1) ω = x t ω - (10 / adaGradNormB 1 hn t ω) • hn t ω) ∧
      (∀ t ∈ Finset.Icc 1 10000,
        (rademacherProdMeasure 10000)[fun ω ↦ hn t ω - 0 |
          rademacherFiltration 10000 t] =ᵐ[rademacherProdMeasure 10000] 0) ∧
      (∀ t ∈ Finset.Icc 1 10000,
        IsCondSubgaussian (fun ω ↦ ‖hn t ω - 0‖) 1
          (rademacherFiltration 10000 t) (rademacherProdMeasure 10000)) ∧
      (rademacherProdMeasure 10000).real {ω |
        adaGradNormB 1 hn 10000 ω ≤
          4 * 1 + 4 * ((0 : ℝ) - 0) / 10 +
            (32 / ((10 : ℝ) ^ 2 * 1)) * (1 : ℝ) ^ 2 * Real.log (2 / (1 / 2)) +
            (16 * 1 / (10 : ℝ) ^ 2) * Real.sqrt ((10000 : ℝ) + Real.log (2 / (1 / 2))) +
            4 * (1 / 10) * 10 * Real.log ((1 / 10) * 10 / 1)} < 1 - 1 / 2 := by
  obtain ⟨hf', hL_lip, hfStar, hx1, hhnm, hstep, hmean, hsg⟩ :=
    rademacherZeroSetup_valid 10000 (b0 := 1) (η := 10) (L := 1 / 10) (σ := 1)
      (by norm_num) (by norm_num)
  refine ⟨rademacherZeroAdaGradIter 10000 1 10 1, rademacherNoise 10000 1,
    hf', hL_lip, hfStar, hx1, hhnm, hstep, hmean, hsg, ?_⟩
  have hempty : {ω : Fin 10000 → Bool |
      adaGradNormB 1 (rademacherNoise 10000 1) 10000 ω ≤
        4 * 1 + 4 * ((0 : ℝ) - 0) / 10 +
          (32 / ((10 : ℝ) ^ 2 * 1)) * (1 : ℝ) ^ 2 * Real.log (2 / (1 / 2)) +
          (16 * 1 / (10 : ℝ) ^ 2) * Real.sqrt ((10000 : ℝ) + Real.log (2 / (1 / 2))) +
          4 * (1 / 10) * 10 * Real.log ((1 / 10) * 10 / 1)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    have hbT_gt : (100 : ℝ) < adaGradNormB 1 (rademacherNoise 10000 1) 10000 ω := by
      have hsq := adaGradNormB_rademacherNoise_sq 10000 1 1 le_rfl ω
      have hpos : 0 < adaGradNormB 1 (rademacherNoise 10000 1) 10000 ω :=
        adaGradNormB_pos (by norm_num : (0 : ℝ) < 1) _ 10000 ω
      norm_num at hsq
      nlinarith
    have hlog4 : Real.log (2 / (1 / 2 : ℝ)) < 2 := by
      have h1 : (2 : ℝ) / (1 / 2 : ℝ) = 2 ^ 2 := by norm_num
      rw [h1, Real.log_pow]
      push_cast
      linarith [Real.log_two_lt_d9]
    have hsqrt_le : Real.sqrt ((10000 : ℝ) + Real.log (2 / (1 / 2 : ℝ))) ≤ 101 := by
      conv_rhs => rw [show (101 : ℝ) = Real.sqrt (101 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hlog1 : Real.log ((1 / 10 : ℝ) * 10 / 1) = 0 := by
      rw [show (1 / 10 : ℝ) * 10 / 1 = 1 by norm_num, Real.log_one]
    rw [hlog1]
    linarith
  rw [hempty, measureReal_empty]
  norm_num

end Counterexamples

/-! ### Main Convergence Theorem (`thm:adagrad-nonconvex`) and Non-Vacuity Witness -/

section MainTheorem

/-- Deterministic high-probability upper envelope for `b_T` in `adagrad_nonconvex`
(evaluated at confidence level `δ / 4`). -/
noncomputable def adaGradNormBUpper (b0 η L σ Δ₁ : ℝ) (T : ℕ) (δ : ℝ) : ℝ :=
  b0 + 4 * Δ₁ / η + (32 / b0) * σ ^ 2 * Real.log (8 / δ) +
    16 * σ * Real.sqrt ((T : ℝ) + Real.log (8 / δ)) +
    4 * L * η * max 0 (Real.log (L * η / b0))

/-- Definitional unfolding of `adaGradNormBUpper`. -/
theorem adaGradNormBUpper_def (b0 η L σ Δ₁ : ℝ) (T : ℕ) (δ : ℝ) :
    adaGradNormBUpper b0 η L σ Δ₁ T δ =
      b0 + 4 * Δ₁ / η + (32 / b0) * σ ^ 2 * Real.log (8 / δ) +
        16 * σ * Real.sqrt ((T : ℝ) + Real.log (8 / δ)) +
        4 * L * η * max 0 (Real.log (L * η / b0)) := by
  rfl

/-- Deterministic high-probability upper envelope for `∑_{t=1}^T ‖ξ_t‖ ^ 2 / b_t ^ 2` in
`adagrad_nonconvex` (evaluated at confidence level `δ / 4`). -/
noncomputable def adaGradNormErrorSqUpper (b0 σ : ℝ) (T : ℕ) (δ : ℝ) : ℝ :=
  (8 * σ ^ 2 / b0 ^ 2) * Real.log (8 / δ) +
    2 * Real.log (1 + (σ ^ 2 * T + σ ^ 2 * Real.log (8 / δ)) / (2 * b0 ^ 2))

/-- Definitional unfolding of `adaGradNormErrorSqUpper`. -/
theorem adaGradNormErrorSqUpper_def (b0 σ : ℝ) (T : ℕ) (δ : ℝ) :
    adaGradNormErrorSqUpper b0 σ T δ =
      (8 * σ ^ 2 / b0 ^ 2) * Real.log (8 / δ) +
        2 * Real.log (1 + (σ ^ 2 * T + σ ^ 2 * Real.log (8 / δ)) / (2 * b0 ^ 2)) := by
  rfl

/-- Deterministic polylogarithmic gradient-sum factor `g(δ)` in `adagrad_nonconvex`
(evaluated at confidence level `δ / 4`). -/
noncomputable def adaGradNormGradFactor (b0 η L σ Δ₁ : ℝ) (T : ℕ) (δ : ℝ) : ℝ :=
  Δ₁ / η +
    σ * Real.sqrt (Real.log (4 * (T : ℝ) / δ)) *
      (8 * Real.log (adaGradNormBUpper b0 η L σ Δ₁ T δ / b0) +
        5 * adaGradNormErrorSqUpper b0 σ T δ) +
    σ * Real.sqrt (Real.log (4 / δ)) +
    L * η * Real.log (adaGradNormBUpper b0 η L σ Δ₁ T δ / b0)

/-- Definitional unfolding of `adaGradNormGradFactor`. -/
theorem adaGradNormGradFactor_def (b0 η L σ Δ₁ : ℝ) (T : ℕ) (δ : ℝ) :
    adaGradNormGradFactor b0 η L σ Δ₁ T δ =
      Δ₁ / η +
        σ * Real.sqrt (Real.log (4 * (T : ℝ) / δ)) *
          (8 * Real.log (adaGradNormBUpper b0 η L σ Δ₁ T δ / b0) +
            5 * adaGradNormErrorSqUpper b0 σ T δ) +
        σ * Real.sqrt (Real.log (4 / δ)) +
        L * η * Real.log (adaGradNormBUpper b0 η L σ Δ₁ T δ / b0) := by
  rfl

variable {Ω H : Type*} [m0 : MeasurableSpace Ω] [StandardBorelSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Theorem `thm:adagrad-nonconvex`** (`adagrad-nonconvex-main-body.tex:68-83`,
`adagrad-norm-nonconvex-analysis.tex:121-136`): explicit non-asymptotic high-probability
convergence guarantee for AdaGrad-Norm on an `L`-smooth non-convex objective over a real Hilbert
space under conditionally `σ`-sub-Gaussian zero-mean gradient noise. -/
theorem adagrad_nonconvex [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0) {T : ℕ}
    (hT : 1 ≤ T) {b0 η L σ fStar δ : ℝ} (hb0 : 0 < b0) (hη : 0 < η) (hL_pos : 0 < L)
    (hδ0 : 0 < δ)
    {f : H → ℝ} {gradf : H → H} {x₁ : H} {x hn : ℕ → Ω → H}
    (hf' : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hL : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    (hfStar : ∀ z, fStar ≤ f z)
    (hx1 : ∀ ω, x 1 ω = x₁)
    (hhnm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (hn t))
    (hstep : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      x (t + 1) ω = x t ω - (η / adaGradNormB b0 hn t ω) • hn t ω)
    (hmean : ∀ t ∈ Finset.Icc 1 T,
      P[fun ω ↦ hn t ω - gradf (x t ω) | ℱ t] =ᵐ[P] 0)
    (hsg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ (ℱ t) P) :
    let Δ₁ : ℝ := f x₁ - fStar
    let B := adaGradNormBUpper b0 η L σ Δ₁ T δ
    let G := adaGradNormGradFactor b0 η L σ Δ₁ T δ
    1 - δ ≤ P.real {ω |
      (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 ≤ G * (B / T)} := by
  intro Δ₁ B G
  have hσ : 0 < σ := (hsg 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).pos
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hδ4 : 0 < δ / 4 := by linarith
  let K : NNReal := ⟨L, hL_pos.le⟩
  have hcont_g : Continuous gradf :=
    (LipschitzWith.of_dist_le_mul (K := K) fun u v ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hL u v).continuous
  have hx1_sm : StronglyMeasurable[ℱ 1] (x 1) := by
    have heq : x 1 = fun _ ↦ x₁ := funext hx1
    rw [heq]; exact stronglyMeasurable_const
  have hxm := stronglyMeasurable_adagrad_iter ℱ T hx1_sm hhnm hstep
  have hgm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (fun ω ↦ gradf (x t ω)) :=
    fun t ht ↦ hcont_g.comp_stronglyMeasurable (hxm t (by rw [Finset.mem_Icc] at ht ⊢; omega))
  have hbm : ∀ t ≤ T, StronglyMeasurable[m0] (adaGradNormB b0 hn t) := fun t ht ↦
    (stronglyMeasurable_adaGradNormB ℱ T b0 hhnm ht).mono (ℱ.le (t + 1))
  have hξm : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[m0] (fun ω ↦ hn t ω - gradf (x t ω)) :=
    fun t ht ↦ ((hhnm t ht).mono (ℱ.le (t + 1))).sub ((hgm t ht).mono (ℱ.le t))
  have hdiv2 : 2 / (δ / 4) = 8 / δ := by field_simp [hδ0.ne']; norm_num
  have hdivT : (T : ℝ) / (δ / 4) = 4 * (T : ℝ) / δ := by field_simp [hδ0.ne']
  have hdiv1 : 1 / (δ / 4) = 4 / δ := by field_simp [hδ0.ne']
  -- Event 1: martingale difference bound at δ / 4 (prob ≥ 1 - δ / 2)
  let E1 : Set Ω := {ω |
    ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω ≤
      (f (x 1 ω) - fStar) / η +
        σ * Real.sqrt (Real.log (4 * (T : ℝ) / δ)) *
          (8 * Real.log (adaGradNormB b0 hn T ω / b0) +
            5 * ∑ t ∈ Finset.Icc 1 T,
              ‖hn t ω - gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2) +
        σ * Real.sqrt (Real.log (4 / δ)) +
        L * η * Real.log (adaGradNormB b0 hn T ω / b0)}
  -- Event 2: ∑ ‖ξ_t‖^2 / b_t^2 bound at δ / 4 (prob ≥ 1 - δ / 4)
  let E2 : Set Ω := {ω |
    ∑ t ∈ Finset.Icc 1 T, ‖hn t ω - gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2 ≤
      adaGradNormErrorSqUpper b0 σ T δ}
  -- Event 3: b_T bound at δ / 4 (prob ≥ 1 - δ / 4)
  let E3 : Set Ω := {ω | adaGradNormB b0 hn T ω ≤ B}
  have hE1_meas : MeasurableSet E1 := by
    have hm_lhs : StronglyMeasurable[m0]
        (fun ω ↦ ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω) :=
      Finset.stronglyMeasurable_fun_sum _ fun t ht ↦
        (((hgm t ht).mono (ℱ.le t)).norm.pow 2).div (hbm t (Finset.mem_Icc.mp ht).2)
    have hm_log : StronglyMeasurable[m0] (fun ω ↦ Real.log (adaGradNormB b0 hn T ω / b0)) :=
      ((hbm T le_rfl).div stronglyMeasurable_const).measurable.log.stronglyMeasurable
    have hm_err : StronglyMeasurable[m0]
        (fun ω ↦ ∑ t ∈ Finset.Icc 1 T,
          ‖hn t ω - gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2) :=
      Finset.stronglyMeasurable_fun_sum _ fun t ht ↦
        ((hξm t ht).norm.pow 2).div ((hbm t (Finset.mem_Icc.mp ht).2).pow 2)
    have hm_f1 : StronglyMeasurable[m0] (fun ω ↦ (f (x 1 ω) - fStar) / η) := by
      have heq : (fun ω ↦ (f (x 1 ω) - fStar) / η) = fun _ ↦ (f x₁ - fStar) / η := by
        ext ω; rw [hx1 ω]
      rw [heq]; exact stronglyMeasurable_const
    have hm_rhs : StronglyMeasurable[m0] (fun ω ↦
        (f (x 1 ω) - fStar) / η +
          σ * Real.sqrt (Real.log (4 * (T : ℝ) / δ)) *
            (8 * Real.log (adaGradNormB b0 hn T ω / b0) +
              5 * ∑ t ∈ Finset.Icc 1 T,
                ‖hn t ω - gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2) +
          σ * Real.sqrt (Real.log (4 / δ)) +
          L * η * Real.log (adaGradNormB b0 hn T ω / b0)) :=
      ((hm_f1.add (((hm_log.const_mul 8).add (hm_err.const_mul 5)).const_mul _)).add
        stronglyMeasurable_const).add (hm_log.const_mul (L * η))
    exact measurableSet_le hm_lhs.measurable hm_rhs.measurable
  have hE2_meas : MeasurableSet E2 := by
    have hm_err : StronglyMeasurable[m0]
        (fun ω ↦ ∑ t ∈ Finset.Icc 1 T,
          ‖hn t ω - gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2) :=
      Finset.stronglyMeasurable_fun_sum _ fun t ht ↦
        ((hξm t ht).norm.pow 2).div ((hbm t (Finset.mem_Icc.mp ht).2).pow 2)
    exact measurableSet_le hm_err.measurable measurable_const
  have hE3_meas : MeasurableSet E3 :=
    measurableSet_le (hbm T le_rfl).measurable measurable_const
  have hE1_prob : 1 - δ / 2 ≤ P.real E1 := by
    have h := adagrad_martingale_dif_error_term ℱ hT hb0 hη hL_pos.le hδ4
      hf' hL hfStar hx1_sm hhnm hstep hmean hsg
    rw [hdivT, hdiv1] at h
    linarith
  have hE2_prob : 1 - δ / 4 ≤ P.real E2 := by
    have h := adagrad_bound_on_eps_sq_by_bt_sq ℱ hT hb0 hδ4 hgm hhnm hmean hsg
    simpa only [E2, adaGradNormErrorSqUpper_def, hdiv2] using h
  have hE3_prob : 1 - δ / 4 ≤ P.real E3 := by
    have h := adagrad_bound_on_bT ℱ hT hb0 hη hL_pos hδ4
      hf' hL hfStar hx1_sm hhnm hstep hmean hsg
    refine h.trans (measureReal_mono fun ω hω ↦ ?_)
    simp only [Set.mem_ofPred_eq, E3, B, adaGradNormBUpper_def, Δ₁] at hω ⊢
    rw [hx1 ω, hdiv2] at hω
    exact hω
  have hE12 : 1 - (δ / 2 + δ / 4) ≤ P.real (E1 ∩ E2) :=
    measureReal_inter_ge_of_measurableSet hE1_meas hE2_meas hE1_prob hE2_prob
  have hE123 : 1 - δ ≤ P.real ((E1 ∩ E2) ∩ E3) := by
    have h := measureReal_inter_ge_of_measurableSet
      (hE1_meas.inter hE2_meas) hE3_meas hE12 hE3_prob
    linarith
  refine hE123.trans (measureReal_mono fun ω ⟨⟨hω1, hω2⟩, hω3⟩ ↦ ?_)
  simp only [Set.mem_ofPred_eq, E1, E2, E3] at hω1 hω2 hω3 ⊢
  have hbT_pos : 0 < adaGradNormB b0 hn T ω := adaGradNormB_pos hb0 hn T ω
  have hB_pos : 0 < B := hbT_pos.trans_le hω3
  have hlog_le : Real.log (adaGradNormB b0 hn T ω / b0) ≤ Real.log (B / b0) :=
    Real.log_le_log (div_pos hbT_pos hb0) (div_le_div_of_nonneg_right hω3 hb0.le)
  have hsum_div_bT : (1 / adaGradNormB b0 hn T ω) *
        ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 ≤
      ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t ht ↦ ?_
    have hbt_pos : 0 < adaGradNormB b0 hn t ω := adaGradNormB_pos hb0 hn t ω
    have hbt_le : adaGradNormB b0 hn t ω ≤ adaGradNormB b0 hn T ω :=
      adaGradNormB_mono b0 hn (Finset.mem_Icc.mp ht).2 ω
    calc
      1 / adaGradNormB b0 hn T ω * ‖gradf (x t ω)‖ ^ 2
          = ‖gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn T ω := by ring
      _ ≤ ‖gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω :=
            div_le_div_of_nonneg_left (sq_nonneg _) hbt_pos hbt_le
  have hG_bound : ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω ≤ G := by
    rw [hx1 ω] at hω1
    have h1 : 8 * Real.log (adaGradNormB b0 hn T ω / b0) +
          5 * ∑ t ∈ Finset.Icc 1 T,
            ‖hn t ω - gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2 ≤
        8 * Real.log (B / b0) + 5 * adaGradNormErrorSqUpper b0 σ T δ := by linarith
    have h2 : σ * Real.sqrt (Real.log (4 * (T : ℝ) / δ)) *
          (8 * Real.log (adaGradNormB b0 hn T ω / b0) +
            5 * ∑ t ∈ Finset.Icc 1 T,
              ‖hn t ω - gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω ^ 2) ≤
        σ * Real.sqrt (Real.log (4 * (T : ℝ) / δ)) *
          (8 * Real.log (B / b0) + 5 * adaGradNormErrorSqUpper b0 σ T δ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : L * η * Real.log (adaGradNormB b0 hn T ω / b0) ≤
        L * η * Real.log (B / b0) :=
      mul_le_mul_of_nonneg_left hlog_le (by positivity)
    dsimp only [G, B, Δ₁]
    rw [adaGradNormGradFactor_def]
    linarith
  have hG_nn : 0 ≤ G := by
    have h0 : 0 ≤ ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 / adaGradNormB b0 hn t ω :=
      Finset.sum_nonneg fun t _ ↦ div_nonneg (sq_nonneg _) (adaGradNormB_pos hb0 hn t ω).le
    exact h0.trans hG_bound
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 ≤ G * B := by
    have h1 : (1 / adaGradNormB b0 hn T ω) * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 ≤ G :=
      hsum_div_bT.trans hG_bound
    have h2 := mul_le_mul_of_nonneg_left h1 hbT_pos.le
    have hl : adaGradNormB b0 hn T ω *
        (1 / adaGradNormB b0 hn T ω * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2) =
        ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 := by
      field_simp [hbT_pos.ne']
    have hr : adaGradNormB b0 hn T ω * G ≤ G * B := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hω3 hG_nn
    linarith
  have hdivT := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hT_pos.le)
  refine hdivT.trans_eq ?_
  ring

end MainTheorem

/-! ### Non-Vacuity Witness for `adagrad_nonconvex` -/

section NonVacuity

/-- Recursive AdaGrad-Norm iterate sequence and stochastic gradient pair `(x t ω, hn t ω)` on
`H = ℝ` for `f z = (L / 2) * z ^ 2` with additive Rademacher noise `rademacherNoise T σ t`. -/
private noncomputable def adaGradQuadStep (T : ℕ) (b0 η L σ : ℝ) (ω : Fin T → Bool) :
    ℕ → ℝ × ℝ
  | 0 => (1, b0 ^ 2)
  | t + 1 =>
      let prev := adaGradQuadStep T b0 η L σ ω t
      let g := L * prev.1 + rademacherNoise T σ (t + 1) ω
      let s := prev.2 + g ^ 2
      (prev.1 - (η / Real.sqrt s) * g, s)

private noncomputable def adaGradQuadX (T : ℕ) (b0 η L σ : ℝ) (t : ℕ) (ω : Fin T → Bool) : ℝ :=
  (adaGradQuadStep T b0 η L σ ω (t - 1)).1

private noncomputable def adaGradQuadHN (T : ℕ) (b0 η L σ : ℝ) (t : ℕ) (ω : Fin T → Bool) : ℝ :=
  L * adaGradQuadX T b0 η L σ t ω + rademacherNoise T σ t ω

private lemma adaGradQuadStep_snd_eq (T : ℕ) (b0 η L σ : ℝ) (ω : Fin T → Bool) (t : ℕ) :
    (adaGradQuadStep T b0 η L σ ω t).2 =
      b0 ^ 2 + ∑ s ∈ Finset.Icc 1 t, ‖adaGradQuadHN T b0 η L σ s ω‖ ^ 2 := by
  induction t with
  | zero => simp [adaGradQuadStep]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    dsimp only [adaGradQuadStep]
    rw [ih]
    have hhn_eq : ‖adaGradQuadHN T b0 η L σ (k + 1) ω‖ ^ 2 =
        (L * (adaGradQuadStep T b0 η L σ ω k).1 + rademacherNoise T σ (k + 1) ω) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs]
      rfl
    rw [hhn_eq]
    ring

private lemma adaGradQuadX_succ (T : ℕ) (b0 η L σ : ℝ) {t : ℕ} (ht : 1 ≤ t) (ω : Fin T → Bool) :
    adaGradQuadX T b0 η L σ (t + 1) ω =
      adaGradQuadX T b0 η L σ t ω -
        (η / adaGradNormB b0 (adaGradQuadHN T b0 η L σ) t ω) •
          adaGradQuadHN T b0 η L σ t ω := by
  cases t with
  | zero => omega
  | succ k =>
    dsimp only [adaGradQuadX, Nat.add_sub_cancel, adaGradQuadStep, smul_eq_mul]
    rw [adaGradNormB_def]
    have hsnd := adaGradQuadStep_snd_eq T b0 η L σ ω (k + 1)
    dsimp only [adaGradQuadStep] at hsnd
    rw [← hsnd]
    rfl

private lemma stronglyMeasurable_adaGradQuadStep (T : ℕ) (b0 η L σ : ℝ) :
    ∀ t ≤ T,
      StronglyMeasurable[rademacherFiltration T (t + 1)]
        (fun ω ↦ (adaGradQuadStep T b0 η L σ ω t).1) ∧
      StronglyMeasurable[rademacherFiltration T (t + 1)]
        (fun ω ↦ (adaGradQuadStep T b0 η L σ ω t).2) := by
  intro t ht
  induction t with
  | zero =>
    exact ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hprev1 := ih1.mono ((rademacherFiltration T).mono (Nat.le_succ (k + 1)))
    have hprev2 := ih2.mono ((rademacherFiltration T).mono (Nat.le_succ (k + 1)))
    have hk_mem : k + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, ht⟩
    have hnoise := stronglyMeasurable_rademacherNoise T σ hk_mem
    have hg : StronglyMeasurable[rademacherFiltration T (k + 2)]
        (fun ω ↦ L * (adaGradQuadStep T b0 η L σ ω k).1 + rademacherNoise T σ (k + 1) ω) :=
      (hprev1.const_mul L).add hnoise
    have hs : StronglyMeasurable[rademacherFiltration T (k + 2)]
        (fun ω ↦ (adaGradQuadStep T b0 η L σ ω k).2 +
          (L * (adaGradQuadStep T b0 η L σ ω k).1 + rademacherNoise T σ (k + 1) ω) ^ 2) :=
      hprev2.add (hg.pow 2)
    refine ⟨hprev1.sub ((stronglyMeasurable_const.div
      (Real.continuous_sqrt.comp_stronglyMeasurable hs)).mul hg), hs⟩

/-- Non-vacuity witness for `adagrad_nonconvex`: on `H = ℝ`, `f z = (L / 2) * z ^ 2`,
`gradf z = L * z`, `fStar = 0`, `x₁ = 1`, and `rademacherProdMeasure T`, every hypothesis of
`adagrad_nonconvex` is jointly satisfied for any `1 ≤ T`, `0 < b0`, `0 < η`, `0 < L`, `0 < σ`,
`0 < δ`. -/
theorem adagrad_nonconvex_rademacher_witness {T : ℕ} (hT : 1 ≤ T)
    {b0 η L σ δ : ℝ} (hb0 : 0 < b0) (hη : 0 < η) (hL_pos : 0 < L)
    (hσ_pos : 0 < σ) (hδ0 : 0 < δ) :
    let f : ℝ → ℝ := fun z ↦ (L / 2) * z ^ 2
    let gradf : ℝ → ℝ := fun z ↦ L * z
    let Δ₁ : ℝ := f 1 - 0
    ∃ (x hn : ℕ → (Fin T → Bool) → ℝ),
      (∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z) ∧
      (∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖) ∧
      (∀ z, (0 : ℝ) ≤ f z) ∧
      (∀ ω, x 1 ω = 1) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ ω,
        x (t + 1) ω = x t ω - (η / adaGradNormB b0 hn t ω) • hn t ω) ∧
      (1 - δ ≤ (rademacherProdMeasure T).real {ω |
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, ‖gradf (x t ω)‖ ^ 2 ≤
          adaGradNormGradFactor b0 η L σ Δ₁ T δ *
            (adaGradNormBUpper b0 η L σ Δ₁ T δ / T)}) := by
  intro f gradf Δ₁
  let x := adaGradQuadX T b0 η L σ
  let hn := adaGradQuadHN T b0 η L σ
  have hf' : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z := by
    intro z
    have hd : HasDerivAt f (L * z) z := by
      have h1 := ((hasDerivAt_pow 2 z).const_mul (L / 2))
      convert h1 using 1
      ring
    convert hd.hasFDerivAt using 1
    ext
    simp [gradf]
  have hL_lip : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖ := by
    intro u v
    dsimp [gradf]
    rw [← mul_sub, abs_mul, abs_of_pos hL_pos]
  have hfStar : ∀ z, (0 : ℝ) ≤ f z := fun z ↦ by dsimp [f]; positivity
  have hx1 : ∀ ω, x 1 ω = 1 := fun _ ↦ rfl
  have hhnm : ∀ t ∈ Finset.Icc 1 T,
      StronglyMeasurable[rademacherFiltration T (t + 1)] (hn t) := by
    intro t ht
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    have htT : t ≤ T := (Finset.mem_Icc.mp ht).2
    have hprev := (stronglyMeasurable_adaGradQuadStep T b0 η L σ (t - 1) (by omega)).1
    have hEq : t - 1 + 1 = t := Nat.sub_add_cancel ht1
    rw [hEq] at hprev
    have hprev' := hprev.mono ((rademacherFiltration T).mono (Nat.le_succ t))
    exact (hprev'.const_mul L).add (stronglyMeasurable_rademacherNoise T σ ht)
  have hstep : ∀ t ∈ Finset.Icc 1 T, ∀ ω,
      x (t + 1) ω = x t ω - (η / adaGradNormB b0 hn t ω) • hn t ω :=
    fun t ht ω ↦ adaGradQuadX_succ T b0 η L σ (Finset.mem_Icc.mp ht).1 ω
  have hmean : ∀ t ∈ Finset.Icc 1 T,
      (rademacherProdMeasure T)[fun ω ↦ hn t ω - gradf (x t ω) |
        rademacherFiltration T t] =ᵐ[rademacherProdMeasure T] 0 := by
    intro t ht
    simpa [hn, x, gradf, adaGradQuadHN] using (isCondSubgaussian_rademacherNoise hσ_pos ht).2
  have hsg : ∀ t ∈ Finset.Icc 1 T,
      IsCondSubgaussian (fun ω ↦ ‖hn t ω - gradf (x t ω)‖) σ
        (rademacherFiltration T t) (rademacherProdMeasure T) := by
    intro t ht
    have h := (isCondSubgaussian_rademacherNoise hσ_pos ht).1
    simpa only [hn, x, gradf, adaGradQuadHN, add_sub_cancel_left, isCondSubgaussian_iff,
      Real.norm_eq_abs, sq_abs] using h
  have hres := adagrad_nonconvex (rademacherFiltration T) hT hb0 hη hL_pos hδ0
    hf' hL_lip hfStar hx1 hhnm hstep hmean hsg
  exact ⟨x, hn, hf', hL_lip, hfStar, hx1, hstep, hres⟩

end NonVacuity

end Papers.arxiv_2302_14843
