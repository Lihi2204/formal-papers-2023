module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubhanshu Shekhar, Aaditya Ramdas, "On the
   near-optimality of betting confidence sets for bounded means", arXiv:2310.01547,
   https://arxiv.org/abs/2310.01547. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_01547.InfoProjectionLocal
public import Papers.arxiv_2310_01547.MixtureStrategy
public import TauCeti.Probability.Process.EmpiricalMeasure

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import PaperLib.Probability.Concentration.Hoeffding
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Non-Asymptotic Fixed-Sample Betting CI Upper Bounds (arXiv:2310.01547, §4.2, App. C.2)

Formalizes Theorem 2 (`prop:betting-ci-width`) and all Appendix C.2 results from Shekhar and
Ramdas (2023, arXiv:2310.01547v2):
- Empirical distribution `empiricalSampleMeasure` and empirical log-optimal payoffs `hatKLPlus`
  and `hatKLMinus` (`newMain.tex:374, 1099–1102`), with exact expectations `klInfPlusUnit P m` and
  `klInfMinusUnit P m`.
- Exponential wealth growth for no-regret strategies (`exp_klInf_sub_regret_le_bettingWealth`,
  `exp_hatKL_sub_regret_le_bettingWealth`) and the data-dependent random upper bound
  (`prop_betting_ci_width_random_sharp`, `prop_betting_ci_width_random`).
- Coarse outer enclosure (`lemma:coarse-betting-CI`), including a formal refutation of the literal
  `σ̂_n` factor (`not_lemma_coarse_betting_CI_sigma_factor`), the repaired deterministic inclusion
  (`lemma_coarse_betting_CI`), and its high-probability `b_n` band (`lemma_coarse_betting_CI_prob`).
- Local empirical information-projection concentration (`lemma:klinf-concentration`):
  `lemma_klinf_concentration_plus` and `lemma_klinf_concentration_minus`.
- Large-`n` conditions (`BettingCILargeN`, `eventually_bettingCILargeN`) and the deterministic CI
  width envelope (`prop_betting_ci_width_deterministic`,
  `prop_betting_ci_width_deterministic_eventually`).

## Source correspondence

* `eq:empirical-info-projection`: `hatKLPlus`, `hatKLMinus`, `integral_hatKLPlus`,
  `integral_hatKLMinus`.
* `eq:ci-upper-bound-proof-0` / `eq:ci-random-upper-bound` (`prop:betting-ci-width` Part 1):
  `exp_klInf_sub_regret_le_bettingWealth`, `exp_hatKL_sub_regret_le_bettingWealth`,
  `prop_betting_ci_width_random_sharp`, `prop_betting_ci_width_random`.
* `lemma:coarse-betting-CI`: `coarseBandRadius`, `lemma_coarse_betting_CI`,
  `lemma_coarse_betting_CI_prob`, `not_lemma_coarse_betting_CI_sigma_factor`.
* `lemma:klinf-concentration`: `klinfConcDev`, `lemma_klinf_concentration_plus`,
  `lemma_klinf_concentration_minus`.
* `appendix:n-large-enough`: `BettingCILargeN`, `eventually_bettingCILargeN`,
  `exists_forall_bettingCILargeN`.
* `eq:ci-deterministic-upper-bound` (`prop:betting-ci-width` Part 2): `bDet`,
  `prop_betting_ci_width_deterministic`, `prop_betting_ci_width_deterministic_eventually`.

## Formalization notes

* `eq:empirical-info-projection` (`newMain.tex:1099–1100`): writes `m - X_t` instead of `X_t - m`
  in `hatKLPlus` and `hatKLMinus`; formalized with `X_t - m` matching `newMain.tex:364, 1102,
  1271, 1284` so `hatKLPlus` and `hatKLMinus` are unbiased for `klInfPlusUnit` and
  `klInfMinusUnit`.
* `lemma:coarse-betting-CI` (`newMain.tex:1120, 1228`): states `|m - μ̂_n| ≤ σ̂_n √(2 log(3n^c/α)
  / n)`, which fails on constant sequences `X_t ≡ 1` (`σ̂_n = 0`) and is formally refuted under
  standard Lean axioms (`not_lemma_coarse_betting_CI_sigma_factor`); formalized via `log(1 + u) ≥
  u - u^2` (`|u| ≤ 1/2`) as `|m - μ̂_n| ≤ 2 √(log(3n^2/α)/n)` (`lemma_coarse_betting_CI`),
  preserving the `b_n = 2 √(2 log(3n^2/α)/n)` event `E₁` (`lemma_coarse_betting_CI_prob`).
* `lemma:klinf-concentration` (`newMain.tex:1141, 1145, 1275, 1309`): states probability `≥ β`
  instead of `≥ 1 - β` (cf. `1307`), writes `|u|^3 / 3` instead of `|u|^3 / (3(1 - δ))`, and
  writes `log(4/β)/(2n)` instead of `√(log(4/β)/(2n))`; formalized with the sharp cubic
  remainder `|u|^3 / (3(1 - δ))` and probability `≥ 1 - β`.
* `prop:betting-ci-width` (`newMain.tex:372, 377`): `eq:ci-random-upper-bound` omits `/ n` in
  the inverse projection argument (we prove both the sharp `/ n` bound and the weaker literal
  `eq:ci-random-upper-bound`), and `377` omits the leading factor `2` and `2 / n^2` present in
  `1196` (we prove the `1196` bound `2 * max (...) (...) + 2 / n^2`).
-/

public section

open scoped ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Filter Finset Set

namespace Papers.arxiv_2310_01547

/-! ### 0. Auxiliary Calculus, Measure, and Support Helpers -/

lemma integrable_id_Icc {Q : Measure ℝ} [IsFiniteMeasure Q]
    (hQ : ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1) : Integrable id Q := by
  refine Integrable.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [hQ] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2

lemma integral_mem_Icc {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ : ∀ᵐ x ∂Q, x ∈ Set.Icc (0 : ℝ) 1) : ∫ x, x ∂Q ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg_of_ae (hQ.mono fun _ hx ↦ hx.1), ?_⟩
  calc ∫ x, x ∂Q ≤ ∫ _x, (1 : ℝ) ∂Q :=
        integral_mono_ae (integrable_id_Icc hQ) (integrable_const 1) (hQ.mono fun _ hx ↦ hx.2)
    _ = 1 := by simp

lemma memLp_id_two_Icc {P : Measure ℝ} [IsFiniteMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) : MemLp id 2 P := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  filter_upwards [hP] with x hx
  rw [id_eq, Real.norm_eq_abs, abs_of_nonneg hx.1]; exact hx.2

lemma abs_sub_le_one_Icc {x m : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hm : m ∈ Set.Icc (0 : ℝ) 1) : |x - m| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hx.1, hm.2], by linarith [hx.2, hm.1]⟩

lemma measurable_one_sub : Measurable (fun t : ℝ ↦ 1 - t) :=
  measurable_const.sub measurable_id

lemma isProb_map_one_sub (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) :=
  ⟨by rw [Measure.map_apply measurable_one_sub MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

lemma ae_Icc_map_one_sub {P : Measure ℝ} (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂P.map (fun t : ℝ ↦ 1 - t), x ∈ Set.Icc (0 : ℝ) 1 := by
  refine (ae_map_iff measurable_one_sub.aemeasurable measurableSet_Icc).mpr ?_
  filter_upwards [hP] with x hx; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩

lemma integral_map_one_sub {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    ∫ x, x ∂P.map (fun t : ℝ ↦ 1 - t) = 1 - ∫ x, x ∂P := by
  have hid : Integrable (fun x : ℝ ↦ x) P := integrable_id_Icc hP
  have h := integral_map (μ := P) (φ := fun t : ℝ ↦ 1 - t) (f := fun x : ℝ ↦ x)
    measurable_one_sub.aemeasurable aestronglyMeasurable_id
  rw [h, integral_sub (integrable_const 1) hid, integral_const, probReal_univ, smul_eq_mul,
    mul_one]

lemma variance_map_one_sub {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) :
    Var[id; P.map (fun t : ℝ ↦ 1 - t)] = Var[id; P] := by
  let P' := P.map (fun t : ℝ ↦ 1 - t)
  have _ : IsProbabilityMeasure P' := isProb_map_one_sub P
  have h1 := InformationTheory.integral_sub_sq_eq_variance_add_sq
    (memLp_id_two_Icc hP) (∫ x, x ∂P)
  have h2 := InformationTheory.integral_sub_sq_eq_variance_add_sq
    (memLp_id_two_Icc (ae_Icc_map_one_sub hP)) (∫ x, x ∂P')
  rw [sub_self, sq, mul_zero, add_zero] at h1 h2
  have hmap : ∫ x, (x - ∫ y, y ∂P') ^ 2 ∂P' = ∫ t, (t - ∫ y, y ∂P) ^ 2 ∂P := by
    rw [integral_map measurable_one_sub.aemeasurable
      (Measurable.aestronglyMeasurable (by fun_prop)), integral_map_one_sub hP]
    congr 1; ext t; ring
  have hv1 : ∫ x, (x - ∫ y, y ∂P) ^ 2 ∂P = Var[id; P] := by simpa [id] using h1
  have hv2 : ∫ x, (x - ∫ y, y ∂P') ^ 2 ∂P' = Var[id; P'] := by simpa [id] using h2
  change Var[id; P'] = Var[id; P]; rw [← hv2, ← hv1, hmap]

lemma ae_mem_Icc_of_identDistrib {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} {P : Measure ℝ} (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1)
    {Y : Ω → ℝ} (hident : IdentDistrib Y id PΩ P) :
    ∀ᵐ ω ∂PΩ, Y ω ∈ Set.Icc (0 : ℝ) 1 := by
  have hmap : PΩ.map Y = P := by simpa [Measure.map_id] using hident.map_eq
  rw [← hmap] at hP
  exact (ae_map_iff hident.aemeasurable_fst measurableSet_Icc).mp hP

lemma identDistrib_one_sub {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} {P : Measure ℝ} {Y : Ω → ℝ} (hident : IdentDistrib Y id PΩ P) :
    IdentDistrib (fun ω ↦ 1 - Y ω) id PΩ (P.map (fun t : ℝ ↦ 1 - t)) := by
  have h1 := hident.comp measurable_one_sub
  refine ⟨h1.aemeasurable_fst, aemeasurable_id, ?_⟩
  simpa [Function.comp_def, Measure.map_id, hident.map_eq] using h1.map_eq

lemma measureReal_not_forall_Icc_eq_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX01 : ∀ k, ∀ᵐ ω ∂PΩ, X k ω ∈ Set.Icc (0 : ℝ) 1) (n : ℕ) :
    PΩ.real {ω | ¬ ∀ k < n, X k ω ∈ Set.Icc (0 : ℝ) 1} = 0 := by
  have hae : ∀ᵐ ω ∂PΩ, ∀ k < n, X k ω ∈ Set.Icc (0 : ℝ) 1 := by
    rw [ae_all_iff]
    intro k
    by_cases hk : k < n
    · exact (hX01 k).mono fun _ hω _ ↦ hω
    · exact ae_of_all _ fun _ hlt ↦ absurd hlt hk
  rw [measureReal_def, ae_iff.mp hae, ENNReal.toReal_zero]

lemma hoeffding_unit_empiricalMean_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} {Z : ℕ → Ω → ℝ} (hZ_meas : ∀ k, Measurable (Z k))
    (hZ_indep : iIndepFun Z PΩ) (hZ01 : ∀ k, ∀ᵐ ω ∂PΩ, Z k ω ∈ Set.Icc (0 : ℝ) 1)
    {n : ℕ} (hn : 0 < n) {c t : ℝ} (hc : ∀ k, ∫ ω, Z k ω ∂PΩ = c) (ht : 0 ≤ t) :
    PΩ.real {ω | t ≤ |(∑ k ∈ Finset.range n, Z k ω) / n - c|} ≤
      2 * Real.exp (-2 * (n : ℝ) * t ^ 2) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h := ProbabilityTheory.hoeffding_empiricalMean_abs_ge_le (Z := fun i : Fin n ↦ Z i.1)
    (hZ_indep.precomp Fin.val_injective) (fun i ↦ (hZ_meas i.1).aemeasurable)
    (fun i ↦ hZ01 i.1) (a := 0) (b := 1) (t := t) zero_le_one ht
  simp only [sub_zero, one_pow, div_one] at h
  have heq : {ω | t ≤ |(∑ k ∈ Finset.range n, Z k ω) / n - c|} =
      {ω | t ≤ |(n : ℝ)⁻¹ * ∑ i : Fin n, (Z i.1 ω - ∫ ω', Z i.1 ω' ∂PΩ)|} := by
    ext ω
    have hsum : (n : ℝ)⁻¹ * ∑ i : Fin n, (Z i.1 ω - ∫ ω', Z i.1 ω' ∂PΩ) =
        (∑ k ∈ Finset.range n, Z k ω) / n - c := by
      simp_rw [hc]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_sub, inv_mul_cancel_left₀ hn0,
        Fin.sum_univ_eq_sum_range (fun k ↦ Z k ω) n, inv_mul_eq_div]
    simp only [Set.mem_ofPred_eq, hsum]
  rwa [heq]

lemma log_three_mul_sq_div_eq {n : ℕ} (hn : 0 < n) {α : ℝ} (hα : 0 < α) :
    Real.log (3 / α) + 2 * Real.log n = Real.log (3 * (n : ℝ) ^ 2 / α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h2 : (2 : ℝ) * Real.log n = Real.log ((n : ℝ) ^ 2) := by
    rw [Real.log_pow]; norm_num
  rw [h2, ← Real.log_mul (div_pos (by norm_num) hα).ne' (pow_ne_zero 2 hn_pos.ne')]
  congr 1; ring

lemma log_three_mul_sq_div_pos {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) : 0 < Real.log (3 * (n : ℝ) ^ 2 / α) := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact Real.log_pos ((one_lt_div hα.1).mpr (by nlinarith [hα.2]))

lemma log_succ_le_two_mul_log {n : ℕ} (hn : 2 ≤ n) :
    Real.log ((n : ℝ) + 1) ≤ 2 * Real.log n := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [show (2 : ℝ) * Real.log n = Real.log ((n : ℝ) ^ 2) by rw [Real.log_pow]; norm_num]
  exact Real.log_le_log (by positivity) (by nlinarith)

private lemma log_one_add_ge_sub_sq_of_abs_le_half {u : ℝ} (hu : |u| ≤ 1 / 2) :
    u - u ^ 2 ≤ Real.log (1 + u) := by
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2)
  have hderiv : ∀ t ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt g (t * (1 + 2 * t) / (1 + t)) t := fun t ht ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id t).const_add 1).log ht1
    have hpoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 2) (1 - 2 * t) t := by
      simpa using (hasDerivAt_id t).fun_sub (hasDerivAt_pow 2 t)
    refine (hlog.sub hpoly).congr_deriv ?_
    field_simp [ht1]; ring
  have h0 : g 0 = 0 := by simp [g]
  rcases le_total 0 u with hu_nn | hu_np
  · have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
        (fun t ht ↦ (hderiv t ⟨by linarith [ht.1], ht.2⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv t ⟨by linarith [(interior_subset ht).1],
          (interior_subset ht).2⟩).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          rw [(hderiv t ⟨by linarith [ht.1], ht.2.le⟩).deriv]
          exact div_nonneg (mul_nonneg ht.1.le (by linarith [ht.1])) (by linarith [ht.1])
    have hgu := hmono ⟨le_rfl, by norm_num⟩ ⟨hu_nn, (abs_le.mp hu).2⟩ hu_nn
    dsimp [g] at h0 hgu; linarith
  · have hanti : AntitoneOn g (Set.Icc (-1 / 2 : ℝ) 0) :=
      antitoneOn_of_deriv_nonpos (convex_Icc (-1 / 2) 0)
        (fun t ht ↦ (hderiv t ⟨ht.1, by linarith [ht.2]⟩).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hderiv t ⟨(interior_subset ht).1,
          by linarith [(interior_subset ht).2]⟩).differentiableAt.differentiableWithinAt)
        fun t ht ↦ by
          rw [interior_Icc] at ht
          rw [(hderiv t ⟨ht.1.le, by linarith [ht.2]⟩).deriv]
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonpos_of_nonneg ht.2.le (by linarith [ht.1])) (by linarith [ht.1])
    have hgu := hanti ⟨by linarith [(abs_le.mp hu).1], hu_np⟩ ⟨by norm_num, le_rfl⟩ hu_np
    dsimp [g] at h0 hgu; linarith

/-- Sharp cubic remainder bound for `log (1 + u)` around `u = 0` when `|u| ≤ δ < 1`. -/
theorem abs_log_one_add_sub_quadratic_le {u δ : ℝ} (hu : |u| ≤ δ) (hδ : δ < 1) :
    |Real.log (1 + u) - (u - u ^ 2 / 2)| ≤ |u| ^ 3 / (3 * (1 - δ)) := by
  have hδ1 : 0 < 1 - δ := sub_pos.mpr hδ
  have hu_ge : -δ ≤ u := (abs_le.mp hu).1
  have hu_le : u ≤ δ := (abs_le.mp hu).2
  let f : ℝ → ℝ := fun t ↦ Real.log (1 + t) - (t - t ^ 2 / 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hf_deriv : ∀ t ∈ Set.Icc (-δ) δ, HasDerivAt f (t ^ 2 / (1 + t)) t := fun t ht ↦ by
    have ht1 : 1 + t ≠ 0 := by linarith [ht.1]
    have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + t)) t := by
      simpa [one_div] using ((hasDerivAt_id t).const_add 1).log ht1
    have hpoly : HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t :=
      (hasDerivAt_id t).fun_sub (by simpa using (hasDerivAt_pow 2 t).div_const 2)
    refine (hlog.sub hpoly).congr_deriv ?_; field_simp [ht1]; ring
  have hf_mono : MonotoneOn f (Set.Icc (-δ) δ) :=
    monotoneOn_of_deriv_nonneg (convex_Icc (-δ) δ)
      (fun t ht ↦ (hf_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hf_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        rw [interior_Icc] at ht; rw [(hf_deriv t (Set.Ioo_subset_Icc_self ht)).deriv]
        exact div_nonneg (sq_nonneg t) (by linarith [ht.1])
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-δ) δ :=
    ⟨by linarith [(abs_nonneg u).trans hu], (abs_nonneg u).trans hu⟩
  rcases le_total 0 u with hu_nn | hu_np
  · let h_up : ℝ → ℝ := fun t ↦ t ^ 3 / 3 - f t
    have hup_mono : MonotoneOn h_up (Set.Icc (0 : ℝ) δ) := by
      have hd : ∀ t ∈ Set.Icc (0 : ℝ) δ,
          HasDerivAt h_up (t ^ 2 - t ^ 2 / (1 + t)) t := fun t ht ↦
        ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring) |>.sub
          (hf_deriv t ⟨by linarith [ht.1, h0_mem.1], ht.2⟩)
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
        (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht; rw [(hd t (Set.Ioo_subset_Icc_self ht)).deriv, sub_nonneg]
      exact div_le_self (sq_nonneg t) (by linarith [ht.1])
    have hf_lo : 0 ≤ f u := hf0 ▸ hf_mono h0_mem ⟨hu_ge, hu_le⟩ hu_nn
    have hf_hi : f u ≤ u ^ 3 / 3 := by
      have := hup_mono ⟨le_rfl, h0_mem.2⟩ ⟨hu_nn, hu_le⟩ hu_nn
      dsimp [h_up] at this; linarith [hf0]
    rw [abs_of_nonneg hf_lo]
    refine hf_hi.trans ?_
    rw [abs_of_nonneg hu_nn]
    exact div_le_div_of_nonneg_left (pow_nonneg hu_nn 3) (by positivity)
      (by nlinarith [(abs_nonneg u).trans hu])
  · let h_lo : ℝ → ℝ := fun t ↦ f t - t ^ 3 / (3 * (1 - δ))
    have hlo_anti : AntitoneOn h_lo (Set.Icc (-δ) 0) := by
      have hd : ∀ t ∈ Set.Icc (-δ) 0,
          HasDerivAt h_lo (t ^ 2 / (1 + t) - t ^ 2 / (1 - δ)) t := fun t ht ↦ by
        refine (hf_deriv t ⟨ht.1, by linarith [ht.2, h0_mem.2]⟩).sub
          (((hasDerivAt_pow 3 t).div_const (3 * (1 - δ))).congr_deriv ?_)
        field_simp [hδ1.ne']; ring
      refine antitoneOn_of_deriv_nonpos (convex_Icc (-δ) 0)
        (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        fun t ht ↦ ?_
      rw [interior_Icc] at ht; rw [(hd t (Set.Ioo_subset_Icc_self ht)).deriv, sub_nonpos]
      exact div_le_div_of_nonneg_left (sq_nonneg t) hδ1 (by linarith [ht.1])
    have hf_hi : f u ≤ 0 := hf0 ▸ hf_mono ⟨hu_ge, hu_le⟩ h0_mem hu_np
    have hf_lo : -(|u| ^ 3 / (3 * (1 - δ))) ≤ f u := by
      have := hlo_anti ⟨hu_ge, hu_np⟩ ⟨h0_mem.1, le_rfl⟩ hu_np
      dsimp [h_lo] at this
      rw [hf0, zero_pow (by norm_num : 3 ≠ 0), zero_div, zero_sub] at this
      have habs : |u| ^ 3 = -(u ^ 3) := by rw [abs_of_nonpos hu_np]; ring
      rw [habs, neg_div, neg_neg]; linarith
    rw [abs_of_nonpos hf_hi]; linarith

/-! ### 1. Empirical Sample Measure and Empirical KL Terms (`newMain.tex:374, 1099–1102`) -/

section EmpiricalKL

/-- Empirical probability measure `P̂_n(ω) = (1/n) ∑_{t < n} δ_{X_t(ω)}` for `n ≥ 1`,
defaulting to `Measure.dirac 0` when `n = 0`. -/
noncomputable def empiricalSampleMeasure {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Measure ℝ :=
  if hn : 0 < n then
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n ↦ X i.1 ω) : Measure ℝ)
  else Measure.dirac 0

lemma empiricalSampleMeasure_def {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    empiricalSampleMeasure X n ω =
      if hn : 0 < n then
        let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n ↦ X i.1 ω) : Measure ℝ)
      else Measure.dirac 0 := by rfl

lemma empiricalSampleMeasure_pos {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    empiricalSampleMeasure X n ω =
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin n ↦ X i.1 ω) : Measure ℝ) := by
  rw [empiricalSampleMeasure_def, dite_eq_left hn]

@[simp]
lemma empiricalSampleMeasure_zero {Ω : Type*} (X : ℕ → Ω → ℝ) (ω : Ω) :
    empiricalSampleMeasure X 0 ω = Measure.dirac 0 := by
  rw [empiricalSampleMeasure_def, dite_eq_right (lt_irrefl 0)]

lemma isProbabilityMeasure_empiricalSampleMeasure {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) : IsProbabilityMeasure (empiricalSampleMeasure X n ω) := by
  rw [empiricalSampleMeasure_def]
  split_ifs with hn
  · let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; infer_instance
  · infer_instance

lemma integral_empiricalSampleMeasure {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n)
    (ω : Ω) {f : ℝ → ℝ} (hf : StronglyMeasurable f) :
    ∫ y, f y ∂(empiricalSampleMeasure X n ω) = (∑ t ∈ Finset.range n, f (X t ω)) / n := by
  rw [empiricalSampleMeasure_pos X hn ω]
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [TauCeti.Probability.integral_empiricalMeasureOfFintype hf, Fintype.card_fin, smul_eq_mul,
    Fin.sum_univ_eq_sum_range (fun t ↦ f (X t ω)) n, inv_mul_eq_div]

lemma integral_id_empiricalSampleMeasure {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n)
    (ω : Ω) :
    ∫ x, x ∂(empiricalSampleMeasure X n ω) = sampleMeanPrefix X n ω := by
  rw [sampleMeanPrefix_apply]
  exact integral_empiricalSampleMeasure X hn ω stronglyMeasurable_id

lemma ae_mem_Icc_empiricalSampleMeasure {Ω : Type*} (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω)
    (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ x ∂(empiricalSampleMeasure X n ω), x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [empiricalSampleMeasure_def]
  split_ifs with hn
  · let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, ae_finsetSum_measure_iff]
    intro i _
    exact Measure.ae_smul_measure (by simpa using hX i.1 i.2) _
  · simp

lemma empiricalSampleMeasure_eq_dirac_of_const {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n)
    (ω : Ω) {c : ℝ} (hc : ∀ t < n, X t ω = c) :
    empiricalSampleMeasure X n ω = Measure.dirac c := by
  rw [empiricalSampleMeasure_pos X hn ω]
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [TauCeti.Probability.empiricalMeasureOfFintype_toMeasure]
  have hsum : ∑ i : Fin n, ((Fintype.card (Fin n) : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (X i.1 ω) =
      ∑ _i : Fin n, ((n : ℝ≥0∞)⁻¹) • Measure.dirac c :=
    Finset.sum_congr rfl fun i _ ↦ by rw [Fintype.card_fin, hc i.1 i.2]
  rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
    smul_smul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hn.ne') (ENNReal.natCast_ne_top n),
    one_smul]

/-- Empirical right-sided log-optimal payoff `(1/n) ∑_{t < n} log(1 + λ_+^*(m)(X_t - m))`
(`eq:empirical-info-projection`, repairing the `m - X_t` sign typo in `newMain.tex:1099`). -/
noncomputable def hatKLPlus {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ) (m : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Finset.range n, Real.log (1 + optBetPlus P m * (X t ω - m))) / n

lemma hatKLPlus_def {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ) (m : ℝ) (n : ℕ) (ω : Ω) :
    hatKLPlus P X m n ω =
      (∑ t ∈ Finset.range n, Real.log (1 + optBetPlus P m * (X t ω - m))) / n := by rfl

/-- Empirical left-sided log-optimal payoff `(1/n) ∑_{t < n} log(1 + λ_-^*(m)(X_t - m))`
(`eq:empirical-info-projection`, repairing the `m - X_t` sign typo in `newMain.tex:1100`). -/
noncomputable def hatKLMinus {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ) (m : ℝ)
    (n : ℕ) (ω : Ω) : ℝ :=
  (∑ t ∈ Finset.range n, Real.log (1 + optBetMinus P m * (X t ω - m))) / n

lemma hatKLMinus_def {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ) (m : ℝ) (n : ℕ) (ω : Ω) :
    hatKLMinus P X m n ω =
      (∑ t ∈ Finset.range n, Real.log (1 + optBetMinus P m * (X t ω - m))) / n := by rfl

lemma hatKLMinus_eq_hatKLPlus_one_sub {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (m : ℝ) (n : ℕ) (ω : Ω) :
    hatKLMinus P X m n ω =
      hatKLPlus (P.map (fun t : ℝ ↦ 1 - t)) (fun k ω' ↦ 1 - X k ω') (1 - m) n ω := by
  rw [hatKLMinus_def, hatKLPlus_def]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [optBetMinus_def]; congr 2; ring

lemma measurable_hatKLPlus {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure ℝ) {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (m : ℝ) (n : ℕ) :
    Measurable (hatKLPlus P X m n) := by
  have heq : hatKLPlus P X m n = fun ω ↦
      (∑ t ∈ Finset.range n, Real.log (1 + optBetPlus P m * (X t ω - m))) / n := by
    ext ω; exact hatKLPlus_def P X m n ω
  rw [heq]
  exact (Finset.measurable_sum _ fun t _ ↦ Real.measurable_log.comp
    (measurable_const.add (measurable_const.mul ((hX t).sub_const m)))).div_const _

lemma measurable_hatKLMinus {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure ℝ) {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (m : ℝ) (n : ℕ) :
    Measurable (hatKLMinus P X m n) := by
  have heq : hatKLMinus P X m n =
      hatKLPlus (P.map (fun t : ℝ ↦ 1 - t)) (fun k ω' ↦ 1 - X k ω') (1 - m) n := by
    ext ω; exact hatKLMinus_eq_hatKLPlus_one_sub P X m n ω
  rw [heq]
  exact measurable_hatKLPlus _ (fun k ↦ measurable_const.sub (hX k)) (1 - m) n

lemma integrable_log_one_add_optBetPlus {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {m : ℝ} (hm : m < 1) :
    Integrable (fun x : ℝ ↦ Real.log (1 + optBetPlus P m * (x - m))) P := by
  by_cases hμm : ∫ x, x ∂P < m
  · have hpos : 0 < ∫ x, Real.log (1 + optBetPlus P m * (x - m)) ∂P := by
      have h1 : ∫ x, Real.log (1 + optBetPlus P m * (x - m)) ∂P = klInfPlusUnit P m := by
        simpa [dualPayoffObj_def] using dualPayoffObj_optBetPlus_eq_klInfPlusUnit hP hm
      rw [h1, klInfPlusUnit_eq_klDualSup hP hm]
      exact InformationTheory.klDualSup_pos_of_integral_lt hP hμm hm
    by_contra hnot
    rw [integral_undef hnot] at hpos
    exact lt_irrefl 0 hpos
  · push Not at hμm
    rw [optBetPlus_eq_zero_of_le_integral P hμm]
    simp

/-- Unbiasedness of `hatKLPlus` (`newMain.tex:1102`): `E[hatKLPlus P X m n] = klInfPlusUnit P m`
for identically distributed `[0, 1]`-valued observations (`m < 1`, `n ≥ 1`). -/
theorem integral_hatKLPlus {Ω : Type*} {mΩ : MeasurableSpace Ω} {PΩ : Measure Ω}
    {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {X : ℕ → Ω → ℝ}
    (hident : ∀ k, IdentDistrib (X k) id PΩ P) {m : ℝ} (hm : m < 1) {n : ℕ} (hn : 0 < n) :
    ∫ ω, hatKLPlus P X m n ω ∂PΩ = klInfPlusUnit P m := by
  let f : ℝ → ℝ := fun x ↦ Real.log (1 + optBetPlus P m * (x - m))
  have hf_meas : Measurable f := by dsimp [f]; fun_prop
  have hf_int : Integrable f P := integrable_log_one_add_optBetPlus hP hm
  have hcomp : ∀ t, IdentDistrib (fun ω ↦ f (X t ω)) f PΩ P := fun t ↦ by
    simpa [Function.comp_def] using (hident t).comp hf_meas
  have hterm_int : ∀ t, Integrable (fun ω ↦ f (X t ω)) PΩ := fun t ↦
    (hcomp t).integrable_iff.mpr hf_int
  have hterm_val : ∀ t, ∫ ω, f (X t ω) ∂PΩ = klInfPlusUnit P m := fun t ↦ by
    rw [(hcomp t).integral_eq]
    simpa [f, dualPayoffObj_def] using dualPayoffObj_optBetPlus_eq_klInfPlusUnit hP hm
  have hfun : hatKLPlus P X m n = fun ω ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.range n, f (X t ω) := by
    ext ω; rw [hatKLPlus_def, inv_mul_eq_div]
  rw [hfun, integral_const_mul, integral_finsetSum _ (fun t _ ↦ hterm_int t)]
  simp_rw [hterm_val]
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

/-- Unbiasedness of `hatKLMinus` (`newMain.tex:1102`): `E[hatKLMinus P X m n] = klInfMinusUnit P m`
for identically distributed `[0, 1]`-valued observations (`0 < m`, `n ≥ 1`). -/
theorem integral_hatKLMinus {Ω : Type*} {mΩ : MeasurableSpace Ω} {PΩ : Measure Ω}
    {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {X : ℕ → Ω → ℝ}
    (hident : ∀ k, IdentDistrib (X k) id PΩ P) {m : ℝ} (hm : 0 < m) {n : ℕ} (hn : 0 < n) :
    ∫ ω, hatKLMinus P X m n ω ∂PΩ = klInfMinusUnit P m := by
  have _ : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub P
  have heq : hatKLMinus P X m n =
      hatKLPlus (P.map (fun t : ℝ ↦ 1 - t)) (fun k ω ↦ 1 - X k ω) (1 - m) n := by
    ext ω; exact hatKLMinus_eq_hatKLPlus_one_sub P X m n ω
  rw [heq, klInfMinusUnit_eq_klInfPlusUnit_map_one_sub]
  exact integral_hatKLPlus (ae_Icc_map_one_sub hP)
    (fun k ↦ identDistrib_one_sub (hident k)) (by linarith) hn

end EmpiricalKL

/-! ### 2. Exponential Growth of Wealth and Random Upper Bound (`newMain.tex:372, 1106–1112`) -/

section ExponentialGrowthAndRandomBound

private lemma prod_one_add_le_pow {Ω : Type*} {X : ℕ → Ω → ℝ} {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    {n : ℕ} {ω : Ω} (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) {l : ℝ}
    (hl : l ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹) :
    (∀ t < n, 0 ≤ 1 + l * (X t ω - m)) ∧
      ∏ t ∈ Finset.range n, (1 + l * (X t ω - m)) ≤ (1 + max (1 - m)⁻¹ m⁻¹) ^ n := by
  have hm0 : 0 < m := hm.1
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  have hnn : ∀ t < n, 0 ≤ 1 + l * (X t ω - m) := fun t ht ↦ by
    have hxt := hX t ht
    rcases le_total (X t ω - m) 0 with hneg | hpos
    · have h1 : m⁻¹ * (-m) ≤ m⁻¹ * (X t ω - m) :=
        mul_le_mul_of_nonneg_left (by linarith [hxt.1]) (inv_pos.mpr hm0).le
      have h2 : m⁻¹ * (X t ω - m) ≤ l * (X t ω - m) := mul_le_mul_of_nonpos_right hl.2 hneg
      have h3 : m⁻¹ * (-m) = -1 := by field_simp [hm0.ne']
      linarith
    · have h1 : -(1 - m)⁻¹ * (1 - m) ≤ -(1 - m)⁻¹ * (X t ω - m) := by
        nlinarith [inv_pos.mpr hm1, hxt.2]
      have h2 : -(1 - m)⁻¹ * (X t ω - m) ≤ l * (X t ω - m) :=
        mul_le_mul_of_nonneg_right hl.1 hpos
      have h3 : -(1 - m)⁻¹ * (1 - m) = -1 := by field_simp [hm1.ne']
      linarith
  refine ⟨hnn, ?_⟩
  have hle : ∀ t ∈ Finset.range n, 1 + l * (X t ω - m) ≤ 1 + max (1 - m)⁻¹ m⁻¹ := fun t ht ↦ by
    have hxm := abs_sub_le_one_Icc (hX t (Finset.mem_range.mp ht)) ⟨hm0.le, hm.2.le⟩
    have hl_abs : |l| ≤ max (1 - m)⁻¹ m⁻¹ :=
      abs_le.mpr ⟨by linarith [hl.1, le_max_left (1 - m)⁻¹ m⁻¹], hl.2.trans (le_max_right _ _)⟩
    have hmul : |l * (X t ω - m)| ≤ max (1 - m)⁻¹ m⁻¹ := by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg l) hxm).trans hl_abs
    linarith [(abs_le.mp hmul).2]
  calc ∏ t ∈ Finset.range n, (1 + l * (X t ω - m))
      ≤ ∏ _t ∈ Finset.range n, (1 + max (1 - m)⁻¹ m⁻¹) :=
        Finset.prod_le_prod₀ (fun t ht ↦ hnn t (Finset.mem_range.mp ht)) hle
    _ = (1 + max (1 - m)⁻¹ m⁻¹) ^ n := by simp

private lemma bddAbove_log_prod_image {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (ω : Ω)
    (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) :
    BddAbove ((fun l : ℝ ↦ Real.log (∏ t ∈ Finset.range n, (1 + l * (X t ω - m)))) ''
      Set.Icc (-(1 - m)⁻¹) m⁻¹) := by
  have hM : 1 ≤ 1 + max (1 - m)⁻¹ m⁻¹ := by
    linarith [le_trans (inv_pos.mpr hm.1).le (le_max_right (1 - m)⁻¹ m⁻¹)]
  refine ⟨Real.log ((1 + max (1 - m)⁻¹ m⁻¹) ^ n), ?_⟩
  rintro _ ⟨l, hl, rfl⟩
  dsimp only
  obtain ⟨hnn, hup⟩ := prod_one_add_le_pow hm hX hl
  have hprod_nn : 0 ≤ ∏ t ∈ Finset.range n, (1 + l * (X t ω - m)) :=
    Finset.prod_nonneg fun t ht ↦ hnn t (Finset.mem_range.mp ht)
  rcases hprod_nn.eq_or_lt with h0 | hpos
  · rw [← h0, Real.log_zero]; exact Real.log_nonneg (one_le_pow₀ hM)
  · exact Real.log_le_log hpos hup

private lemma one_add_mul_sub_pos_of_mem_Icc_Ioo {m l x : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1)
    (hl : l ∈ Set.Ioo (-(1 - m)⁻¹) m⁻¹) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 + l * (x - m) := by
  have hm0 : 0 < m := hm.1
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  rcases le_total (x - m) 0 with hneg | hpos
  · have h1 : m⁻¹ * (-m) ≤ m⁻¹ * (x - m) :=
      mul_le_mul_of_nonneg_left (by linarith [hx.1]) (inv_pos.mpr hm0).le
    have h2 : m⁻¹ * (-m) = -1 := by field_simp [hm0.ne']
    rcases eq_or_lt_of_le hneg with h0 | hlt
    · rw [h0, mul_zero, add_zero]; exact zero_lt_one
    · linarith [mul_lt_mul_of_neg_right hl.2 hlt]
  · have h1 : -(1 - m)⁻¹ * (1 - m) ≤ -(1 - m)⁻¹ * (x - m) := by
      nlinarith [inv_pos.mpr hm1, hx.2]
    have h2 : -(1 - m)⁻¹ * (1 - m) = -1 := by field_simp [hm1.ne']
    rcases eq_or_lt_of_le hpos with h0 | hlt
    · rw [← h0, mul_zero, add_zero]; exact zero_lt_one
    · linarith [mul_lt_mul_of_pos_right hl.1 hlt]

lemma sum_log_one_add_le_sSup_log_prod {Ω : Type*} (X : ℕ → Ω → ℝ) {m l : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (ω : Ω)
    (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) (hl : l ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹)
    (hpos : ∀ t < n, 0 < 1 + l * (X t ω - m)) :
    ∑ t ∈ Finset.range n, Real.log (1 + l * (X t ω - m)) ≤
      sSup ((fun l' : ℝ ↦ Real.log (∏ t ∈ Finset.range n, (1 + l' * (X t ω - m)))) ''
        Set.Icc (-(1 - m)⁻¹) m⁻¹) := by
  rw [← Real.log_prod fun t ht ↦ (hpos t (Finset.mem_range.mp ht)).ne']
  exact le_csSup (bddAbove_log_prod_image X hm n ω hX) ⟨l, hl, rfl⟩

private lemma mul_klInf_le_sSup_log_prod {Ω : Type*} (X : ℕ → Ω → ℝ) {m : ℝ}
    (hm : m ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) (ω : Ω)
    (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) :
    (n : ℝ) * max (klInfPlusUnit (empiricalSampleMeasure X n ω) m)
        (klInfMinusUnit (empiricalSampleMeasure X n ω) m) ≤
      sSup ((fun l : ℝ ↦ Real.log (∏ t ∈ Finset.range n, (1 + l * (X t ω - m)))) ''
        Set.Icc (-(1 - m)⁻¹) m⁻¹) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    have h0 : (0 : ℝ) ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹ :=
      ⟨neg_nonpos.mpr (inv_nonneg.mpr (sub_pos.mpr hm.2).le), (inv_pos.mpr hm.1).le⟩
    exact le_csSup (bddAbove_log_prod_image X hm 0 ω hX) ⟨0, h0, by simp⟩
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let Phat := empiricalSampleMeasure X n ω
    have _ : IsProbabilityMeasure Phat := isProbabilityMeasure_empiricalSampleMeasure X n ω
    have hPhat : ∀ᵐ x ∂Phat, x ∈ Set.Icc (0 : ℝ) 1 := ae_mem_Icc_empiricalSampleMeasure X n ω hX
    have hsup_eq : ∀ {l : ℝ}, l ∈ Set.Ioo (-(1 - m)⁻¹) m⁻¹ →
        (n : ℝ) * dualPayoffObj Phat m l ≤
          sSup ((fun l' : ℝ ↦ Real.log (∏ t ∈ Finset.range n, (1 + l' * (X t ω - m)))) ''
            Set.Icc (-(1 - m)⁻¹) m⁻¹) := fun {l} hl ↦ by
      have hpos : ∀ t < n, 0 < 1 + l * (X t ω - m) := fun t ht ↦
        one_add_mul_sub_pos_of_mem_Icc_Ioo hm hl (hX t ht)
      rw [dualPayoffObj_def, integral_empiricalSampleMeasure X hn ω
        (Measurable.stronglyMeasurable (by fun_prop)), mul_div_cancel₀ _ hn_pos.ne']
      exact sum_log_one_add_le_sSup_log_prod X hm n ω hX ⟨hl.1.le, hl.2.le⟩ hpos
    have hplus : (n : ℝ) * klInfPlusUnit Phat m ≤
        sSup ((fun l : ℝ ↦ Real.log (∏ t ∈ Finset.range n, (1 + l * (X t ω - m)))) ''
          Set.Icc (-(1 - m)⁻¹) m⁻¹) := by
      rw [klInfPlusUnit_eq_sSup_dualPayoff hPhat hm.2, ← le_div_iff₀' hn_pos]
      refine csSup_le ⟨0, 0, ⟨by rw [neg_lt_zero, inv_pos]; exact sub_pos.mpr hm.2, le_rfl⟩,
        dualPayoffObj_zero Phat m⟩ ?_
      rintro _ ⟨l, hl, rfl⟩
      rw [le_div_iff₀' hn_pos]
      exact hsup_eq ⟨hl.1, hl.2.trans_lt (inv_pos.mpr hm.1)⟩
    have hminus : (n : ℝ) * klInfMinusUnit Phat m ≤
        sSup ((fun l : ℝ ↦ Real.log (∏ t ∈ Finset.range n, (1 + l * (X t ω - m)))) ''
          Set.Icc (-(1 - m)⁻¹) m⁻¹) := by
      rw [klInfMinusUnit_eq_sSup_dualPayoff hPhat hm.1, ← le_div_iff₀' hn_pos]
      refine csSup_le ⟨0, 0, ⟨le_rfl, inv_pos.mpr hm.1⟩, dualPayoffObj_zero Phat m⟩ ?_
      rintro _ ⟨l, hl, rfl⟩
      rw [le_div_iff₀' hn_pos]
      exact hsup_eq ⟨(neg_lt_zero.mpr (inv_pos.mpr (sub_pos.mpr hm.2))).trans_le hl.1, hl.2⟩
    rw [mul_max_of_nonneg _ _ hn_pos.le]
    exact max_le hplus hminus

/-- Exponential growth of betting wealth in terms of empirical information projections
(`eq:ci-upper-bound-proof-0`, `newMain.tex:1108`). -/
theorem exp_klInf_sub_regret_le_bettingWealth {Ω : Type*} (X : ℕ → Ω → ℝ)
    (lam : ℝ → ℕ → Ω → ℝ) {m r : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) {ω : Ω}
    (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) (hw : 0 < bettingWealth X lam m n ω)
    (hreg : bettingRegret X lam m n ω ≤ r) :
    Real.exp ((n : ℝ) * max (klInfPlusUnit (empiricalSampleMeasure X n ω) m)
        (klInfMinusUnit (empiricalSampleMeasure X n ω) m) - r) ≤
      bettingWealth X lam m n ω := by
  have hsup := mul_klInf_le_sSup_log_prod X hm n ω hX
  rw [bettingRegret_def] at hreg
  calc Real.exp ((n : ℝ) * max (klInfPlusUnit (empiricalSampleMeasure X n ω) m)
          (klInfMinusUnit (empiricalSampleMeasure X n ω) m) - r)
      ≤ Real.exp (Real.log (bettingWealth X lam m n ω)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = bettingWealth X lam m n ω := Real.exp_log hw

/-- Exponential growth of betting wealth in terms of `hatKLPlus` and `hatKLMinus` (`newMain.tex:
1109`) whenever the population optimal bets lie strictly inside the payoff positivity domain
(e.g. when `|optBetPlus P m| < 1` and `|optBetMinus P m| < 1`). -/
theorem exp_hatKL_sub_regret_le_bettingWealth {Ω : Type*} (P : Measure ℝ) (X : ℕ → Ω → ℝ)
    (lam : ℝ → ℕ → Ω → ℝ) {m r : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) {ω : Ω}
    (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) (hw : 0 < bettingWealth X lam m n ω)
    (hreg : bettingRegret X lam m n ω ≤ r)
    (hp_pos : ∀ t < n, 0 < 1 + optBetPlus P m * (X t ω - m))
    (hm_pos : ∀ t < n, 0 < 1 + optBetMinus P m * (X t ω - m)) :
    Real.exp ((n : ℝ) * max (hatKLPlus P X m n ω) (hatKLMinus P X m n ω) - r) ≤
      bettingWealth X lam m n ω := by
  have hp_mem : optBetPlus P m ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹ :=
    ⟨(optBetPlus_mem_Icc P hm.2).1, (optBetPlus_nonpos P hm.2).trans (inv_pos.mpr hm.1).le⟩
  have hm_mem : optBetMinus P m ∈ Set.Icc (-(1 - m)⁻¹) m⁻¹ :=
    ⟨(neg_nonpos.mpr (inv_nonneg.mpr (sub_pos.mpr hm.2).le)).trans (optBetMinus_nonneg P hm.1),
      (optBetMinus_mem_Icc P hm.1).2⟩
  have hplus : (n : ℝ) * hatKLPlus P X m n ω ≤
      sSup ((fun l : ℝ ↦ Real.log (∏ t ∈ Finset.range n, (1 + l * (X t ω - m)))) ''
        Set.Icc (-(1 - m)⁻¹) m⁻¹) := by
    have hsup := sum_log_one_add_le_sSup_log_prod X hm n ω hX hp_mem hp_pos
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hsup
    · rwa [hatKLPlus_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  have hminus : (n : ℝ) * hatKLMinus P X m n ω ≤
      sSup ((fun l : ℝ ↦ Real.log (∏ t ∈ Finset.range n, (1 + l * (X t ω - m)))) ''
        Set.Icc (-(1 - m)⁻¹) m⁻¹) := by
    have hsup := sum_log_one_add_le_sSup_log_prod X hm n ω hX hm_mem hm_pos
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simpa using hsup
    · rwa [hatKLMinus_def, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  have hmax : (n : ℝ) * max (hatKLPlus P X m n ω) (hatKLMinus P X m n ω) ≤
      sSup ((fun l : ℝ ↦ Real.log (∏ t ∈ Finset.range n, (1 + l * (X t ω - m)))) ''
        Set.Icc (-(1 - m)⁻¹) m⁻¹) := by
    rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg n)]; exact max_le hplus hminus
  rw [bettingRegret_def] at hreg
  calc Real.exp ((n : ℝ) * max (hatKLPlus P X m n ω) (hatKLMinus P X m n ω) - r)
      ≤ Real.exp (Real.log (bettingWealth X lam m n ω)) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = bettingWealth X lam m n ω := Real.exp_log hw

private lemma integral_le_klInfPlusUnitInv {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {x : ℝ} (hx : 0 < x) :
    ∫ y, y ∂P ≤ klInfPlusUnitInv P x := by
  classical
  rw [klInfPlusUnitInv_def]
  split_ifs with hne
  · refine le_csInf hne fun m hm ↦ ?_
    by_contra hlt; push Not at hlt
    have h0 := InformationTheory.klInfGe_eq_zero_of_le_integral hP hlt.le
    exact not_lt_of_ge hm.2 (h0 ▸ ENNReal.ofReal_pos.mpr hx)
  · exact (integral_mem_Icc hP).2

lemma klInfMinusUnitInv_le_klInfPlusUnitInv {P : Measure ℝ} [IsProbabilityMeasure P]
    (hP : ∀ᵐ x ∂P, x ∈ Set.Icc (0 : ℝ) 1) {x : ℝ} (hx : 0 < x) :
    klInfMinusUnitInv P x ≤ ∫ y, y ∂P ∧ ∫ y, y ∂P ≤ klInfPlusUnitInv P x := by
  have _ : IsProbabilityMeasure (P.map (fun t : ℝ ↦ 1 - t)) := isProb_map_one_sub P
  have h1 := integral_le_klInfPlusUnitInv (ae_Icc_map_one_sub hP) hx
  rw [integral_map_one_sub hP, ← sub_le_sub_iff_left (1 : ℝ)] at h1
  rw [klInfMinusUnitInv_eq_one_sub_klInfPlusUnitInv_map_one_sub]
  exact ⟨by linarith, integral_le_klInfPlusUnitInv hP hx⟩

private lemma klInfPlusUnitInv_dirac_one {x : ℝ} (hx : 0 < x) :
    klInfPlusUnitInv (Measure.dirac 1) x = 1 := by
  classical
  have hempty : ¬ {m ∈ Set.Icc (0 : ℝ) 1 |
      ENNReal.ofReal x ≤ InformationTheory.klInfGe (Measure.dirac 1) m}.Nonempty := by
    rintro ⟨m, hm1, hm2⟩
    have h0 : InformationTheory.klInfGe (Measure.dirac 1) m = 0 :=
      InformationTheory.klInfGe_eq_zero_of_le_integral (by simp) (by simpa using hm1.2)
    rw [h0] at hm2
    exact not_lt_of_ge hm2 (ENNReal.ofReal_pos.mpr hx)
  rw [klInfPlusUnitInv_def, ite_eq_right hempty]

private lemma klInfMinusUnitInv_dirac_zero {x : ℝ} (hx : 0 < x) :
    klInfMinusUnitInv (Measure.dirac 0) x = 0 := by
  classical
  have hempty : ¬ {m ∈ Set.Icc (0 : ℝ) 1 |
      ENNReal.ofReal x ≤ InformationTheory.klInfLe (Measure.dirac 0) m}.Nonempty := by
    rintro ⟨m, hm1, hm2⟩
    have h0 : InformationTheory.klInfLe (Measure.dirac 0) m = 0 :=
      InformationTheory.klInfLe_eq_zero_of_integral_le (by simp) (by simpa using hm1.1)
    rw [h0] at hm2
    exact not_lt_of_ge hm2 (ENNReal.ofReal_pos.mpr hx)
  rw [klInfMinusUnitInv_def, ite_eq_right hempty]

private lemma mem_bettingCIExt_mixture_zero {Ω : Type*} {X : ℕ → Ω → ℝ} {α : ℝ}
    {n : ℕ} {ω : Ω} (h : (0 : ℝ) ∈ bettingCIExt (mixtureWealthExt X) (α / 3) n ω) :
    ∀ i < n, X i ω = 0 := by
  rw [mem_bettingCIExt_iff, mixtureWealthExt_def, ite_eq_left rfl] at h
  have hlt := h.2
  split_ifs at hlt with hall
  · exact hall
  · exact absurd hlt not_top_lt

private lemma mem_bettingCIExt_mixture_one {Ω : Type*} {X : ℕ → Ω → ℝ} {α : ℝ}
    {n : ℕ} {ω : Ω} (h : (1 : ℝ) ∈ bettingCIExt (mixtureWealthExt X) (α / 3) n ω) :
    ∀ i < n, X i ω = 1 := by
  rw [mem_bettingCIExt_iff, mixtureWealthExt_def, ite_eq_right one_ne_zero, ite_eq_left rfl] at h
  have hlt := h.2
  split_ifs at hlt with hall
  · exact hall
  · exact absurd hlt not_top_lt

/-- Sharp Theorem 2 Part 1 (`prop:betting-ci-width`, `eq:ci-random-upper-bound`): random
empirical-KL width bound for the continuous mixture betting CI with `log(3n^2/α)/n`. -/
theorem prop_betting_ci_width_random_sharp {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {ω : Ω} (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1)
    (μ : ℝ) :
    let Phat := empiricalSampleMeasure X n ω
    let x := Real.log (3 * (n : ℝ) ^ 2 / α) / n
    ciWidth (bettingCIExt (mixtureWealthExt X) (α / 3) n ω) ≤
      2 * max (klInfPlusUnitInv Phat x - μ) (μ - klInfMinusUnitInv Phat x) := by
  intro Phat x
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hx_pos : 0 < x := div_pos (log_three_mul_sq_div_pos hn hα) hn_real_pos
  have _ : IsProbabilityMeasure Phat := isProbabilityMeasure_empiricalSampleMeasure X n ω
  have hPhat : ∀ᵐ y ∂Phat, y ∈ Set.Icc (0 : ℝ) 1 := ae_mem_Icc_empiricalSampleMeasure X n ω hX
  have hLU := klInfMinusUnitInv_le_klInfPlusUnitInv hPhat hx_pos
  have hsub : bettingCIExt (mixtureWealthExt X) (α / 3) n ω ⊆
      Set.Icc (klInfMinusUnitInv Phat x) (klInfPlusUnitInv Phat x) := by
    intro m hm
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [show Phat = Measure.dirac 0 from empiricalSampleMeasure_eq_dirac_of_const X hn_pos ω
          (mem_bettingCIExt_mixture_zero hm), klInfMinusUnitInv_dirac_zero hx_pos]
      exact ⟨le_rfl, (klInfPlusUnitInv_mem_Icc _ x).1⟩
    · rcases eq_or_ne m 1 with rfl | hm1
      · rw [show Phat = Measure.dirac 1 from empiricalSampleMeasure_eq_dirac_of_const X hn_pos ω
            (mem_bettingCIExt_mixture_one hm), klInfPlusUnitInv_dirac_one hx_pos]
        exact ⟨(klInfMinusUnitInv_mem_Icc _ x).2, le_rfl⟩
      · rw [mem_bettingCIExt_iff] at hm
        have hm01 := hm.1
        have hmIoo : m ∈ Set.Ioo (0 : ℝ) 1 :=
          ⟨lt_of_le_of_ne hm01.1 hm0.symm, lt_of_le_of_ne hm01.2 hm1⟩
        have hw_lt : mixtureWealth X m n ω < 3 / α := by
          have h := hm.2
          rwa [mixtureWealthExt_of_mem_Ioo X hmIoo n ω, div_div_eq_mul_div, one_mul,
            ENNReal.ofReal_lt_ofReal_iff (div_pos (by norm_num) hα.1)] at h
        have hreg : bettingRegret X (mixtureBet X) m n ω ≤ 2 * Real.log n :=
          (bettingRegret_mixtureBet_le_log_succ X hmIoo n hX).trans (log_succ_le_two_mul_log hn)
        have hexp := exp_klInf_sub_regret_le_bettingWealth X (mixtureBet X) hmIoo n hX
          (by rw [bettingWealth_mixtureBet_eq X hmIoo hX]; exact mixtureWealth_pos X hmIoo hX) hreg
        rw [bettingWealth_mixtureBet_eq X hmIoo hX] at hexp
        have hlt_log := Real.lt_log_iff_exp_lt (div_pos (by norm_num) hα.1) |>.mpr
          (hexp.trans_lt hw_lt)
        have hmax_lt : max (klInfPlusUnit Phat m) (klInfMinusUnit Phat m) < x := by
          dsimp only [x]; rw [lt_div_iff₀' hn_real_pos]
          linarith [log_three_mul_sq_div_eq hn_pos hα.1]
        exact ⟨klInfMinusUnitInv_le_of_lt hPhat ⟨hmIoo.1, hm01.2⟩
            ((le_max_right _ _).trans_lt hmax_lt),
          le_klInfPlusUnitInv_of_lt hPhat ⟨hm01.1, hmIoo.2⟩
            ((le_max_left _ _).trans_lt hmax_lt)⟩
  calc ciWidth (bettingCIExt (mixtureWealthExt X) (α / 3) n ω)
      ≤ klInfPlusUnitInv Phat x - klInfMinusUnitInv Phat x :=
        ciWidth_le_sub (hLU.1.trans hLU.2) hsub
    _ = (klInfPlusUnitInv Phat x - μ) + (μ - klInfMinusUnitInv Phat x) := by ring
    _ ≤ 2 * max (klInfPlusUnitInv Phat x - μ) (μ - klInfMinusUnitInv Phat x) := by
        linarith [le_max_left (klInfPlusUnitInv Phat x - μ) (μ - klInfMinusUnitInv Phat x),
          le_max_right (klInfPlusUnitInv Phat x - μ) (μ - klInfMinusUnitInv Phat x)]

/-- Literal `eq:ci-random-upper-bound` (`newMain.tex:372`): immediate corollary of
`prop_betting_ci_width_random_sharp` using monotonicity/antitonicity of the inverse
information projections since `log(3n^2/α)/n ≤ log(3n^2/α)`. -/
theorem prop_betting_ci_width_random {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {ω : Ω} (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1)
    (μ : ℝ) :
    let Phat := empiricalSampleMeasure X n ω
    let x := Real.log (3 * (n : ℝ) ^ 2 / α)
    ciWidth (bettingCIExt (mixtureWealthExt X) (α / 3) n ω) ≤
      2 * max (klInfPlusUnitInv Phat x - μ) (μ - klInfMinusUnitInv Phat x) := by
  intro Phat x
  have _ : IsProbabilityMeasure Phat := isProbabilityMeasure_empiricalSampleMeasure X n ω
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hdiv_le : x / n ≤ x := div_le_self (log_three_mul_sq_div_pos hn hα).le h1n
  have hplus := klInfPlusUnitInv_mono Phat hdiv_le
  have hminus := klInfMinusUnitInv_anti Phat hdiv_le
  refine (prop_betting_ci_width_random_sharp X hn hα hX μ).trans
    (mul_le_mul_of_nonneg_left (max_le_max (by linarith) (by linarith)) (by norm_num))

end ExponentialGrowthAndRandomBound

/-! ### 3. Coarse Outer CI Enclosure (`lemma:coarse-betting-CI`, `newMain.tex:1116–1123`) -/

section CoarseBettingCI

private lemma mixtureWealth_const_one_eq {m : ℝ} (hm : m ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) :
    mixtureWealth (fun (_ : ℕ) (_ : Unit) ↦ (1 : ℝ)) m n () = (m ^ n * ((n : ℝ) + 1))⁻¹ := by
  have hm0 : 0 < m := hm.1
  have hm1 : 0 < 1 - m := sub_pos.mpr hm.2
  rw [mixtureWealth_def]
  have hfn : ∀ l : ℝ, ∏ _i ∈ Finset.range n, (1 + l * ((1 : ℝ) - m)) =
      (1 + l * (1 - m)) ^ n := fun l ↦ by simp
  simp_rw [hfn]
  have hcomp := intervalIntegral.integral_comp_mul_add (fun u : ℝ ↦ u ^ n)
    (a := -(1 - m)⁻¹) (b := m⁻¹) hm1.ne' (1 : ℝ)
  have hlo : (1 - m) * (-(1 - m)⁻¹) + 1 = 0 := by field_simp [hm1.ne']; ring
  have hhi : (1 - m) * m⁻¹ + 1 = m⁻¹ := by field_simp [hm0.ne', hm1.ne']; ring
  rw [hlo, hhi, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, smul_eq_mul] at hcomp
  have hint : (∫ l in (-(1 - m)⁻¹)..m⁻¹, (1 + l * (1 - m)) ^ n) =
      ∫ x in (-(1 - m)⁻¹)..m⁻¹, ((1 - m) * x + 1) ^ n := by
    congr 1; ext l; ring
  have hpow : (∫ l in (-(1 - m)⁻¹)..m⁻¹, (1 + l * (1 - m)) ^ n) =
      (1 - m)⁻¹ * (m⁻¹ ^ (n + 1) / ((n : ℝ) + 1)) := by
    rw [hint]; exact hcomp
  have hlen : (1 - m)⁻¹ + m⁻¹ = (m * (1 - m))⁻¹ := by field_simp [hm0.ne', hm1.ne']; ring
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [hpow, hlen, pow_succ, inv_pow]
  field_simp [hm0.ne', hm1.ne', hn1]

/-- Standard-Lean-axioms refutation of the literal `σ̂_n` factor in `lemma:coarse-betting-CI`
(`newMain.tex:1120, 1228`): for every `c : ℝ` and `α ∈ (0, 1)`, no threshold `N : ℕ` makes the
`σ̂_n` outer CI bound hold for all `n ≥ N` on `[0, 1]`-valued sequences, as witnessed by `X_t ≡ 1`
(`σ̂_n = 0`), `n = max N 2`, and
`m = 1 - 1 / (4 * n) ∈ bettingCIExt (mixtureWealthExt X) (α / 3) n ()`. -/
theorem not_lemma_coarse_betting_CI_sigma_factor :
    ∀ (c : ℝ) (α : ℝ), α ∈ Set.Ioo (0 : ℝ) 1 →
      ¬ (∀ (X : ℕ → Unit → ℝ), (∀ t, X t () ∈ Set.Icc (0 : ℝ) 1) →
          ∃ N : ℕ, ∀ (n : ℕ), N ≤ n →
            ∀ m ∈ bettingCIExt (mixtureWealthExt X) (α / 3) n (),
              |m - sampleMeanPrefix X n ()| ≤
                Real.sqrt (empVariancePlugIn X n ()) *
                  Real.sqrt (2 * Real.log (3 * (n : ℝ) ^ c / α) / n)) := by
  intro _ α hα hclaim
  let X : ℕ → Unit → ℝ := fun _ _ ↦ 1
  have hX : ∀ t, X t () ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦ ⟨zero_le_one, le_rfl⟩
  obtain ⟨N, hN⟩ := hclaim X hX
  let n : ℕ := max N 2
  have hn2 : 2 ≤ n := le_max_right N 2
  have hNn : N ≤ n := le_max_left N 2
  have hn2_real : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn_pos : (0 : ℝ) < n := by linarith
  let m : ℝ := 1 - 1 / (4 * (n : ℝ))
  have hm0 : 0 < m := by
    dsimp [m]
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  have hm1 : m < 1 := by
    dsimp [m]
    linarith [show (0 : ℝ) < 1 / (4 * (n : ℝ)) from by positivity]
  have hm : m ∈ Set.Ioo (0 : ℝ) 1 := ⟨hm0, hm1⟩
  have hpow_ind : ∀ k : ℕ, 1 - (k : ℝ) * (1 / (4 * (n : ℝ))) ≤ m ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hmul := mul_le_mul_of_nonneg_right ih hm0.le
      have hnn : 0 ≤ (k : ℝ) * (1 / (4 * (n : ℝ))) ^ 2 := by positivity
      have hexp : (1 - (k : ℝ) * (1 / (4 * (n : ℝ)))) * m =
          1 - ((k : ℝ) + 1) * (1 / (4 * (n : ℝ))) +
            (k : ℝ) * (1 / (4 * (n : ℝ))) ^ 2 := by
        dsimp [m]; ring
      have hstep : 1 - ((k + 1 : ℕ) : ℝ) * (1 / (4 * (n : ℝ))) ≤
          (1 - (k : ℝ) * (1 / (4 * (n : ℝ)))) * m := by
        push_cast; linarith [hnn, hexp]
      exact hstep.trans (hmul.trans_eq (pow_succ m k).symm)
  have hmn_ge : (3 / 4 : ℝ) ≤ m ^ n := by
    have h34 : (1 : ℝ) - (n : ℝ) * (1 / (4 * (n : ℝ))) = 3 / 4 := by
      field_simp [hn_pos.ne']; ring
    exact h34.symm.trans_le (hpow_ind n)
  have hmix : mixtureWealth X m n () < 3 / α := by
    dsimp only [X]
    rw [mixtureWealth_const_one_eq hm n, ← one_div]
    have hle1 : 1 / (m ^ n * ((n : ℝ) + 1)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith [hmn_ge, hn2_real])
    have h3α : (1 : ℝ) < 3 / α := (one_lt_div hα.1).mpr (by linarith [hα.2])
    exact hle1.trans_lt h3α
  have hmem : m ∈ bettingCIExt (mixtureWealthExt X) (α / 3) n () := by
    rw [mem_bettingCIExt_iff]
    refine ⟨⟨hm0.le, hm1.le⟩, ?_⟩
    rw [mixtureWealthExt_of_mem_Ioo X hm n (), div_div_eq_mul_div, one_mul]
    exact (ENNReal.ofReal_lt_ofReal_iff (div_pos (by norm_num) hα.1)).mpr hmix
  have hbound := hN n hNn m hmem
  have hvar : empVariancePlugIn X n () = 0 := by
    rw [empVariancePlugIn_def]; exact ProbabilityTheory.sampleVariance_const 1
  have hmean : sampleMeanPrefix X n () = 1 := by
    rw [sampleMeanPrefix_apply]
    dsimp only [X]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, div_self hn_pos.ne']
  rw [hvar, Real.sqrt_zero, zero_mul, hmean] at hbound
  exact not_lt_of_ge hbound (abs_pos.mpr (sub_ne_zero.mpr hm1.ne))

/-- Outer coarse band radius `b_n(n, α) = 2 √(2 log(3n^2/α) / n)` (`newMain.tex:1122`). -/
noncomputable def coarseBandRadius (n : ℕ) (α : ℝ) : ℝ :=
  2 * Real.sqrt (2 * Real.log (3 * (n : ℝ) ^ 2 / α) / n)

lemma coarseBandRadius_def (n : ℕ) (α : ℝ) :
    coarseBandRadius n α = 2 * Real.sqrt (2 * Real.log (3 * (n : ℝ) ^ 2 / α) / n) := by rfl

lemma coarseBandRadius_nonneg (n : ℕ) (α : ℝ) : 0 ≤ coarseBandRadius n α := by
  rw [coarseBandRadius_def]; positivity

/-- Repaired deterministic **Lemma 5** (`lemma:coarse-betting-CI`): every `m` in the level-`(1 -
α/3)` mixture betting CI satisfies `|m - μ̂_n| ≤ 2 √(log(3n^2/α)/n)` for all `n ≥ 2`. -/
theorem lemma_coarse_betting_CI {Ω : Type*} (X : ℕ → Ω → ℝ) {n : ℕ} (hn : 2 ≤ n)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) {ω : Ω} (hX : ∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1)
    {m : ℝ} (hm : m ∈ bettingCIExt (mixtureWealthExt X) (α / 3) n ω) :
    |m - sampleMeanPrefix X n ω| ≤ 2 * Real.sqrt (Real.log (3 * (n : ℝ) ^ 2 / α) / n) := by
  have hn_pos : 0 < n := by omega
  have hn_real_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
  have hlog_nn : 0 ≤ Real.log (3 * (n : ℝ) ^ 2 / α) / n :=
    div_nonneg (log_three_mul_sq_div_pos hn hα).le hn_real_pos.le
  rcases eq_or_ne m 0 with rfl | hm0
  · have hmean : sampleMeanPrefix X n ω = 0 := by
      have hall := mem_bettingCIExt_mixture_zero hm
      rw [sampleMeanPrefix_apply, Finset.sum_eq_zero (fun t ht ↦ hall t (Finset.mem_range.mp ht)),
        zero_div]
    rw [hmean, sub_self, abs_zero]; positivity
  · rcases eq_or_ne m 1 with rfl | hm1
    · have hmean : sampleMeanPrefix X n ω = 1 := by
        have hall := mem_bettingCIExt_mixture_one hm
        rw [sampleMeanPrefix_apply,
          Finset.sum_congr rfl (fun t ht ↦ hall t (Finset.mem_range.mp ht)),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, div_self hn_real_pos.ne']
      rw [hmean, sub_self, abs_zero]; positivity
    · rw [mem_bettingCIExt_iff] at hm
      have hm01 := hm.1
      have hmIoo : m ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne hm01.1 hm0.symm, lt_of_le_of_ne hm01.2 hm1⟩
      have hw_lt : mixtureWealth X m n ω < 3 / α := by
        have h := hm.2
        rwa [mixtureWealthExt_of_mem_Ioo X hmIoo n ω, div_div_eq_mul_div, one_mul,
          ENNReal.ofReal_lt_ofReal_iff (div_pos (by norm_num) hα.1)] at h
      let μhat := sampleMeanPrefix X n ω
      have hμhat : μhat ∈ Set.Icc (0 : ℝ) 1 := by
        rw [show μhat = (∑ t ∈ Finset.range n, X t ω) / n from sampleMeanPrefix_apply X n ω]
        refine ⟨div_nonneg (Finset.sum_nonneg fun t ht ↦ (hX t (Finset.mem_range.mp ht)).1)
          hn_real_pos.le, (div_le_one hn_real_pos).mpr ?_⟩
        calc ∑ t ∈ Finset.range n, X t ω ≤ ∑ _t ∈ Finset.range n, (1 : ℝ) :=
              Finset.sum_le_sum fun t ht ↦ (hX t (Finset.mem_range.mp ht)).2
          _ = n := by simp
      let Δhat := μhat - m
      let lam := Δhat / 2
      have hΔ_abs : |Δhat| ≤ 1 := abs_sub_le_one_Icc hμhat hm01
      have hlam_abs : |lam| ≤ 1 / 2 := by
        dsimp [lam]; rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hlam_mem : lam ∈ Set.Ioo (-(1 - m)⁻¹) m⁻¹ := by
        have h1m : 1 < (1 - m)⁻¹ := (one_lt_inv₀ (sub_pos.mpr hmIoo.2)).mpr (by linarith [hmIoo.1])
        have hm_inv : 1 < m⁻¹ := (one_lt_inv₀ hmIoo.1).mpr hmIoo.2
        have hb := abs_le.mp hlam_abs
        exact ⟨by linarith, by linarith⟩
      have hfac_pos : ∀ t < n, 0 < 1 + lam * (X t ω - m) := fun t ht ↦
        one_add_mul_sub_pos_of_mem_Icc_Ioo hmIoo hlam_mem (hX t ht)
      have hlog_sum : (n : ℝ) * Δhat ^ 2 / 4 ≤
          ∑ t ∈ Finset.range n, Real.log (1 + lam * (X t ω - m)) := by
        have hterm : ∀ t ∈ Finset.range n,
            lam * (X t ω - m) - lam ^ 2 * (X t ω - m) ^ 2 ≤
              Real.log (1 + lam * (X t ω - m)) := fun t ht ↦ by
          have hxm := abs_sub_le_one_Icc (hX t (Finset.mem_range.mp ht)) hm01
          have hu : |lam * (X t ω - m)| ≤ 1 / 2 := by
            rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg lam) hxm).trans hlam_abs
          have h := log_one_add_ge_sub_sq_of_abs_le_half hu
          rwa [mul_pow] at h
        have hsum_ge := Finset.sum_le_sum hterm
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum_ge
        have hsum_diff : ∑ t ∈ Finset.range n, (X t ω - m) = (n : ℝ) * Δhat := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hμeq : ∑ t ∈ Finset.range n, X t ω = (n : ℝ) * μhat := by
            rw [show μhat = (∑ t ∈ Finset.range n, X t ω) / n from sampleMeanPrefix_apply X n ω]
            field_simp [hn_real_pos.ne']
          rw [hμeq]; ring
        have hsum_sq : ∑ t ∈ Finset.range n, (X t ω - m) ^ 2 ≤ (n : ℝ) := by
          calc ∑ t ∈ Finset.range n, (X t ω - m) ^ 2 ≤ ∑ _t ∈ Finset.range n, (1 : ℝ) :=
                Finset.sum_le_sum fun t ht ↦ by
                  have hxm := abs_sub_le_one_Icc (hX t (Finset.mem_range.mp ht)) hm01
                  rw [← sq_abs]; nlinarith [abs_nonneg (X t ω - m)]
            _ = n := by simp
        have hsq_le : lam ^ 2 * ∑ t ∈ Finset.range n, (X t ω - m) ^ 2 ≤ lam ^ 2 * n :=
          mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg lam)
        have hquad : lam * ((n : ℝ) * Δhat) - lam ^ 2 * n = (n : ℝ) * Δhat ^ 2 / 4 := by
          dsimp [lam]; ring
        rw [hsum_diff] at hsum_ge
        linarith
      have hsup_ge := hlog_sum.trans
        (sum_log_one_add_le_sSup_log_prod X hmIoo n ω hX ⟨hlam_mem.1.le, hlam_mem.2.le⟩ hfac_pos)
      have hreg : bettingRegret X (mixtureBet X) m n ω ≤ 2 * Real.log n :=
        (bettingRegret_mixtureBet_le_log_succ X hmIoo n hX).trans (log_succ_le_two_mul_log hn)
      rw [bettingRegret_def, bettingWealth_mixtureBet_eq X hmIoo hX] at hreg
      have hlog_lt := Real.log_lt_log (mixtureWealth_pos X hmIoo hX) hw_lt
      have hmul_lt : (n : ℝ) * Δhat ^ 2 / 4 < Real.log (3 * (n : ℝ) ^ 2 / α) := by
        linarith [log_three_mul_sq_div_eq hn_pos hα.1]
      have hsq_lt : Δhat ^ 2 ≤ 4 * (Real.log (3 * (n : ℝ) ^ 2 / α) / n) := by
        rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 4)] at hmul_lt
        rw [mul_div_assoc', le_div_iff₀ hn_real_pos]; linarith
      have hsqrt := Real.sqrt_le_sqrt hsq_lt
      rw [Real.sqrt_sq_eq_abs, show (4 : ℝ) * (Real.log (3 * (n : ℝ) ^ 2 / α) / n) =
          2 ^ 2 * (Real.log (3 * (n : ℝ) ^ 2 / α) / n) by norm_num,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)] at hsqrt
      simpa [Δhat, μhat, abs_sub_comm] using hsqrt

lemma coarse_band_plus_hoeffding_le {n : ℕ} (hn : 2 ≤ n) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    2 * Real.sqrt (Real.log (3 * (n : ℝ) ^ 2 / α) / n) +
        Real.sqrt (Real.log (6 / α) / (2 * n)) ≤ coarseBandRadius n α := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hlog_le : Real.log (6 / α) ≤ Real.log (3 * (n : ℝ) ^ 2 / α) := by
    have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    exact Real.log_le_log (div_pos (by norm_num) hα.1)
      (div_le_div_of_nonneg_right (by nlinarith) hα.1.le)
  have hsqrt_le : Real.sqrt (Real.log (6 / α) / (2 * n)) ≤
      Real.sqrt (Real.log (3 * (n : ℝ) ^ 2 / α) / n) / Real.sqrt 2 := by
    have h1 : Real.log (6 / α) / (2 * n) ≤ (Real.log (3 * (n : ℝ) ^ 2 / α) / n) / 2 := by
      rw [div_div, mul_comm (n : ℝ) 2]; exact div_le_div_of_nonneg_right hlog_le (by positivity)
    exact (Real.sqrt_le_sqrt h1).trans_eq
      (Real.sqrt_div (div_nonneg (log_three_mul_sq_div_pos hn hα).le hn_pos.le) 2)
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2s2 : 2 * Real.sqrt 2 ≤ 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    calc 2 * Real.sqrt 2 = Real.sqrt (2 ^ 2 * 2) := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      _ ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
  have hconst : (2 : ℝ) + 1 / Real.sqrt 2 ≤ 2 * Real.sqrt 2 := by
    refine le_of_mul_le_mul_right ?_ hs2
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    calc (2 + 1 / Real.sqrt 2) * Real.sqrt 2 = 2 * Real.sqrt 2 + 1 := by
          field_simp [hs2.ne']
      _ ≤ 4 := by linarith
      _ = (2 * Real.sqrt 2) * Real.sqrt 2 := by nlinarith [hsq2]
  calc 2 * Real.sqrt (Real.log (3 * (n : ℝ) ^ 2 / α) / n) +
        Real.sqrt (Real.log (6 / α) / (2 * n))
      ≤ (2 + 1 / Real.sqrt 2) * Real.sqrt (Real.log (3 * (n : ℝ) ^ 2 / α) / n) := by
        linarith [show Real.sqrt (Real.log (3 * (n : ℝ) ^ 2 / α) / n) / Real.sqrt 2 =
          (1 / Real.sqrt 2) * Real.sqrt (Real.log (3 * (n : ℝ) ^ 2 / α) / n) by ring]
    _ ≤ (2 * Real.sqrt 2) * Real.sqrt (Real.log (3 * (n : ℝ) ^ 2 / α) / n) :=
        mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)
    _ = coarseBandRadius n α := by
        rw [coarseBandRadius_def, mul_assoc, ← Real.sqrt_mul (by norm_num),
          show (2 : ℝ) * (Real.log (3 * (n : ℝ) ^ 2 / α) / n) =
            2 * Real.log (3 * (n : ℝ) ^ 2 / α) / n by ring]

/-- Good prefix event `E₁` for `lemma:coarse-betting-CI` (`newMain.tex:1120–1121`): all `n`
observations lie in `[0, 1]` and the sample mean is within `√(log(6/α) / (2n))` of `μ`. -/
def coarseGoodEvent {Ω : Type*} (X : ℕ → Ω → ℝ) (μ α : ℝ) (n : ℕ) : Set Ω :=
  {ω | (∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) ∧
    |sampleMeanPrefix X n ω - μ| ≤ Real.sqrt (Real.log (6 / α) / (2 * n))}

lemma mem_coarseGoodEvent_iff {Ω : Type*} (X : ℕ → Ω → ℝ) (μ α : ℝ) (n : ℕ) {ω : Ω} :
    ω ∈ coarseGoodEvent X μ α n ↔
      (∀ t < n, X t ω ∈ Set.Icc (0 : ℝ) 1) ∧
        |sampleMeanPrefix X n ω - μ| ≤ Real.sqrt (Real.log (6 / α) / (2 * n)) := by
  exact Iff.rfl

lemma measurableSet_coarseGoodEvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k)) (μ α : ℝ) (n : ℕ) :
    MeasurableSet (coarseGoodEvent X μ α n) := by
  have heq : coarseGoodEvent X μ α n =
      (⋂ t ∈ Finset.range n, {ω | X t ω ∈ Set.Icc (0 : ℝ) 1}) ∩
        {ω | |sampleMeanPrefix X n ω - μ| ≤ Real.sqrt (Real.log (6 / α) / (2 * n))} := by
    ext ω; simp [coarseGoodEvent, Finset.mem_range]
  rw [heq]
  refine MeasurableSet.inter (Finset.measurableSet_biInter _ fun t _ ↦ (hX t) measurableSet_Icc) ?_
  rw [show {ω | |sampleMeanPrefix X n ω - μ| ≤ Real.sqrt (Real.log (6 / α) / (2 * n))} =
      {ω | |(∑ i ∈ Finset.range n, X i ω) / n - μ| ≤ Real.sqrt (Real.log (6 / α) / (2 * n))} by
    ext ω; simp [sampleMeanPrefix_apply]]
  exact measurableSet_le
    (continuous_abs.measurable.comp
      (((Finset.measurable_sum _ fun i _ ↦ hX i).div_const _).sub_const _))
    measurable_const

lemma measureReal_compl_coarseGoodEvent {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} [IsProbabilityMeasure PΩ] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X PΩ) (hX01 : ∀ k, ∀ᵐ ω ∂PΩ, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {μ α : ℝ} (hmean : ∀ k, ∫ ω, X k ω ∂PΩ = μ) {n : ℕ} (hn : 2 ≤ n)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    PΩ.real (coarseGoodEvent X μ α n)ᶜ ≤ α / 3 := by
  let t : ℝ := Real.sqrt (Real.log (6 / α) / (2 * n))
  have hlog_nn : 0 ≤ Real.log (6 / α) := Real.log_nonneg (by rw [one_le_div hα.1]; linarith [hα.2])
  have hn_pos : (0 : ℝ) < n := by positivity
  have hhoeff := hoeffding_unit_empiricalMean_le hX hindep hX01 (by omega : 0 < n) hmean
    (Real.sqrt_nonneg _) (t := t)
  have hexp_eq : 2 * Real.exp (-2 * (n : ℝ) * t ^ 2) = α / 3 := by
    have hsq : t ^ 2 = Real.log (6 / α) / (2 * n) :=
      Real.sq_sqrt (div_nonneg hlog_nn (by positivity))
    rw [hsq, show -2 * (n : ℝ) * (Real.log (6 / α) / (2 * n)) = -Real.log (6 / α) by
        field_simp [hn_pos.ne'],
      Real.exp_neg, Real.exp_log (div_pos (by norm_num) hα.1)]
    field_simp [hα.1.ne']; ring
  have hcompl_sub : (coarseGoodEvent X μ α n)ᶜ ⊆
      {ω | ¬ ∀ k < n, X k ω ∈ Set.Icc (0 : ℝ) 1} ∪
        {ω | t ≤ |(∑ k ∈ Finset.range n, X k ω) / n - μ|} := by
    intro ω hω
    by_cases hall : ∀ k < n, X k ω ∈ Set.Icc (0 : ℝ) 1
    · right
      have hnot : ¬ |sampleMeanPrefix X n ω - μ| ≤ t := fun hle ↦ hω ⟨hall, hle⟩
      push Not at hnot
      change t ≤ |(∑ k ∈ Finset.range n, X k ω) / n - μ|
      rw [← sampleMeanPrefix_apply X n ω]; exact hnot.le
    · exact Or.inl hall
  calc PΩ.real (coarseGoodEvent X μ α n)ᶜ
      ≤ PΩ.real ({ω | ¬ ∀ k < n, X k ω ∈ Set.Icc (0 : ℝ) 1} ∪
          {ω | t ≤ |(∑ k ∈ Finset.range n, X k ω) / n - μ|}) :=
        measureReal_mono hcompl_sub (measure_ne_top PΩ _)
    _ ≤ PΩ.real {ω | ¬ ∀ k < n, X k ω ∈ Set.Icc (0 : ℝ) 1} +
          PΩ.real {ω | t ≤ |(∑ k ∈ Finset.range n, X k ω) / n - μ|} :=
        measureReal_union_le _ _
    _ ≤ α / 3 := by
        rw [measureReal_not_forall_Icc_eq_zero hX01 n, zero_add]
        exact hhoeff.trans_eq hexp_eq

/-- High-probability `b_n` band (`E₁` in `lemma:coarse-betting-CI`, `newMain.tex:1122`): with
probability at least `1 - α / 3`, every `m ∈ C_n` satisfies `|m - μ| ≤ coarseBandRadius n α`. -/
theorem lemma_coarse_betting_CI_prob {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {PΩ : Measure Ω} [IsProbabilityMeasure PΩ] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hindep : iIndepFun X PΩ) (hX01 : ∀ k, ∀ᵐ ω ∂PΩ, X k ω ∈ Set.Icc (0 : ℝ) 1)
    {μ α : ℝ} (hmean : ∀ k, ∫ ω, X k ω ∂PΩ = μ) {n : ℕ} (hn : 2 ≤ n)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    1 - α / 3 ≤ PΩ.real {ω | ∀ m ∈ bettingCIExt (mixtureWealthExt X) (α / 3) n ω,
      |m - μ| ≤ coarseBandRadius n α} := by
  have hprob_good : 1 - α / 3 ≤ PΩ.real (coarseGoodEvent X μ α n) := by
    have hcompl := probReal_compl_eq_one_sub (μ := PΩ) (measurableSet_coarseGoodEvent hX μ α n)
    linarith [measureReal_compl_coarseGoodEvent hX hindep hX01 hmean hn hα]
  refine hprob_good.trans (measureReal_mono (fun ω hω m hm ↦ ?_) (measure_ne_top PΩ _))
  calc |m - μ| = |(m - sampleMeanPrefix X n ω) + (sampleMeanPrefix X n ω - μ)| := by ring_nf
    _ ≤ |m - sampleMeanPrefix X n ω| + |sampleMeanPrefix X n ω - μ| := abs_add_le _ _
    _ ≤ 2 * Real.sqrt (Real.log (3 * (n : ℝ) ^ 2 / α) / n) +
          Real.sqrt (Real.log (6 / α) / (2 * n)) :=
        add_le_add (lemma_coarse_betting_CI X hn hα hω.1 hm) hω.2
    _ ≤ coarseBandRadius n α := coarse_band_plus_hoeffding_le hn hα

end CoarseBettingCI


end Papers.arxiv_2310_01547
