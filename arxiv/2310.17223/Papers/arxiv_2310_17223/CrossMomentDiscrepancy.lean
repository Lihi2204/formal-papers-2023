module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Venugopal V. Veeravalli, Georgios
   Fellouris, George V. Moustakides, "Quickest Change Detection with Controlled Sensing",
   arXiv:2310.17223 (v1), https://arxiv.org/abs/2310.17223. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_17223.WindowedDriftBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries

/-!
# Counterexample to Diagonal Assumption A1 Sufficiency Without `AssumpA1Cross`

This module formalizes a concrete discrete model `crossMomentCounterexModel` on `𝓧 = ℕ`
(with counting dominating measure `Measure.count`, `𝔸 = Fin 2`, `Θ = Fin 2`) satisfying
`SupportEquiv`, diagonal `AssumpA1`, `AssumpA2`, and `AssumpA3`, yet violating cross-parameter
integrability and second-moment bounds (`AssumpA1Cross`). Specifically, under `Ppost M 1 0 A*` at
`w = 2, q = 1, 𝒩 = periodicExploreSet 2 1, n = 5` (`1 + 2 * 2 ≤ 5`, `5 ∉ 𝒩`), the adaptive
increment `ω ↦ llrStep M (mleθ M A* 2 5 ω) A* 5 ω` is neither `L¹`-integrable nor `L²`,
demonstrating why `AssumpA1Cross` is mathematically necessary for Lemma 4 (`lemma:LB on Exp`),
Proposition `th:appen`'s `L²` hypothesis in Theorem 2 (`th:aub`), and `wcc_asymptotic_optimality`.

All results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2310_17223.crossMomentCounterexModel`: concrete `ℕ`-valued `DensityModel`.
* `Papers.arxiv_2310_17223.crossMomentCounterexModel_assumptions`: satisfies `SupportEquiv`,
  `AssumpA1`, `AssumpA2`, and `AssumpA3`.
* `Papers.arxiv_2310_17223.counterexample_assumpA1_without_cross`: proves `¬ AssumpA1Cross M`,
  cross-`L¹` non-integrability of `B_0(0, 1)`, and non-integrability / non-`L²` of the adaptive
  LLR increment `llrStep M (mleθ M A* 2 5) A* 5` under `Ppost M 1 0 A*`.
-/

open Filter InformationTheory MeasureTheory PaperLib.MeasureTheory PaperLib.ProbabilityTheory
  Preorder ProbabilityTheory Set
open scoped ENNReal NNReal Topology

public section

namespace Papers.arxiv_2310_17223

section CrossMomentCounterexample

private lemma fin2_cases' (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma fin2_one_ne_zero' : (1 : Fin 2) ≠ 0 := by decide

private noncomputable def teleSeq (k : ℕ) : ℝ :=
  1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))

private lemma teleSeq_pos (k : ℕ) : 0 < teleSeq k := by
  unfold teleSeq; positivity

private lemma teleSeq_eq_sub (k : ℕ) :
    teleSeq k = 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
  unfold teleSeq
  have h1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h1, h2]
  ring

private lemma hasSum_teleSeq : HasSum teleSeq 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ (teleSeq_pos k).le)]
  have hsum (n : ℕ) : ∑ k ∈ Finset.range n, teleSeq k = 1 - 1 / ((n : ℝ) + 1) := by
    have htele : ∑ k ∈ Finset.range n, teleSeq k =
        ∑ k ∈ Finset.range n, (1 / ((k : ℝ) + 1) - 1 / ((k + 1 : ℕ) + 1 : ℝ)) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [teleSeq_eq_sub]; push_cast; ring
    rw [htele, Finset.sum_range_sub' (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) n]
    simp
  simp_rw [hsum]
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  simpa using tendsto_const_nhds.sub hinv

private lemma hasSum_halfPow : HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ (k + 1)) 1 := by
  have h : HasSum (fun k : ℕ ↦ (2 : ℝ)⁻¹ ^ k * (2 : ℝ)⁻¹) (2 * (2 : ℝ)⁻¹) := by
    simpa [one_div] using hasSum_geometric_two.mul_right (2 : ℝ)⁻¹
  convert h using 1
  · ext k; rw [pow_succ]
  · norm_num

private lemma lintegral_ofReal_eq_one_of_hasSum {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k)
    (hsum : HasSum f 1) :
    ∫⁻ k : ℕ, ENNReal.ofReal (f k) ∂Measure.count = 1 := by
  rw [lintegral_count, ← ENNReal.ofReal_tsum_of_nonneg hf_nn hsum.summable, hsum.tsum_eq,
    ENNReal.ofReal_one]

private lemma hasSum_pert_tele {a b : ℝ} (hab : a + b = 1 / 2 + 1 / 6) :
    HasSum (fun k : ℕ ↦ if k = 0 then a else if k = 1 then b else teleSeq k) 1 := by
  have hfin : (fun k : ℕ ↦ if k = 0 then a else if k = 1 then b else teleSeq k) =
      fun k ↦ teleSeq k +
        ((if k = 0 then a - teleSeq 0 else 0) + (if k = 1 then b - teleSeq 1 else 0)) := by
    ext k
    rcases k with _ | _ | k <;> simp
  rw [hfin]
  have h0 : HasSum (fun k ↦ if k = 0 then a - teleSeq 0 else 0) (a - teleSeq 0) :=
    hasSum_ite_eq 0 (a - teleSeq 0)
  have h1 : HasSum (fun k ↦ if k = 1 then b - teleSeq 1 else 0) (b - teleSeq 1) :=
    hasSum_ite_eq 1 (b - teleSeq 1)
  have ht0 : teleSeq 0 = 1 / 2 := by unfold teleSeq; norm_num
  have ht1 : teleSeq 1 = 1 / 6 := by unfold teleSeq; norm_num
  have hsum := hasSum_teleSeq.add (h0.add h1)
  convert hsum using 1
  linarith

private lemma hasSum_pert_half {a b : ℝ} (hab : a + b = 1 / 2 + 1 / 4) :
    HasSum (fun k : ℕ ↦
      if k = 0 then a else if k = 1 then b else (2 : ℝ)⁻¹ ^ (k + 1)) 1 := by
  have hfin : (fun k : ℕ ↦ if k = 0 then a else if k = 1 then b else (2 : ℝ)⁻¹ ^ (k + 1)) =
      fun k ↦ (2 : ℝ)⁻¹ ^ (k + 1) +
        ((if k = 0 then a - (2 : ℝ)⁻¹ ^ 1 else 0) +
          (if k = 1 then b - (2 : ℝ)⁻¹ ^ 2 else 0)) := by
    ext k
    rcases k with _ | _ | k <;> simp
  rw [hfin]
  have h0 : HasSum (fun k ↦ if k = 0 then a - (2 : ℝ)⁻¹ ^ 1 else 0)
      (a - (2 : ℝ)⁻¹ ^ 1) :=
    hasSum_ite_eq 0 (a - (2 : ℝ)⁻¹ ^ 1)
  have h1 : HasSum (fun k ↦ if k = 1 then b - (2 : ℝ)⁻¹ ^ 2 else 0)
      (b - (2 : ℝ)⁻¹ ^ 2) :=
    hasSum_ite_eq 1 (b - (2 : ℝ)⁻¹ ^ 2)
  have hsum := hasSum_halfPow.add (h0.add h1)
  convert hsum using 1
  norm_num at *; linarith

/-- Concrete `2`-action, `2`-hypothesis density model on `𝓧 = ℕ` (`lam = Measure.count`)
satisfying `SupportEquiv`, diagonal `AssumpA1`, `AssumpA2`, and `AssumpA3`, yet failing
cross-parameter `L¹` integrability and `AssumpA1Cross`. -/
noncomputable def crossMomentCounterexModel :
    DensityModel (Measure.count : Measure ℕ) (Fin 2) (Fin 2) where
  fPre a k := if a = 0 then teleSeq k else (2 : ℝ)⁻¹ ^ (k + 1)
  fPost θ a k :=
    if θ = 0 then
      (if a = 0 then (if k = 0 then 1 / 4 else if k = 1 then 5 / 12 else teleSeq k)
       else (2 : ℝ)⁻¹ ^ (k + 1))
    else
      (if a = 0 then (2 : ℝ)⁻¹ ^ (k + 1)
       else (if k = 0 then 49 / 100 else if k = 1 then 26 / 100 else (2 : ℝ)⁻¹ ^ (k + 1)))
  measurable_fPre _ := measurable_of_countable _
  measurable_fPost _ _ := measurable_of_countable _
  fPre_nonneg a k := by
    rcases fin2_cases' a with rfl | rfl
    · simp [(teleSeq_pos k).le]
    · simp
  fPost_nonneg θ a k := by
    rcases fin2_cases' θ with rfl | rfl <;> rcases fin2_cases' a with rfl | rfl
    · simp only [↓reduceIte]
      split_ifs
      · norm_num
      · norm_num
      · exact (teleSeq_pos k).le
    · simp only [↓reduceIte, fin2_one_ne_zero']; positivity
    · simp only [↓reduceIte, fin2_one_ne_zero']; positivity
    · simp only [↓reduceIte, fin2_one_ne_zero']
      split_ifs <;> positivity
  lintegral_fPre a := by
    rcases fin2_cases' a with rfl | rfl
    · simpa using lintegral_ofReal_eq_one_of_hasSum (fun k ↦ (teleSeq_pos k).le) hasSum_teleSeq
    · simpa [fin2_one_ne_zero'] using
        lintegral_ofReal_eq_one_of_hasSum (fun k ↦ by positivity) hasSum_halfPow
  lintegral_fPost θ a := by
    rcases fin2_cases' θ with rfl | rfl <;> rcases fin2_cases' a with rfl | rfl
    · simp only [↓reduceIte]
      exact lintegral_ofReal_eq_one_of_hasSum
        (fun k ↦ by
          split_ifs
          · norm_num
          · norm_num
          · exact (teleSeq_pos k).le)
        (hasSum_pert_tele (by norm_num))
    · simpa [fin2_one_ne_zero'] using
        lintegral_ofReal_eq_one_of_hasSum (fun k ↦ by positivity) hasSum_halfPow
    · simpa [fin2_one_ne_zero'] using
        lintegral_ofReal_eq_one_of_hasSum (fun k ↦ by positivity) hasSum_halfPow
    · simpa [fin2_one_ne_zero'] using lintegral_ofReal_eq_one_of_hasSum
        (fun k ↦ by split_ifs <;> positivity)
        (hasSum_pert_half (by norm_num))

private lemma crossMomentCounterexModel_fPre_pos (a : Fin 2) (k : ℕ) :
    0 < crossMomentCounterexModel.fPre a k := by
  rcases fin2_cases' a with rfl | rfl
  · simp [crossMomentCounterexModel, teleSeq_pos k]
  · simp [crossMomentCounterexModel]

private lemma crossMomentCounterexModel_fPost_pos (θ a : Fin 2) (k : ℕ) :
    0 < crossMomentCounterexModel.fPost θ a k := by
  rcases fin2_cases' θ with rfl | rfl <;> rcases fin2_cases' a with rfl | rfl
  · simp only [crossMomentCounterexModel, ↓reduceIte]
    split_ifs
    · norm_num
    · norm_num
    · exact teleSeq_pos k
  · simp [crossMomentCounterexModel]
  · simp [crossMomentCounterexModel]
  · simp only [crossMomentCounterexModel, ↓reduceIte, fin2_one_ne_zero']
    split_ifs <;> positivity

private lemma crossMomentCounterexModel_supportEquiv :
    crossMomentCounterexModel.SupportEquiv := by
  rw [DensityModel.supportEquiv_iff]
  intro θ a k
  exact ⟨fun _ ↦ crossMomentCounterexModel_fPost_pos θ a k,
    fun _ ↦ crossMomentCounterexModel_fPre_pos a k⟩

private lemma nat_add_two_sq_le_pow (k : ℕ) :
    ((k : ℝ) + 2) ^ 2 ≤ 8 * (3 / 2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases lt_or_ge k 4 with hk | hk
    · interval_cases k <;> norm_num
    · have hk4 : (4 : ℝ) ≤ k := by exact_mod_cast hk
      have hratio : ((k : ℝ) + 3) ^ 2 ≤ (3 / 2 : ℝ) * ((k : ℝ) + 2) ^ 2 := by nlinarith
      calc ((k + 1 : ℕ) + 2 : ℝ) ^ 2 = ((k : ℝ) + 3) ^ 2 := by push_cast; ring
        _ ≤ (3 / 2 : ℝ) * ((k : ℝ) + 2) ^ 2 := hratio
        _ ≤ (3 / 2 : ℝ) * (8 * (3 / 2 : ℝ) ^ k) := by nlinarith
        _ = 8 * (3 / 2 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

private lemma cross10_sq_le_geom (k : ℕ) :
    Real.log (((2 : ℝ)⁻¹ ^ (k + 1)) / teleSeq k) ^ 2 * ((2 : ℝ)⁻¹ ^ (k + 1)) ≤
      36 * (3 / 4 : ℝ) ^ k := by
  have hdiv : ((2 : ℝ)⁻¹ ^ (k + 1)) / teleSeq k =
      ((k : ℝ) + 1) * ((k : ℝ) + 2) / (2 : ℝ) ^ (k + 1) := by
    unfold teleSeq; rw [inv_pow]; field_simp
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk2 : (1 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hlog_k1 : |Real.log ((k : ℝ) + 1)| ≤ k := by
    rw [abs_of_nonneg (Real.log_nonneg hk1)]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hlog_k2 : |Real.log ((k : ℝ) + 2)| ≤ (k : ℝ) + 1 := by
    rw [abs_of_nonneg (Real.log_nonneg hk2)]
    exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hlog_pow : |Real.log ((2 : ℝ) ^ (k + 1))| ≤ (k : ℝ) + 1 := by
    have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
    rw [abs_of_nonneg (Real.log_nonneg hpow), Real.log_pow]
    have hl2 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    push_cast
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hlog_abs : |Real.log (((2 : ℝ)⁻¹ ^ (k + 1)) / teleSeq k)| ≤ 3 * ((k : ℝ) + 2) := by
    rw [hdiv, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity)]
    have h1 := (abs_sub _ _).trans (add_le_add
      ((abs_add_le _ _).trans (add_le_add hlog_k1 hlog_k2)) hlog_pow)
    linarith
  have hsq : Real.log (((2 : ℝ)⁻¹ ^ (k + 1)) / teleSeq k) ^ 2 ≤
      9 * ((k : ℝ) + 2) ^ 2 := by
    rw [← sq_abs (Real.log _)]
    calc |Real.log (((2 : ℝ)⁻¹ ^ (k + 1)) / teleSeq k)| ^ 2
        ≤ (3 * ((k : ℝ) + 2)) ^ 2 :=
          sq_le_sq' (by linarith [abs_nonneg (Real.log (((2 : ℝ)⁻¹ ^ (k + 1)) / teleSeq k))])
            hlog_abs
      _ = 9 * ((k : ℝ) + 2) ^ 2 := by ring
  calc Real.log (((2 : ℝ)⁻¹ ^ (k + 1)) / teleSeq k) ^ 2 * ((2 : ℝ)⁻¹ ^ (k + 1))
      ≤ (9 * ((k : ℝ) + 2) ^ 2) * ((2 : ℝ)⁻¹ ^ (k + 1)) :=
        mul_le_mul_of_nonneg_right hsq (by positivity)
    _ ≤ (9 * (8 * (3 / 2 : ℝ) ^ k)) * ((2 : ℝ)⁻¹ * (2 : ℝ)⁻¹ ^ k) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (nat_add_two_sq_le_pow k) (by norm_num))
          (by rw [pow_succ']) (by positivity) (by positivity)
    _ = 36 * ((3 / 2 : ℝ) ^ k * (2 : ℝ)⁻¹ ^ k) := by ring
    _ = 36 * ((3 / 2 : ℝ) * (2 : ℝ)⁻¹) ^ k := by rw [← mul_pow]
    _ = 36 * (3 / 4 : ℝ) ^ k := by norm_num

private lemma summable_cross10_sq :
    Summable (fun k : ℕ ↦
      Real.log (((2 : ℝ)⁻¹ ^ (k + 1)) / teleSeq k) ^ 2 * ((2 : ℝ)⁻¹ ^ (k + 1))) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) cross10_sq_le_geom
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

private lemma integrable_withDensity_count_of_summable {f g : ℕ → ℝ}
    (hf_nn : ∀ k, 0 ≤ f k) (hsum : Summable (fun k ↦ ‖g k‖ * f k)) :
    Integrable g (Measure.count.withDensity fun k ↦ ENNReal.ofReal (f k)) ∧
      ∫ k, g k ∂(Measure.count.withDensity fun k ↦ ENNReal.ofReal (f k)) =
        ∑' k : ℕ, f k * g k := by
  have hint : Integrable (fun k ↦ f k * g k) Measure.count := by
    rw [integrable_count_iff]
    convert hsum using 1
    ext k; rw [norm_mul, Real.norm_of_nonneg (hf_nn k), mul_comm]
  have hint_smul : Integrable (fun k ↦ f k • g k) Measure.count := by
    simpa only [smul_eq_mul] using hint
  have hw := (TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_of_countable f).aemeasurable
    (ae_of_all Measure.count hf_nn)).mpr hint_smul
  have heq : ∫ k, g k ∂(Measure.count.withDensity fun k ↦ ENNReal.ofReal (f k)) =
      ∑' k : ℕ, f k * g k := by
    rw [TauCeti.Probability.integral_withDensity_ofReal
      (measurable_of_countable f).aemeasurable (ae_of_all Measure.count hf_nn),
      integral_countable hint_smul]
    simp [Measure.real_def]
  exact ⟨hw, heq⟩

private lemma integrable_and_tsum_of_finSupport {f g : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k)
    (hg : ∀ k, 2 ≤ k → g k = 0) :
    Integrable g (Measure.count.withDensity fun k ↦ ENNReal.ofReal (f k)) ∧
      ∫ k, g k ∂(Measure.count.withDensity fun k ↦ ENNReal.ofReal (f k)) =
        f 0 * g 0 + f 1 * g 1 := by
  have hsum : Summable (fun k ↦ ‖g k‖ * f k) := by
    refine summable_of_ne_finset_zero (s := {0, 1}) fun k hk ↦ ?_
    have hk2 : 2 ≤ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      omega
    simp [hg k hk2]
  obtain ⟨hint, heq⟩ := integrable_withDensity_count_of_summable hf_nn hsum
  refine ⟨hint, heq.trans ?_⟩
  rw [tsum_eq_sum (s := {0, 1}) fun k hk ↦ ?_]
  · simp [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1)]
  · have hk2 : 2 ≤ k := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      omega
    simp [hg k hk2]

private lemma crossMomentCounterexModel_assumpA1 : AssumpA1 crossMomentCounterexModel := by
  rw [assumpA1_iff]
  refine ⟨∑' k : ℕ, (36 : ℝ) * (3 / 4 : ℝ) ^ k + 10, fun θ a ↦ ?_⟩
  rcases fin2_cases' θ with rfl | rfl <;> rcases fin2_cases' a with rfl | rfl
  · obtain ⟨hint, heq⟩ := integrable_and_tsum_of_finSupport
      (f := crossMomentCounterexModel.fPost 0 0)
      (g := fun k ↦ Real.log (crossMomentCounterexModel.fPost 0 0 k /
        crossMomentCounterexModel.fPre 0 k) ^ 2)
      (fun k ↦ crossMomentCounterexModel.fPost_nonneg 0 0 k)
      (fun k hk ↦ by
        rcases k with _ | _ | k
        · omega
        · omega
        · simp [crossMomentCounterexModel])
    rw [← DensityModel.postStepMeasure_def] at hint heq
    refine ⟨hint, ?_⟩
    rw [heq]
    have hts : (0 : ℝ) ≤ ∑' k : ℕ, (36 : ℝ) * (3 / 4 : ℝ) ^ k :=
      tsum_nonneg fun k ↦ by positivity
    have h01 : crossMomentCounterexModel.fPost 0 0 0 *
          Real.log (crossMomentCounterexModel.fPost 0 0 0 /
            crossMomentCounterexModel.fPre 0 0) ^ 2 +
        crossMomentCounterexModel.fPost 0 0 1 *
          Real.log (crossMomentCounterexModel.fPost 0 0 1 /
            crossMomentCounterexModel.fPre 0 1) ^ 2 < 10 := by
      simp only [crossMomentCounterexModel, ↓reduceIte, teleSeq]
      norm_num
      have hl1 : Real.log (2⁻¹ : ℝ) ^ 2 ≤ 1 := by
        rw [Real.log_inv, neg_sq]
        have hl2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
        have hl2_le : Real.log 2 ≤ 1 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        nlinarith
      have hl2 : Real.log (5 / 2 : ℝ) ^ 2 ≤ 9 / 4 := by
        have hnn : 0 ≤ Real.log (5 / 2 : ℝ) := Real.log_nonneg (by norm_num)
        have hle : Real.log (5 / 2 : ℝ) ≤ 3 / 2 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        nlinarith
      nlinarith
    linarith
  · have hzero : (fun k ↦ Real.log (crossMomentCounterexModel.fPost 0 1 k /
        crossMomentCounterexModel.fPre 1 k) ^ 2) = fun _ ↦ (0 : ℝ) := by
      ext k; simp [crossMomentCounterexModel]
    rw [hzero]
    refine ⟨integrable_zero _ _ _, ?_⟩
    simp only [integral_zero]
    have hts : (0 : ℝ) ≤ ∑' k : ℕ, (36 : ℝ) * (3 / 4 : ℝ) ^ k :=
      tsum_nonneg fun k ↦ by positivity
    linarith
  · have hsum : Summable (fun k ↦
        ‖Real.log (crossMomentCounterexModel.fPost 1 0 k /
          crossMomentCounterexModel.fPre 0 k) ^ 2‖ *
          crossMomentCounterexModel.fPost 1 0 k) := by
      simpa [crossMomentCounterexModel, fin2_one_ne_zero', Real.norm_of_nonneg (sq_nonneg _)]
        using summable_cross10_sq
    obtain ⟨hint, heq⟩ := integrable_withDensity_count_of_summable
      (fun k ↦ crossMomentCounterexModel.fPost_nonneg 1 0 k) hsum
    rw [← DensityModel.postStepMeasure_def] at hint heq
    refine ⟨hint, ?_⟩
    rw [heq]
    have hle : ∑' k : ℕ, crossMomentCounterexModel.fPost 1 0 k *
          Real.log (crossMomentCounterexModel.fPost 1 0 k /
            crossMomentCounterexModel.fPre 0 k) ^ 2 ≤
        ∑' k : ℕ, (36 : ℝ) * (3 / 4 : ℝ) ^ k := by
      refine Summable.tsum_le_tsum (fun k ↦ ?_) ?_
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      · simpa [crossMomentCounterexModel, fin2_one_ne_zero', mul_comm] using
          cross10_sq_le_geom k
      · simpa [crossMomentCounterexModel, fin2_one_ne_zero', mul_comm] using summable_cross10_sq
    linarith
  · obtain ⟨hint, heq⟩ := integrable_and_tsum_of_finSupport
      (f := crossMomentCounterexModel.fPost 1 1)
      (g := fun k ↦ Real.log (crossMomentCounterexModel.fPost 1 1 k /
        crossMomentCounterexModel.fPre 1 k) ^ 2)
      (fun k ↦ crossMomentCounterexModel.fPost_nonneg 1 1 k)
      (fun k hk ↦ by
        rcases k with _ | _ | k
        · omega
        · omega
        · simp [crossMomentCounterexModel])
    rw [← DensityModel.postStepMeasure_def] at hint heq
    refine ⟨hint, ?_⟩
    rw [heq]
    have hts : (0 : ℝ) ≤ ∑' k : ℕ, (36 : ℝ) * (3 / 4 : ℝ) ^ k :=
      tsum_nonneg fun k ↦ by positivity
    have h01 : crossMomentCounterexModel.fPost 1 1 0 *
          Real.log (crossMomentCounterexModel.fPost 1 1 0 /
            crossMomentCounterexModel.fPre 1 0) ^ 2 +
        crossMomentCounterexModel.fPost 1 1 1 *
          Real.log (crossMomentCounterexModel.fPost 1 1 1 /
            crossMomentCounterexModel.fPre 1 1) ^ 2 < 10 := by
      simp only [crossMomentCounterexModel, ↓reduceIte, fin2_one_ne_zero']
      norm_num
      have hl1 : Real.log (49 / 50 : ℝ) ^ 2 ≤ 1 := by
        have hpos : (0 : ℝ) < 49 / 50 := by norm_num
        have h1 : Real.log (49 / 50 : ℝ) ≤ 0 := Real.log_nonpos hpos.le (by norm_num)
        have h2 : -Real.log (49 / 50 : ℝ) ≤ 1 := by
          rw [← Real.log_inv]; norm_num
          exact (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        nlinarith
      have hl2 : Real.log (26 / 25 : ℝ) ^ 2 ≤ 1 := by
        have h1 : 0 ≤ Real.log (26 / 25 : ℝ) := Real.log_nonneg (by norm_num)
        have h2 : Real.log (26 / 25 : ℝ) ≤ 1 :=
          (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
        nlinarith
      nlinarith
    linarith

private lemma crossMomentCounterexModel_klStep_pos_of_ne (θ a : Fin 2) {k₀ : ℕ}
    (hk₀ : crossMomentCounterexModel.fPost θ a k₀ ≠ crossMomentCounterexModel.fPre a k₀) :
    0 < klStep crossMomentCounterexModel θ a := by
  have hne : crossMomentCounterexModel.postStepMeasure θ a ≠
      crossMomentCounterexModel.preStepMeasure a := by
    intro heq
    have hsing : crossMomentCounterexModel.postStepMeasure θ a {k₀} =
        crossMomentCounterexModel.preStepMeasure a {k₀} := by rw [heq]
    simp only [DensityModel.postStepMeasure_def, DensityModel.preStepMeasure_def,
      withDensity_apply _ (measurableSet_singleton k₀), lintegral_singleton,
      Measure.count_singleton, mul_one] at hsing
    have h1 := congrArg ENNReal.toReal hsing
    rw [ENNReal.toReal_ofReal (crossMomentCounterexModel.fPost_nonneg θ a k₀),
      ENNReal.toReal_ofReal (crossMomentCounterexModel.fPre_nonneg a k₀)] at h1
    exact hk₀ h1
  rw [klStep_def]
  exact ENNReal.toReal_pos (by rw [ne_eq, klDiv_eq_zero_iff]; exact hne)
    (klStep_ne_top_and_eq_integral crossMomentCounterexModel_supportEquiv
      crossMomentCounterexModel_assumpA1 θ a).1

private lemma crossMomentCounterexModel_klPost_one_pos (θ θ' : Fin 2) (hne : θ ≠ θ') :
    0 < klPost crossMomentCounterexModel θ θ' 1 := by
  have hac := crossMomentCounterexModel.postStepMeasure_ac_postStepMeasure
    crossMomentCounterexModel_supportEquiv θ θ' 1
  have hne_meas : crossMomentCounterexModel.postStepMeasure θ 1 ≠
      crossMomentCounterexModel.postStepMeasure θ' 1 := by
    intro heq
    have hsing : crossMomentCounterexModel.postStepMeasure θ 1 {0} =
        crossMomentCounterexModel.postStepMeasure θ' 1 {0} := by rw [heq]
    simp only [DensityModel.postStepMeasure_def, withDensity_apply _ (measurableSet_singleton 0),
      lintegral_singleton, Measure.count_singleton, mul_one] at hsing
    have h1 := congrArg ENNReal.toReal hsing
    rw [ENNReal.toReal_ofReal (crossMomentCounterexModel.fPost_nonneg θ 1 0),
      ENNReal.toReal_ofReal (crossMomentCounterexModel.fPost_nonneg θ' 1 0)] at h1
    rcases fin2_cases' θ with rfl | rfl <;> rcases fin2_cases' θ' with rfl | rfl
    · exact hne rfl
    · simp [crossMomentCounterexModel] at h1; norm_num at h1
    · simp [crossMomentCounterexModel] at h1; norm_num at h1
    · exact hne rfl
  have hint_log : Integrable (fun k ↦
      Real.log (crossMomentCounterexModel.fPost θ 1 k /
        crossMomentCounterexModel.fPre 1 k) -
      Real.log (crossMomentCounterexModel.fPost θ' 1 k /
        crossMomentCounterexModel.fPre 1 k))
      (crossMomentCounterexModel.postStepMeasure θ 1) := by
    rw [DensityModel.postStepMeasure_def]
    refine (integrable_and_tsum_of_finSupport
      (f := crossMomentCounterexModel.fPost θ 1)
      (g := fun k ↦ Real.log (crossMomentCounterexModel.fPost θ 1 k /
        crossMomentCounterexModel.fPre 1 k) -
        Real.log (crossMomentCounterexModel.fPost θ' 1 k /
          crossMomentCounterexModel.fPre 1 k))
      (fun k ↦ crossMomentCounterexModel.fPost_nonneg θ 1 k) fun k hk ↦ ?_).1
    rcases fin2_cases' θ with rfl | rfl <;> rcases fin2_cases' θ' with rfl | rfl
    · simp
    · rcases k with _ | _ | k
      · omega
      · omega
      · simp [crossMomentCounterexModel]
    · rcases k with _ | _ | k
      · omega
      · omega
      · simp [crossMomentCounterexModel]
    · simp
  have hae := llr_postStepMeasure_postStepMeasure_ae crossMomentCounterexModel
    crossMomentCounterexModel_supportEquiv θ θ' 1
  have hntop : klDiv (crossMomentCounterexModel.postStepMeasure θ 1)
      (crossMomentCounterexModel.postStepMeasure θ' 1) ≠ ⊤ :=
    klDiv_ne_top hac (hint_log.congr hae.symm)
  rw [klPost_def]
  exact ENNReal.toReal_pos (by rw [ne_eq, klDiv_eq_zero_iff]; exact hne_meas) hntop

/-- `crossMomentCounterexModel` satisfies `SupportEquiv`, diagonal `AssumpA1`, `AssumpA2`, and
`AssumpA3`. -/
theorem crossMomentCounterexModel_assumptions :
    crossMomentCounterexModel.SupportEquiv ∧
      AssumpA1 crossMomentCounterexModel ∧
      AssumpA2 crossMomentCounterexModel ∧
      AssumpA3 crossMomentCounterexModel := by
  refine ⟨crossMomentCounterexModel_supportEquiv, crossMomentCounterexModel_assumpA1, ?_, ?_⟩
  · rw [assumpA2_iff]
    intro θ
    rcases fin2_cases' θ with rfl | rfl
    · refine ⟨0, crossMomentCounterexModel_klStep_pos_of_ne 0 0 (k₀ := 0) ?_⟩
      simp [crossMomentCounterexModel, teleSeq]
    · refine ⟨0, crossMomentCounterexModel_klStep_pos_of_ne 1 0 (k₀ := 1) ?_⟩
      simp [crossMomentCounterexModel, teleSeq]; norm_num
  · rw [assumpA3_iff]
    intro θ θ' hne
    exact ⟨1, crossMomentCounterexModel_klPost_one_pos θ θ' hne⟩

private lemma crossMomentCounterexModel_optAction_one :
    optAction crossMomentCounterexModel 1 = 0 := by
  have hkl : klStep crossMomentCounterexModel 1 1 < klStep crossMomentCounterexModel 1 0 := by
    have h11 : klStep crossMomentCounterexModel 1 1 ≤ 3 / 5000 := by
      rw [(klStep_ne_top_and_eq_integral crossMomentCounterexModel_supportEquiv
        crossMomentCounterexModel_assumpA1 1 1).2]
      obtain ⟨_, heq⟩ := integrable_and_tsum_of_finSupport
        (f := crossMomentCounterexModel.fPost 1 1)
        (g := fun k ↦ Real.log (crossMomentCounterexModel.fPost 1 1 k /
          crossMomentCounterexModel.fPre 1 k))
        (fun k ↦ crossMomentCounterexModel.fPost_nonneg 1 1 k)
        (fun k hk ↦ by
          rcases k with _ | _ | k
          · omega
          · omega
          · simp [crossMomentCounterexModel])
      rw [DensityModel.postStepMeasure_def, heq]
      simp only [crossMomentCounterexModel, ↓reduceIte, fin2_one_ne_zero']
      norm_num
      have hl1 : Real.log (49 / 50 : ℝ) ≤ -1 / 50 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      have hl2 : Real.log (26 / 25 : ℝ) ≤ 1 / 25 :=
        (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      nlinarith
    have h10 : 1 / 144 < klStep crossMomentCounterexModel 1 0 := by
      have hntop := (klStep_ne_top_and_eq_integral crossMomentCounterexModel_supportEquiv
        crossMomentCounterexModel_assumpA1 1 0).1
      have hlog := neg_two_mul_log_hellingerAffinity_le_toReal_klDiv hntop
      have haff_pos : 0 < hellingerAffinity (crossMomentCounterexModel.postStepMeasure 1 0)
          (crossMomentCounterexModel.preStepMeasure 0) :=
        hellingerAffinity_pos_of_klDiv_ne_top hntop
      have h1ml : 1 - hellingerAffinity (crossMomentCounterexModel.postStepMeasure 1 0)
          (crossMomentCounterexModel.preStepMeasure 0) ≤
          -Real.log (hellingerAffinity (crossMomentCounterexModel.postStepMeasure 1 0)
            (crossMomentCounterexModel.preStepMeasure 0)) := by
        linarith [Real.log_le_sub_one_of_pos haff_pos]
      have hsq : hellingerSq (crossMomentCounterexModel.postStepMeasure 1 0)
          (crossMomentCounterexModel.preStepMeasure 0) ≤ klStep crossMomentCounterexModel 1 0 := by
        rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity, klStep_def]
        linarith
      have hsq_eq : hellingerSq (crossMomentCounterexModel.postStepMeasure 1 0)
          (crossMomentCounterexModel.preStepMeasure 0) =
          ∫ k : ℕ, (Real.sqrt (crossMomentCounterexModel.fPost 1 0 k) -
            Real.sqrt (crossMomentCounterexModel.fPre 0 k)) ^ 2 ∂Measure.count := by
        have hac1 := crossMomentCounterexModel.postStepMeasure_ac_preStepMeasure
          crossMomentCounterexModel_supportEquiv 1 0
        have hac2 : crossMomentCounterexModel.preStepMeasure 0 ≪
            crossMomentCounterexModel.preStepMeasure 0 := Measure.AbsolutelyContinuous.rfl
        have hint_f : Integrable (crossMomentCounterexModel.fPost 1 0) Measure.count := by
          rw [integrable_count_iff]
          simp_rw [Real.norm_of_nonneg (crossMomentCounterexModel.fPost_nonneg 1 0 _)]
          simpa [crossMomentCounterexModel, fin2_one_ne_zero'] using hasSum_halfPow.summable
        have hint_g : Integrable (crossMomentCounterexModel.fPre 0) Measure.count := by
          rw [integrable_count_iff]
          simp_rw [Real.norm_of_nonneg (crossMomentCounterexModel.fPre_nonneg 0 _)]
          simpa [crossMomentCounterexModel] using hasSum_teleSeq.summable
        have hsq_lam :
            hellingerSq (crossMomentCounterexModel.postStepMeasure 1 0)
              (crossMomentCounterexModel.preStepMeasure 0) =
            2 - 2 * ∫ k : ℕ, Real.sqrt (crossMomentCounterexModel.fPost 1 0 k *
              crossMomentCounterexModel.fPre 0 k) ∂Measure.count := by
          rw [hellingerSq_eq_two_mul_one_sub_hellingerAffinity]
          have hba : hellingerAffinity (crossMomentCounterexModel.postStepMeasure 1 0)
              (crossMomentCounterexModel.preStepMeasure 0) =
              ∫ k : ℕ, Real.sqrt (crossMomentCounterexModel.fPost 1 0 k *
                crossMomentCounterexModel.fPre 0 k) ∂Measure.count := by
            rw [hellingerAffinity_eq_integral_of_ac hac1 hac2]
            have hae : (fun k : ℕ ↦ Real.sqrt
                (((crossMomentCounterexModel.postStepMeasure 1 0).rnDeriv
                  (crossMomentCounterexModel.preStepMeasure 0) k).toReal *
                ((crossMomentCounterexModel.preStepMeasure 0).rnDeriv
                  (crossMomentCounterexModel.preStepMeasure 0) k).toReal)) =ᵐ[
                    crossMomentCounterexModel.preStepMeasure 0]
                fun k : ℕ ↦ Real.sqrt (crossMomentCounterexModel.fPost 1 0 k /
                  crossMomentCounterexModel.fPre 0 k) := by
              have h1 := crossMomentCounterexModel.postStepMeasure_eq_withDensity_preStepMeasure
                crossMomentCounterexModel_supportEquiv 1 0
              have hrn1 := (crossMomentCounterexModel.preStepMeasure 0).rnDeriv_self
              have hrn2 := Measure.rnDeriv_withDensity (crossMomentCounterexModel.preStepMeasure 0)
                (measurable_of_countable fun k ↦ ENNReal.ofReal (Real.exp (Real.log
                  (crossMomentCounterexModel.fPost 1 0 k /
                    crossMomentCounterexModel.fPre 0 k))))
              rw [← h1] at hrn2
              filter_upwards [hrn1, hrn2] with k hk1 hk2
              rw [hk1, hk2, ENNReal.toReal_one, mul_one, ENNReal.toReal_ofReal (Real.exp_pos _).le,
                Real.exp_log (div_pos (crossMomentCounterexModel_fPost_pos 1 0 k)
                  (crossMomentCounterexModel_fPre_pos 0 k))]
            rw [integral_congr_ae hae, DensityModel.preStepMeasure_def,
              TauCeti.Probability.integral_withDensity_ofReal
                (measurable_of_countable _).aemeasurable
                (ae_of_all Measure.count (crossMomentCounterexModel.fPre_nonneg 0))]
            refine integral_congr_ae (ae_of_all Measure.count fun k ↦ ?_)
            have hp := crossMomentCounterexModel_fPre_pos 0 k
            change crossMomentCounterexModel.fPre 0 k *
                  Real.sqrt (crossMomentCounterexModel.fPost 1 0 k /
                    crossMomentCounterexModel.fPre 0 k) =
              Real.sqrt (crossMomentCounterexModel.fPost 1 0 k *
                crossMomentCounterexModel.fPre 0 k)
            calc crossMomentCounterexModel.fPre 0 k *
                  Real.sqrt (crossMomentCounterexModel.fPost 1 0 k /
                    crossMomentCounterexModel.fPre 0 k)
                = Real.sqrt (crossMomentCounterexModel.fPre 0 k ^ 2) *
                    Real.sqrt (crossMomentCounterexModel.fPost 1 0 k /
                      crossMomentCounterexModel.fPre 0 k) := by rw [Real.sqrt_sq hp.le]
              _ = Real.sqrt (crossMomentCounterexModel.fPre 0 k ^ 2 *
                    (crossMomentCounterexModel.fPost 1 0 k /
                      crossMomentCounterexModel.fPre 0 k)) :=
                    (Real.sqrt_mul (sq_nonneg _) _).symm
              _ = Real.sqrt (crossMomentCounterexModel.fPost 1 0 k *
                    crossMomentCounterexModel.fPre 0 k) := by
                    congr 1; field_simp [hp.ne']
          rw [hba]; ring
        have hint_sqrt : Integrable (fun k : ℕ ↦
            Real.sqrt (crossMomentCounterexModel.fPost 1 0 k *
              crossMomentCounterexModel.fPre 0 k)) Measure.count := by
          refine ((hint_f.add hint_g).div_const 2).mono'
            (measurable_of_countable _).aestronglyMeasurable
            (ae_of_all Measure.count fun k ↦ ?_)
          have h1 := crossMomentCounterexModel.fPost_nonneg 1 0 k
          have h2 := crossMomentCounterexModel.fPre_nonneg 0 k
          rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_mul h1]
          change Real.sqrt (crossMomentCounterexModel.fPost 1 0 k) *
            Real.sqrt (crossMomentCounterexModel.fPre 0 k) ≤
            (crossMomentCounterexModel.fPost 1 0 k + crossMomentCounterexModel.fPre 0 k) / 2
          nlinarith [sq_nonneg (Real.sqrt (crossMomentCounterexModel.fPost 1 0 k) -
            Real.sqrt (crossMomentCounterexModel.fPre 0 k)),
            Real.mul_self_sqrt h1, Real.mul_self_sqrt h2]
        have h_exp : (fun k : ℕ ↦ (Real.sqrt (crossMomentCounterexModel.fPost 1 0 k) -
            Real.sqrt (crossMomentCounterexModel.fPre 0 k)) ^ 2) =
            fun k ↦ (crossMomentCounterexModel.fPost 1 0 k + crossMomentCounterexModel.fPre 0 k) -
              2 * Real.sqrt (crossMomentCounterexModel.fPost 1 0 k *
                crossMomentCounterexModel.fPre 0 k) := by
          ext k
          have h1 := crossMomentCounterexModel.fPost_nonneg 1 0 k
          have h2 := crossMomentCounterexModel.fPre_nonneg 0 k
          rw [sub_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, Real.sqrt_mul h1]; ring
        have hsum_f : ∫ k : ℕ, crossMomentCounterexModel.fPost 1 0 k ∂Measure.count = 1 := by
          rw [integral_countable hint_f]
          simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
            crossMomentCounterexModel, fin2_one_ne_zero', ↓reduceIte]
          exact hasSum_halfPow.tsum_eq
        have hsum_g : ∫ k : ℕ, crossMomentCounterexModel.fPre 0 k ∂Measure.count = 1 := by
          rw [integral_countable hint_g]
          simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul,
            crossMomentCounterexModel, ↓reduceIte]
          exact hasSum_teleSeq.tsum_eq
        have hint_fg : Integrable (fun k : ℕ ↦
            crossMomentCounterexModel.fPost 1 0 k + crossMomentCounterexModel.fPre 0 k)
            Measure.count := hint_f.add hint_g
        rw [hsq_lam, h_exp, integral_sub hint_fg (hint_sqrt.const_mul 2),
          integral_add hint_f hint_g, hsum_f, hsum_g, integral_const_mul]
        norm_num
      have h_int : Integrable (fun k : ℕ ↦
          (Real.sqrt (crossMomentCounterexModel.fPost 1 0 k) -
            Real.sqrt (crossMomentCounterexModel.fPre 0 k)) ^ 2) Measure.count := by
        have hint_f : Integrable (crossMomentCounterexModel.fPost 1 0) Measure.count := by
          rw [integrable_count_iff]
          simp_rw [Real.norm_of_nonneg (crossMomentCounterexModel.fPost_nonneg 1 0 _)]
          simpa [crossMomentCounterexModel] using hasSum_halfPow.summable
        have hint_g : Integrable (crossMomentCounterexModel.fPre 0) Measure.count := by
          rw [integrable_count_iff]
          simp_rw [Real.norm_of_nonneg (crossMomentCounterexModel.fPre_nonneg 0 _)]
          simpa [crossMomentCounterexModel] using hasSum_teleSeq.summable
        refine ((hint_f.add hint_g).mul_const 2).mono'
          (measurable_of_countable _).aestronglyMeasurable (ae_of_all Measure.count fun k ↦ ?_)
        have h1 := crossMomentCounterexModel.fPost_nonneg 1 0 k
        have h2 := crossMomentCounterexModel.fPre_nonneg 0 k
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        change (Real.sqrt (crossMomentCounterexModel.fPost 1 0 k) -
          Real.sqrt (crossMomentCounterexModel.fPre 0 k)) ^ 2 ≤
          (crossMomentCounterexModel.fPost 1 0 k + crossMomentCounterexModel.fPre 0 k) * 2
        nlinarith [sq_nonneg (Real.sqrt (crossMomentCounterexModel.fPost 1 0 k) +
          Real.sqrt (crossMomentCounterexModel.fPre 0 k)),
          Real.mul_self_sqrt h1, Real.mul_self_sqrt h2]
      have h_term1 : 1 / 144 <
          (Real.sqrt (crossMomentCounterexModel.fPost 1 0 1) -
            Real.sqrt (crossMomentCounterexModel.fPre 0 1)) ^ 2 := by
        simp only [crossMomentCounterexModel, ↓reduceIte, fin2_one_ne_zero', teleSeq]
        norm_num
        have h1 : (Real.sqrt 4)⁻¹ = 2⁻¹ := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        have h2 : (Real.sqrt 6)⁻¹ < 5 / 12 := by
          rw [← Real.sqrt_inv]
          exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
        rw [h1]
        nlinarith
      have h_le_int : (Real.sqrt (crossMomentCounterexModel.fPost 1 0 1) -
            Real.sqrt (crossMomentCounterexModel.fPre 0 1)) ^ 2 ≤
          ∫ k : ℕ, (Real.sqrt (crossMomentCounterexModel.fPost 1 0 k) -
            Real.sqrt (crossMomentCounterexModel.fPre 0 k)) ^ 2 ∂Measure.count := by
        rw [integral_countable h_int]
        simp only [Measure.real_def, Measure.count_singleton, ENNReal.toReal_one, one_smul]
        have hsum_sq : Summable (fun k : ℕ ↦
            (Real.sqrt (crossMomentCounterexModel.fPost 1 0 k) -
              Real.sqrt (crossMomentCounterexModel.fPre 0 k)) ^ 2) := by
          simpa [Real.norm_of_nonneg (sq_nonneg _)] using integrable_count_iff.mp h_int
        exact hsum_sq.le_tsum 1 fun _ _ ↦ sq_nonneg _
      linarith [hsq, hsq_eq, h_term1, h_le_int]
    linarith
  have hmax : klStep crossMomentCounterexModel 1 (optAction crossMomentCounterexModel 1) =
      maxKL crossMomentCounterexModel 1 := klStep_optAction crossMomentCounterexModel 1
  rcases fin2_cases' (optAction crossMomentCounterexModel 1) with h0 | h1
  · exact h0
  · rw [h1] at hmax
    have hle := klStep_le_maxKL crossMomentCounterexModel 1 0
    linarith

private lemma two_mul_nat_sq_le_pow_of_ge {k : ℕ} (hk : 16 ≤ k) :
    (((k : ℝ) + 1) * ((k : ℝ) + 2)) ^ 2 ≤ (2 : ℝ) ^ (k + 1) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast hk
    have hstep : (((k : ℝ) + 2) * ((k : ℝ) + 3)) ^ 2 ≤
        2 * (((k : ℝ) + 1) * ((k : ℝ) + 2)) ^ 2 := by
      nlinarith [sq_nonneg ((k : ℝ) + 2), show ((k : ℝ) + 3) ^ 2 ≤ 2 * ((k : ℝ) + 1) ^ 2 by
        nlinarith]
    calc (((k + 1 : ℕ) + 1 : ℝ) * ((k + 1 : ℕ) + 2 : ℝ)) ^ 2
        = (((k : ℝ) + 2) * ((k : ℝ) + 3)) ^ 2 := by push_cast; ring
      _ ≤ 2 * (((k : ℝ) + 1) * ((k : ℝ) + 2)) ^ 2 := hstep
      _ ≤ 2 * (2 : ℝ) ^ (k + 1) := by nlinarith
      _ = (2 : ℝ) ^ (k + 1 + 1) := by rw [pow_succ']; ring

/-- Cross-parameter log-likelihood ratio `log(f_0^1 / f_0^{θ₀})` is NOT `L¹`-integrable under
`postStepMeasure 0 0`. -/
theorem crossMomentCounterexModel_cross_not_integrable :
    ¬ Integrable (fun k : ℕ ↦
        Real.log (crossMomentCounterexModel.fPost 1 0 k / crossMomentCounterexModel.fPre 0 k))
      (crossMomentCounterexModel.postStepMeasure 0 0) := by
  intro hint
  rw [DensityModel.postStepMeasure_def] at hint
  have hint_mul := (TauCeti.Probability.integrable_withDensity_ofReal_iff
    (measurable_of_countable _).aemeasurable
    (ae_of_all Measure.count (crossMomentCounterexModel.fPost_nonneg 0 0))).mp hint
  rw [integrable_count_iff] at hint_mul
  let err : ℕ → ℝ := fun k ↦ if k < 16 then 1 / 4 else 0
  have herr : Summable err := by
    refine summable_of_ne_finset_zero (s := Finset.range 16) fun k hk ↦ ?_
    rw [Finset.mem_range] at hk
    simp [err, hk]
  have hharm : Summable (fun k : ℕ ↦ (1 : ℝ) / (4 * ((k : ℝ) + 2))) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_) (hint_mul.add herr)
    by_cases hk16 : 16 ≤ k
    · have hk2 : k ≠ 0 ∧ k ≠ 1 := by omega
      have hf00 : crossMomentCounterexModel.fPost 0 0 k = teleSeq k := by
        simp [crossMomentCounterexModel, hk2.1, hk2.2]
      have hf10 : crossMomentCounterexModel.fPost 1 0 k = (2 : ℝ)⁻¹ ^ (k + 1) := by
        simp [crossMomentCounterexModel]
      have hfpre : crossMomentCounterexModel.fPre 0 k = teleSeq k := by
        simp [crossMomentCounterexModel]
      have hdiv : ((2 : ℝ)⁻¹ ^ (k + 1)) / teleSeq k =
          ((k : ℝ) + 1) * ((k : ℝ) + 2) / (2 : ℝ) ^ (k + 1) := by
        unfold teleSeq; rw [inv_pow]; field_simp
      have hsq_le : (((k : ℝ) + 1) * ((k : ℝ) + 2) / (2 : ℝ) ^ (k + 1)) ^ 2 ≤
          ((2 : ℝ) ^ (k + 1))⁻¹ := by
        rw [div_pow]
        have hnum := two_mul_nat_sq_le_pow_of_ge hk16
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
        calc (((k : ℝ) + 1) * ((k : ℝ) + 2)) ^ 2 / ((2 : ℝ) ^ (k + 1)) ^ 2
            ≤ (2 : ℝ) ^ (k + 1) / ((2 : ℝ) ^ (k + 1)) ^ 2 :=
              div_le_div_of_nonneg_right hnum (sq_nonneg _)
          _ = ((2 : ℝ) ^ (k + 1))⁻¹ := by rw [sq]; field_simp [hpos.ne']
      have hlog_le : 2 * Real.log (((k : ℝ) + 1) * ((k : ℝ) + 2) / (2 : ℝ) ^ (k + 1)) ≤
          -((k : ℝ) + 1) * Real.log 2 := by
        have hlog_sq := Real.log_le_log (by positivity) hsq_le
        rw [Real.log_pow, Real.log_inv, Real.log_pow] at hlog_sq
        push_cast at hlog_sq
        linarith
      have hl2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hneg_log : ((k : ℝ) + 1) / 4 ≤
          -Real.log (((k : ℝ) + 1) * ((k : ℝ) + 2) / (2 : ℝ) ^ (k + 1)) := by
        nlinarith
      have hnorm : ((k : ℝ) + 1) / 4 ≤
          ‖Real.log (crossMomentCounterexModel.fPost 1 0 k /
            crossMomentCounterexModel.fPre 0 k)‖ := by
        rw [hf10, hfpre, hdiv]
        exact hneg_log.trans (neg_le_abs _)
      have hnonneg_err : 0 ≤ err k := by dsimp [err]; split_ifs <;> norm_num
      have h1 : ((k : ℝ) + 1) / 4 * teleSeq k ≤
          crossMomentCounterexModel.fPost 0 0 k * ‖Real.log
            (crossMomentCounterexModel.fPost 1 0 k / crossMomentCounterexModel.fPre 0 k)‖ := by
        rw [← hf00]
        calc ((k : ℝ) + 1) / 4 * crossMomentCounterexModel.fPost 0 0 k
            = crossMomentCounterexModel.fPost 0 0 k * (((k : ℝ) + 1) / 4) := by ring
          _ ≤ crossMomentCounterexModel.fPost 0 0 k *
                ‖Real.log (crossMomentCounterexModel.fPost 1 0 k /
                  crossMomentCounterexModel.fPre 0 k)‖ :=
              mul_le_mul_of_nonneg_left hnorm (crossMomentCounterexModel.fPost_nonneg 0 0 k)
      have h2 : (1 : ℝ) / (4 * ((k : ℝ) + 2)) = ((k : ℝ) + 1) / 4 * teleSeq k := by
        unfold teleSeq
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hk1]
      change (1 : ℝ) / (4 * ((k : ℝ) + 2)) ≤
        ‖crossMomentCounterexModel.fPost 0 0 k •
          Real.log (crossMomentCounterexModel.fPost 1 0 k /
            crossMomentCounterexModel.fPre 0 k)‖ + err k
      rw [smul_eq_mul, norm_mul,
        Real.norm_of_nonneg (crossMomentCounterexModel.fPost_nonneg 0 0 k)]
      linarith
    · have hlt : k < 16 := not_le.mp hk16
      have herr_eq : err k = 1 / 4 := by simp [err, hlt]
      have hle : (1 : ℝ) / (4 * ((k : ℝ) + 2)) ≤ 1 / 4 := by
        have : (4 : ℝ) ≤ 4 * ((k : ℝ) + 2) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        exact one_div_le_one_div_of_le (by norm_num) this
      change (1 : ℝ) / (4 * ((k : ℝ) + 2)) ≤
        ‖crossMomentCounterexModel.fPost 0 0 k •
          Real.log (crossMomentCounterexModel.fPost 1 0 k /
            crossMomentCounterexModel.fPre 0 k)‖ + err k
      rw [herr_eq]
      linarith [norm_nonneg (crossMomentCounterexModel.fPost 0 0 k •
        Real.log (crossMomentCounterexModel.fPost 1 0 k / crossMomentCounterexModel.fPre 0 k))]
  have hharm2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := by
    have hmul := hharm.mul_left 4
    have heq : (fun k : ℕ ↦ 4 * ((1 : ℝ) / (4 * ((k : ℝ) + 2)))) =
        fun k : ℕ ↦ (1 : ℝ) / (((k + 1 : ℕ) : ℝ) + 1) := by
      ext k; push_cast
      rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
      field_simp
    rw [heq] at hmul
    exact (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) 1).mp hmul
  have hharm3 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
    refine (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp ?_
    convert hharm2 using 2
    push_cast; rfl
  exact Real.not_summable_one_div_natCast hharm3

/-- `crossMomentCounterexModel` does not satisfy `AssumpA1Cross`. -/
theorem crossMomentCounterexModel_not_assumpA1Cross :
    ¬ AssumpA1Cross crossMomentCounterexModel := fun hA1c ↦
  crossMomentCounterexModel_cross_not_integrable
    (memLp_and_integrable_log_of_assumpA1Cross hA1c 0 1 0).2

private lemma trajMeasure_inter_obs_eq' {𝓧 𝔸 : Type*}
    [MeasurableSpace 𝓧] [Nonempty 𝓧] [Finite 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸] [Nonempty 𝔸]
    (stepLaw : ℕ → 𝔸 → Measure 𝓧) [∀ n a, IsProbabilityMeasure (stepLaw n a)]
    (A : ControlPolicy 𝓧 𝔸) (k : ℕ) {E : Set (PathSpace 𝓧)}
    (hE : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) k] E)
    {a₀ : 𝔸} (hA : ∀ ω ∈ E, A.act (k + 1) ω = a₀)
    {S : Set 𝓧} (hS : MeasurableSet S) :
    Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
        (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
        (E ∩ {ω | obs (k + 1) ω ∈ S}) =
      stepLaw (k + 1) a₀ S *
        Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
          (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A) E := by
  let P := Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
    (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
  have : IsProbabilityMeasure P := by dsimp [P]; infer_instance
  let cond := P[fun ω ↦ ({ω' | obs (k + 1) ω' ∈ S}).indicator (fun _ ↦ (1 : ℝ)) ω |
    Filtration.piLE (X := fun _ : ℕ ↦ 𝓧 × ℝ) k]
  have hce : cond =ᵐ[P] fun ω ↦ (stepLaw (k + 1) (A.act (k + 1) ω) S).toReal := by
    have hstep := condExp_piLE_step_trajMeasure stepLaw A k
      (fun _ x ↦ S.indicator (fun _ ↦ (1 : ℝ)) x)
      (fun _ ↦ measurable_const.indicator hS)
      (fun _ ↦ (integrable_const _).indicator hS)
    refine hstep.trans (Eventually.of_forall fun ω ↦ ?_)
    dsimp only
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hE_meas : MeasurableSet E := (Filtration.piLE.le k) E hE
  have hS_meas : MeasurableSet {ω : PathSpace 𝓧 | obs (k + 1) ω ∈ S} :=
    hS.preimage (measurable_obs (k + 1))
  have hint_ind : Integrable
      (fun ω ↦ ({ω' | obs (k + 1) ω' ∈ S}).indicator (fun _ ↦ (1 : ℝ)) ω) P :=
    (integrable_const 1).indicator hS_meas
  have h_eq1 : ∫ ω in E, ({ω' | obs (k + 1) ω' ∈ S}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      (P (E ∩ {ω | obs (k + 1) ω ∈ S})).toReal := by
    rw [setIntegral_indicator hS_meas, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def]
  have h_eq2 : ∫ ω in E, ({ω' | obs (k + 1) ω' ∈ S}).indicator (fun _ ↦ (1 : ℝ)) ω ∂P =
      ∫ ω in E, cond ω ∂P := (setIntegral_condExp ((Filtration.piLE).le k) hint_ind hE).symm
  have h_eq3 : ∫ ω in E, cond ω ∂P =
      ∫ ω in E, (stepLaw (k + 1) a₀ S).toReal ∂P := by
    refine setIntegral_congr_ae hE_meas ?_
    filter_upwards [hce] with ω hω hωE
    rw [hω, hA ω hωE]
  rw [setIntegral_const, smul_eq_mul, Measure.real_def] at h_eq3
  have hreal : (P (E ∩ {ω | obs (k + 1) ω ∈ S})).toReal =
      (stepLaw (k + 1) a₀ S * P E).toReal := by
    rw [ENNReal.toReal_mul]; linarith [h_eq1, h_eq2, h_eq3]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P _)
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top P _))).mp hreal

private lemma trajMeasure_inter_randVar_eq_act_zero {𝓧 𝔸 : Type*}
    [MeasurableSpace 𝓧] [Nonempty 𝓧] [Fintype 𝔸] [Nonempty 𝔸]
    [MeasurableSpace 𝔸] [DiscreteMeasurableSpace 𝔸]
    (stepLaw : ℕ → 𝔸 → Measure 𝓧) [∀ n a, IsProbabilityMeasure (stepLaw n a)]
    (A : ControlPolicy 𝓧 𝔸) (k : ℕ) {E : Set (PathSpace 𝓧)}
    (hE : MeasurableSet[preRandSigma 𝓧 k] E) (a₀ : 𝔸) :
    Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
        (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
        (E ∩ {ω | unifAction 𝔸 (randVar k ω) = a₀}) =
      Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
          (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A) E *
        (Fintype.card 𝔸 : ℝ≥0∞)⁻¹ := by
  let P := Kernel.trajMeasure (X := fun _ : ℕ ↦ 𝓧 × ℝ)
    (initUniformLaw (𝓧 := 𝓧)) (trajStepKernel stepLaw A)
  have hind := indep_preRandSigma_randVar_trajMeasure stepLaw A k
  have hU_meas : MeasurableSet[MeasurableSpace.comap (randVar k) inferInstance]
      {ω : PathSpace 𝓧 | unifAction 𝔸 (randVar k ω) = a₀} :=
    ⟨unifAction 𝔸 ⁻¹' {a₀}, (measurable_unifAction (MeasurableSet.singleton a₀)), rfl⟩
  rw [Indep_iff] at hind
  rw [hind E _ hE hU_meas]
  have hmap : P.map (randVar k) = TauCeti.Probability.uniformMeasure 0 1 :=
    map_randVar_trajMeasure stepLaw A k
  have hunif : P {ω | unifAction 𝔸 (randVar k ω) = a₀} = (Fintype.card 𝔸 : ℝ≥0∞)⁻¹ := by
    have hpre : {ω : PathSpace 𝓧 | unifAction 𝔸 (randVar k ω) = a₀} =
        randVar k ⁻¹' (unifAction 𝔸 ⁻¹' {a₀}) := rfl
    rw [hpre, ← Measure.map_apply (measurable_randVar k)
      (measurable_unifAction (MeasurableSet.singleton a₀)), hmap,
      ← Measure.map_apply measurable_unifAction (MeasurableSet.singleton a₀),
      map_unifAction_uniform, uniformOn_univ, Measure.count_singleton, one_div]
  rw [hunif]

/-- **Counterexample 4 (Diagonal `AssumpA1` without `AssumpA1Cross`, `paper.tex:276-285`)**:
`crossMomentCounterexModel` satisfies `SupportEquiv`, diagonal `AssumpA1`, `AssumpA2`, and
`AssumpA3`, yet fails `AssumpA1Cross` and cross-`L¹` integrability of `B_0(0, 1)`. Moreover, for
`w = 2`, `q = 1`, `𝒩 = periodicExploreSet 2 1`, `n = 5` (`1 + 2 * 2 ≤ 5`, `5 ∉ 𝒩`), the adaptive
LLR increment `ω ↦ llrStep M (mleθ M A* 2 5 ω) A* 5 ω` is neither `Ppost M 1 0 A*`-integrable
nor in `L²(Ppost M 1 0 A*)`, refuting both Lemma 4 and Proposition `th:appen`'s `L²` hypothesis in
Theorem 2 under diagonal `AssumpA1` alone. -/
theorem counterexample_assumpA1_without_cross :
    let M := crossMomentCounterexModel
    let 𝒩 := periodicExploreSet 2 1
    let A_star := wccPolicy M 2 𝒩
    M.SupportEquiv ∧ AssumpA1 M ∧ AssumpA2 M ∧ AssumpA3 M ∧
      ¬ AssumpA1Cross M ∧
      ¬ Integrable (fun k : ℕ ↦ Real.log (M.fPost 1 0 k / M.fPre 0 k))
          (M.postStepMeasure 0 0) ∧
      WindowExploreSet 2 1 𝒩 ∧ 1 + 2 * 2 ≤ 5 ∧ 5 ∉ 𝒩 ∧
      ¬ Integrable (fun ω ↦ llrStep M (mleθ M A_star 2 5 ω) A_star 5 ω)
          (Ppost M 1 0 A_star) ∧
      ¬ MemLp (fun ω ↦ llrStep M (mleθ M A_star 2 5 ω) A_star 5 ω) 2
          (Ppost M 1 0 A_star) := by
  dsimp only
  set M := crossMomentCounterexModel
  set 𝒩 := periodicExploreSet 2 1
  set A_star := wccPolicy M 2 𝒩
  obtain ⟨hsupp, hA1, hA2, hA3⟩ := crossMomentCounterexModel_assumptions
  have hWin : WindowExploreSet 2 1 𝒩 := periodicExploreSet_isWindowExploreSet (by omega) (by omega)
  have hnot5 : 5 ∉ 𝒩 := by
    rw [show 𝒩 = periodicExploreSet 2 1 from rfl, periodicExploreSet_def]; simp
  have hnot3 : 3 ∉ 𝒩 := by
    rw [show 𝒩 = periodicExploreSet 2 1 from rfl, periodicExploreSet_def]; simp
  have hmem4 : 4 ∈ 𝒩 := by
    rw [show 𝒩 = periodicExploreSet 2 1 from rfl, periodicExploreSet_def]; simp
  let P := Ppost M 1 0 A_star
  let E : Set (PathSpace ℕ) :=
    {ω | ∀ j ∈ Finset.Icc 1 4, A_star.act j ω = 0 ∧ obs j ω = 0}
  have hpost00 : ∀ m : ℕ, 1 ≤ m → M.postStepLaw 1 0 m 0 {0} = ENNReal.ofReal (1 / 4) := by
    intro m hm
    rw [DensityModel.postStepLaw_apply, ite_eq_right (by omega), DensityModel.postStepMeasure_def,
      withDensity_apply _ (measurableSet_singleton 0), lintegral_singleton,
      Measure.count_singleton, mul_one]
    simp [M, crossMomentCounterexModel]
  have hpost00_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 4) := ENNReal.ofReal_pos.mpr (by norm_num)
  have hpe_step {k : ℕ} {E_k : Set (PathSpace ℕ)}
      (hE_meas : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℕ × ℝ) k] E_k)
      (hE_pos : 0 < P E_k) (hA : ∀ ω ∈ E_k, A_star.act (k + 1) ω = 0) :
      0 < P (E_k ∩ {ω | obs (k + 1) ω = 0}) := by
    have hP_eq : P (E_k ∩ {ω | obs (k + 1) ω = 0}) =
        M.postStepLaw 1 0 (k + 1) 0 {0} * P E_k := by
      simpa only [P, Ppost_def, Set.mem_singleton_iff] using
        trajMeasure_inter_obs_eq' (M.postStepLaw 1 0) A_star k hE_meas hA
          (measurableSet_singleton 0)
    rw [hP_eq, hpost00 (k + 1) (by omega)]
    exact ENNReal.mul_pos hpost00_pos.ne' hE_pos.ne'
  have hm_pre_le_piLE (k : ℕ) :
      preRandSigma ℕ k ≤ Filtration.piLE (X := fun _ : ℕ ↦ ℕ × ℝ) k := by
    cases k with
    | zero => rw [preRandSigma_zero]; exact bot_le
    | succ m => exact (preRandSigma_le_obsFiltration (m + 1)).trans_eq (obsFiltration_succ m)
  have hm_rand_piLE (k : ℕ) :
      MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℕ × ℝ) k]
        {ω : PathSpace ℕ | unifAction (Fin 2) (randVar k ω) = 0} := by
    rw [Filtration.piLE_eq_comap_frestrictLe]
    refine ⟨{x | unifAction (Fin 2) (x ⟨k, Finset.mem_Iic.2 le_rfl⟩).2 = 0},
      (measurable_unifAction.comp (measurable_snd.comp (measurable_pi_apply _)))
        (MeasurableSet.singleton 0), ?_⟩
    ext ω; simp [randVar_apply, frestrictLe_apply]
  have hm_Icc_preRand (k : ℕ) (hk : 1 ≤ k) :
      MeasurableSet[preRandSigma ℕ k]
        {ω : PathSpace ℕ | ∀ j ∈ Finset.Icc 1 k, A_star.act j ω = 0 ∧ obs j ω = 0} := by
    let _ : MeasurableSpace (PathSpace ℕ) := preRandSigma ℕ k
    rw [show {ω : PathSpace ℕ | ∀ j ∈ Finset.Icc 1 k, A_star.act j ω = 0 ∧ obs j ω = 0} =
        ⋂ j ∈ Finset.Icc 1 k, {ω | A_star.act j ω = 0} ∩ {ω | obs j ω = 0} from by
      ext ω; simp]
    refine Finset.measurableSet_biInter _ fun j hj ↦ ?_
    have hj' := Finset.mem_Icc.mp hj
    exact ((measurable_act_preRandSigma_of_le A_star hj'.1 hj'.2)
      (MeasurableSet.singleton 0)).inter
      ((measurable_obs_preRandSigma_of_le hj'.2 hk) (MeasurableSet.singleton 0))
  have hm_E_piLE : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℕ × ℝ) 4] E := by
    have hpre := hm_Icc_preRand 4 (by omega)
    exact hm_pre_le_piLE 4 _ hpre
  have hE_meas : MeasurableSet E := (Filtration.piLE.le 4) E hm_E_piLE
  let E1a : Set (PathSpace ℕ) := {ω | unifAction (Fin 2) (randVar 0 ω) = 0}
  let E1b : Set (PathSpace ℕ) := {ω | ∀ j ∈ Finset.Icc 1 1, A_star.act j ω = 0 ∧ obs j ω = 0}
  let E2a : Set (PathSpace ℕ) := E1b ∩ {ω | unifAction (Fin 2) (randVar 1 ω) = 0}
  let E2b : Set (PathSpace ℕ) := {ω | ∀ j ∈ Finset.Icc 1 2, A_star.act j ω = 0 ∧ obs j ω = 0}
  let E3b : Set (PathSpace ℕ) := {ω | ∀ j ∈ Finset.Icc 1 3, A_star.act j ω = 0 ∧ obs j ω = 0}
  let E4a : Set (PathSpace ℕ) := E3b ∩ {ω | unifAction (Fin 2) (randVar 3 ω) = 0}
  have hP_unif : ∀ k {S : Set (PathSpace ℕ)},
      MeasurableSet[preRandSigma ℕ k] S → 0 < P S →
      0 < P (S ∩ {ω | unifAction (Fin 2) (randVar k ω) = 0}) := by
    intro k S hS_meas hS_pos
    have hP_eq : P (S ∩ {ω | unifAction (Fin 2) (randVar k ω) = 0}) =
        P S * (Fintype.card (Fin 2) : ℝ≥0∞)⁻¹ := by
      simpa only [P, Ppost_def] using
        trajMeasure_inter_randVar_eq_act_zero (M.postStepLaw 1 0) A_star k hS_meas 0
    rw [hP_eq]
    exact ENNReal.mul_pos hS_pos.ne' (ENNReal.inv_pos.mpr (by norm_num)).ne'
  have hE1a_pos : 0 < P E1a := by
    have h := hP_unif 0 (S := Set.univ) MeasurableSet.univ (by simp [P])
    simpa [E1a] using h
  have hE1a_pi0 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℕ × ℝ) 0] E1a := hm_rand_piLE 0
  have hE1b_eq : E1b = E1a ∩ {ω | obs 1 ω = 0} := by
    ext ω
    have hact1 : A_star.act 1 ω = unifAction (Fin 2) (randVar 0 ω) := wccPolicy_act_one M 2 𝒩 ω
    simp only [E1b, E1a, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_Icc]
    refine ⟨fun h ↦ ⟨hact1 ▸ (h 1 ⟨le_rfl, le_rfl⟩).1, (h 1 ⟨le_rfl, le_rfl⟩).2⟩,
      fun ⟨h1, h2⟩ j hj ↦ ?_⟩
    have hj1 : j = 1 := by omega
    subst hj1
    exact ⟨hact1.trans h1, h2⟩
  have hE1b_pos : 0 < P E1b := by
    rw [hE1b_eq]
    refine hpe_step hE1a_pi0 hE1a_pos fun ω hω ↦ ?_
    rw [wccPolicy_act_one]; exact hω
  have hE2a_pos : 0 < P E2a := hP_unif 1 (hm_Icc_preRand 1 (by omega)) hE1b_pos
  have hE2a_pi1 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℕ × ℝ) 1] E2a :=
    (hm_pre_le_piLE 1 _ (hm_Icc_preRand 1 (by omega))).inter (hm_rand_piLE 1)
  have hE2b_eq : E2b = E2a ∩ {ω | obs 2 ω = 0} := by
    ext ω
    have hact2 : A_star.act 2 ω = unifAction (Fin 2) (randVar 1 ω) := by
      simpa using wccPolicy_act_of_le_or_mem M 2 𝒩 (by omega : 1 ≤ 2) (Or.inl (by omega)) ω
    simp only [E2b, E2a, E1b, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_Icc]
    constructor
    · intro h
      refine ⟨⟨fun j hj ↦ h j ⟨hj.1, by omega⟩, ?_⟩, (h 2 ⟨by omega, le_rfl⟩).2⟩
      rw [← hact2]; exact (h 2 ⟨by omega, le_rfl⟩).1
    · intro ⟨⟨h1, h2⟩, h3⟩ j hj
      have hj_cases : j = 1 ∨ j = 2 := by omega
      rcases hj_cases with rfl | rfl
      · exact h1 1 ⟨le_rfl, le_rfl⟩
      · exact ⟨hact2.trans h2, h3⟩
  have hE2b_pos : 0 < P E2b := by
    rw [hE2b_eq]
    refine hpe_step hE2a_pi1 hE2a_pos fun ω hω ↦ ?_
    have hact2 : A_star.act 2 ω = unifAction (Fin 2) (randVar 1 ω) := by
      simpa using wccPolicy_act_of_le_or_mem M 2 𝒩 (by omega : 1 ≤ 2) (Or.inl (by omega)) ω
    exact hact2.trans hω.2
  have hmle_on_pair : ∀ (n : ℕ) (ω : PathSpace ℕ), n = 3 ∨ n = 5 →
      (∀ m ∈ Finset.Icc (n - 2) (n - 1), A_star.act m ω = 0 ∧ obs m ω = 0) →
      mleθ M A_star 2 n ω = 1 := by
    intro n ω hn hw
    refine mleθ_eq_of_strict_max M A_star 2 n ω fun ϑ hne ↦ ?_
    rcases fin2_cases' ϑ with rfl | rfl
    · rw [windowLogLik_apply, windowLogLik_apply]
      have hcongr (u : Fin 2) : ∑ m ∈ Finset.Icc (n - 2) (n - 1),
          Real.log (M.fPost u (A_star.act m ω) (obs m ω)) =
          ∑ _m ∈ Finset.Icc (n - 2) (n - 1), Real.log (M.fPost u 0 0) :=
        Finset.sum_congr rfl fun m hm ↦ by rw [(hw m hm).1, (hw m hm).2]
      have hcard : (Finset.Icc (n - 2) (n - 1)).card = 2 := by rcases hn with rfl | rfl <;> decide
      rw [hcongr 0, hcongr 1, Finset.sum_const, Finset.sum_const, hcard, nsmul_eq_mul, nsmul_eq_mul]
      simp only [M, crossMomentCounterexModel, ↓reduceIte, fin2_one_ne_zero']
      have hlog : Real.log (1 / 4 : ℝ) < Real.log (1 / 2 : ℝ) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      linarith
    · exact absurd rfl hne
  have hact3_on_E2b : ∀ ω ∈ E2b, A_star.act 3 ω = 0 := fun ω hω ↦ by
    rw [wccPolicy_act_of_gt_of_notMem M (by omega : 1 ≤ 2) (by omega : 2 < 3) hnot3 ω]
    have hmle3 : mleθ M A_star 2 3 ω = 1 :=
      hmle_on_pair 3 ω (Or.inl rfl) fun m hm ↦ by
        have hm' : m ∈ Finset.Icc 1 2 := by
          rw [Finset.mem_Icc] at hm ⊢; omega
        exact hω m hm'
    rw [hmle3, crossMomentCounterexModel_optAction_one]
  have hE3b_eq : E3b = E2b ∩ {ω | obs 3 ω = 0} := by
    ext ω
    simp only [E3b, E2b, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_Icc]
    constructor
    · intro h
      exact ⟨fun j hj ↦ h j ⟨hj.1, by omega⟩, (h 3 ⟨by omega, le_rfl⟩).2⟩
    · intro ⟨h1, h2⟩ j hj
      rcases (Nat.le_iff_lt_or_eq.mp hj.2) with hlt | rfl
      · exact h1 j ⟨hj.1, Nat.lt_succ_iff.mp hlt⟩
      · exact ⟨hact3_on_E2b ω (by simpa [E2b] using h1), h2⟩
  have hE3b_pos : 0 < P E3b := by
    rw [hE3b_eq]
    exact hpe_step (hm_pre_le_piLE 2 _ (hm_Icc_preRand 2 (by omega))) hE2b_pos hact3_on_E2b
  have hE4a_pos : 0 < P E4a := hP_unif 3 (hm_Icc_preRand 3 (by omega)) hE3b_pos
  have hE4a_pi3 : MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ ℕ × ℝ) 3] E4a :=
    (hm_pre_le_piLE 3 _ (hm_Icc_preRand 3 (by omega))).inter (hm_rand_piLE 3)
  have hact4_on_E4a : ∀ ω ∈ E4a, A_star.act 4 ω = 0 := fun ω hω ↦ by
    have hact4 : A_star.act 4 ω = unifAction (Fin 2) (randVar 3 ω) := by
      simpa using wccPolicy_act_of_le_or_mem M 2 𝒩 (by omega : 1 ≤ 4) (Or.inr hmem4) ω
    exact hact4.trans hω.2
  have hE_eq : E = E4a ∩ {ω | obs 4 ω = 0} := by
    ext ω
    have hact4 : A_star.act 4 ω = unifAction (Fin 2) (randVar 3 ω) := by
      simpa using wccPolicy_act_of_le_or_mem M 2 𝒩 (by omega : 1 ≤ 4) (Or.inr hmem4) ω
    simp only [E, E4a, E3b, Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_Icc]
    constructor
    · intro h
      refine ⟨⟨fun j hj ↦ h j ⟨hj.1, by omega⟩, ?_⟩, (h 4 ⟨by omega, le_rfl⟩).2⟩
      rw [← hact4]; exact (h 4 ⟨by omega, le_rfl⟩).1
    · intro ⟨⟨h1, h2⟩, h3⟩ j hj
      rcases (Nat.le_iff_lt_or_eq.mp hj.2) with hlt | rfl
      · exact h1 j ⟨hj.1, Nat.lt_succ_iff.mp hlt⟩
      · exact ⟨hact4.trans h2, h3⟩
  have hPE_pos : 0 < P E := by
    rw [hE_eq]
    exact hpe_step hE4a_pi3 hE4a_pos hact4_on_E4a
  have hact5_on_E : ∀ ω ∈ E, A_star.act 5 ω = 0 := fun ω hω ↦ by
    rw [wccPolicy_act_of_gt_of_notMem M (by omega : 1 ≤ 2) (by omega : 2 < 5) hnot5 ω]
    have hmle5 : mleθ M A_star 2 5 ω = 1 :=
      hmle_on_pair 5 ω (Or.inr rfl) fun m hm ↦ by
        have hm' : m ∈ Finset.Icc 1 4 := by rw [Finset.mem_Icc] at hm ⊢; omega
        exact hω m hm'
    rw [hmle5, crossMomentCounterexModel_optAction_one]
  have hmle5_on_E : ∀ ω ∈ E, mleθ M A_star 2 5 ω = 1 := fun ω hω ↦
    hmle_on_pair 5 ω (Or.inr rfl) fun m hm ↦ by
      have hm' : m ∈ Finset.Icc 1 4 := by rw [Finset.mem_Icc] at hm ⊢; omega
      exact hω m hm'
  have hmap_obs5 : (P.restrict E).map (obs 5) = P E • M.postStepMeasure 0 0 := by
    ext S hS
    rw [Measure.map_apply (measurable_obs 5) hS, Measure.restrict_apply ((measurable_obs 5) hS),
      Set.inter_comm]
    have hP_eq := trajMeasure_inter_obs_eq' (M.postStepLaw 1 0) A_star 4 hm_E_piLE hact5_on_E hS
    simp only [P, Ppost_def] at hP_eq ⊢
    rw [show E ∩ obs 5 ⁻¹' S = E ∩ {ω | obs (4 + 1) ω ∈ S} from rfl, hP_eq,
      DensityModel.postStepLaw_apply, ite_eq_right (by omega), smul_apply, smul_eq_mul,
      mul_comm]
  have hnot_int :
      ¬ Integrable (fun ω ↦ llrStep M (mleθ M A_star 2 5 ω) A_star 5 ω) P := by
    intro hint
    have hint_on : Integrable
        (fun ω ↦ Real.log (M.fPost 1 0 (obs 5 ω) / M.fPre 0 (obs 5 ω))) (P.restrict E) := by
      refine hint.integrableOn.congr_fun (fun ω hω ↦ ?_) hE_meas
      simp only [llrStep_apply, hmle5_on_E ω hω, hact5_on_E ω hω]
    have hint_map : Integrable
        (fun k : ℕ ↦ Real.log (M.fPost 1 0 k / M.fPre 0 k)) ((P.restrict E).map (obs 5)) :=
      (integrable_map_measure (measurable_of_countable _).aestronglyMeasurable
        (measurable_obs 5).aemeasurable).mpr hint_on
    rw [hmap_obs5] at hint_map
    have hcross : Integrable
        (fun k : ℕ ↦ Real.log (M.fPost 1 0 k / M.fPre 0 k)) (M.postStepMeasure 0 0) :=
      (integrable_smul_measure hPE_pos.ne' (measure_ne_top P E)).mp hint_map
    exact crossMomentCounterexModel_cross_not_integrable hcross
  have hnot_memLp :
      ¬ MemLp (fun ω ↦ llrStep M (mleθ M A_star 2 5 ω) A_star 5 ω) 2 P :=
    fun hmem ↦ hnot_int (hmem.integrable one_le_two)
  exact ⟨hsupp, hA1, hA2, hA3, crossMomentCounterexModel_not_assumpA1Cross,
    crossMomentCounterexModel_cross_not_integrable, hWin, by omega, hnot5, hnot_int, hnot_memLp⟩

end CrossMomentCounterexample

end Papers.arxiv_2310_17223
