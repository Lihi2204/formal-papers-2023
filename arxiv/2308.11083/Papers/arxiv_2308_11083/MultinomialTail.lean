module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios Los, Thomas Sauerwald, "An
   Improved Drift Theorem for Balanced Allocations", arXiv:2308.11083,
   https://arxiv.org/abs/2308.11083, DOI: https://doi.org/10.1145/3673900. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11083.Defs
public import Papers.arxiv_2308_11083.ExponentialMoments
public import Papers.arxiv_2308_11083.MultinomialFKG

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Multinomial Tail Bounds, Exponential Weights, and Unsampled-Bin Concentration

Probabilistic lower-bound toolkit for Section 7 of `arXiv:2308.11083`. -/

public section
namespace Papers.arxiv_2308_11083
open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### 1. Thinning Event-Probability Domination -/
private lemma sum_smul_dirac_apply {α : Type*} [MeasurableSpace α] (s : Finset α)
    (c : α → ℝ≥0∞) {E : Set α} (hE : MeasurableSet E) :
    (∑ a ∈ s, c a • Measure.dirac a) E = ∑ a ∈ s, c a * E.indicator 1 a := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_apply, smul_apply,
      Measure.dirac_apply' a hE, smul_eq_mul, ih]
private noncomputable def thinnedMultinomialMeasure (n K : ℕ) (q : ℝ) :
    Measure (Fin K → Option (Fin n)) := ∑ y₀ : Fin K → Option (Fin n),
  ENNReal.ofReal (∏ t : Fin K, thinnedBinProb q (y₀ t)) • Measure.dirac y₀
private lemma isProbabilityMeasure_thinnedMultinomialMeasure {n K : ℕ} (hn : 0 < n) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : IsProbabilityMeasure (thinnedMultinomialMeasure n K q) where
  measure_univ := by
    rw [thinnedMultinomialMeasure, sum_smul_dirac_apply univ _ MeasurableSet.univ]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ thinnedBinProb_nonneg hq _,
      sum_prod_thinnedBinProb hn q, ENNReal.ofReal_one]
private lemma isThinnedMultinomial_canonical {n K : ℕ} (hn : 0 < n) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    IsThinnedMultinomial (thinnedMultinomialMeasure n K q) q (fun t y ↦ y t) := by
  rw [isThinnedMultinomial_def]; refine ⟨hn, hq, fun t ↦ measurable_pi_apply t, fun y₀ ↦ ?_⟩
  have hmeas : MeasurableSet ({y : Fin K → Option (Fin n) | ∀ t, y t = y₀ t}) := by
    rw [show ({y : Fin K → Option (Fin n) | ∀ t, y t = y₀ t} : Set _) =
      {y | (fun t ↦ y t) ∈ ({y₀} : Set _)} by ext y; simp [funext_iff]]
    exact measurableSet_preimage_config (fun t ↦ measurable_pi_apply t) {y₀}
  rw [Measure.real, thinnedMultinomialMeasure, sum_smul_dirac_apply univ _ hmeas]
  simp_rw [show ∀ y₁ : Fin K → Option (Fin n),
      ENNReal.ofReal (∏ t, thinnedBinProb q (y₁ t)) * Set.indicator {y | ∀ t, y t = y₀ t} 1 y₁ =
      if y₁ = y₀ then ENNReal.ofReal (∏ t, thinnedBinProb q (y₀ t)) else 0 from fun y₁ ↦ by
    by_cases hy : y₁ = y₀
    · subst hy; rw [ite_eq_left rfl, Set.indicator_of_mem (fun _ ↦ rfl), Pi.one_apply, mul_one]
    · rw [ite_eq_right hy, Set.indicator_of_notMem (fun h ↦ hy (funext h)), mul_zero]]
  rw [sum_ite_eq' univ y₀, ite_eq_left (mem_univ y₀)]
  exact ENNReal.toReal_ofReal (prod_nonneg fun _ _ ↦ thinnedBinProb_nonneg hq _)
private lemma configBinCount_update_some_le_none {K n : ℕ} (y : Fin K → Option (Fin n))
    (t : Fin K) (i j : Fin n) : configBinCount (Function.update y t none) j ≤
      configBinCount (Function.update y t (some i)) j := by
  rw [configBinCount_def, configBinCount_def]; refine card_le_card fun s hs ↦ ?_
  rw [mem_filter] at hs ⊢; refine ⟨mem_univ s, ?_⟩; by_cases hst : s = t; · subst hst; simp at hs
  · simpa [Function.update_of_ne hst] using hs.2
private lemma measureReal_event_le_of_condExp_ge {K n : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (hn : 0 < n) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) {B : Fin K → Ω → Option (Fin n)}
    (hB : ∀ t : Fin K, Measurable[ℱ (t.1 + 1)] (B t)) (hc : ∀ (t : Fin K) (i : Fin n),
      (fun _ : Ω ↦ q / (n : ℝ)) ≤ᵐ[P] P[Set.indicator {ω | B t ω = some i} (1 : Ω → ℝ) | ℱ t.1])
    (E : (Fin K → Option (Fin n)) → Prop) {b : ℝ}
    (hmono : ∀ y₁ y₂, (∀ j, configBinCount y₁ j ≤ configBinCount y₂ j) → E y₂ → E y₁)
    (hb : ∀ {Ω' : Type} [MeasurableSpace Ω'] {Q : Measure Ω'} [IsProbabilityMeasure Q]
      {Y : Fin K → Ω' → Option (Fin n)}, IsThinnedMultinomial Q q Y →
        Q.real {ω' | E (fun t ↦ Y t ω')} ≤ b) : P.real {ω | E (fun t ↦ B t ω)} ≤ b := by
  classical
  let G : (Fin K → Option (Fin n)) → ℝ := fun y ↦ if E y then 1 else 0
  have hG : ∀ y t i, G (Function.update y t (some i)) ≤ G (Function.update y t none) :=
    fun y t i ↦ by
      dsimp only [G]; by_cases h1 : E (Function.update y t (some i))
      · rw [ite_eq_left h1, ite_eq_left (hmono _ _ (configBinCount_update_some_le_none y t i) h1)]
      · rw [ite_eq_right h1]; split_ifs <;> norm_num
  have hm : MeasurableSet {ω | E (fun t ↦ B t ω)} :=
    measurableSet_preimage_config (fun t ↦ (hB t).mono (ℱ.le _) le_rfl) {y | E y}
  rw [← integral_indicator_one hm, show Set.indicator {ω | E (fun t ↦ B t ω)} (1 : Ω → ℝ) =
      fun ω ↦ G (fun t ↦ B t ω) from funext fun ω ↦ by
    by_cases h : E (fun t ↦ B t ω) <;> simp [G, h]]
  let Q₀ := thinnedMultinomialMeasure n K q
  let _ : IsProbabilityMeasure Q₀ := isProbabilityMeasure_thinnedMultinomialMeasure hn hq
  have hY₀ := isThinnedMultinomial_canonical (K := K) hn hq
  have heq : (∑ y, (∏ t, thinnedBinProb q (y t)) * G y) = Q₀.real {y | E y} := by
    rw [hY₀.measureReal_event E, sum_filter]; exact sum_congr rfl fun _ _ ↦ by
      dsimp [G]; split_ifs <;> ring
  exact (integral_le_sum_thinnedBinProb_of_condExp_ge ℱ hn hq hB hc hG).trans
    (heq.trans_le (hb hY₀))
/-- Max-load survival bound on `(Ω, P)` via thinning. -/
theorem measureReal_forall_binCount_lt_le_of_condExp_ge {K n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (hn : 0 < n) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {B : Fin K → Ω → Option (Fin n)}
    (hB_adap : ∀ t : Fin K, Measurable[ℱ (t.1 + 1)] (B t))
    (hcond_ge : ∀ (t : Fin K) (i : Fin n), (fun _ : Ω ↦ q / (n : ℝ)) ≤ᵐ[P]
      P[Set.indicator {ω | B t ω = some i} (1 : Ω → ℝ) | ℱ t.1]) (T : ℕ) :
    P.real {ω | ∀ i : Fin n, binCount B i ω < T} ≤
      Real.exp (-(n : ℝ) * binomTailProb K (q / (n : ℝ)) T) := by
  simpa only [binCount_def] using measureReal_event_le_of_condExp_ge ℱ hn hq hB_adap hcond_ge
    (fun y ↦ ∀ i : Fin n, configBinCount y i < T) (fun _ _ hle h i ↦ lt_of_le_of_lt (hle i) (h i))
    (fun hY ↦ by simpa only [binCount_def] using hY.measureReal_forall_binCount_lt_le_exp T)
/-- Overload bin-count Chebyshev lower-tail bound on `(Ω, P)` via thinning. -/
theorem measureReal_overloadBinCount_le_half_le_of_condExp_ge {K n : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ)
    (hn : 0 < n) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) {B : Fin K → Ω → Option (Fin n)}
    (hB_adap : ∀ t : Fin K, Measurable[ℱ (t.1 + 1)] (B t))
    (hcond_ge : ∀ (t : Fin K) (i : Fin n), (fun _ : Ω ↦ q / (n : ℝ)) ≤ᵐ[P]
      P[Set.indicator {ω | B t ω = some i} (1 : Ω → ℝ) | ℱ t.1])
    {T : ℕ} (hpT : 0 < binomTailProb K (q / (n : ℝ)) T) :
    P.real {ω | (overloadBinCount B T ω : ℝ) ≤ (n : ℝ) * binomTailProb K (q / (n : ℝ)) T / 2} ≤
      4 / ((n : ℝ) * binomTailProb K (q / (n : ℝ)) T) := by
  simpa only [overloadBinCount_def, binCount_def] using
    measureReal_event_le_of_condExp_ge ℱ hn hq hB_adap hcond_ge
      (fun y ↦ ((univ.filter (T ≤ configBinCount y ·)).card : ℝ) ≤
        (n : ℝ) * binomTailProb K (q / (n : ℝ)) T / 2)
      (fun _ _ hle h ↦ (Nat.cast_le.mpr (card_le_card fun i hi ↦ by
        rw [mem_filter] at hi ⊢; exact ⟨mem_univ i, hi.2.trans (hle i)⟩)).trans h)
      (fun hY ↦ by simpa only [overloadBinCount_def, binCount_def] using
        hY.measureReal_overloadBinCount_le_half_le hpT)
/-! ### 2. Binomial Point-Mass Bounds, Max-Load Gap, and Overload Bin Counts -/
private lemma card_filter_sortedNormLoad {n : ℕ} (x : Fin n → ℝ) (P_pred : ℝ → Prop)
    [DecidablePred P_pred] : (univ.filter fun i ↦ P_pred (sortedNormLoad x i)).card =
      (univ.filter fun i ↦ P_pred (normLoad x i)).card := by
  refine card_bij (fun r _ ↦ (binRank x).symm r) (fun r hr ↦ ?_)
    (fun _ _ _ _ h ↦ (binRank x).symm.injective h)
    (fun i hi ↦ ⟨binRank x i, ?_, (binRank x).symm_apply_apply i⟩)
  · rw [mem_filter] at hr ⊢; rw [normLoad_binRank_symm]; exact ⟨mem_univ _, hr.2⟩
  · rw [mem_filter] at hi ⊢; rw [sortedNormLoad_binRank]; exact ⟨mem_univ _, hi.2⟩
private lemma mul_exp_neg_half_log {x : ℝ} (hx : 0 < x) :
    x * Real.exp (-(1 / 2 : ℝ) * Real.log x) = Real.sqrt x := by
  rw [show x * Real.exp (-(1 / 2 : ℝ) * Real.log x) =
      Real.exp (Real.log x) * Real.exp (-(1 / 2 : ℝ) * Real.log x) by rw [Real.exp_log hx],
    ← Real.exp_add, show Real.log x + -(1 / 2 : ℝ) * Real.log x = Real.log (Real.sqrt x) by
      rw [Real.log_sqrt hx.le]; ring, Real.exp_log (Real.sqrt_pos.mpr hx)]
private lemma cub_div_six_le_exp {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 6 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero] at h; norm_num [Nat.factorial] at h; linarith [sq_nonneg x]
private lemma measureReal_iInter_of_iIndepFun {m : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {α : Fin m → Type*} [∀ t, MeasurableSpace (α t)]
    {S : ∀ t, Ω → α t} (hindep : iIndepFun S P) {E : ∀ t, Set (α t)}
    (hE : ∀ t, MeasurableSet (E t)) :
    P.real (⋂ t : Fin m, S t ⁻¹' E t) = ∏ t : Fin m, P.real (S t ⁻¹' E t) := by
  have h := hindep.meas_biInter (S := (univ : Finset (Fin m))) (s := fun t ↦ S t ⁻¹' E t)
    fun t _ ↦ ⟨E t, hE t, rfl⟩
  simp only [mem_univ, Set.iInter_true] at h; simp only [Measure.real, h, ENNReal.toReal_prod]
private lemma one_sub_le_measureReal_of_ae_imp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Bad Good : Set Ω} {ε : ℝ}
    (hBad_meas : MeasurableSet Bad) (hBad : P.real Bad ≤ ε)
    (himp : ∀ᵐ ω ∂P, ω ∉ Bad → ω ∈ Good) : 1 - ε ≤ P.real Good := by
  obtain ⟨N, hN_sub, _, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp himp)
  have hM_sub : Badᶜ \ N ⊆ Good := fun _ ⟨h1, h2⟩ ↦
    Classical.byContradiction fun h3 ↦ h2 (hN_sub fun h4 ↦ h3 (h4 h1))
  have hN_real : P.real N = 0 := by simp [Measure.real, hN_zero]
  have hunion : P.real Badᶜ ≤ P.real (Badᶜ \ N) + P.real N :=
    (measureReal_mono fun ω h ↦ by by_cases hN : ω ∈ N <;> simp [h, hN]).trans
      (measureReal_union_le _ _)
  rw [measureReal_compl hBad_meas, probReal_univ] at hunion
  linarith [measureReal_mono (μ := P) hM_sub]
/-- Elementary lower bound $(K / T)^T \le \binom{K}{T}$ for $T \le K$. -/
private lemma pow_div_le_choose {K T : ℕ} (hTK : T ≤ K) :
    ((K : ℝ) / (T : ℝ)) ^ T ≤ (Nat.choose K T : ℝ) := by
  induction T generalizing K with
  | zero => simp
  | succ t ih => cases K with | zero => omega | succ k =>
      have htk : t ≤ k := Nat.le_of_succ_le_succ hTK
      rcases eq_or_lt_of_le (Nat.zero_le t) with rfl | ht_pos; · simp
      · have hid : ((k : ℝ) + 1) * (Nat.choose k t : ℝ) =
            (Nat.choose (k + 1) (t + 1) : ℝ) * ((t : ℝ) + 1) :=
          by exact_mod_cast Nat.add_one_mul_choose_eq k t
        have hdiv : ((k + 1 : ℕ) : ℝ) / ((t + 1 : ℕ) : ℝ) ≤ (k : ℝ) / (t : ℝ) := by
          rw [div_le_div_iff₀ (by positivity) (Nat.cast_pos.mpr ht_pos)]
          push_cast; nlinarith [show (t : ℝ) ≤ (k : ℝ) from Nat.cast_le.mpr htk]
        rw [pow_succ']
        exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hdiv t).trans (ih htk))
          (by positivity)).trans_eq (by
            rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]; push_cast at hid ⊢; linarith)
/-- Exponential point-mass lower bound on `binomTailProb K p T` for $1 \le T \le K$. -/
theorem exp_le_binomTailProb {K T : ℕ} (hT1 : 1 ≤ T) (hTK : T ≤ K) {p : ℝ}
    (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) :
    Real.exp (-(T : ℝ) * Real.log ((T : ℝ) / ((K : ℝ) * p)) - 2 * (K : ℝ) * p) ≤
      binomTailProb K p T := by
  have hKp : 0 < (K : ℝ) * p := mul_pos (Nat.cast_pos.mpr (hT1.trans hTK)) hp.1
  have hT_pos : 0 < (T : ℝ) := Nat.cast_pos.mpr hT1
  have hexp_T : Real.exp (-(T : ℝ) * Real.log ((T : ℝ) / ((K : ℝ) * p))) =
      (((K : ℝ) * p) / (T : ℝ)) ^ T := by
    rw [show -(T : ℝ) * Real.log ((T : ℝ) / ((K : ℝ) * p)) =
        (T : ℝ) * (-Real.log ((T : ℝ) / ((K : ℝ) * p))) by ring,
      ← Real.log_inv, inv_div, ← Real.log_pow, Real.exp_log (pow_pos (div_pos hKp hT_pos) T)]
  have h1 : (((K : ℝ) * p) / (T : ℝ)) ^ T ≤ (Nat.choose K T : ℝ) * p ^ T := by
    rw [mul_div_right_comm, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_div_le_choose hTK) (pow_nonneg hp.1.le T)
  have hKT : ((K - T : ℕ) : ℝ) ≤ (K : ℝ) := Nat.cast_le.mpr (Nat.sub_le K T)
  have h2 : Real.exp (-2 * (K : ℝ) * p) ≤ (1 - p) ^ (K - T) :=
    (Real.exp_le_exp.mpr (by nlinarith [hp.1] : -2 * (K : ℝ) * p ≤ (K - T : ℕ) * (-2 * p))).trans
      ((Real.exp_nat_mul (-2 * p) (K - T)).le.trans
        (pow_le_pow_left₀ (Real.exp_nonneg _) (exp_neg_two_mul_le_one_sub hp.1.le hp.2) _))
  rw [show -(T : ℝ) * Real.log ((T : ℝ) / ((K : ℝ) * p)) - 2 * (K : ℝ) * p =
      -(T : ℝ) * Real.log ((T : ℝ) / ((K : ℝ) * p)) + (-2 * (K : ℝ) * p) by ring,
    Real.exp_add, hexp_T]; exact (mul_le_mul h1 h2 (Real.exp_nonneg _)
    (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1.le T))).trans
    (single_le_binomTailProb hTK ⟨hp.1.le, by linarith [hp.2]⟩)
private lemma exp_neg_le_binomTailProb_of_ratio {K T : ℕ} {p : ℝ} (T_hi R E : ℝ) (hT1 : 1 ≤ T)
    (hTK : T ≤ K) (hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2)) (hT_hi : (T : ℝ) ≤ T_hi)
    (hrat_lo : 1 ≤ (T : ℝ) / ((K : ℝ) * p)) (hrat_hi : (T : ℝ) / ((K : ℝ) * p) ≤ R)
    (hE : T_hi * Real.log R + 2 * (K : ℝ) * p ≤ E) : Real.exp (-E) ≤ binomTailProb K p T := by
  have hKp : 0 < (K : ℝ) * p := mul_pos (Nat.cast_pos.mpr (hT1.trans hTK)) hp.1
  have hlog : Real.log ((T : ℝ) / ((K : ℝ) * p)) ≤ Real.log R :=
    Real.log_le_log (div_pos (Nat.cast_pos.mpr hT1) hKp) hrat_hi
  have hmul : (T : ℝ) * Real.log ((T : ℝ) / ((K : ℝ) * p)) ≤ T_hi * Real.log R :=
    (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg T)).trans
      (mul_le_mul_of_nonneg_right hT_hi (Real.log_nonneg (hrat_lo.trans hrat_hi)))
  exact (Real.exp_le_exp.mpr (by linarith)).trans (exp_le_binomTailProb hT1 hTK hp)
private lemma exists_log_regime_binomTailProb {q c_max : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1)
    (hc_max : 0 < c_max) : ∃ C > 0, ∃ M > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ 4 * c_max ≤ M ∧
      ∀ {n K : ℕ}, N₀ ≤ n → |(K : ℝ) - C * (n : ℝ) * Real.log (n : ℝ)| ≤ 1 →
        0 < Real.log (n : ℝ) ∧ (K : ℝ) + 1 ≤ (3 / 2) * C * (n : ℝ) * Real.log (n : ℝ) ∧
        ∃ T : ℕ, (3 / 4 : ℝ) * C * M * Real.log (n : ℝ) ≤ (T : ℝ) ∧
          Real.exp (-(n : ℝ) * binomTailProb K (q / (n : ℝ)) T) ≤ (n : ℝ)⁻¹ := by
  have hq0 : 0 < q := hq.1; obtain ⟨M, hM_cmax, hM_2q⟩ : ∃ M : ℝ, 4 * c_max ≤ M ∧ 2 * q ≤ M :=
    ⟨max (4 * c_max) (2 * q), le_max_left _ _, le_max_right _ _⟩
  have hM : 0 < M := lt_of_lt_of_le (by positivity) hM_2q; have hMq : 2 ≤ M / q :=
    (le_div_iff₀ hq0).mpr hM_2q
  obtain ⟨D, hD_eq⟩ : ∃ D : ℝ, D = M * Real.log (4 * M / q) + 4 * q + 1 := ⟨_, rfl⟩
  have hD : 1 ≤ D := by have h4Mq : (1 : ℝ) ≤ 4 * M / q := by rw [mul_div_assoc]; linarith
                        nlinarith [mul_nonneg hM.le (Real.log_nonneg h4Mq)]
  obtain ⟨C, hC, hCD⟩ : ∃ C : ℝ, 0 < C ∧ C * D = 1 / 4 :=
    ⟨1 / (4 * D), by positivity, by field_simp [show D ≠ 0 by linarith]⟩
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℝ, 16 / C ≤ R ∧ 8 / (C * M) ≤ R :=
    ⟨max (16 / C) (8 / (C * M)), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨N₀, hN₀2, hN144, hN2M, hNR⟩ :
      ∃ N₀ : ℕ, 2 ≤ N₀ ∧ 144 ≤ N₀ ∧ 2 * M + 4 ≤ (N₀ : ℝ) ∧ Real.exp R ≤ (N₀ : ℝ) :=
    ⟨max 144 (max (Nat.ceil (2 * M + 4)) (Nat.ceil (Real.exp R))),
      (by norm_num : 2 ≤ 144).trans (le_max_left _ _), le_max_left _ _,
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))),
      (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))⟩
  refine ⟨C, hC, M, hM, N₀, hN₀2, hM_cmax, fun hn hK ↦ ?_⟩
  rename_i n K; have hn_pos : 0 < n := lt_of_lt_of_le (by omega) (hN₀2.trans hn)
  have hn_r : (144 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (hN144.trans hn)
  have hn2M : 2 * M + 4 ≤ (n : ℝ) := hN2M.trans (Nat.cast_le.mpr hn)
  have hlogR : R ≤ Real.log (n : ℝ) := (Real.log_exp R).symm.trans_le
    (Real.log_le_log (Real.exp_pos R) (hNR.trans (Nat.cast_le.mpr hn)))
  have hClog : 16 ≤ C * Real.log (n : ℝ) := (div_le_iff₀' hC).mp (hR1.trans hlogR)
  have hCMlog : 8 ≤ C * M * Real.log (n : ℝ) := (div_le_iff₀' (mul_pos hC hM)).mp (hR2.trans hlogR)
  have hlog_pos : 0 < Real.log (n : ℝ) := (by nlinarith)
  have hK_lo : (1 / 2) * C * (n : ℝ) * Real.log (n : ℝ) ≤ (K : ℝ) :=
    (by linarith [(abs_le.mp hK).1, show 2 ≤ C * (n : ℝ) * Real.log (n : ℝ) by nlinarith])
  have hK_hi : (K : ℝ) + 1 ≤ (3 / 2) * C * (n : ℝ) * Real.log (n : ℝ) :=
    (by linarith [(abs_le.mp hK).2, show 4 ≤ C * (n : ℝ) * Real.log (n : ℝ) by nlinarith])
  obtain ⟨T, hT_lo, hT_hi⟩ : ∃ T : ℕ, (3 / 4 : ℝ) * C * M * Real.log (n : ℝ) ≤ (T : ℝ) ∧
      (T : ℝ) ≤ C * M * Real.log (n : ℝ) :=
    ⟨Nat.ceil ((3 / 4 : ℝ) * C * M * Real.log (n : ℝ)), Nat.le_ceil _, by
      linarith [(Nat.ceil_lt_add_one (by positivity :
        0 ≤ (3 / 4 : ℝ) * C * M * Real.log (n : ℝ))).le, hCMlog]⟩
  have hT1 : 1 ≤ T := Nat.one_le_cast.mp (by linarith : (1 : ℝ) ≤ (T : ℝ))
  have hTK : T ≤ K := Nat.cast_le.mp (hT_hi.trans (by nlinarith))
  have hp : q / (n : ℝ) ∈ Set.Ioc (0 : ℝ) (1 / 2) := ⟨div_pos hq0 (Nat.cast_pos.mpr hn_pos),
    (div_le_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr (by linarith [hq.2])⟩
  have hKp_lo : (1 / 2) * C * q * Real.log (n : ℝ) ≤ (K : ℝ) * (q / (n : ℝ)) := by
    rw [← mul_div_assoc, le_div_iff₀ (Nat.cast_pos.mpr hn_pos)]
    nlinarith [mul_le_mul_of_nonneg_right hK_lo hq0.le]
  have hKp_hi : (K : ℝ) * (q / (n : ℝ)) ≤ (3 / 2) * C * q * Real.log (n : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]; nlinarith
      [mul_le_mul_of_nonneg_right (by linarith : (K : ℝ) ≤ (3 / 2) * C * (n : ℝ) * Real.log (n : ℝ))
        hq0.le]
  have hKp_pos : 0 < (K : ℝ) * (q / (n : ℝ)) := mul_pos (Nat.cast_pos.mpr (hT1.trans hTK)) hp.1
  have hpT_ge : Real.exp (-(1 / 2) * Real.log (n : ℝ)) ≤ binomTailProb K (q / (n : ℝ)) T := by
    have hKp_le_T : (K : ℝ) * (q / (n : ℝ)) ≤ (T : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_right hM_2q (mul_nonneg hC.le hlog_pos.le)
      linarith [show (2 * q) * (C * Real.log (n : ℝ)) = 2 * (C * q * Real.log (n : ℝ)) by ring,
        show M * (C * Real.log (n : ℝ)) = C * M * Real.log (n : ℝ) by ring]
    have hTq_le : (T : ℝ) * q ≤ 4 * M * ((K : ℝ) * (q / (n : ℝ))) := by
      have h1 : (T : ℝ) * q ≤ C * M * Real.log (n : ℝ) * q :=
        mul_le_mul_of_nonneg_right hT_hi hq0.le
      have h2 := mul_le_mul_of_nonneg_left hKp_lo (mul_nonneg zero_le_two hM.le)
      linarith [mul_nonneg hM.le hKp_pos.le,
        show 2 * M * ((1 / 2) * C * q * Real.log (n : ℝ)) = C * M * Real.log (n : ℝ) * q by ring]
    have hE_le : C * M * Real.log (n : ℝ) * Real.log (4 * M / q) + 2 * (K : ℝ) * (q / (n : ℝ)) ≤
        (1 / 2) * Real.log (n : ℝ) := by
      have hCq : 0 ≤ C * q * Real.log (n : ℝ) := mul_nonneg (mul_nonneg hC.le hq0.le) hlog_pos.le
      have hCl : 0 ≤ C * Real.log (n : ℝ) := mul_nonneg hC.le hlog_pos.le
      have h1 : C * M * Real.log (n : ℝ) * Real.log (4 * M / q) + 3 * (C * q * Real.log (n : ℝ)) ≤
          C * D * Real.log (n : ℝ) := by
        rw [hD_eq]; linarith [show C * (M * Real.log (4 * M / q) + 4 * q + 1) * Real.log (n : ℝ) =
          C * M * Real.log (n : ℝ) * Real.log (4 * M / q) + 4 * (C * q * Real.log (n : ℝ)) +
            C * Real.log (n : ℝ) by ring]
      linarith [show C * D * Real.log (n : ℝ) = (1 / 4) * Real.log (n : ℝ) by rw [← hCD, mul_assoc]]
    rw [show -(1 / 2 : ℝ) * Real.log (n : ℝ) = -((1 / 2 : ℝ) * Real.log (n : ℝ)) by ring]
    exact exp_neg_le_binomTailProb_of_ratio (C * M * Real.log (n : ℝ)) (4 * M / q)
      ((1 / 2 : ℝ) * Real.log (n : ℝ)) hT1 hTK hp hT_hi
      ((one_le_div hKp_pos).mpr hKp_le_T) ((div_le_div_iff₀ hKp_pos hq0).mpr hTq_le) hE_le
  have hnpT_ge : Real.sqrt (n : ℝ) ≤ (n : ℝ) * binomTailProb K (q / (n : ℝ)) T :=
    (mul_exp_neg_half_log (Nat.cast_pos.mpr hn_pos)) ▸
      mul_le_mul_of_nonneg_left hpT_ge (Nat.cast_nonneg n)
  have hsqrt12 : 12 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12)]; exact Real.sqrt_le_sqrt (by linarith)
  refine ⟨hlog_pos, hK_hi, T, hT_lo, ?_⟩
  rw [neg_mul, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (Nat.cast_pos.mpr hn_pos)]
  have hn_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  exact (by nlinarith : (n : ℝ) ≤ (Real.sqrt (n : ℝ)) ^ 3 / 6).trans
    ((cub_div_six_le_exp (Real.sqrt_nonneg _)).trans (Real.exp_le_exp.mpr hnpT_ge))
/-- **General $\Omega(\log n)$ gap lower bound**. -/
theorem exists_allocGap_log_lower_bound {c c_max : ℝ} (hc : 0 < c) (hc_max : 0 < c_max) :
    ∃ C > 0, ∃ κ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {n K : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
        (ℱ : Filtration ℕ mΩ) {B : Fin K → Ω → Option (Fin n)} {X : Ω → Fin n → ℝ},
        N₀ ≤ n → |(K : ℝ) - C * (n : ℝ) * Real.log (n : ℝ)| ≤ 1 →
        (∀ t : Fin K, Measurable[ℱ (t.1 + 1)] (B t)) →
        (∀ (t : Fin K) (i : Fin n), (fun _ : Ω ↦ min c 1 / (n : ℝ)) ≤ᵐ[P]
          P[Set.indicator {ω | B t ω = some i} (1 : Ω → ℝ) | ℱ t.1]) →
        (∀ᵐ ω ∂P, totalWeight (X ω) ≤ ((K : ℝ) + 1) * c_max ∧
          ∀ i : Fin n, (binCount B i ω : ℝ) ≤ X ω i) →
        1 - (n : ℝ)⁻¹ ≤ P.real {ω | κ * Real.log (n : ℝ) ≤ allocGap (X ω)} := by
  obtain ⟨C, hC, M, hM, N₀, hN₀2, hM_cmax, hreg⟩ :=
    exists_log_regime_binomTailProb ⟨lt_min hc zero_lt_one, min_le_right c 1⟩ hc_max
  refine ⟨C, hC, C * M / 4, by positivity, N₀, hN₀2, ?_⟩
  intro n K Ω mΩ P _ ℱ B X hn hK hB_adap hcond hX
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) (hN₀2.trans hn)
  obtain ⟨hlog_pos, hK_hi, T, hT_lo, htail_le⟩ := hreg hn hK
  let Bad : Set Ω := {ω | ∀ i : Fin n, binCount B i ω < T}; have hBad_m : MeasurableSet Bad := by
    simp only [Bad, binCount_def]; exact measurableSet_preimage_config
      (fun t ↦ (hB_adap t).mono (ℱ.le _) le_rfl) {y | ∀ i : Fin n, configBinCount y i < T}
  refine one_sub_le_measureReal_of_ae_imp hBad_m
    ((measureReal_forall_binCount_lt_le_of_condExp_ge ℱ hn_pos
      ⟨(lt_min hc zero_lt_one).le, min_le_right c 1⟩ hB_adap hcond T).trans htail_le) ?_
  filter_upwards [hX] with ω ⟨hW, hBX⟩ hnot
  simp only [Bad, Set.mem_ofPred_eq, not_forall, not_lt] at hnot; rcases hnot with ⟨i, hi⟩
  have hXi : (3 / 4 : ℝ) * C * M * Real.log (n : ℝ) ≤ X ω i :=
    hT_lo.trans ((Nat.cast_le.mpr hi).trans (hBX i))
  have havg : totalWeight (X ω) / (n : ℝ) ≤ (1 / 2) * C * M * Real.log (n : ℝ) := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]; have hCn : 0 ≤ C * (n : ℝ) * Real.log (n : ℝ) :=
      mul_nonneg (mul_nonneg hC.le (Nat.cast_nonneg n)) hlog_pos.le
    nlinarith [mul_le_mul_of_nonneg_right hK_hi hc_max.le, mul_le_mul_of_nonneg_right hM_cmax hCn]
  exact (by linarith : C * M / 4 * Real.log (n : ℝ) ≤ X ω i - totalWeight (X ω) / (n : ℝ)).trans
    ((normLoad_apply (X ω) i).symm ▸ normLoad_le_allocGap (X ω) i)
/-- **Tight overload bin-count lower bound**. -/
theorem exists_overload_count_lower_bound {c c_max z₀ : ℝ} (hc : c ∈ Set.Ioc (0 : ℝ) 1)
    (hc_max : 1 ≤ c_max) (hz₀ : 0 < z₀) : ∃ c₁ > 0, ∃ c₂ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {n m : ℕ} {z : ℝ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
        [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) {B : Fin m → Ω → Option (Fin n)}
        {X : Ω → Fin n → ℝ},
        N₀ ≤ n → z ∈ Set.Ico z₀ (c₁ * Real.log (n : ℝ)) → |(m : ℝ) - (n : ℝ) * z| ≤ 1 →
        (∀ t : Fin m, Measurable[ℱ (t.1 + 1)] (B t)) →
        (∀ (t : Fin m) (i : Fin n), (fun _ : Ω ↦ c / (n : ℝ)) ≤ᵐ[P]
          P[Set.indicator {ω | B t ω = some i} (1 : Ω → ℝ) | ℱ t.1]) →
        (∀ᵐ ω ∂P, totalWeight (X ω) ≤ ((m : ℝ) + 1) * c_max ∧
          ∀ i : Fin n, (binCount B i ω : ℝ) ≤ X ω i) →
        1 - 4 / Real.sqrt (n : ℝ) ≤ P.real {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-c₂ * z) ≤
          ((univ.filter fun i : Fin n ↦ z ≤ sortedNormLoad (X ω) i).card : ℝ)} ∧
        1 - (1 / 2 : ℝ) * Real.exp (-1 / 8) ≤
          P.real {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-c₂ * z) ≤
            ((univ.filter fun i : Fin n ↦ z ≤ sortedNormLoad (X ω) i).card : ℝ)} := by
  let A := (3 / 2 : ℝ) * c_max + 1; let B_c := A + 1 / z₀
  have hBc_ge : 5 / 2 ≤ B_c := by dsimp [B_c, A]; linarith [div_pos zero_lt_one hz₀]
  let c₂ := B_c * Real.log (2 * B_c / c) + 3 * c; have hc₂ : 0 < c₂ := by
    have hlog := Real.log_nonneg ((one_le_div hc.1).mpr (by linarith [hc.2] : c ≤ 2 * B_c))
    dsimp [c₂]; nlinarith [hc.1]
  let c₁ := 1 / (2 * c₂); let N₀ := max 256 (max (Nat.ceil (4 / z₀) + 2) (Nat.ceil (2 * B_c) + 2))
  refine ⟨c₁, by positivity, c₂, hc₂, N₀, by omega, ?_⟩
  intro n m z Ω mΩ P _ ℱ B X hn hz hm hB_adap hcond hX; have hn_pos : 0 < n := by omega
  have hn_256 : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left _ _).trans hn
  have hn_z0 : 4 / z₀ ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (by have := ((le_max_left _ _).trans (le_max_right _ _)).trans hn; omega))
  have hn_Bc : 2 * B_c ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
    (by have := ((le_max_right _ _).trans (le_max_right _ _)).trans hn; omega))
  have hz_pos : 0 < z := lt_of_lt_of_le hz₀ hz.1
  have hnz4 : 4 ≤ (n : ℝ) * z := by have := (div_le_iff₀ hz₀).mp hn_z0; nlinarith [hz.1]
  have hm_lo : (1 / 2) * (n : ℝ) * z ≤ (m : ℝ) := (by linarith [(abs_le.mp hm).1])
  have hm_hi : (m : ℝ) + 1 ≤ (3 / 2) * (n : ℝ) * z := (by linarith [(abs_le.mp hm).2])
  let T : ℕ := Nat.ceil (A * z); have hT_lo : A * z ≤ (T : ℝ) := Nat.le_ceil _
  have hT_hi : (T : ℝ) ≤ B_c * z := by
    have h1 : 1 ≤ (1 / z₀) * z := by rw [one_div_mul_eq_div]; exact (one_le_div hz₀).mpr hz.1
    dsimp [B_c]; linarith [(Nat.ceil_lt_add_one (by dsimp [A]; positivity : 0 ≤ A * z)).le]
  have hT1 : 1 ≤ T := Nat.ceil_pos.mpr (by dsimp [A]; positivity)
  have hTm : T ≤ m := Nat.cast_le.mp (hT_hi.trans (by nlinarith)); let p := c / (n : ℝ)
  have hp : p ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
    ⟨div_pos hc.1 (by positivity), (div_le_iff₀ (by positivity)).mpr (by linarith [hc.2])⟩
  have hmp_lo : (1 / 2) * c * z ≤ (m : ℝ) * p := by
    dsimp [p]; rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hm_lo hc.1.le]
  have hmp_hi : (m : ℝ) * p ≤ (3 / 2) * c * z := by
    dsimp [p]; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right (by linarith : (m : ℝ) ≤ (3 / 2) * (n : ℝ) * z) hc.1.le]
  have hmp_pos : 0 < (m : ℝ) * p := by nlinarith [mul_pos hc.1 hz_pos]
  have hpT_ge : Real.exp (-c₂ * z) ≤ binomTailProb m p T := by
    rw [show -c₂ * z = -(c₂ * z) by ring]
    exact exp_neg_le_binomTailProb_of_ratio (B_c * z) (2 * B_c / c) (c₂ * z) hT1 hTm hp hT_hi
      ((one_le_div hmp_pos).mpr (by dsimp [A] at hT_lo; nlinarith [hc.2]))
      ((div_le_div_iff₀ hmp_pos hc.1).mpr <| by
        nlinarith [mul_le_mul_of_nonneg_right hT_hi hc.1.le,
          mul_le_mul_of_nonneg_left hmp_lo (by linarith : 0 ≤ 2 * B_c)]) (by dsimp [c₂]; nlinarith)
  have hpT_pos : 0 < binomTailProb m p T := lt_of_lt_of_le (Real.exp_pos _) hpT_ge
  have hc₂z : c₂ * z ≤ (1 / 2) * Real.log (n : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hz.2.le hc₂.le
    linarith [show c₂ * (c₁ * Real.log (n : ℝ)) = (1 / 2) * Real.log (n : ℝ) by
      dsimp [c₁]; field_simp [hc₂.ne']]
  have hnpT_ge : Real.sqrt (n : ℝ) ≤ (n : ℝ) * binomTailProb m p T :=
    (mul_exp_neg_half_log (Nat.cast_pos.mpr hn_pos)) ▸
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg n)).trans
        (mul_le_mul_of_nonneg_left hpT_ge (Nat.cast_nonneg n))
  let Bad : Set Ω := {ω | (overloadBinCount B T ω : ℝ) ≤ (n : ℝ) * binomTailProb m p T / 2}
  have hBad_m : MeasurableSet Bad := by
    simp only [Bad, overloadBinCount_def, binCount_def]; exact measurableSet_preimage_config
      (fun t ↦ (hB_adap t).mono (ℱ.le _) le_rfl)
      {y | ((univ.filter (T ≤ configBinCount y ·)).card : ℝ) ≤ (n : ℝ) * binomTailProb m p T / 2}
  have hBad_prob : P.real Bad ≤ 4 / Real.sqrt (n : ℝ) :=
    (measureReal_overloadBinCount_le_half_le_of_condExp_ge ℱ hn_pos ⟨hc.1.le, hc.2⟩ hB_adap hcond
      hpT_pos).trans (div_le_div_of_nonneg_left (by norm_num)
        (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)) hnpT_ge)
  have hmain : 1 - 4 / Real.sqrt (n : ℝ) ≤ P.real {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-c₂ * z) ≤
      ((univ.filter fun i : Fin n ↦ z ≤ sortedNormLoad (X ω) i).card : ℝ)} := by
    refine one_sub_le_measureReal_of_ae_imp hBad_m hBad_prob ?_
    filter_upwards [hX] with ω ⟨hW, hBX⟩ hnot; simp only [Bad, Set.mem_ofPred_eq, not_le] at hnot
    rw [card_filter_sortedNormLoad (X ω) (z ≤ ·)]
    have havg : totalWeight (X ω) / (n : ℝ) ≤ (3 / 2) * c_max * z :=
      (div_le_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr
        (by nlinarith [mul_le_mul_of_nonneg_right hm_hi (by linarith : 0 ≤ c_max)])
    have hcard : (overloadBinCount B T ω : ℝ) ≤
        ((univ.filter fun i : Fin n ↦ z ≤ normLoad (X ω) i).card : ℝ) := by
      rw [overloadBinCount_def]; exact Nat.cast_le.mpr (card_le_card fun i hi ↦ by
        rw [mem_filter] at hi ⊢; refine ⟨mem_univ i, ?_⟩
        have hXi : A * z ≤ X ω i := hT_lo.trans ((Nat.cast_le.mpr hi.2).trans (hBX i))
        rw [normLoad_apply]; dsimp [A] at hXi; linarith)
    nlinarith [mul_le_mul_of_nonneg_left hpT_ge (Nat.cast_nonneg n)]
  refine ⟨hmain, ?_⟩; have hsqrt16 : 16 ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]; exact Real.sqrt_le_sqrt (by linarith)
  have hexp18 : Real.exp (1 / 8 : ℝ) ≤ 2 := by
    have := exp_le_one_add_add_sq (v := (1 / 8 : ℝ)) (by norm_num); norm_num at this; linarith
  have hexp_n18 : (1 / 2 : ℝ) ≤ Real.exp (-1 / 8 : ℝ) := by
    rw [show (-1 / 8 : ℝ) = -(1 / 8 : ℝ) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (Real.exp_pos _) hexp18
  linarith [show 4 / Real.sqrt (n : ℝ) ≤ 1 / 4 from (div_le_iff₀ (by linarith)).mpr (by linarith)]
/-! ### 3. Unit-Rate Exponential Weight Gap Lower Bound -/
private lemma pow_five_fourths_ge (k : ℕ) :
    1 + (k : ℝ) / 4 + (k : ℝ) * ((k : ℝ) - 1) / 32 ≤ (5 / 4 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ m ih => push_cast; rw [pow_succ']
                 have hmul := mul_le_mul_of_nonneg_left ih (by norm_num : (0 : ℝ) ≤ 5 / 4)
                 rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos; · norm_num at hmul ⊢
                 · nlinarith [show (1 : ℝ) ≤ (m : ℝ) from Nat.one_le_cast.mpr hm_pos]
/-- **Weighted $\mathsf{Exp}(1)$ gap lower bound**. -/
theorem exists_expMeasure_allocGap_lower_bound :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧
      ∀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {W : Fin n → Ω → ℝ} {X : Ω → Fin n → ℝ}, N₀ ≤ n → (∀ t, Measurable (W t)) →
        iIndepFun W P → (∀ t, HasLaw (W t) (expMeasure 1) P) →
        (∀ᵐ ω ∂P, totalWeight (X ω) ≤ ∑ t : Fin n, W t ω ∧
          ∀ t : Fin n, ∃ i : Fin n, W t ω ≤ X ω i) →
        1 - (n : ℝ)⁻¹ ≤ P.real {ω | (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ allocGap (X ω)} := by
  refine ⟨max 66 (Nat.ceil ((12 * Real.exp 6) ^ 2) + 2), by omega, ?_⟩
  intro n Ω _ P _ W X hn hW_meas hindep hW hX
  have hn_pos : 0 < n := (by omega); have hn_66 : 66 ≤ n := (le_max_left _ _).trans hn
  let M := (1 / 2 : ℝ) * Real.log (n : ℝ) + 2; have hM_nn : 0 ≤ M := by
    dsimp [M]; linarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ))]
  let Bad₁ : Set Ω := ⋂ t : Fin n, W t ⁻¹' Set.Iic M
  have hBad₁_m : MeasurableSet Bad₁ := MeasurableSet.iInter fun t ↦ hW_meas t measurableSet_Iic
  have hmarg : ∀ t : Fin n, P.real (W t ⁻¹' Set.Iic M) = 1 - Real.exp (-M) := fun t ↦ by
    rw [show W t ⁻¹' Set.Iic M = (W t ⁻¹' Set.Ioi M)ᶜ by ext ω; simp,
      measureReal_compl (hW_meas t measurableSet_Ioi), probReal_univ,
      ← map_measureReal_apply (hW_meas t) measurableSet_Ioi, (hW t).map_eq,
      TauCeti.Probability.measureReal_Ioi_expMeasure zero_lt_one M, ite_eq_left hM_nn, one_mul]
  have hBad₁_prob : P.real Bad₁ ≤ 1 / (2 * (n : ℝ)) := by
    rw [measureReal_iInter_of_iIndepFun hindep fun _ ↦ measurableSet_Iic]
    simp_rw [hmarg]; rw [prod_const, card_univ, Fintype.card_fin]
    have h1 : (1 - Real.exp (-M)) ^ n ≤ Real.exp (-(n : ℝ) * Real.exp (-M)) :=
      (pow_le_pow_left₀ (by rw [← hmarg ⟨0, hn_pos⟩]; exact measureReal_nonneg)
        (by linarith [Real.add_one_le_exp (-Real.exp (-M))] :
          1 - Real.exp (-M) ≤ Real.exp (-Real.exp (-M))) n).trans_eq
        (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hexpM : (n : ℝ) * Real.exp (-M) = Real.exp (-2) * Real.sqrt (n : ℝ) := by
      dsimp [M]; rw [show -((1 / 2 : ℝ) * Real.log (n : ℝ) + 2) =
        -(1 / 2 : ℝ) * Real.log (n : ℝ) + (-2) by ring, Real.exp_add, ← mul_assoc,
        mul_exp_neg_half_log (Nat.cast_pos.mpr hn_pos), mul_comm]
    have hsq_le : (12 * Real.exp 6) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr
      (by have := (le_max_right _ _).trans hn; omega))
    have hsqrt_ge : 12 * Real.exp 6 ≤ Real.sqrt (n : ℝ) :=
      (Real.sqrt_sq (by positivity : 0 ≤ 12 * Real.exp 6)) ▸ Real.sqrt_le_sqrt hsq_le
    have h12 : 12 ≤ Real.exp (-6) * Real.sqrt (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hsqrt_ge (Real.exp_nonneg (-6))
      rwa [← mul_left_comm, ← Real.exp_add, show (-6 : ℝ) + 6 = 0 by ring, Real.exp_zero,
        mul_one] at hmul
    have he6 : (Real.exp (-2)) ^ 3 = Real.exp (-6) := (by rw [← Real.exp_nat_mul]; congr 1; ring)
    have hn_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have h2n_le : 2 * (n : ℝ) ≤ Real.exp (Real.exp (-2) * Real.sqrt (n : ℝ)) :=
      (by rw [mul_pow, he6, show (Real.sqrt (n : ℝ)) ^ 3 = (Real.sqrt (n : ℝ)) *
            (Real.sqrt (n : ℝ)) ^ 2 by ring, hn_sq]; nlinarith :
          2 * (n : ℝ) ≤ (Real.exp (-2) * Real.sqrt (n : ℝ)) ^ 3 / 6).trans
        (cub_div_six_le_exp (mul_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)))
    refine h1.trans ?_; rw [neg_mul, hexpM, Real.exp_neg, one_div]
    exact inv_anti₀ (by positivity) h2n_le
  let Bad₂ : Set Ω := {ω | 2 * (n : ℝ) ≤ ∑ t : Fin n, W t ω}; have hBad₂_m : MeasurableSet Bad₂ :=
    (Finset.measurable_sum univ fun t _ ↦ hW_meas t) measurableSet_Ici
  have hmgf_t : ∀ t : Fin n, mgf (W t) P (1 / 2) = 2 := fun t ↦ by
    rw [← congrFun (mgf_id_map (hW t).aemeasurable) (1 / 2), (hW t).map_eq,
      TauCeti.Probability.mgf_id_expMeasure zero_lt_one (by norm_num)]; norm_num
  have hBad₂_prob : P.real Bad₂ ≤ 1 / (2 * (n : ℝ)) := by
    have hch := measure_ge_le_exp_mul_mgf (μ := P) (X := ∑ t : Fin n, W t) (2 * (n : ℝ))
      (t := 1 / 2) (by norm_num) (hindep.integrable_exp_mul_sum hW_meas fun t _ ↦
        mgf_pos_iff.mp (by rw [hmgf_t t]; norm_num))
    rw [hindep.mgf_sum hW_meas univ] at hch; simp_rw [hmgf_t] at hch
    rw [prod_const, card_univ, Fintype.card_fin, show -(1 / 2 : ℝ) * (2 * (n : ℝ)) = -(n : ℝ) by
      ring] at hch; have hch' : P.real Bad₂ ≤ Real.exp (-(n : ℝ)) * (2 : ℝ) ^ n :=
      by simpa only [Bad₂, Finset.sum_apply] using hch
    have he52 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero] at h; norm_num [Nat.factorial] at h; exact h
    have hratio : Real.exp (-(n : ℝ)) * (2 : ℝ) ^ n ≤ ((5 / 4 : ℝ) ^ n)⁻¹ := by
      rw [Real.exp_neg, show Real.exp (n : ℝ) = (Real.exp 1) ^ n by
        rw [← Real.exp_nat_mul, mul_one], inv_mul_le_iff₀ (by positivity),
        le_mul_inv_iff₀ (by positivity), ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) n
    have h54 : 2 * (n : ℝ) ≤ (5 / 4 : ℝ) ^ n :=
      (by nlinarith [pow_five_fourths_ge n, show (66 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn_66])
    exact hch'.trans (hratio.trans (by rw [one_div]; exact inv_anti₀ (by positivity) h54))
  have hBad_prob : P.real (Bad₁ ∪ Bad₂) ≤ (n : ℝ)⁻¹ :=
    ((measureReal_union_le Bad₁ Bad₂).trans (add_le_add hBad₁_prob hBad₂_prob)).trans_eq
      (by field_simp [Nat.cast_ne_zero.mpr hn_pos.ne']; ring)
  refine one_sub_le_measureReal_of_ae_imp (hBad₁_m.union hBad₂_m) hBad_prob ?_
  filter_upwards [hX] with ω ⟨hW_sum, hex_i⟩ hnot
  simp only [Set.mem_union, Bad₁, Bad₂, Set.mem_iInter, Set.mem_preimage, Set.mem_Iic,
    Set.mem_ofPred_eq, not_or, not_forall, not_le] at hnot
  rcases hnot with ⟨⟨t, ht⟩, hsum_lt⟩; rcases hex_i t with ⟨i, hi⟩
  have havg : totalWeight (X ω) / (n : ℝ) ≤ 2 :=
    (div_le_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr (hW_sum.trans hsum_lt.le)
  have hgap := normLoad_le_allocGap (X ω) i; rw [normLoad_apply] at hgap; dsimp [M] at ht; linarith
/-! ### 4. Unsampled-Bin Bounded Differences and Underload Lower Bounds -/
/-- Number of bins in `Fin n` never sampled across $m$ rounds `x : Fin m → α`. -/
def unsampledBinCount {m n : ℕ} {α : Type*} (binsOf : α → Finset (Fin n)) (x : Fin m → α) : ℕ :=
  (univ.filter fun i : Fin n ↦ ∀ t : Fin m, i ∉ binsOf (x t)).card
lemma unsampledBinCount_def {m n : ℕ} {α : Type*} (binsOf : α → Finset (Fin n)) (x : Fin m → α) :
    unsampledBinCount binsOf x =
      (univ.filter fun i : Fin n ↦ ∀ t : Fin m, i ∉ binsOf (x t)).card := by rfl
/-- Updating a single round changes `unsampledBinCount binsOf` by at most `d`. -/
theorem hasBoundedDifferences_unsampledBinCount {m n d : ℕ} {α : Type*}
    {binsOf : α → Finset (Fin n)} (hcard : ∀ a : α, (binsOf a).card ≤ d) :
    HasBoundedDifferences (fun x : Fin m → α ↦ (unsampledBinCount binsOf x : ℝ))
      (fun _ : Fin m ↦ (d : ℝ)) := by
  rw [hasBoundedDifferences_iff_update]; intro t₀ x y; have hstep : ∀ (u : Fin m → α) (a : α),
      unsampledBinCount binsOf u ≤ unsampledBinCount binsOf (Function.update u t₀ a) + d := by
    intro u a; rw [unsampledBinCount_def, unsampledBinCount_def]
    refine (card_le_card fun i hi ↦ ?_).trans
      ((card_union_le _ _).trans (Nat.add_le_add_left (hcard a) _))
    rw [mem_filter] at hi; rw [mem_union, mem_filter]; by_cases hia : i ∈ binsOf a
    · exact Or.inr hia
    · refine Or.inl ⟨mem_univ i, fun t ↦ ?_⟩; by_cases ht : t = t₀; · subst ht; simpa using hia
      · rw [Function.update_of_ne ht]; exact hi.2 t
  have h1 : (unsampledBinCount binsOf x : ℝ) ≤
      (unsampledBinCount binsOf (Function.update x t₀ y) : ℝ) + (d : ℝ) := by
    exact_mod_cast hstep x y
  have h2 : (unsampledBinCount binsOf (Function.update x t₀ y) : ℝ) ≤
      (unsampledBinCount binsOf x : ℝ) + (d : ℝ) := by
    have := hstep (Function.update x t₀ y) (x t₀)
    rw [Function.update_idem, Function.update_eq_self] at this; exact_mod_cast this
  rw [abs_le]; constructor <;> linarith
/-- **Tight underload bin-count lower bound**. -/
theorem exists_underload_count_lower_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {z : ℝ} {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
        {P : Measure Ω} [IsProbabilityMeasure P] {binsOf : α → Finset (Fin n)}
        {S : Fin m → Ω → α} {X : Ω → Fin n → ℝ},
        N₀ ≤ n → z ∈ Set.Ioo (0 : ℝ) ((1 / (8 * (d : ℝ))) * Real.log (n : ℝ)) →
        (n : ℝ) * z ≤ (m : ℝ) → (m : ℝ) ≤ (n : ℝ) * z + 1 → (∀ a : α, (binsOf a).card ≤ d) →
        (∀ i : Fin n, MeasurableSet {a : α | i ∉ binsOf a}) → (∀ t : Fin m, Measurable (S t)) →
        iIndepFun S P →
        (∀ (t : Fin m) (i : Fin n), 1 - (d : ℝ) / (n : ℝ) ≤ P.real {ω | i ∉ binsOf (S t ω)}) →
        (∀ᵐ ω ∂P, (m : ℝ) ≤ totalWeight (X ω) ∧
          ∀ i : Fin n, (∀ t : Fin m, i ∉ binsOf (S t ω)) → X ω i ≤ 0) →
        1 - (n : ℝ)⁻¹ ≤ P.real {ω | (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-2 * (d : ℝ) * z) ≤
          ((univ.filter fun i : Fin n ↦ sortedNormLoad (X ω) i ≤ -z).card : ℝ)} := by
  let N₀ := max (8 * d + 2) ((256 * d + 2) ^ 4); refine ⟨N₀, by omega, ?_⟩
  intro n m z α Ω _ _ P _ binsOf S X hn hz hm_lo hm_hi hcard hbins_meas hS_meas hindep havoid hX
  have hn_pos : 0 < n := (by omega); have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hn_8d : 8 * (d : ℝ) ≤ (n : ℝ) :=
    (by exact_mod_cast (by have := (le_max_left _ _).trans hn; omega : 8 * d ≤ n))
  have hdom_unsamp : ∀ ω : Ω, (m : ℝ) ≤ totalWeight (X ω) →
      (∀ i : Fin n, (∀ t : Fin m, i ∉ binsOf (S t ω)) → X ω i ≤ 0) →
      (unsampledBinCount binsOf (fun t ↦ S t ω) : ℝ) ≤
        ((univ.filter fun i : Fin n ↦ sortedNormLoad (X ω) i ≤ -z).card : ℝ) := fun ω hW hX0 ↦ by
    rw [card_filter_sortedNormLoad (X ω) (· ≤ -z), unsampledBinCount_def]
    refine Nat.cast_le.mpr (card_le_card fun i hi ↦ ?_); rw [mem_filter] at hi ⊢
    refine ⟨mem_univ i, ?_⟩; have havg : z ≤ totalWeight (X ω) / (n : ℝ) :=
      (le_div_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr (by linarith)
    rw [normLoad_apply]; linarith [hX0 i hi.2]
  by_cases hsmall : (m : ℝ) * (d : ℝ) ≤ (n : ℝ) / 2
  · refine one_sub_le_measureReal_of_ae_imp MeasurableSet.empty (by simp) ?_
    filter_upwards [hX] with ω ⟨hW, hX0⟩ _
    let U : Finset (Fin n) := univ.biUnion fun t : Fin m ↦ binsOf (S t ω)
    have hU_card : U.card ≤ m * d :=
      card_biUnion_le.trans ((sum_le_sum fun t _ ↦ hcard (S t ω)).trans_eq (by simp))
    have hcomp_sub : univ \ U ⊆ univ.filter fun i : Fin n ↦ ∀ t : Fin m, i ∉ binsOf (S t ω) :=
      fun i hi ↦ by rw [mem_sdiff, mem_biUnion] at hi; rw [mem_filter]
                    exact ⟨mem_univ i, fun t ht ↦ hi.2 ⟨t, mem_univ t, ht⟩⟩
    have hc : (univ \ U).card = n - U.card :=
      (by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin])
    have hcard_ge : n - m * d ≤ unsampledBinCount binsOf (fun t ↦ S t ω) :=
      (by have := card_le_card hcomp_sub; rw [unsampledBinCount_def]; omega)
    have hr_ge : (n : ℝ) / 2 ≤ (unsampledBinCount binsOf (fun t ↦ S t ω) : ℝ) := by
      by_cases hmn : m * d ≤ n
      · linarith [show (n : ℝ) - (m : ℝ) * (d : ℝ) ≤
          (unsampledBinCount binsOf (fun t ↦ S t ω) : ℝ) by exact_mod_cast hcard_ge]
      · linarith [show (n : ℝ) < (m : ℝ) * (d : ℝ) by exact_mod_cast not_le.mp hmn]
    have hexp1 : Real.exp (-2 * (d : ℝ) * z) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hz.1, hd_pos])
    exact (by nlinarith : (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-2 * (d : ℝ) * z) ≤ (n : ℝ) / 2).trans
      (hr_ge.trans (hdom_unsamp ω hW hX0))
  · push Not at hsmall; have hm_gt4 : 4 < (m : ℝ) := (by nlinarith)
    have hm_32 : (m : ℝ) ≤ (3 / 2) * (n : ℝ) * z := (by linarith)
    let f : (Fin m → α) → ℝ := fun x ↦ (unsampledBinCount binsOf x : ℝ)
    let E_b : Fin n → Set (Fin m → α) :=
      fun i ↦ ⋂ t : Fin m, (fun x : Fin m → α ↦ x t) ⁻¹' {a | i ∉ binsOf a}
    have hf_eq : f = fun x ↦ ∑ i : Fin n, Set.indicator (E_b i) (1 : (Fin m → α) → ℝ) x := by
      ext x; dsimp [f]; rw [unsampledBinCount_def, ← sum_boole]
      exact sum_congr rfl fun i _ ↦ by by_cases h : ∀ t : Fin m, i ∉ binsOf (x t) <;> simp [E_b, h]
    have hf_meas : Measurable f := hf_eq ▸ Finset.measurable_sum univ fun i _ ↦
      measurable_const.indicator (MeasurableSet.iInter fun t ↦ measurable_pi_apply t (hbins_meas i))
    have hmean_ge : (n : ℝ) * Real.exp (-2 * (d : ℝ) * z) ≤ ∫ ω, f (fun t ↦ S t ω) ∂P := by
      rw [show (fun ω ↦ f (fun t ↦ S t ω)) = fun ω ↦ ∑ i : Fin n,
          Set.indicator (⋂ t : Fin m, S t ⁻¹' {a | i ∉ binsOf a}) (1 : Ω → ℝ) ω from funext
            fun ω ↦ by rw [hf_eq]; simp only [E_b]; refine sum_congr rfl fun i _ ↦ ?_
                       by_cases h : ∀ t : Fin m, i ∉ binsOf (S t ω) <;> simp [h],
        integral_finsetSum univ (f := fun i ω ↦ Set.indicator
          (⋂ t : Fin m, S t ⁻¹' {a | i ∉ binsOf a}) (1 : Ω → ℝ) ω) fun i _ ↦
          (integrable_const (1 : ℝ)).indicator
            (MeasurableSet.iInter fun t ↦ hS_meas t (hbins_meas i))]
      have hx_le : (d : ℝ) / (n : ℝ) ≤ 1 / 8 :=
        (div_le_iff₀ (Nat.cast_pos.mpr hn_pos)).mpr (by linarith)
      have h1mx : Real.exp (-(7 / 6 : ℝ) * ((d : ℝ) / (n : ℝ))) ≤ 1 - (d : ℝ) / (n : ℝ) :=
        (Real.exp_le_exp.mpr (by nlinarith [div_nonneg hd_pos.le (Nat.cast_nonneg n)])).trans
          (exp_neg_sub_sq_le_one_sub (div_nonneg hd_pos.le (Nat.cast_nonneg n)) (by linarith))
      have hpow_ge : Real.exp (-2 * (d : ℝ) * z) ≤ (1 - (d : ℝ) / (n : ℝ)) ^ m := by
        have hmul : (m : ℝ) * ((7 / 6 : ℝ) * ((d : ℝ) / (n : ℝ))) ≤ (7 / 4 : ℝ) * (d : ℝ) * z := by
          rw [show (m : ℝ) * ((7 / 6 : ℝ) * ((d : ℝ) / (n : ℝ))) =
            ((7 / 6 : ℝ) * (m : ℝ) * (d : ℝ)) / (n : ℝ) by ring,
            div_le_iff₀ (Nat.cast_pos.mpr hn_pos)]
          nlinarith [mul_le_mul_of_nonneg_right hm_32 hd_pos.le]
        exact (Real.exp_le_exp.mpr (by nlinarith [hz.1])).trans
          ((by rw [← Real.exp_nat_mul]; congr 1; ring :
            Real.exp (-(m : ℝ) * ((7 / 6 : ℝ) * ((d : ℝ) / (n : ℝ)))) =
              (Real.exp (-(7 / 6 : ℝ) * ((d : ℝ) / (n : ℝ)))) ^ m).le.trans
            (pow_le_pow_left₀ (Real.exp_nonneg _) h1mx m))
      rw [show (n : ℝ) * Real.exp (-2 * (d : ℝ) * z) = ∑ _i : Fin n, Real.exp (-2 * (d : ℝ) * z) by
        simp]; refine sum_le_sum fun i _ ↦ ?_
      rw [integral_indicator_one (MeasurableSet.iInter fun t ↦ hS_meas t (hbins_meas i)),
        measureReal_iInter_of_iIndepFun hindep fun _ ↦ hbins_meas i]
      exact hpow_ge.trans ((by simp : (1 - (d : ℝ) / (n : ℝ)) ^ m =
        ∏ _t ∈ (univ : Finset (Fin m)), (1 - (d : ℝ) / (n : ℝ))).trans_le
          (Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) (fun t _ ↦ havoid t i)))
    let μ_f := ∫ ω, f (fun t ↦ S t ω) ∂P
    let target := (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-2 * (d : ℝ) * z); let lam := μ_f - target
    have hlam_ge : target ≤ lam := (by dsimp [lam, target]; linarith)
    have hlam_pos : 0 < lam := lt_of_lt_of_le (by dsimp [target]; positivity) hlam_ge
    have hmcd := (measureReal_lt_integral_sub_le_exp hS_meas hindep hf_meas
      (fun _ ↦ Nat.cast_nonneg d) (hasBoundedDifferences_unsampledBinCount hcard) hlam_pos).2
    let Bad : Set Ω := {ω | f (fun t ↦ S t ω) < target}; have hBad_m : MeasurableSet Bad :=
      (hf_meas.comp (measurable_pi_iff.mpr hS_meas)) measurableSet_Iio
    let u := Real.sqrt (Real.sqrt (Real.sqrt (n : ℝ))); have hu_pos : 0 < u :=
      Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos)))
    have hu2 : u ^ 2 = Real.sqrt (Real.sqrt (n : ℝ)) := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hu4 : u ^ 4 = Real.sqrt (n : ℝ) :=
      (by rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, hu2, Real.sq_sqrt (Real.sqrt_nonneg _)])
    have hu8 : u ^ 8 = (n : ℝ) :=
      (by rw [show u ^ 8 = (u ^ 4) ^ 2 by ring, hu4, Real.sq_sqrt (Nat.cast_nonneg n)])
    have hu2_ge : 256 * (d : ℝ) ≤ u ^ 2 := by
      have hn_p : ((256 * (d : ℝ) + 2)) ^ 4 ≤ (n : ℝ) :=
        by exact_mod_cast ((le_max_right _ _).trans hn : (256 * d + 2) ^ 4 ≤ n)
      have hs1 := Real.sqrt_le_sqrt hn_p
      rw [show ((256 * (d : ℝ) + 2)) ^ 4 = (((256 * (d : ℝ) + 2)) ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)] at hs1; have hs2 := Real.sqrt_le_sqrt hs1
      rw [Real.sqrt_sq (by positivity)] at hs2; rw [hu2]; linarith
    have hlog_u : Real.log (n : ℝ) ≤ 8 * u :=
      (by rw [← hu8, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos hu_pos])
    have hlam_sq : (1 / 4 : ℝ) * (n : ℝ) * u ^ 4 ≤ lam ^ 2 := by
      have h2dz : 2 * (d : ℝ) * z ≤ (1 / 4) * Real.log (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hz.2.le (by positivity : 0 ≤ 2 * (d : ℝ))
        linarith [show 2 * (d : ℝ) * (1 / (8 * (d : ℝ)) * Real.log (n : ℝ)) =
          (1 / 4) * Real.log (n : ℝ) by field_simp [hd_pos.ne']; ring]
      have ht_sq : (1 / 4 : ℝ) * (n : ℝ) * Real.sqrt (n : ℝ) ≤ target ^ 2 := by
        dsimp [target]; rw [← mul_exp_neg_half_log (Nat.cast_pos.mpr hn_pos),
          show (1 / 4 : ℝ) * (n : ℝ) * ((n : ℝ) * Real.exp (-(1 / 2) * Real.log (n : ℝ))) =
            (1 / 4 : ℝ) * (n : ℝ) ^ 2 * Real.exp (-(1 / 2) * Real.log (n : ℝ)) by ring,
          mul_pow, mul_pow, show (Real.exp (-2 * (d : ℝ) * z)) ^ 2 = Real.exp (-4 * (d : ℝ) * z) by
            rw [← Real.exp_nat_mul]; congr 1; ring,
          show (1 / 2 : ℝ) ^ 2 * (n : ℝ) ^ 2 = (1 / 4 : ℝ) * (n : ℝ) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
      rw [hu4]; exact ht_sq.trans (pow_le_pow_left₀ (by dsimp [target]; positivity) hlam_ge 2)
    have hdenom : 2 * ∑ _t : Fin m, (d : ℝ) ^ 2 ≤ (d : ℝ) * (n : ℝ) * (8 * u) := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hdz : (d : ℝ) * z ≤ (1 / 8) * Real.log (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hz.2.le hd_pos.le
        linarith [show (d : ℝ) * (1 / (8 * (d : ℝ)) * Real.log (n : ℝ)) =
          (1 / 8) * Real.log (n : ℝ) by field_simp [hd_pos.ne']]
      have h1 : 2 * ((m : ℝ) * (d : ℝ) ^ 2) ≤ 3 * (d : ℝ) * (n : ℝ) * ((d : ℝ) * z) :=
        (by nlinarith [mul_le_mul_of_nonneg_right hm_32 (sq_nonneg (d : ℝ))])
      have h2 : 3 * (d : ℝ) * (n : ℝ) * ((d : ℝ) * z) ≤ (d : ℝ) * (n : ℝ) * Real.log (n : ℝ) := by
        have := mul_le_mul_of_nonneg_left hdz (by positivity : 0 ≤ 3 * (d : ℝ) * (n : ℝ))
        nlinarith [Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n) : (1 : ℝ) ≤ (n : ℝ))]
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hlog_u
        (mul_nonneg hd_pos.le (Nat.cast_nonneg n))))
    have hden_pos : 0 < 2 * ∑ _t : Fin m, (d : ℝ) ^ 2 :=
      (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; positivity)
    have hexp_ratio : Real.log (n : ℝ) ≤ lam ^ 2 / (2 * ∑ _t : Fin m, (d : ℝ) ^ 2) := by
      rw [le_div_iff₀ hden_pos]
      have h8u : 8 * u * ((d : ℝ) * (n : ℝ) * (8 * u)) ≤ (1 / 4 : ℝ) * (n : ℝ) * u ^ 4 := by
        have : 256 * (d : ℝ) * u ^ 2 ≤ u ^ 4 := (show u ^ 4 = u ^ 2 * u ^ 2 by ring) ▸
          mul_le_mul_of_nonneg_right hu2_ge (sq_nonneg u)
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      exact (mul_le_mul hlog_u hdenom hden_pos.le (by positivity)).trans (h8u.trans hlam_sq)
    have hBad_prob : P.real Bad ≤ (n : ℝ)⁻¹ := by
      have hmcd' : P.real Bad ≤ Real.exp (-lam ^ 2 / (2 * ∑ _t : Fin m, (d : ℝ) ^ 2)) := by
        dsimp only [Bad]; rw [← show μ_f - lam = target by dsimp [lam]; ring]; exact hmcd
      refine hmcd'.trans ?_
      rw [neg_div, Real.exp_neg, inv_le_inv₀ (Real.exp_pos _) (Nat.cast_pos.mpr hn_pos)]
      simpa only [Real.exp_log (Nat.cast_pos.mpr hn_pos)] using Real.exp_le_exp.mpr hexp_ratio
    refine one_sub_le_measureReal_of_ae_imp hBad_m hBad_prob ?_
    filter_upwards [hX] with ω ⟨hW, hX0⟩ hnot
    simp only [Bad, Set.mem_ofPred_eq, not_lt] at hnot; exact hnot.trans (hdom_unsamp ω hW hX0)
/-- **Coupon-collector minimum normalized load bound** (`main.tex` Remark before
`\label{rem:weighted_lower_bound}`). -/
theorem exists_min_sortedNormLoad_log_upper_bound {d : ℕ} (hd : 1 ≤ d) :
    ∃ C > 0, ∃ κ > 0, ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ {n m : ℕ} {α Ω : Type*} [MeasurableSpace α]
        [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {binsOf : α → Finset (Fin n)}
        {S : Fin m → Ω → α} {X : Ω → Fin n → ℝ},
        N₀ ≤ n → (n : ℝ) * (C * Real.log (n : ℝ)) ≤ (m : ℝ) →
        (m : ℝ) ≤ (n : ℝ) * (C * Real.log (n : ℝ)) + 1 → (∀ a : α, (binsOf a).card ≤ d) →
        (∀ i : Fin n, MeasurableSet {a : α | i ∉ binsOf a}) → (∀ t : Fin m, Measurable (S t)) →
        iIndepFun S P →
        (∀ (t : Fin m) (i : Fin n), 1 - (d : ℝ) / (n : ℝ) ≤ P.real {ω | i ∉ binsOf (S t ω)}) →
        (∀ᵐ ω ∂P, (m : ℝ) ≤ totalWeight (X ω) ∧
          ∀ i : Fin n, (∀ t : Fin m, i ∉ binsOf (S t ω)) → X ω i ≤ 0) →
        1 - (n : ℝ)⁻¹ ≤
          P.real {ω | ∃ i : Fin n, sortedNormLoad (X ω) i ≤ -κ * Real.log (n : ℝ)} := by
  obtain ⟨N₁, hN₁, hunder⟩ := exists_underload_count_lower_bound hd
  let C := 1 / (16 * (d : ℝ)); have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  refine ⟨C, by positivity, C, by positivity, max 4 N₁, by omega, ?_⟩
  intro n m α Ω _ _ P _ binsOf S X hn hm_lo hm_hi hcard hbins_meas hS_meas hindep havoid hX
  have hn_pos : 0 < n := (by omega); let z := C * Real.log (n : ℝ)
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hz : z ∈ Set.Ioo (0 : ℝ) ((1 / (8 * (d : ℝ))) * Real.log (n : ℝ)) :=
    ⟨by positivity, mul_lt_mul_of_pos_right
      (by dsimp [C]; rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith) hlog_pos⟩
  have hprob := hunder ((le_max_right _ _).trans hn) hz hm_lo hm_hi hcard hbins_meas hS_meas
    hindep havoid hX
  have hcnt_ge1 : (1 : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) * Real.exp (-2 * (d : ℝ) * z) := by
    have h2dz : 2 * (d : ℝ) * z ≤ (1 / 2) * Real.log (n : ℝ) := by
      dsimp [z, C]; linarith [show 2 * (d : ℝ) * (1 / (16 * (d : ℝ)) * Real.log (n : ℝ)) =
        (1 / 8) * Real.log (n : ℝ) by field_simp [hd_pos.ne']; ring]
    have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left _ _).trans hn
    have hsqrt2 : (2 : ℝ) ≤ Real.sqrt (n : ℝ) :=
      (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)) ▸ Real.sqrt_le_sqrt (by linarith)
    have hge : (1 / 2 : ℝ) * Real.sqrt (n : ℝ) ≤
        (1 / 2 : ℝ) * ((n : ℝ) * Real.exp (-2 * (d : ℝ) * z)) :=
      (mul_exp_neg_half_log (Nat.cast_pos.mpr hn_pos)) ▸ mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg n))
        (by norm_num)
    linarith
  refine hprob.trans (measureReal_mono (μ := P) fun ω hω ↦ ?_); rw [Set.mem_ofPred_eq] at hω ⊢
  have hcard_pos : 0 < (univ.filter fun i : Fin n ↦ sortedNormLoad (X ω) i ≤ -z).card := by
    exact_mod_cast lt_of_lt_of_le zero_lt_one (hcnt_ge1.trans hω)
  rcases card_pos.mp hcard_pos with ⟨i, hi⟩
  rw [mem_filter] at hi; exact ⟨i, by dsimp [z] at hi; linarith [hi.2]⟩
end Papers.arxiv_2308_11083
