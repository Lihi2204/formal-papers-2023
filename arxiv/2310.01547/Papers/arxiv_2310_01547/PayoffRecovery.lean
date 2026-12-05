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

public import Papers.arxiv_2310_01547.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Betting Validity, Fan's Inequality, and Payoff Recovery (arXiv:2310.01547, §2.2, App. A)

Formalizes the foundational betting validity results, Fan's exponential inequality, and exponential-
payoff recovery of Hoeffding and PrPl-EB confidence intervals from Shekhar and Ramdas (2023):
- Fixed-sample Markov validity for `bettingCI` and time-uniform Ville validity for predictable
  betting confidence sequences (`bettingCS_time_uniform_valid`, `bettingCS_isConfidenceSequence`).
- Fan's exponential inequality (`fan_inequality`, `def:fans-inequality`).
- Hoeffding and PrPl-EB confidence intervals as intersections of two-sided exponential-payoff
  betting CIs (`remark:prpieb-ci-as-betting`), together with payoff expectation bounds `≤ 1`.

## Source correspondence

* `def:betting-CI-def`, `def:betting-CS-def`: `isConfidenceInterval_bettingCI`,
  `bettingCS_time_uniform_valid`, `bettingCS_isConfidenceSequence`.
* `def:fans-inequality`: `fan_inequality`.
* `remark:prpieb-ci-as-betting`: `hoeffdingPayoff`, `integral_hoeffdingPayoff_le_one`,
  `hoeffdingPayoff_eq_hoeffdingCI_Ioo`, `prplPayoff`, `integral_prplPayoff_le_one`,
  `prplPayoff_eq_prplCI_Ioo`.

## Formalization notes

* `remark:prpieb-ci-as-betting` (`newMain.tex:188`): omits the factor `4` before `ψ_E(λ)` inside the
  PrPl-EB payoff; formalized with `4 * ψ_E(λ)` to match `eq:prpieb-width` (`newMain.tex:142`) and
  yield `E[prplPayoff] ≤ 1` via Fan's inequality.
-/

public section

open scoped ENNReal NNReal
open MeasureTheory Filter Finset

namespace Papers.arxiv_2310_01547

/-! ### 1. General betting CI and CS validity (§2.2, §5) -/

/-- A fixed-sample betting CI `{m ∈ [0, 1] : W_n(m) < 1 / α}` is a valid level-`(1 - α)`
confidence interval whenever `W_n(μ)` is nonnegative, integrable, and satisfies `E[W_n(μ)] ≤ 1`
under `P`. -/
theorem isConfidenceInterval_bettingCI {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    {W : ℝ → ℕ → Ω → ℝ} {n : ℕ} {μ α : ℝ} (hα : 0 < α) (hμ : μ ∈ Set.Icc (0 : ℝ) 1)
    (hmeas : ∀ m, Measurable[ProbabilityTheory.prefixFiltration X hX n] (W m n))
    (hnn : 0 ≤ᵐ[P] W μ n) (hint : Integrable (W μ n) P) (hexp : ∫ ω, W μ n ω ∂P ≤ 1) :
    IsConfidenceInterval P X hX n (bettingCI W α n) μ α := by
  rw [isConfidenceInterval_iff]
  refine ⟨fun m ↦ ?_, ?_⟩
  · by_cases hm : m ∈ Set.Icc (0 : ℝ) 1
    · have heq : {ω | m ∈ bettingCI W α n ω} = {ω | W m n ω < 1 / α} := by
        ext ω; simp [hm]
      rw [heq]
      exact measurableSet_lt (hmeas m) measurable_const
    · have heq : {ω | m ∈ bettingCI W α n ω} = ∅ := by
        ext ω; simp [hm]
      rw [heq]
      exact @MeasurableSet.empty Ω (ProbabilityTheory.prefixFiltration X hX n)
  · have hcompl : {ω | μ ∉ bettingCI W α n ω} = {ω | 1 / α ≤ W μ n ω} := by
      ext ω; simp [hμ, not_lt]
    have hmarkov : (1 / α) * P.real {ω | 1 / α ≤ W μ n ω} ≤ ∫ ω, W μ n ω ∂P :=
      mul_meas_ge_le_integral_of_nonneg hnn hint (1 / α)
    have hle : P.real {ω | 1 / α ≤ W μ n ω} ≤ α := by
      have hpos : (0 : ℝ) < 1 / α := one_div_pos.mpr hα
      calc P.real {ω | 1 / α ≤ W μ n ω}
          ≤ (∫ ω, W μ n ω ∂P) / (1 / α) := (le_div_iff₀' hpos).mpr hmarkov
        _ ≤ 1 / (1 / α) := div_le_div_of_nonneg_right hexp hpos.le
        _ = α := one_div_one_div α
    have hmeas_set : MeasurableSet {ω | μ ∈ bettingCI W α n ω} := by
      have heq : {ω | μ ∈ bettingCI W α n ω} = {ω | W μ n ω < 1 / α} := by
        ext ω; simp [hμ]
      rw [heq]
      exact (ProbabilityTheory.prefixFiltration X hX).le n _
        (measurableSet_lt (hmeas μ) measurable_const)
    have hprob_compl :
        P.real {ω | μ ∈ bettingCI W α n ω} + P.real {ω | μ ∉ bettingCI W α n ω} = 1 := by
      have h := measureReal_add_measureReal_compl (μ := P) hmeas_set
      rw [probReal_univ] at h
      exact h
    rw [hcompl] at hprob_compl
    linarith

/-- Time-uniform confidence sequence validity for predictable bounded betting strategies
(`def:betting-CS-def`): for i.i.d. observations `X_t ∈ [0, 1]` a.s. with mean `μ ∈ [0, 1]` and
predictable bets `lam m n` keeping `1 + lam m n * (X n - m) ≥ 0`, the running intersection of
`bettingCI (bettingWealth X lam) α` is a time-uniform `(1 - α)` confidence sequence for `μ`. -/
theorem bettingCS_time_uniform_valid {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hX_int : ∀ k, Integrable (X k) P)
    (hcond : ∀ k, P[X k | ProbabilityTheory.prefixFiltration X hX k] =ᵐ[P] fun _ ↦ ∫ ω, X 0 ω ∂P)
    {lam : ℝ → ℕ → Ω → ℝ}
    (hlam_sm : ∀ m n, StronglyMeasurable[ProbabilityTheory.prefixFiltration X hX n] (lam m n))
    (hfac_nn : ∀ n, 0 ≤ᵐ[P] fun ω ↦ 1 + lam (∫ x, X 0 x ∂P) n ω * (X n ω - ∫ x, X 0 x ∂P))
    {α : ℝ} (hα : 0 < α) (hμ : (∫ x, X 0 x ∂P) ∈ Set.Icc (0 : ℝ) 1) :
    let μ := ∫ x, X 0 x ∂P
    let C := ProbabilityTheory.runningIntersection (bettingCI (bettingWealth X lam) α)
    (∀ m n, MeasurableSet[ProbabilityTheory.prefixFiltration X hX n] {ω | m ∈ C n ω}) ∧
      P.real {ω | ∃ n : ℕ, μ ∉ C n ω} ≤ α := by
  intro μ C
  set ℱ := ProbabilityTheory.prefixFiltration X hX
  have hX_sm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n) := fun n ↦
    (ProbabilityTheory.measurable_prefixFiltration_succ X hX n).stronglyMeasurable
  have heproc : ProbabilityTheory.IsEProcess (bettingWealth X lam μ) ℱ P := by
    have hbw : bettingWealth X lam μ = ProbabilityTheory.bettingWealthProcess X (lam μ) μ := by
      ext n ω; exact bettingWealth_def X lam μ n ω
    rw [hbw]
    exact ProbabilityTheory.isEProcess_bettingWealthProcess_of_condExp_eq hX_sm hX_int
      (hlam_sm μ) hfac_nn hcond
  have hmeas_base : ∀ m n, MeasurableSet[ℱ n] {ω | m ∈ bettingCI (bettingWealth X lam) α n ω} := by
    intro m n
    by_cases hm : m ∈ Set.Icc (0 : ℝ) 1
    · have heq : {ω | m ∈ bettingCI (bettingWealth X lam) α n ω} =
          {ω | bettingWealth X lam m n ω < 1 / α} := by ext ω; simp [hm]
      rw [heq]
      have hbw : bettingWealth X lam m n =
          ProbabilityTheory.bettingWealthProcess X (lam m) m n := by
        ext ω; exact bettingWealth_def X lam m n ω
      rw [hbw]
      have hsm : StronglyMeasurable[ℱ n] (ProbabilityTheory.bettingWealthProcess X (lam m) m n) :=
        (ProbabilityTheory.stronglyAdapted_bettingWealthProcess hX_sm (hlam_sm m)) n
      exact measurableSet_lt hsm.measurable measurable_const
    · have heq : {ω | m ∈ bettingCI (bettingWealth X lam) α n ω} = ∅ := by ext ω; simp [hm]
      rw [heq]
      exact @MeasurableSet.empty Ω (ℱ n)
  refine ⟨fun m n ↦ ?_, ?_⟩
  · have heq : {ω | m ∈ C n ω} = ⋂ k ≤ n, {ω | m ∈ bettingCI (bettingWealth X lam) α k ω} := by
      ext ω; simp [C, ProbabilityTheory.mem_runningIntersection_iff]
    rw [heq]
    exact MeasurableSet.biInter (Set.to_countable _) fun k hk ↦
      ℱ.mono hk _ (hmeas_base m k)
  · have hsub : {ω | ∃ n : ℕ, μ ∉ C n ω} = {ω | ∃ n : ℕ, 1 / α ≤ bettingWealth X lam μ n ω} := by
      ext ω
      simp only [C, Set.mem_ofPred_eq, ProbabilityTheory.exists_notMem_runningIntersection_iff,
        mem_bettingCI_iff]
      refine exists_congr fun n ↦ ?_
      have hμ_mem : 0 ≤ μ ∧ μ ≤ 1 := Set.mem_Icc.mp hμ
      simp [hμ_mem.1, hμ_mem.2, not_lt]
    rw [hsub]
    exact heproc.measureReal_exists_one_div_le hα

/-- Parameter-family `IsConfidenceSequence` bridge via `isConfidenceSequence_eProcessConfidenceSeq`
for predictable betting wealth processes on `[0, 1]`. -/
theorem bettingCS_isConfidenceSequence {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : ℝ → Measure Ω} [∀ m, IsProbabilityMeasure (P m)]
    {X : ℕ → Ω → ℝ} (hX : ∀ k, Measurable (X k))
    (hX_int : ∀ m k, Integrable (X k) (P m))
    (hcond : ∀ m k, (P m)[X k | ProbabilityTheory.prefixFiltration X hX k] =ᵐ[P m] fun _ ↦ m)
    {lam : ℝ → ℕ → Ω → ℝ}
    (hlam_sm : ∀ m n, StronglyMeasurable[ProbabilityTheory.prefixFiltration X hX n] (lam m n))
    (hfac_nn : ∀ m n, 0 ≤ᵐ[P m] fun ω ↦ 1 + lam m n ω * (X n ω - m))
    {α : ℝ} (hα : 0 < α) :
    ProbabilityTheory.IsConfidenceSequence (ProbabilityTheory.prefixFiltration X hX) P
      (ProbabilityTheory.runningIntersection
        (ProbabilityTheory.eProcessConfidenceSeq (bettingWealth X lam) α))
      α := by
  set ℱ := ProbabilityTheory.prefixFiltration X hX
  have hX_sm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (X n) := fun n ↦
    (ProbabilityTheory.measurable_prefixFiltration_succ X hX n).stronglyMeasurable
  have heproc : ∀ m, ProbabilityTheory.IsEProcess (bettingWealth X lam m) ℱ (P m) := fun m ↦ by
    have hbw : bettingWealth X lam m = ProbabilityTheory.bettingWealthProcess X (lam m) m := by
      ext n ω; exact bettingWealth_def X lam m n ω
    rw [hbw]
    exact ProbabilityTheory.isEProcess_bettingWealthProcess_of_condExp_eq hX_sm (hX_int m)
      (hlam_sm m) (hfac_nn m) (hcond m)
  exact (ProbabilityTheory.isConfidenceSequence_eProcessConfidenceSeq hα heproc).runningIntersection

/-! ### 2. Fan's inequality and Hoeffding / PrPl-EB payoff recovery (§2.2, App. A) -/

/-- **Fan's inequality** (`def:fans-inequality`, eq. (8)): for all `x ≥ -1` and `λ ∈ [0, 1)`,
`log(1 + λ x) ≥ λ x - 4 ψ_E(λ) x^2`. -/
theorem fan_inequality {x lam : ℝ} (hx : -1 ≤ x) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    lam * x - 4 * psiE lam * x ^ 2 ≤ Real.log (1 + lam * x) := by
  rcases hlam0.eq_or_lt with rfl | hlam_pos
  · simp
  rw [psiE_def, show 4 * ((-Real.log (1 - lam) - lam) / 4) = -Real.log (1 - lam) - lam by ring]
  set a : ℝ := -lam
  have ha_gt : -1 < a := by linarith
  set c : ℝ := (-Real.log (1 - lam) - lam) / lam ^ 2
  have hc_gt : (1 / 2 : ℝ) < c := by
    let h : ℝ → ℝ := fun t ↦ -Real.log (1 - t) - t - t ^ 2 / 2
    have hderiv : ∀ t ∈ Set.Icc 0 lam, HasDerivAt h (t ^ 2 / (1 - t)) t := fun t ht ↦ by
      have ht1 : 1 - t ≠ 0 := by linarith [(Set.mem_Icc.mp ht).2]
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have hdlog : HasDerivAt (fun s : ℝ ↦ -Real.log (1 - s)) (-((-1) / (1 - t))) t :=
        (hd1.log ht1).neg
      have hdsq : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        simpa using (hasDerivAt_pow 2 t).div_const 2
      refine ((hdlog.fun_sub (hasDerivAt_id t)).fun_sub hdsq).congr_deriv ?_
      field_simp [ht1]
      ring
    have hmono : StrictMonoOn h (Set.Icc 0 lam) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 lam) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
      · exact (hderiv t ht).continuousAt.continuousWithinAt
      · rw [interior_Icc] at ht
        rw [(hderiv t (Set.Ioo_subset_Icc_self ht)).deriv]
        have ht' := Set.mem_Ioo.mp ht
        have ht1 : 0 < 1 - t := sub_pos.mpr (ht'.2.trans hlam1)
        exact div_pos (sq_pos_of_pos ht'.1) ht1
    have hpos_val : 0 < h lam := by
      have := hmono ⟨le_rfl, hlam_pos.le⟩ ⟨hlam_pos.le, le_rfl⟩ hlam_pos
      simpa [h] using this
    dsimp [h] at hpos_val
    dsimp [c]
    rw [lt_div_iff₀ (sq_pos_of_pos hlam_pos)]
    linarith
  let φ : ℝ → ℝ := fun u ↦ c * u ^ 2 - (u - Real.log (1 + u))
  have hφ_deriv : ∀ u ∈ Set.Ioi (-1 : ℝ),
      HasDerivAt φ (u * (2 * c * (1 + u) - 1) / (1 + u)) u := fun u hu ↦ by
    have h1u : 0 < 1 + u := by linarith [Set.mem_Ioi.mp hu]
    have hd1 : HasDerivAt (fun s : ℝ ↦ c * s ^ 2) (2 * c * u) u := by
      have := (hasDerivAt_pow 2 u).const_mul c
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    have hdlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id u).const_add (1 : ℝ)).log h1u.ne'
    refine (hd1.fun_sub ((hasDerivAt_id u).fun_sub hdlog)).congr_deriv ?_
    field_simp [h1u.ne']
    ring
  have hφ_a : φ a = 0 := by
    dsimp [φ, c, a]
    have hne : lam ≠ 0 := hlam_pos.ne'
    have h1a : 1 + (-lam) = 1 - lam := by ring
    rw [h1a]
    field_simp
    ring
  have hφ_zero : φ 0 = 0 := by simp [φ]
  set u := lam * x
  have hu_ge : a ≤ u := by dsimp [a, u]; nlinarith [hlam_pos]
  have hu_gt : -1 < u := lt_of_lt_of_le ha_gt hu_ge
  have hφ_nonneg : 0 ≤ φ u := by
    by_cases hu0 : 0 ≤ u
    · have hmono : MonotoneOn φ (Set.Icc 0 u) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
          (fun t ht ↦ ?_)
        · have ht1 : -1 < t := by have h := (Set.mem_Icc.mp ht).1; linarith [h]
          exact (hφ_deriv t (Set.mem_Ioi.mpr ht1)).continuousAt.continuousWithinAt
        · have ht1 : -1 < t := by have h := (Set.mem_Icc.mp (interior_subset ht)).1; linarith [h]
          exact (hφ_deriv t (Set.mem_Ioi.mpr ht1)).differentiableAt.differentiableWithinAt
        · rw [interior_Icc] at ht
          have ht' := Set.mem_Ioo.mp ht
          have ht1 : -1 < t := by linarith [ht'.1]
          rw [(hφ_deriv t (Set.mem_Ioi.mpr ht1)).deriv]
          have h1t : 0 < 1 + t := by linarith
          have hlin : 0 ≤ 2 * c * (1 + t) - 1 := by nlinarith [ht'.1]
          exact div_nonneg (mul_nonneg ht'.1.le hlin) h1t.le
      exact hφ_zero ▸ hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    · push Not at hu0
      by_cases hlin : 0 ≤ 2 * c * (1 + u) - 1
      · have hanti : AntitoneOn φ (Set.Icc u 0) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc u 0) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
            (fun t ht ↦ ?_)
          · have ht1 : -1 < t := by have h := (Set.mem_Icc.mp ht).1; linarith [h, hu_gt]
            exact (hφ_deriv t (Set.mem_Ioi.mpr ht1)).continuousAt.continuousWithinAt
          · have ht1 : -1 < t := by
              have h := (Set.mem_Icc.mp (interior_subset ht)).1; linarith [h, hu_gt]
            exact (hφ_deriv t (Set.mem_Ioi.mpr ht1)).differentiableAt.differentiableWithinAt
          · rw [interior_Icc] at ht
            have ht' := Set.mem_Ioo.mp ht
            have ht1 : -1 < t := by linarith [ht'.1, hu_gt]
            rw [(hφ_deriv t (Set.mem_Ioi.mpr ht1)).deriv]
            have h1t : 0 < 1 + t := by linarith
            have hc_pos : 0 ≤ c := by linarith
            have hlin_t : 0 ≤ 2 * c * (1 + t) - 1 := by
              have : 2 * c * (1 + u) ≤ 2 * c * (1 + t) := by nlinarith [ht'.1]
              linarith
            exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg ht'.2.le hlin_t)
              h1t.le
        exact hφ_zero ▸ hanti ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
      · push Not at hlin
        have hmono : MonotoneOn φ (Set.Icc a u) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc a u) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
            (fun t ht ↦ ?_)
          · have ht1 : -1 < t := by have h := (Set.mem_Icc.mp ht).1; linarith [h, ha_gt]
            exact (hφ_deriv t (Set.mem_Ioi.mpr ht1)).continuousAt.continuousWithinAt
          · have ht1 : -1 < t := by
              have h := (Set.mem_Icc.mp (interior_subset ht)).1; linarith [h, ha_gt]
            exact (hφ_deriv t (Set.mem_Ioi.mpr ht1)).differentiableAt.differentiableWithinAt
          · rw [interior_Icc] at ht
            have ht' := Set.mem_Ioo.mp ht
            have ht1 : -1 < t := by linarith [ht'.1, ha_gt]
            rw [(hφ_deriv t (Set.mem_Ioi.mpr ht1)).deriv]
            have h1t : 0 < 1 + t := by linarith
            have hc_pos : 0 ≤ c := by linarith
            have hlin_t : 2 * c * (1 + t) - 1 ≤ 0 := by
              have : 2 * c * (1 + t) ≤ 2 * c * (1 + u) := by nlinarith [ht'.2]
              linarith
            exact div_nonneg (mul_nonneg_of_nonpos_of_nonpos (ht'.2.le.trans hu0.le) hlin_t) h1t.le
        exact hφ_a ▸ hmono ⟨le_rfl, hu_ge⟩ ⟨hu_ge, le_rfl⟩ hu_ge
  have hrew : c * u ^ 2 = (-Real.log (1 - lam) - lam) * x ^ 2 := by
    dsimp [c, u]
    have hne : lam ≠ 0 := hlam_pos.ne'
    field_simp
  dsimp [φ] at hφ_nonneg
  rw [hrew] at hφ_nonneg
  dsimp [u] at hφ_nonneg
  linarith

/-- One-sided Hoeffding exponential payoff `exp (s * λ * (x - m) - λ^2 / 8)`
(`remark:prpieb-ci-as-betting`). -/
noncomputable def hoeffdingPayoff (s lam x m : ℝ) : ℝ :=
  Real.exp (s * lam * (x - m) - lam ^ 2 / 8)

lemma hoeffdingPayoff_def (s lam x m : ℝ) :
    hoeffdingPayoff s lam x m = Real.exp (s * lam * (x - m) - lam ^ 2 / 8) := by rfl

/-- On `[0, 1]`-valued observations with mean `μ`, each one-sided Hoeffding payoff has expectation
at most `1`. -/
theorem integral_hoeffdingPayoff_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY01 : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1) (s lam : ℝ) (hs : |s| = 1) :
    ∫ ω, hoeffdingPayoff s lam (Y ω) (∫ x, Y x ∂P) ∂P ≤ 1 := by
  have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := P) hY.aemeasurable hY01
  have hmgf := hsg.mgf_le (s * lam)
  simp only [ProbabilityTheory.mgf, sub_zero, nnNorm_one, NNReal.coe_pow, NNReal.coe_div,
    NNReal.coe_ofNat, NNReal.coe_one] at hmgf
  have hsq : ((1 : ℝ) / 2) ^ 2 * (s * lam) ^ 2 / 2 = lam ^ 2 / 8 := by
    have hs2 : s ^ 2 = 1 := by rw [← sq_abs s, hs, one_pow]
    calc ((1 : ℝ) / 2) ^ 2 * (s * lam) ^ 2 / 2 = s ^ 2 * lam ^ 2 / 8 := by ring
      _ = lam ^ 2 / 8 := by rw [hs2, one_mul]
  have heq : (fun ω ↦ hoeffdingPayoff s lam (Y ω) (∫ x, Y x ∂P)) =
      fun ω ↦ Real.exp (-(lam ^ 2 / 8)) * Real.exp ((s * lam) * (Y ω - ∫ x, Y x ∂P)) := by
    ext ω; simp [hoeffdingPayoff, ← Real.exp_add]; ring_nf
  rw [heq, integral_const_mul]
  calc Real.exp (-(lam ^ 2 / 8)) * ∫ ω, Real.exp (s * lam * (Y ω - ∫ x, Y x ∂P)) ∂P
      ≤ Real.exp (-(lam ^ 2 / 8)) * Real.exp (((1 : ℝ) / 2) ^ 2 * (s * lam) ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_nonneg _)
    _ = Real.exp (-(lam ^ 2 / 8)) * Real.exp (lam ^ 2 / 8) := by rw [hsq]
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

/-- Recovery of the Hoeffding CI interior from two-sided exponential-payoff betting CIs at
`λ = √(8 log(2/α) / n)` (`remark:prpieb-ci-as-betting`). -/
theorem hoeffdingPayoff_eq_hoeffdingCI_Ioo {Ω : Type*} (X : ℕ → Ω → ℝ) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    let lam := Real.sqrt (8 * Real.log (2 / α) / n)
    let W0 := fun m ↦ ∏ i ∈ Finset.range n, hoeffdingPayoff 1 lam (X i ω) m
    let W1 := fun m ↦ ∏ i ∈ Finset.range n, hoeffdingPayoff (-1) lam (X i ω) m
    ({m ∈ Set.Icc (0 : ℝ) 1 | W0 m < 2 / α} ∩ {m ∈ Set.Icc (0 : ℝ) 1 | W1 m < 2 / α}) =
      Set.Icc (0 : ℝ) 1 ∩
        Set.Ioo (sampleMeanPrefix X n ω - hoeffdingWidth α n / 2)
          (sampleMeanPrefix X n ω + hoeffdingWidth α n / 2) := by
  intro lam W0 W1
  have hlog : 0 < Real.log (2 / α) := Real.log_pos (by rw [one_lt_div hα0]; linarith)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have hlam_sq : lam ^ 2 = 8 * Real.log (2 / α) / n := Real.sq_sqrt (by positivity)
  have hW0_eq : ∀ m, W0 m =
      Real.exp (lam * n * (sampleMeanPrefix X n ω - m) - n * lam ^ 2 / 8) := by
    intro m
    simp only [W0, hoeffdingPayoff, one_mul]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      sampleMeanPrefix_apply]
    have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
  have hW1_eq : ∀ m, W1 m =
      Real.exp (-(lam * n * (sampleMeanPrefix X n ω - m)) - n * lam ^ 2 / 8) := by
    intro m
    simp only [W1, hoeffdingPayoff, neg_mul, one_mul]
    rw [← Real.exp_sum]
    congr 1
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, sampleMeanPrefix_apply]
    have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
    field_simp
  have hhalf : (Real.log (2 / α) + n * lam ^ 2 / 8) / (lam * n) = hoeffdingWidth α n / 2 := by
    have h1 : n * lam ^ 2 / 8 = Real.log (2 / α) := by
      rw [hlam_sq]; field_simp [hn_pos.ne']
    rw [h1, hoeffdingWidth_def]
    have hsq_lam : lam * n = Real.sqrt (8 * n * Real.log (2 / α)) := by
      dsimp [lam]
      calc Real.sqrt (8 * Real.log (2 / α) / n) * n
          = Real.sqrt (8 * Real.log (2 / α) / n) * Real.sqrt (n ^ 2) := by
            rw [Real.sqrt_sq hn_pos.le]
        _ = Real.sqrt ((8 * Real.log (2 / α) / n) * n ^ 2) := by
            rw [← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt (8 * n * Real.log (2 / α)) := by
            congr 1; field_simp [hn_pos.ne']
    have h8 : Real.sqrt (8 * n * Real.log (2 / α)) = 2 * Real.sqrt (2 * n * Real.log (2 / α)) := by
      rw [show 8 * (n : ℝ) * Real.log (2 / α) = 2 ^ 2 * (2 * n * Real.log (2 / α)) by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hquot : 2 * Real.log (2 / α) / (2 * Real.sqrt (2 * n * Real.log (2 / α))) =
        Real.sqrt (Real.log (2 / α) / (2 * n)) := by
      rw [mul_div_mul_left _ _ two_ne_zero, div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne',
        ← Real.sqrt_mul (by positivity),
        show Real.log (2 / α) / (2 * n) * (2 * n * Real.log (2 / α)) = Real.log (2 / α) ^ 2 by
          field_simp [hn_pos.ne'],
        Real.sqrt_sq hlog.le]
    calc (Real.log (2 / α) + Real.log (2 / α)) / (lam * n)
        = (2 * Real.log (2 / α)) / (2 * Real.sqrt (2 * n * Real.log (2 / α))) := by
          rw [hsq_lam, h8]; ring_nf
      _ = Real.sqrt (Real.log (2 / α) / (2 * n)) := hquot
      _ = 2 * Real.sqrt (Real.log (2 / α) / (2 * n)) / 2 := by ring
  ext m
  have h2α_pos : 0 < 2 / α := by positivity
  have hln_pos : 0 < lam * n := mul_pos hlam_pos hn_pos
  have hexp_lt : ∀ a : ℝ, Real.exp a < 2 / α ↔ a < Real.log (2 / α) := fun a ↦
    ⟨fun h ↦ by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos a) h,
     fun h ↦ (Real.exp_lt_exp.mpr h).trans_eq (Real.exp_log h2α_pos)⟩
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, hW0_eq, hW1_eq, hexp_lt]
  constructor
  · rintro ⟨⟨hm, h0⟩, ⟨_, h1⟩⟩
    refine ⟨hm, ?_, ?_⟩
    · rw [← hhalf, sub_lt_iff_lt_add']
      have hdiv : (Real.log (2 / α) + n * lam ^ 2 / 8) / (lam * n) >
          (lam * n * (sampleMeanPrefix X n ω - m)) / (lam * n) := by
        have : lam * n * (sampleMeanPrefix X n ω - m) < Real.log (2 / α) + n * lam ^ 2 / 8 := by
          linarith
        exact div_lt_div_of_pos_right this hln_pos
      have hsimp : lam * n * (sampleMeanPrefix X n ω - m) / (lam * n) =
          sampleMeanPrefix X n ω - m := by
        field_simp [hln_pos.ne']
      linarith
    · rw [← hhalf]
      have hdiv : -(lam * n * (sampleMeanPrefix X n ω - m)) / (lam * n) <
          (Real.log (2 / α) + n * lam ^ 2 / 8) / (lam * n) := by
        have : -(lam * n * (sampleMeanPrefix X n ω - m)) < Real.log (2 / α) + n * lam ^ 2 / 8 := by
          linarith
        exact div_lt_div_of_pos_right this hln_pos
      have hsimp : -(lam * n * (sampleMeanPrefix X n ω - m)) / (lam * n) =
          m - sampleMeanPrefix X n ω := by
        field_simp [hln_pos.ne']; ring
      linarith
  · rintro ⟨hm, hlo, hhi⟩
    rw [← hhalf] at hlo hhi
    have h1 : lam * n * (sampleMeanPrefix X n ω - m) < Real.log (2 / α) + n * lam ^ 2 / 8 := by
      have hsub : sampleMeanPrefix X n ω - m <
          (Real.log (2 / α) + n * lam ^ 2 / 8) / (lam * n) := by linarith
      exact (lt_div_iff₀' hln_pos).mp hsub
    have h2 : -(lam * n * (sampleMeanPrefix X n ω - m)) < Real.log (2 / α) + n * lam ^ 2 / 8 := by
      have hsub : m - sampleMeanPrefix X n ω <
          (Real.log (2 / α) + n * lam ^ 2 / 8) / (lam * n) := by linarith
      have := (lt_div_iff₀' hln_pos).mp hsub
      linarith
    exact ⟨⟨hm, by linarith⟩, ⟨hm, by linarith⟩⟩

/-- One-sided PrPl-EB exponential payoff `exp (s * λ * (x - m) - 4 * ψ_E(λ) * (x - μ̂)^2)`
(`remark:prpieb-ci-as-betting`, with factor `4` matching `prplWidth`). -/
noncomputable def prplPayoff (s lam x muhat m : ℝ) : ℝ :=
  Real.exp (s * lam * (x - m) - 4 * psiE lam * (x - muhat) ^ 2)

lemma prplPayoff_def (s lam x muhat m : ℝ) :
    prplPayoff s lam x muhat m = Real.exp (s * lam * (x - m) - 4 * psiE lam * (x - muhat) ^ 2) :=
  by rfl

/-- For `[0, 1]`-valued `Y` with mean `μ`, `μ̂ ∈ [0, 1]`, and `0 ≤ λ < 1`, Fan's inequality yields
`E[exp(s * λ * (Y - μ) - 4 * ψ_E(λ) * (Y - μ̂)^2)] ≤ 1` for `s ∈ {-1, 1}`. -/
theorem integral_prplPayoff_le_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : Measurable Y)
    (hY01 : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (0 : ℝ) 1) {muhat : ℝ} (hmuhat : muhat ∈ Set.Icc (0 : ℝ) 1)
    {s lam : ℝ} (hs : s = 1 ∨ s = -1) (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    ∫ ω, prplPayoff s lam (Y ω) muhat (∫ x, Y x ∂P) ∂P ≤ 1 := by
  set μ := ∫ x, Y x ∂P
  have hY_int : Integrable Y P :=
    Integrable.of_bound hY.aestronglyMeasurable 1 (hY01.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg hω.1]; exact hω.2)
  have hpoint : ∀ᵐ ω ∂P, prplPayoff s lam (Y ω) muhat μ ≤
      Real.exp (s * lam * (muhat - μ)) * (1 + s * lam * (Y ω - muhat)) := by
    filter_upwards [hY01] with ω hω
    have hfan : s * lam * (Y ω - muhat) - 4 * psiE lam * (Y ω - muhat) ^ 2 ≤
        Real.log (1 + s * lam * (Y ω - muhat)) := by
      rcases hs with rfl | rfl
      · simpa using fan_inequality (x := Y ω - muhat) (by linarith [hω.1, hmuhat.2]) hlam0 hlam1
      · have hx : -1 ≤ muhat - Y ω := by linarith [hω.2, hmuhat.1]
        have hf := fan_inequality hx hlam0 hlam1
        have hsq : (muhat - Y ω) ^ 2 = (Y ω - muhat) ^ 2 := by ring
        rw [hsq] at hf
        convert hf using 1 <;> ring
    have hpos_lin : 0 < 1 + s * lam * (Y ω - muhat) := by
      rcases hs with rfl | rfl
      · nlinarith [hω.1, hmuhat.2]
      · nlinarith [hω.2, hmuhat.1]
    have hexp_le : Real.exp (s * lam * (Y ω - muhat) - 4 * psiE lam * (Y ω - muhat) ^ 2) ≤
        1 + s * lam * (Y ω - muhat) := by
      calc Real.exp (s * lam * (Y ω - muhat) - 4 * psiE lam * (Y ω - muhat) ^ 2)
          ≤ Real.exp (Real.log (1 + s * lam * (Y ω - muhat))) := Real.exp_le_exp.mpr hfan
        _ = 1 + s * lam * (Y ω - muhat) := Real.exp_log hpos_lin
    calc prplPayoff s lam (Y ω) muhat μ
        = Real.exp (s * lam * (muhat - μ)) *
            Real.exp (s * lam * (Y ω - muhat) - 4 * psiE lam * (Y ω - muhat) ^ 2) := by
          simp only [prplPayoff, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (s * lam * (muhat - μ)) * (1 + s * lam * (Y ω - muhat)) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_nonneg _)
  have hint_sub : Integrable (fun ω ↦ Y ω - muhat) P := hY_int.sub (integrable_const muhat)
  have hlin_int : Integrable (fun ω ↦ Real.exp (s * lam * (muhat - μ)) *
      (1 + s * lam * (Y ω - muhat))) P :=
    ((integrable_const 1).add (hint_sub.const_mul _)).const_mul _
  have hpay_int : Integrable (fun ω ↦ prplPayoff s lam (Y ω) muhat μ) P := by
    have hcont : Continuous (fun x : ℝ ↦ prplPayoff s lam x muhat μ) := by
      dsimp [prplPayoff]; fun_prop
    have hsm : AEStronglyMeasurable (fun ω ↦ prplPayoff s lam (Y ω) muhat μ) P :=
      (hcont.measurable.comp hY).aestronglyMeasurable
    refine hlin_int.mono' hsm ?_
    filter_upwards [hpoint] with ω hω
    have hnn : 0 ≤ prplPayoff s lam (Y ω) muhat μ := by
      rw [prplPayoff_def]; exact (Real.exp_pos _).le
    rw [Real.norm_of_nonneg hnn]
    exact hω
  calc ∫ ω, prplPayoff s lam (Y ω) muhat μ ∂P
      ≤ ∫ ω, Real.exp (s * lam * (muhat - μ)) * (1 + s * lam * (Y ω - muhat)) ∂P :=
        integral_mono_ae hpay_int hlin_int hpoint
    _ = Real.exp (s * lam * (muhat - μ)) * (1 + s * lam * (μ - muhat)) := by
        rw [integral_const_mul]
        congr 1
        have hint_val : ∫ a, (Y a - muhat) ∂P = μ - muhat := by
          rw [integral_sub hY_int (integrable_const muhat), integral_const, probReal_univ,
            smul_eq_mul, one_mul]
        rw [integral_add (integrable_const 1) (hint_sub.const_mul (s * lam)),
          integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul, hint_val]
    _ ≤ Real.exp (s * lam * (muhat - μ)) * Real.exp (s * lam * (μ - muhat)) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
        simpa [add_comm] using Real.add_one_le_exp (s * lam * (μ - muhat))
    _ = 1 := by
        rw [← Real.exp_add, show s * lam * (muhat - μ) + s * lam * (μ - muhat) = 0 by ring,
          Real.exp_zero]

/-- Recovery of the PrPl-EB CI interior from two-sided exponential-payoff betting CIs
(`remark:prpieb-ci-as-betting`). -/
theorem prplPayoff_eq_prplCI_Ioo {Ω : Type*} (X : ℕ → Ω → ℝ) (lam : ℕ → Ω → ℝ) {α : ℝ}
    (hα0 : 0 < α) {n : ℕ} (ω : Ω) (hlam : 0 < ∑ t ∈ Finset.range n, lam t ω) :
    let W0 := fun m ↦ ∏ t ∈ Finset.range n,
      prplPayoff 1 (lam t ω) (X t ω) (sampleMeanPrefix X t ω) m
    let W1 := fun m ↦ ∏ t ∈ Finset.range n,
      prplPayoff (-1) (lam t ω) (X t ω) (sampleMeanPrefix X t ω) m
    ({m ∈ Set.Icc (0 : ℝ) 1 | W0 m < 2 / α} ∩ {m ∈ Set.Icc (0 : ℝ) 1 | W1 m < 2 / α}) =
      Set.Icc (0 : ℝ) 1 ∩
        Set.Ioo (prplMean X lam n ω - prplWidth X lam α n ω / 2)
          (prplMean X lam n ω + prplWidth X lam α n ω / 2) := by
  intro W0 W1
  set S := ∑ t ∈ Finset.range n, lam t ω
  set P4 := 4 * ∑ t ∈ Finset.range n, psiE (lam t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2
  have hW0 : ∀ m, W0 m = Real.exp ((∑ t ∈ Finset.range n, lam t ω * X t ω) - m * S - P4) := by
    intro m
    simp only [W0, prplPayoff, one_mul]
    rw [← Real.exp_sum]
    congr 1
    calc ∑ t ∈ Finset.range n,
          (lam t ω * (X t ω - m) - 4 * psiE (lam t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2)
        = (∑ t ∈ Finset.range n, lam t ω * (X t ω - m)) -
            ∑ t ∈ Finset.range n, 4 * psiE (lam t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2 := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ t ∈ Finset.range n, (lam t ω * X t ω - lam t ω * m)) - P4 := by
          congr 1
          · exact Finset.sum_congr rfl fun t _ ↦ by ring
          · dsimp [P4]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ = (∑ t ∈ Finset.range n, lam t ω * X t ω) - m * S - P4 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; dsimp [S]; ring
  have hW1 : ∀ m, W1 m = Real.exp (-((∑ t ∈ Finset.range n, lam t ω * X t ω) - m * S) - P4) := by
    intro m
    simp only [W1, prplPayoff, neg_mul, one_mul]
    rw [← Real.exp_sum]
    congr 1
    calc ∑ t ∈ Finset.range n,
          (-(lam t ω * (X t ω - m)) - 4 * psiE (lam t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2)
        = (∑ t ∈ Finset.range n, -(lam t ω * (X t ω - m))) -
            ∑ t ∈ Finset.range n, 4 * psiE (lam t ω) * (X t ω - sampleMeanPrefix X t ω) ^ 2 := by
          rw [Finset.sum_sub_distrib]
      _ = (∑ t ∈ Finset.range n, (lam t ω * m - lam t ω * X t ω)) - P4 := by
          congr 1
          · exact Finset.sum_congr rfl fun t _ ↦ by ring
          · dsimp [P4]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      _ = -((∑ t ∈ Finset.range n, lam t ω * X t ω) - m * S) - P4 := by
          rw [Finset.sum_sub_distrib, ← Finset.sum_mul]; dsimp [S]; ring
  have h2α_pos : 0 < 2 / α := by positivity
  have hmean : (∑ t ∈ Finset.range n, lam t ω * X t ω) / S = prplMean X lam n ω := by
    rw [prplMean_def]
  have hhalf : (Real.log (2 / α) + P4) / S = prplWidth X lam α n ω / 2 := by
    rw [prplWidth_def]
    change (Real.log (2 / α) + P4) / S = 2 * (Real.log (2 / α) + P4) / S / 2
    ring
  have hexp_lt : ∀ a : ℝ, Real.exp a < 2 / α ↔ a < Real.log (2 / α) := fun a ↦
    ⟨fun h ↦ by simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos a) h,
     fun h ↦ (Real.exp_lt_exp.mpr h).trans_eq (Real.exp_log h2α_pos)⟩
  ext m
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioo, hW0, hW1, hexp_lt]
  constructor
  · rintro ⟨⟨hm, h0⟩, ⟨_, h1⟩⟩
    refine ⟨hm, ?_, ?_⟩
    · have : ((∑ t ∈ Finset.range n, lam t ω * X t ω) - (Real.log (2 / α) + P4)) / S < m := by
        rw [div_lt_iff₀ hlam]
        linarith
      rw [← hmean, ← hhalf, ← sub_div]
      exact this
    · have : m < ((∑ t ∈ Finset.range n, lam t ω * X t ω) + (Real.log (2 / α) + P4)) / S := by
        rw [lt_div_iff₀ hlam]
        linarith
      rw [← hmean, ← hhalf, ← add_div]
      exact this
  · rintro ⟨hm, hlo, hhi⟩
    rw [← hmean, ← hhalf, ← sub_div, div_lt_iff₀ hlam] at hlo
    rw [← hmean, ← hhalf, ← add_div, lt_div_iff₀ hlam] at hhi
    exact ⟨⟨hm, by linarith⟩, ⟨hm, by linarith⟩⟩

end Papers.arxiv_2310_01547
