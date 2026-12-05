module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dietmar Ferger, "Supremal inequalities for
   convex M-estimators with applications to complete and quick convergence", arXiv:2311.17623
   (v1), https://arxiv.org/abs/2311.17623. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2311_17623.AsymptoticTailBounds
public import Papers.arxiv_2311_17623.Basic
public import Papers.arxiv_2311_17623.ConvergenceRates
public import Papers.arxiv_2311_17623.ExponentialBounds
public import Papers.arxiv_2311_17623.LargestMinimizerDuality
public import Papers.arxiv_2311_17623.LargestMinimizerPolynomial
public import Papers.arxiv_2311_17623.PolynomialBounds
public import Papers.arxiv_2311_17623.QuantileBounds
public import Papers.arxiv_2311_17623.ShiftCriterion
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Instances.EReal.Lemmas
import Papers.arxiv_2311_17623.Examples
import Papers.arxiv_2311_17623.PetrovBound
import Papers.arxiv_2311_17623.ReverseMartingale

/-!
# Non-Degenerate Joint-Hypothesis Witnesses Across Sections 2–6

Unconditional, non-degenerate joint-hypothesis witness theorems instantiating Ferger
(`arXiv:2311.17623v1`, Sections 2–6) under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):
* `witness_exponential_and_asymptotic_regime`: Theorem 1 (`(7)`–`(9)`), Cramér–Chernoff
  (`(22)`, `(24)`–`(26)`), complete convergence (`(38)`), Corollaries 1–4, and Remark
  `\label{conj}` (i.i.d. Rademacher, quadratic loss).
* `witness_polynomial_and_petrov_regime`: Theorem 2 (`(58)`–`(60)`), Corollaries 5–7
  (`(65)`–`(68)`), and Proposition 1 (`s = 3`, `x₀ = 1`).
* `witness_largestMinimizer_duals`: largest-minimizer (`m̌_n`) duals across Sections 2, 5, and 6.
* `witness_quantile_uniform_regime`: Section 4 `(34)`–`(35)` and largest-quantile dual on
  `TauCeti.Probability.uniformMeasure (-1) 1` at `α = 1 / 2` (`Q.quantile (1 / 2) = 0`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_17623

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

section Helpers

private abbrev radQ : Measure ℝ := TauCeti.Probability.rademacherMeasure
private abbrev radP : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ radQ
private abbrev coordX : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
private abbrev sqHalfH : ℝ → ℝ → ℝ := fun y t ↦ (1 / 2 : ℝ) * (t - y) ^ 2
private abbrev radA : ℝ → ℝ := fun x ↦ x - 1
private abbrev radB : ℝ → ℝ := fun x ↦ x + 1
private abbrev sqrtSeq : ℕ → ℝ := fun n ↦ Real.sqrt (n + 1)
private abbrev erealId : ℝ → EReal := fun x ↦ (x : EReal)

private lemma iIndepFun_eval_infinitePi_witness (Q : Measure ℝ) [IsProbabilityMeasure Q] :
    (∀ i : ℕ, Measurable (fun ω : ℕ → ℝ ↦ ω i)) ∧
      iIndepFun (fun i (ω : ℕ → ℝ) ↦ ω i) (Measure.infinitePi fun _ ↦ Q) ∧
      (∀ i : ℕ, HasLaw (fun ω : ℕ → ℝ ↦ ω i) Q (Measure.infinitePi fun _ ↦ Q)) :=
  ⟨measurable_pi_apply,
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ Q) (X := fun _ ↦ (id : ℝ → ℝ))
      (fun _ ↦ measurable_id),
    fun i ↦ (measurePreserving_eval_infinitePi (μ := fun _ : ℕ ↦ Q) i).hasLaw⟩

private lemma sqHalf_hasDerivAt_witness (y t : ℝ) :
    HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * (u - y) ^ 2) (t - y) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ (u - y) ^ 2) (2 * (t - y) ^ 1 * 1) t :=
    ((hasDerivAt_id' t).sub_const y).pow 2
  convert h1.const_mul (1 / 2 : ℝ) using 1
  ring

private lemma tendsto_sqrt_nat_div_sqrt_succ :
    Tendsto (fun n : ℕ ↦ Real.sqrt (n : ℝ) / Real.sqrt ((n : ℝ) + 1)) atTop (𝓝 1) := by
  have hdiv : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) =
        fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1) := by
      ext n; have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    rw [heq]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto).comp hdiv
  rw [Real.sqrt_one] at hsqrt
  exact hsqrt.congr fun n ↦ Real.sqrt_div (Nat.cast_nonneg n) ((n : ℝ) + 1)

private lemma rademacherSqHalfSetup :
    IsProbabilityMeasure radQ ∧ IsProbabilityMeasure radP ∧
      (∀ t, Measurable (fun s ↦ sqHalfH s t)) ∧ (∀ s, ConvexOn ℝ univ (sqHalfH s)) ∧
      HasIntegrableOneSidedDerivs radQ sqHalfH ∧ argminSet (criterionFun radQ sqHalfH 0) = {0} ∧
      (∀ i, Measurable (coordX i)) ∧ iIndepFun coordX radP ∧
      (∀ i, HasLaw (coordX i) radQ radP) ∧
      (∀ k ≥ 1, ∀ᵐ ω ∂radP, (argminSet (empiricalCriterion sqHalfH 0 coordX k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion sqHalfH 0 coordX k ω)) ∧
        BddAbove (argminSet (empiricalCriterion sqHalfH 0 coordX k ω))) ∧
      HasBoundedRightDeriv radQ sqHalfH 0 radA radB ∧
      HasBoundedLeftDeriv radQ sqHalfH 0 radA radB ∧
      (Tendsto radA (𝓝[>] 0) (𝓝 (-1)) ∧ Tendsto radA (𝓝[<] 0) (𝓝 (-1)) ∧
        Tendsto radB (𝓝[>] 0) (𝓝 1) ∧ Tendsto radB (𝓝[<] 0) (𝓝 1)) ∧
      HasLinearRightDerivLowerBound (criterionFun radQ sqHalfH 0) 0 1 1 ∧
      HasLinearLeftDerivLowerBound (criterionFun radQ sqHalfH 0) 0 1 1 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ θ : ℝ,
        Integrable (fun s ↦ Real.exp (θ * rightDeriv (sqHalfH s) (0 + x))) radQ ∧
        Integrable (fun s ↦ Real.exp (θ * leftDeriv (sqHalfH s) (0 + x))) radQ) ∧
      (∀ n, 0 < sqrtSeq n) ∧ Tendsto sqrtSeq atTop atTop ∧
      (∀ x : ℝ, Tendsto (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) *
        rightDeriv (criterionFun radQ sqHalfH 0) (0 + x / sqrtSeq n) : ℝ) : EReal))
        atTop (𝓝 (erealId x))) ∧
      (∀ x : ℝ, Tendsto (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) *
        leftDeriv (criterionFun radQ sqHalfH 0) (0 + x / sqrtSeq n) : ℝ) : EReal))
        atTop (𝓝 (erealId x))) ∧
      Tendsto erealId atTop (𝓝 ⊤) ∧ Tendsto erealId atBot (𝓝 ⊥) ∧
      HasLocalRightDerivMoment radQ sqHalfH 0 3 1 ∧
      HasUniformRightDerivMoment radQ sqHalfH 0 3 1 ∧
      HasLocalLeftDerivMoment radQ sqHalfH 0 3 1 ∧
      HasUniformLeftDerivMoment radQ sqHalfH 0 3 1 := by
  have hmeas : ∀ t, Measurable (fun s ↦ sqHalfH s t) := fun t ↦
    measurable_const.mul ((measurable_const.sub measurable_id).pow_const 2)
  have hcvx : ∀ s, ConvexOn ℝ univ (sqHalfH s) := fun s ↦ by
    refine ConvexOn.smul (by norm_num : (0 : ℝ) ≤ 1 / 2)
      ⟨convex_univ, fun t _ u _ c d hc hd hcd ↦ ?_⟩
    simp only [smul_eq_mul]
    have hd_eq : d = 1 - c := by linarith
    have hid : c * t + d * u - s = c * (t - s) + d * (u - s) := by rw [hd_eq]; ring
    have hid2 : c * (t - s) ^ 2 + d * (u - s) ^ 2 - (c * (t - s) + d * (u - s)) ^ 2 =
        c * d * (t - u) ^ 2 := by rw [hd_eq]; ring
    rw [hid]; nlinarith [mul_nonneg hc hd, sq_nonneg (t - u)]
  have hderiv : ∀ s t, rightDeriv (sqHalfH s) t = t - s ∧ leftDeriv (sqHalfH s) t = t - s :=
    fun s t ↦ have hd := sqHalf_hasDerivAt_witness s t
      ⟨(rightDeriv_eq_deriv hd.differentiableAt).trans hd.deriv,
        (leftDeriv_eq_deriv hd.differentiableAt).trans hd.deriv⟩
  have hint : HasIntegrableOneSidedDerivs radQ sqHalfH := fun _ ↦
    ⟨TauCeti.Probability.integrable_rademacherMeasure _,
      TauCeti.Probability.integrable_rademacherMeasure _⟩
  have hint_sub : ∀ t : ℝ, ∫ s, (t - s) ∂radQ = t := fun t ↦ by
    rw [integral_sub (integrable_const t) (TauCeti.Probability.integrable_rademacherMeasure _),
      integral_const, probReal_univ, one_smul,
      TauCeti.Probability.integral_id_rademacherMeasure, sub_zero]
  have hrd_M : ∀ t, rightDeriv (criterionFun radQ sqHalfH 0) t = t := fun t ↦ by
    rw [rightDeriv_criterionFun radQ sqHalfH hmeas hcvx hint 0 t]
    simp_rw [fun s ↦ (hderiv s t).1]; exact hint_sub t
  have hld_M : ∀ t, leftDeriv (criterionFun radQ sqHalfH 0) t = t := fun t ↦ by
    rw [leftDeriv_criterionFun radQ sqHalfH hmeas hcvx hint 0 t]
    simp_rw [fun s ↦ (hderiv s t).2]; exact hint_sub t
  have huniq : argminSet (criterionFun radQ sqHalfH 0) = {0} := by
    ext t
    rw [mem_argminSet_iff_deriv (convexOn_criterionFun radQ sqHalfH hmeas hcvx hint 0) t,
      hld_M t, hrd_M t, mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h0 ↦ h0 ▸ ⟨le_rfl, le_rfl⟩⟩
  obtain ⟨hX, hindep, hlaw⟩ := iIndepFun_eval_infinitePi_witness radQ
  have hemp_all : ∀ k ≥ 1, ∀ᵐ ω ∂radP,
      (argminSet (empiricalCriterion sqHalfH 0 coordX k ω)).Nonempty ∧
      BddBelow (argminSet (empiricalCriterion sqHalfH 0 coordX k ω)) ∧
      BddAbove (argminSet (empiricalCriterion sqHalfH 0 coordX k ω)) := fun k _ ↦
    Eventually.of_forall fun ω ↦ by
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have hsum : ∀ t : ℝ, (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, (t - coordX i ω) =
          t - (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, coordX i ω := fun t ↦ by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub,
          ← mul_assoc, one_div, inv_mul_cancel₀ hk_ne, one_mul]
      have hset : argminSet (empiricalCriterion sqHalfH 0 coordX k ω) =
          {(1 / (k : ℝ)) * ∑ i ∈ Finset.range k, coordX i ω} := by
        ext t
        rw [mem_argminSet_iff_deriv (convexOn_empiricalCriterion sqHalfH 0 coordX hcvx k ω) t,
          leftDeriv_empiricalCriterion sqHalfH 0 coordX hcvx k ω t,
          rightDeriv_empiricalCriterion sqHalfH 0 coordX hcvx k ω t, mem_singleton_iff]
        simp_rw [fun i ↦ (hderiv (coordX i ω) t).1, fun i ↦ (hderiv (coordX i ω) t).2, hsum t]
        exact ⟨fun ⟨h1, h2⟩ ↦ by linarith, fun h0 ↦ ⟨by linarith, by linarith⟩⟩
      rw [hset]; exact ⟨singleton_nonempty _, bddBelow_singleton, bddAbove_singleton⟩
  have hae_pm1 : ∀ᵐ s ∂radQ, s = 1 ∨ s = -1 :=
    TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure Measure.map_id
  have ha_cont : ContinuousAt radA 0 := (continuous_id.sub continuous_const).continuousAt
  have hb_cont : ContinuousAt radB 0 := (continuous_id.add continuous_const).continuousAt
  have hδ_rd : ∀ x : ℝ, Tendsto (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) *
      rightDeriv (criterionFun radQ sqHalfH 0) (0 + x / sqrtSeq n) : ℝ) : EReal))
      atTop (𝓝 (erealId x)) := fun x ↦ (continuous_coe_real_ereal.continuousAt.tendsto).comp <| by
    simpa only [one_mul] using (tendsto_sqrt_nat_div_sqrt_succ.mul_const x).congr fun n ↦ by
      simp only [zero_add, hrd_M, sqrtSeq]; ring
  have hloc_rd : HasLocalRightDerivMoment radQ sqHalfH 0 3 1 :=
    (hasLocalRightDerivMoment_def _ _ _ _ _).mpr
      ⟨zero_lt_one, fun _ _ ↦ TauCeti.Probability.integrable_rademacherMeasure _⟩
  have hloc_ld : HasLocalLeftDerivMoment radQ sqHalfH 0 3 1 :=
    (hasLocalLeftDerivMoment_def _ _ _ _ _).mpr
      ⟨zero_lt_one, fun _ _ ↦ TauCeti.Probability.integrable_rademacherMeasure _⟩
  have hmom_bdd : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∫ y, |x - y| ^ (3 : ℝ) ∂radQ ≤ 8 := fun x hx ↦ by
    rw [mem_Icc] at hx
    rw [TauCeti.Probability.integral_rademacherMeasure, smul_eq_mul, smul_eq_mul]
    have hb : ∀ z : ℝ, |z| ≤ 2 → |z| ^ (3 : ℝ) ≤ 8 := fun z hz ↦
      (Real.rpow_le_rpow (abs_nonneg _) hz (by norm_num)).trans (by norm_num)
    linarith [hb (x - -1) (abs_le.mpr ⟨by linarith, by linarith⟩),
      hb (x - 1) (abs_le.mpr ⟨by linarith, by linarith⟩)]
  exact ⟨inferInstance, inferInstance, hmeas, hcvx, hint, huniq, hX, hindep, hlaw, hemp_all,
    fun x _ ↦ ⟨by dsimp [radA, radB]; linarith, hae_pm1.mono fun s hs ↦ by
      rw [(hderiv s (0 + x)).1, mem_Icc]; dsimp [radA, radB]
      rcases hs with rfl | rfl <;> constructor <;> linarith⟩,
    fun x _ ↦ ⟨by dsimp [radA, radB]; linarith, hae_pm1.mono fun s hs ↦ by
      rw [(hderiv s (0 + x)).2, mem_Icc]; dsimp [radA, radB]
      rcases hs with rfl | rfl <;> constructor <;> linarith⟩,
    ⟨by simpa [radA] using ha_cont.tendsto.mono_left nhdsWithin_le_nhds,
      by simpa [radA] using ha_cont.tendsto.mono_left nhdsWithin_le_nhds,
      by simpa [radB] using hb_cont.tendsto.mono_left nhdsWithin_le_nhds,
      by simpa [radB] using hb_cont.tendsto.mono_left nhdsWithin_le_nhds⟩,
    (hasLinearRightDerivLowerBound_def _ _ _ _).mpr
      ⟨zero_lt_one, zero_lt_one, fun x _ ↦ by rw [zero_add, hrd_M x, one_mul]⟩,
    (hasLinearLeftDerivLowerBound_def _ _ _ _).mpr
      ⟨zero_lt_one, zero_lt_one, fun x _ ↦ by rw [zero_add, hld_M x, one_mul]⟩,
    fun _ _ _ ↦ ⟨TauCeti.Probability.integrable_rademacherMeasure _,
      TauCeti.Probability.integrable_rademacherMeasure _⟩,
    fun n ↦ Real.sqrt_pos.mpr (by positivity),
    Real.tendsto_sqrt_atTop.comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop),
    hδ_rd, fun x ↦ (hδ_rd x).congr fun n ↦ by rw [hld_M, hrd_M],
    EReal.tendsto_coe_nhds_top_iff.mpr tendsto_id, EReal.tendsto_coe_nhds_bot_iff.mpr tendsto_id,
    hloc_rd, (hasUniformRightDerivMoment_def _ _ _ _ _).mpr ⟨hloc_rd, ⟨8, by
      rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [rightDerivMoment_def]
      simp_rw [fun y ↦ (hderiv y (0 + x)).1, zero_add]; exact hmom_bdd x hx⟩⟩,
    hloc_ld, (hasUniformLeftDerivMoment_def _ _ _ _ _).mpr ⟨hloc_ld, ⟨8, by
      rintro _ ⟨x, hx, rfl⟩; dsimp only; rw [leftDerivMoment_def]
      simp_rw [fun y ↦ (hderiv y (0 + x)).2, zero_add]; exact hmom_bdd x hx⟩⟩⟩

end Helpers

/-! ### 1. Exponential and asymptotic regime (`Sections 2 and 5`) -/

/-- Unconditional, non-degenerate joint-hypothesis witness for Sections 2 and 5 on an i.i.d.
Rademacher sequence under quadratic loss `h(y, t) = (1 / 2) (t - y)^2`. -/
theorem witness_exponential_and_asymptotic_regime :
    let Q : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ Q
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let h : ℝ → ℝ → ℝ := fun y t ↦ (1 / 2 : ℝ) * (t - y) ^ 2
    let a : ℝ → ℝ := fun x ↦ x - 1
    let b : ℝ → ℝ := fun x ↦ x + 1
    let a_seq : ℕ → ℝ := fun n ↦ Real.sqrt (n + 1)
    let δ_lim : ℝ → EReal := fun x ↦ (x : EReal)
    let M : ℝ → ℝ := criterionFun Q h 0
    let mHat : ℕ → (ℕ → ℝ) → ℝ := smallestConvexMEstimator h 0 X
    IsProbabilityMeasure Q ∧ IsProbabilityMeasure P ∧
      (∀ t, Measurable (fun s ↦ h s t)) ∧ (∀ s, ConvexOn ℝ univ (h s)) ∧
      HasIntegrableOneSidedDerivs Q h ∧ argminSet M = {0} ∧
      HasBoundedRightDeriv Q h 0 a b ∧
      (Tendsto a (𝓝[>] 0) (𝓝 (-1)) ∧ Tendsto a (𝓝[<] 0) (𝓝 (-1)) ∧
        Tendsto b (𝓝[>] 0) (𝓝 1) ∧ Tendsto b (𝓝[<] 0) (𝓝 1)) ∧
      HasLinearRightDerivLowerBound M 0 1 1 ∧
      (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ θ : ℝ,
        Integrable (fun s ↦ Real.exp (θ * rightDeriv (h s) (0 + x))) Q) ∧
      (∀ n, 0 < a_seq n) ∧ Tendsto a_seq atTop atTop ∧
      (∀ x : ℝ, Tendsto (fun n : ℕ ↦ ((Real.sqrt (n : ℝ) *
        rightDeriv M (0 + x / a_seq n) : ℝ) : EReal)) atTop (𝓝 (δ_lim x))) ∧
      Tendsto δ_lim atTop (𝓝 ⊤) ∧ Tendsto δ_lim atBot (𝓝 ⊥) ∧
      Q {1} ≠ 1 ∧ 0 < 2 * Real.exp (-2 * (2 : ℝ)⁻¹ * 1 * 1) ∧
      (∀ n ≥ 1, ∀ x > 0, P.real {ω | ∃ k ≥ n, x < |mHat k ω - 0|} ≤
        2 * Real.exp (-2 * ((max (b x - a x) (b (-x) - a (-x))) ^ (-2 : ℝ)) * (n : ℝ) *
          (min (rightDeriv M (0 + x)) (-rightDeriv M (0 - x))) ^ 2)) ∧
      (∃ β₁ β₂ : ℝ → ℝ, (∀ x > 0, 0 < β₁ x) ∧ (∀ x > 0, 0 < β₂ x) ∧
        (∀ x > 0, ∀ n ≥ 1, P.real {ω | ∃ k ≥ n, x < mHat k ω - 0} ≤ Real.exp (-β₁ x * (n : ℝ))) ∧
        (∀ x > 0, ∀ n ≥ 1, P.real {ω | ∃ k ≥ n, mHat k ω - 0 < -x} ≤ Real.exp (-β₂ x * (n : ℝ))) ∧
        (∀ x > 0, ∀ n ≥ 1,
          P.real {ω | ∃ k ≥ n, x < |mHat k ω - 0|} ≤ 2 * Real.exp (-min (β₁ x) (β₂ x) * (n : ℝ)))) ∧
      ConvergesCompletely P mHat (fun _ ↦ 0) ∧
      (∀ γ r : ℝ, γ < 1 / 2 → ∀ ε > 0, Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (r - 1)) *
        P.real {ω | ∃ k ≥ n, ε < ((n + 1 : ℝ) ^ γ) * |mHat k ω - 0|}) ∧
      (∀ γ : ℝ, γ < 1 / 2 → ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ ((n + 1 : ℝ) ^ γ) *
        ⨆ k : {k : ℕ // n ≤ k}, |mHat k.1 ω - 0|) atTop (𝓝 0)) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ k ≥ n,
        |mHat k ω - 0| ≤ K * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) * Real.sqrt (Real.log (n + 1))) ∧
      (∀ r > 0, ConvergesRQuickly P r mHat 0) ∧
      (∀ x > 0,
        let Δ : EReal := min (δ_lim x) (-δ_lim (-x))
        limsup (fun n : ℕ ↦ P.real {ω | ∃ k ≥ n, x < a_seq n * |mHat k ω - 0|}) atTop ≤
          if Δ = ⊤ ∨ Δ = ⊥ then 0 else
            2 * Real.exp (-2 * (max ((1 : ℝ) - (-1)) ((1 : ℝ) - (-1))) ^ (-2 : ℝ) *
              Δ.toReal ^ 2)) ∧
      (Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
        P.real {ω | (∃ k ≥ n, x < a_seq n * (mHat k ω - 0)) ∨
          (∀ k ≥ n, a_seq n * (mHat k ω - 0) < -x)}) atTop) atTop (𝓝 0) ∧
      Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
        P.real {ω | (∃ k ≥ n, a_seq n * (mHat k ω - 0) < -x) ∨
          (∀ k ≥ n, x < a_seq n * (mHat k ω - 0))}) atTop) atTop (𝓝 0)) := by
  intro Q P X h a b a_seq δ_lim M mHat
  obtain ⟨hQ_prob, hP_prob, hmeas, hcvx, hint, huniq, hX, hindep, hlaw, hemp_all,
    hbdd_rd, _, ⟨ha_plus, ha_minus, hb_plus, hb_minus⟩, hlb_rd, _, hmgf, ha_pos, ha_top,
    hδ_rd, _, hδ_top, hδ_bot, _, _, _, _⟩ := rademacherSqHalfSetup
  have hemp_below : ∀ k ≥ 1, ∀ᵐ ω ∂P, (argminSet (empiricalCriterion h 0 X k ω)).Nonempty ∧
      BddBelow (argminSet (empiricalCriterion h 0 X k ω)) := fun k hk ↦
    (hemp_all k hk).mono fun _ hω ↦ ⟨hω.1, hω.2.1⟩
  have hm : (0 : ℝ) ∈ argminSet M := huniq ▸ mem_singleton 0
  have hQ_ne : Q {1} ≠ 1 := by
    dsimp only [Q]; rw [TauCeti.Probability.rademacherMeasure_singleton 1]; norm_num
  have hexp_pos : 0 < 2 * Real.exp (-2 * (2 : ℝ)⁻¹ * 1 * 1) := by positivity
  have hcc_sup : ConvergesCompletely P mHat (fun _ ↦ 0) := by
    rw [convergesCompletely_def]
    intro ε hε
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      (convergesCompletely_sup_smallestConvexMEstimator hmeas hcvx hint huniq hX hindep hlaw
        hemp_below hbdd_rd hε)
    exact measureReal_mono fun ω hω ↦ ⟨n, le_rfl, hω⟩
  have hmgf_ex : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∃ θ₀ > 0, ∀ θ ∈ Set.Ioo (-θ₀) θ₀,
      Integrable (fun s ↦ Real.exp (θ * rightDeriv (h s) (0 + x))) Q := fun x hx ↦
    ⟨1, zero_lt_one, fun θ _ ↦ (hmgf x hx θ).1⟩
  exact ⟨hQ_prob, hP_prob, hmeas, hcvx, hint, huniq, hbdd_rd,
    ⟨ha_plus, ha_minus, hb_plus, hb_minus⟩, hlb_rd, fun x hx θ ↦ (hmgf x hx θ).1, ha_pos,
    ha_top, hδ_rd, hδ_top, hδ_bot, hQ_ne, hexp_pos,
    fun _ hn _ hx ↦ sup_abs_smallestConvexMEstimator_sub_tail_bound hmeas hcvx hint hm hX
      hindep hlaw hemp_below hbdd_rd hn hx,
    sup_and_inf_tail_bound_of_mgf hmeas hcvx hint huniq hX hindep hlaw hemp_below
      zero_lt_one hmgf_ex,
    hcc_sup,
    fun _ r hγ _ hε ↦ convergesRCompletely_of_linearRightDerivLowerBound (r := r) hmeas hcvx
      hint hm hX hindep hlaw hemp_below hbdd_rd ha_plus ha_minus hb_plus hb_minus hlb_rd hγ hε,
    fun _ hγ ↦ ae_tendsto_rpow_mul_sup_abs_sub_zero hmeas hcvx hint hm hX hindep hlaw
      hemp_below hbdd_rd ha_plus ha_minus hb_plus hb_minus hlb_rd hγ,
    ae_eventually_sup_abs_le_sqrt_log hmeas hcvx hint hm hX hindep hlaw hemp_below hbdd_rd
      ha_plus ha_minus hb_plus hb_minus hlb_rd,
    fun _ hr ↦ convergesRQuickly_of_unique_argmin hmeas hcvx hint huniq hX hindep hlaw
      hemp_below hbdd_rd hr,
    fun _ hx ↦ by
      have hbd := limsup_sup_abs_tail_bound_of_scaled_rightDeriv hmeas hcvx hint hm hX hindep hlaw
        hemp_below hbdd_rd ha_pos ha_top hδ_rd ha_plus hb_plus ha_minus hb_minus hx
      have hne : max ((1 : ℝ) - (-1)) ((1 : ℝ) - (-1)) ≠ 0 := by norm_num
      refine hbd.trans_eq ?_
      simp only [hne, false_and, or_false, ↓reduceIte]
      rfl,
    tight_sup_and_inf_of_tendsto_atTop hmeas hcvx hint hm hX hindep hlaw hemp_below hbdd_rd
      ha_pos ha_top hδ_rd ha_plus hb_plus ha_minus hb_minus hδ_top hδ_bot⟩

/-! ### 2. Polynomial moments and Petrov strong-law regime (`Section 6`) -/

/-- Unconditional, non-degenerate joint-hypothesis witness for Section 6 (`Theorem 2`,
`Corollaries 5–7`, and `Proposition 1`) on an i.i.d. Rademacher sequence under quadratic loss
with `s = 3` and `x₀ = 1`. -/
theorem witness_polynomial_and_petrov_regime :
    let Q : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ Q
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let h : ℝ → ℝ → ℝ := fun y t ↦ (1 / 2 : ℝ) * (t - y) ^ 2
    let a_seq : ℕ → ℝ := fun n ↦ Real.sqrt (n + 1)
    let δ_lim : ℝ → EReal := fun x ↦ (x : EReal)
    let M : ℝ → ℝ := criterionFun Q h 0
    let mHat : ℕ → (ℕ → ℝ) → ℝ := smallestConvexMEstimator h 0 X
    let K3 : ℝ := (2 : ℝ) ^ (3 : ℝ) * marcinkiewiczZygmundConst 3
    HasLocalRightDerivMoment Q h 0 3 1 ∧ HasUniformRightDerivMoment Q h 0 3 1 ∧
      HasLinearRightDerivLowerBound M 0 1 1 ∧ 0 < supRightDerivMoment Q h 0 3 1 ∧
      (∀ n ≥ 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, P.real {ω | ∃ k ≥ n, x < mHat k ω - 0} ≤
        K3 * rightDerivMoment Q h 0 3 x * ((rightDeriv M (0 + x)) ^ (-(3 : ℝ))) *
          ((n : ℝ) ^ (-(3 : ℝ) / 2))) ∧
      (∀ γ r : ℝ, γ < 1 / 2 → 0 < r → r < (1 / 2 - max γ 0) * 3 → ∀ ε > 0,
        Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (r - 1)) *
          P.real {ω | ∃ k ≥ n, ε < ((n + 1 : ℝ) ^ γ) * |mHat k ω - 0|}) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) (3 / 2), ConvergesRQuickly P r mHat 0) ∧
      (∃ K_s : ℝ, 0 < K_s ∧
        (∀ x > 0, (0 : EReal) < δ_lim x →
          limsup (fun n : ℕ ↦ P.real {ω | ∃ k ≥ n, x < a_seq n * (mHat k ω - 0)}) atTop ≤
            if δ_lim x = ⊤ then 0 else K_s * (δ_lim x).toReal ^ (-(3 : ℝ))) ∧
        (∀ x < 0, (0 : EReal) < -δ_lim x →
          limsup (fun n : ℕ ↦ P.real {ω | ∃ k ≥ n, a_seq n * (mHat k ω - 0) < x}) atTop ≤
            if δ_lim x = ⊥ then 0 else K_s * (-δ_lim x).toReal ^ (-(3 : ℝ))) ∧
        (∀ x > 0, (0 : EReal) < δ_lim x → (0 : EReal) < -δ_lim (-x) →
          limsup (fun n : ℕ ↦ P.real {ω | ∃ k ≥ n, x < a_seq n * |mHat k ω - 0|}) atTop ≤
            if min (δ_lim x) (-δ_lim (-x)) = ⊤ then 0
            else 2 * K_s * (min (δ_lim x) (-δ_lim (-x))).toReal ^ (-(3 : ℝ)))) ∧
      (∀ x > 0, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) - 1) *
        P.real {ω | ∃ k ≥ n, x < |mHat k ω - 0|}) atTop (𝓝 0)) := by
  intro Q P X h a_seq δ_lim M mHat K3
  obtain ⟨_, _, hmeas, hcvx, hint, huniq, hX, hindep, hlaw, hemp_all,
    _, _, _, hlb_rd, _, _, ha_pos, ha_top, hδ_rd, _, _, _,
    hloc_rd, hunif_rd, _, _⟩ := rademacherSqHalfSetup
  have hemp_below : ∀ k ≥ 1, ∀ᵐ ω ∂P, (argminSet (empiricalCriterion h 0 X k ω)).Nonempty ∧
      BddBelow (argminSet (empiricalCriterion h 0 X k ω)) := fun k hk ↦
    (hemp_all k hk).mono fun _ hω ↦ ⟨hω.1, hω.2.1⟩
  have hm : (0 : ℝ) ∈ argminSet M := huniq ▸ mem_singleton 0
  have hsup_pos : 0 < supRightDerivMoment Q h 0 3 1 := by
    have h0_le :=
      rightDerivMoment_le_supRightDerivMoment hunif_rd (by norm_num : (0 : ℝ) ∈ Icc (-1) 1)
    have h0_val : rightDerivMoment Q h 0 3 0 = 1 := by
      rw [rightDerivMoment_def]
      have hrd0 : (fun y : ℝ ↦ |rightDeriv (h y) (0 + 0)| ^ (3 : ℝ)) =
          fun y : ℝ ↦ |0 - y| ^ (3 : ℝ) := funext fun y ↦ by
        have hd := sqHalf_hasDerivAt_witness y 0
        rw [zero_add, (rightDeriv_eq_deriv hd.differentiableAt).trans hd.deriv]
      rw [hrd0]; dsimp only [Q]; rw [TauCeti.Probability.integral_rademacherMeasure]; norm_num
    linarith
  exact ⟨hloc_rd, hunif_rd, hlb_rd, hsup_pos,
    fun _ hn _ hx ↦ sup_smallestConvexMEstimator_sub_poly_bound hmeas hcvx hint huniq hX hindep
      hlaw hemp_below (by norm_num : (2 : ℝ) ≤ 3) hloc_rd hn hx,
    fun _ _ hγ hr₀ hr _ hε ↦ convergesRCompletely_of_uniformMoment hmeas hcvx hint hm hX hindep
      hlaw hemp_below hlb_rd (by norm_num : (2 : ℝ) < 3) hunif_rd hγ hr₀ hr hε,
    fun _ hr ↦ convergesRQuickly_of_localMoment hmeas hcvx hint huniq hX hindep hlaw hemp_below
      (by norm_num : (2 : ℝ) < 3) hloc_rd hr,
    limsup_poly_tail_bounds_of_scaled_rightDeriv hmeas hcvx hint huniq hX hindep hlaw hemp_below
      (by norm_num : (2 : ℝ) ≤ 3) hunif_rd ha_pos ha_top hδ_rd,
    fun _ hx ↦ tendsto_rpow_mul_sup_abs_smallestConvexMEstimator_sub_zero hmeas hcvx hint huniq hX
      hindep hlaw hemp_below (by norm_num : (1 : ℝ) < 3) hloc_rd hx⟩

/-! ### 3. Largest-minimizer (`m̌_n`) duals (`Section 6`) -/

/-- Unconditional, non-degenerate joint-hypothesis witness for the largest-minimizer (`m̌_n`)
duals in `LargestMinimizerDuality` and `LargestMinimizerPolynomial`. -/
theorem witness_largestMinimizer_duals :
    let Q : Measure ℝ := TauCeti.Probability.rademacherMeasure
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ Q
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let h : ℝ → ℝ → ℝ := fun y t ↦ (1 / 2 : ℝ) * (t - y) ^ 2
    let a : ℝ → ℝ := fun x ↦ x - 1
    let b : ℝ → ℝ := fun x ↦ x + 1
    let a_seq : ℕ → ℝ := fun n ↦ Real.sqrt (n + 1)
    let δ_lim : ℝ → EReal := fun x ↦ (x : EReal)
    let M : ℝ → ℝ := criterionFun Q h 0
    let mCheck : ℕ → (ℕ → ℝ) → ℝ := largestConvexMEstimator h 0 X
    let K3 : ℝ := (2 : ℝ) ^ (3 : ℝ) * marcinkiewiczZygmundConst 3
    HasBoundedLeftDeriv Q h 0 a b ∧ HasLinearLeftDerivLowerBound M 0 1 1 ∧
      HasLocalLeftDerivMoment Q h 0 3 1 ∧ HasUniformLeftDerivMoment Q h 0 3 1 ∧
      (∀ n ≥ 1, ∀ x > 0, P.real {ω | ∃ k ≥ n, x < mCheck k ω - 0} ≤
        Real.exp (-2 * (b x - a x) ^ (-2 : ℝ) * (n : ℝ) * (leftDeriv M (0 + x)) ^ 2)) ∧
      (∀ n ≥ 1, ∀ x > 0, P.real {ω | ∃ k ≥ n, mCheck k ω - 0 < -x} ≤
        Real.exp (-2 * (b (-x) - a (-x)) ^ (-2 : ℝ) * (n : ℝ) * (leftDeriv M (0 - x)) ^ 2)) ∧
      (∀ n ≥ 1, ∀ x > 0, P.real {ω | ∃ k ≥ n, x < |mCheck k ω - 0|} ≤
        2 * Real.exp (-2 * ((max (b x - a x) (b (-x) - a (-x))) ^ (-2 : ℝ)) * (n : ℝ) *
          (min (leftDeriv M (0 + x)) (-leftDeriv M (0 - x))) ^ 2)) ∧
      (∃ β : ℝ → ℝ, (∀ x > 0, 0 < β x) ∧ ∀ x > 0, ∀ n ≥ 1,
        P.real {ω | ∃ k ≥ n, x < |mCheck k ω - 0|} ≤ 2 * Real.exp (-β x * (n : ℝ))) ∧
      (∀ ε > 0, Summable fun n : ℕ ↦ P.real {ω | ∃ k ≥ n, ε < |mCheck k ω - 0|}) ∧
      (∀ᵐ ω ∂P, Tendsto (fun n ↦ mCheck n ω) atTop (𝓝 0)) ∧
      (∀ γ r : ℝ, γ < 1 / 2 → ∀ ε > 0, Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (r - 1)) *
        P.real {ω | ∃ k ≥ n, ε < ((n + 1 : ℝ) ^ γ) * |mCheck k ω - 0|}) ∧
      (∃ K : ℝ, 0 < K ∧ ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ k ≥ n,
        |mCheck k ω - 0| ≤ K * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ))) * Real.sqrt (Real.log (n + 1))) ∧
      (∀ r > 0, ConvergesRQuickly P r mCheck 0) ∧
      (∀ x > 0,
        let Δ : EReal := min (δ_lim x) (-δ_lim (-x))
        limsup (fun n : ℕ ↦ P.real {ω | ∃ k ≥ n, x < a_seq n * |mCheck k ω - 0|}) atTop ≤
          if Δ = ⊤ ∨ Δ = ⊥ then 0 else
            2 * Real.exp (-2 * (max ((1 : ℝ) - (-1)) ((1 : ℝ) - (-1))) ^ (-2 : ℝ) *
              Δ.toReal ^ 2)) ∧
      Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
        P.real {ω | ∃ k ≥ n, x < a_seq n * |mCheck k ω - 0|}) atTop) atTop (𝓝 0) ∧
      (∀ n ≥ 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, P.real {ω | ∃ k ≥ n, x < mCheck k ω - 0} ≤
        K3 * leftDerivMoment Q h 0 3 x * ((leftDeriv M (0 + x)) ^ (-(3 : ℝ))) *
          ((n : ℝ) ^ (-(3 : ℝ) / 2))) ∧
      (∀ n ≥ 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, P.real {ω | ∃ k ≥ n, mCheck k ω - 0 < -x} ≤
        K3 * leftDerivMoment Q h 0 3 (-x) * ((-leftDeriv M (0 - x)) ^ (-(3 : ℝ))) *
          ((n : ℝ) ^ (-(3 : ℝ) / 2))) ∧
      (∀ n ≥ 1, ∀ x ∈ Set.Ioc (0 : ℝ) 1, P.real {ω | ∃ k ≥ n, x < |mCheck k ω - 0|} ≤
        (2 : ℝ) ^ ((3 : ℝ) + 1) * marcinkiewiczZygmundConst 3 *
          max (leftDerivMoment Q h 0 3 x) (leftDerivMoment Q h 0 3 (-x)) *
          ((min (leftDeriv M (0 + x)) (-leftDeriv M (0 - x))) ^ (-(3 : ℝ))) *
          ((n : ℝ) ^ (-(3 : ℝ) / 2))) ∧
      (∀ γ r : ℝ, γ < 1 / 2 → 0 < r → r < (1 / 2 - max γ 0) * 3 → ∀ ε > 0,
        Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (r - 1)) *
          P.real {ω | ∃ k ≥ n, ε < ((n + 1 : ℝ) ^ γ) * |mCheck k ω - 0|}) ∧
      (∀ r ∈ Set.Ioo (0 : ℝ) (3 / 2), ConvergesRQuickly P r mCheck 0) ∧
      (∃ K_s : ℝ, 0 < K_s ∧
        (∀ x > 0, (0 : EReal) < δ_lim x →
          limsup (fun n : ℕ ↦ P.real {ω | ∃ k ≥ n, x < a_seq n * (mCheck k ω - 0)}) atTop ≤
            if δ_lim x = ⊤ then 0 else K_s * (δ_lim x).toReal ^ (-(3 : ℝ))) ∧
        (∀ x < 0, (0 : EReal) < -δ_lim x →
          limsup (fun n : ℕ ↦ P.real {ω | ∃ k ≥ n, a_seq n * (mCheck k ω - 0) < x}) atTop ≤
            if δ_lim x = ⊥ then 0 else K_s * (-δ_lim x).toReal ^ (-(3 : ℝ))) ∧
        (∀ x > 0, (0 : EReal) < δ_lim x → (0 : EReal) < -δ_lim (-x) →
          limsup (fun n : ℕ ↦ P.real {ω | ∃ k ≥ n, x < a_seq n * |mCheck k ω - 0|}) atTop ≤
            if min (δ_lim x) (-δ_lim (-x)) = ⊤ then 0
            else 2 * K_s * (min (δ_lim x) (-δ_lim (-x))).toReal ^ (-(3 : ℝ)))) ∧
      (∀ x > 0, Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((3 : ℝ) - 1) *
        P.real {ω | ∃ k ≥ n, x < |mCheck k ω - 0|}) atTop (𝓝 0)) := by
  intro Q P X h a b a_seq δ_lim M mCheck K3
  obtain ⟨_, _, hmeas, hcvx, hint, huniq, hX, hindep, hlaw, hemp_all,
    _, hbdd_ld, ⟨ha_plus, ha_minus, hb_plus, hb_minus⟩, _, hlb_ld, hmgf, ha_pos, ha_top,
    _, hδ_ld, hδ_top, hδ_bot, _, _, hloc_ld, hunif_ld⟩ := rademacherSqHalfSetup
  have hemp_above : ∀ k ≥ 1, ∀ᵐ ω ∂P, (argminSet (empiricalCriterion h 0 X k ω)).Nonempty ∧
      BddAbove (argminSet (empiricalCriterion h 0 X k ω)) := fun k hk ↦
    (hemp_all k hk).mono fun _ hω ↦ ⟨hω.1, hω.2.2⟩
  have hm : (0 : ℝ) ∈ argminSet M := huniq ▸ mem_singleton 0
  have hmgf_ex : ∀ x ∈ Set.Icc (-1 : ℝ) 1, ∃ θ₀ > 0, ∀ θ ∈ Set.Ioo (-θ₀) θ₀,
      Integrable (fun s ↦ Real.exp (θ * leftDeriv (h s) (0 + x))) Q := fun x hx ↦
    ⟨1, zero_lt_one, fun θ _ ↦ (hmgf x hx θ).2⟩
  exact ⟨hbdd_ld, hlb_ld, hloc_ld, hunif_ld,
    fun _ hn _ hx ↦ sup_largestConvexMEstimator_sub_tail_bound hmeas hcvx hint hm hX hindep hlaw
      hemp_above hbdd_ld hn hx,
    fun _ hn _ hx ↦ inf_largestConvexMEstimator_sub_tail_bound hmeas hcvx hint hm hX hindep hlaw
      hemp_above hbdd_ld hn hx,
    fun _ hn _ hx ↦ sup_abs_largestConvexMEstimator_sub_tail_bound hmeas hcvx hint hm hX hindep
      hlaw hemp_above hbdd_ld hn hx,
    sup_abs_largestConvexMEstimator_tail_bound_of_mgf hmeas hcvx hint huniq hX hindep hlaw
      hemp_above zero_lt_one hmgf_ex,
    fun _ hε ↦ convergesCompletely_sup_largestConvexMEstimator hmeas hcvx hint huniq hX hindep hlaw
      hemp_above hbdd_ld hε,
    ae_tendsto_largestConvexMEstimator_of_unique_argmin hmeas hcvx hint huniq hX hindep hlaw
      hemp_above hbdd_ld,
    fun _ r hγ _ hε ↦ convergesRCompletely_largestConvexMEstimator_of_linearLeftDerivLowerBound
      (r := r) hmeas hcvx hint hm hX hindep hlaw hemp_above hbdd_ld ha_plus ha_minus hb_plus
      hb_minus hlb_ld hγ hε,
    ae_eventually_sup_abs_largest_le_sqrt_log hmeas hcvx hint hm hX hindep hlaw hemp_above
      hbdd_ld ha_plus ha_minus hb_plus hb_minus hlb_ld,
    fun _ hr ↦ convergesRQuickly_largestConvexMEstimator_of_unique_argmin hmeas hcvx hint huniq hX
      hindep hlaw hemp_above hbdd_ld hr,
    fun _ hx ↦ by
      have hbd := limsup_sup_abs_largest_tail_bound_of_scaled_leftDeriv hmeas hcvx hint hm hX hindep
        hlaw hemp_above hbdd_ld ha_pos ha_top hδ_ld ha_plus hb_plus ha_minus hb_minus hx
      have hne : max ((1 : ℝ) - (-1)) ((1 : ℝ) - (-1)) ≠ 0 := by norm_num
      refine hbd.trans_eq ?_
      simp only [hne, false_and, or_false, ↓reduceIte]
      rfl,
    tight_sup_abs_largest_of_tendsto_atTop hmeas hcvx hint hm hX hindep hlaw hemp_above hbdd_ld
      ha_pos ha_top hδ_ld ha_plus hb_plus ha_minus hb_minus hδ_top hδ_bot,
    fun _ hn _ hx ↦ sup_largestConvexMEstimator_sub_poly_bound hmeas hcvx hint huniq hX hindep
      hlaw hemp_above (by norm_num) hloc_ld hn hx,
    fun _ hn _ hx ↦ inf_largestConvexMEstimator_sub_poly_bound hmeas hcvx hint huniq hX hindep
      hlaw hemp_above (by norm_num) hloc_ld hn hx,
    fun _ hn _ hx ↦ sup_abs_largestConvexMEstimator_sub_poly_bound hmeas hcvx hint huniq hX hindep
      hlaw hemp_above (by norm_num) hloc_ld hn hx,
    fun _ _ hγ hr₀ hr _ hε ↦ convergesRCompletely_largestConvexMEstimator_of_uniformLeftMoment
      hmeas hcvx hint hm hX hindep hlaw hemp_above hlb_ld (by norm_num) hunif_ld hγ hr₀ hr hε,
    fun _ hr ↦ convergesRQuickly_largestConvexMEstimator_of_localLeftMoment hmeas hcvx hint huniq hX
      hindep hlaw hemp_above (by norm_num) hloc_ld hr,
    limsup_poly_tail_bounds_of_scaled_leftDeriv hmeas hcvx hint huniq hX hindep hlaw hemp_above
      (by norm_num) hunif_ld ha_pos ha_top hδ_ld,
    fun _ hx ↦ tendsto_rpow_mul_sup_abs_largestConvexMEstimator_sub_zero hmeas hcvx hint huniq hX
      hindep hlaw hemp_above (by norm_num) hloc_ld hx⟩

/-! ### 4. Uniform quantile regime (`Section 4`) -/

/-- Unconditional, non-degenerate joint-hypothesis witness for Section 4 (`(34)`–`(35)` and
the largest-quantile dual) on `Q = TauCeti.Probability.uniformMeasure (-1) 1` at `α = 1 / 2`,
where `Q.quantile (1 / 2) = 0` is the unique minimizer. -/
theorem witness_quantile_uniform_regime :
    let Q : Measure ℝ := TauCeti.Probability.uniformMeasure (-1) 1
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ ↦ Q
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let α : ℝ := 1 / 2
    IsProbabilityMeasure Q ∧ IsProbabilityMeasure P ∧
      Q.quantile α = 0 ∧ argminSet (shiftCriterion Q (checkLoss α)) = {0} ∧ Q {0} ≠ 1 ∧
      0 < min (cdf Q (Q.quantile α + 1 / 2) - α) (α - cdf Q (Q.quantile α - 1 / 2)) ∧
      (∀ n ≥ 1, ∀ x > 0,
        0 < min (cdf Q (Q.quantile α + x) - α) (α - cdf Q (Q.quantile α - x)) ∧
        P.real {ω | ∃ k ≥ n,
          x < |((TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (k - 1) :
            Measure ℝ)).quantile α - Q.quantile α|} ≤
          2 * Real.exp (-2 * (n : ℝ) *
            (min (cdf Q (Q.quantile α + x) - α) (α - cdf Q (Q.quantile α - x))) ^ 2)) ∧
      (∀ n ≥ 1, ∀ x > 0,
        P.real {ω | x < |((TauCeti.Probability.empiricalMeasure (fun i ↦ X i ω) (n - 1) :
          Measure ℝ)).quantile α - Q.quantile α|} ≤
          2 * Real.exp (-2 * (n : ℝ) *
            (min (cdf Q (Q.quantile α + x) - α) (α - cdf Q (Q.quantile α - x))) ^ 2)) ∧
      (∀ n ≥ 1, ∀ x > 0,
        0 < min (Function.leftLim ⇑(cdf Q) (Q.quantile α + x) - α)
            (α - Function.leftLim ⇑(cdf Q) (Q.quantile α - x)) ∧
        P.real {ω | ∃ k ≥ n,
          x < |largestConvexMEstimator (fun y t ↦ checkLoss α (t - y)) 0 X k ω -
            Q.quantile α|} ≤
          2 * Real.exp (-2 * (n : ℝ) *
            (min (Function.leftLim ⇑(cdf Q) (Q.quantile α + x) - α)
              (α - Function.leftLim ⇑(cdf Q) (Q.quantile α - x))) ^ 2)) := by
  intro Q P X α
  have hQ_prob : IsProbabilityMeasure Q :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (-1 : ℝ) < 1)
  have hQ_null : NullSingletonClass Q := ⟨fun x ↦ by
    dsimp only [Q]; rw [TauCeti.Probability.uniformMeasure_apply]
    rw [measure_mono_null Set.inter_subset_left (measure_singleton x), mul_zero]⟩
  have hcdf_eq : ∀ t : ℝ, cdf Q t =
      if t ≤ -1 then 0 else if 1 ≤ t then 1 else (t - -1) / (1 - -1) := fun t ↦
    TauCeti.Probability.cdf_uniformMeasure (by norm_num : (-1 : ℝ) < 1) t
  have hq_eq : Q.quantile α = 0 := by
    apply le_antisymm
    · rw [Measure.quantile_le_iff Q (by norm_num) (by norm_num), hcdf_eq]; norm_num [α]
    · by_contra hlt; push Not at hlt
      have hle := Measure.le_cdf_quantile Q (by norm_num : α < 1)
      rw [hcdf_eq] at hle; dsimp only [α] at hle; split_ifs at hle <;> linarith
  have hleftLim : ∀ t : ℝ, Function.leftLim ⇑(cdf Q) t = cdf Q t := fun t ↦ by
    rw [MeasureTheory.Measure.leftLim_cdf Q t, cdf_eq_real, measureReal_congr Iio_ae_eq_Iic]
  have huniq : argminSet (shiftCriterion Q (checkLoss α)) = {0} := by
    ext t
    rw [mem_argminSet_shiftCriterion_checkLoss_iff Q α t, hleftLim t, mem_singleton_iff, hcdf_eq]
    dsimp only [α]
    split_ifs <;> constructor <;> intro h <;> first | linarith | exact ⟨by linarith, by linarith⟩
  have huniq' : argminSet (shiftCriterion Q (checkLoss α)) = {Q.quantile α} := by
    rw [hq_eq, huniq]
  obtain ⟨hX, hindep, hlaw⟩ := iIndepFun_eval_infinitePi_witness Q
  exact ⟨hQ_prob, inferInstance, hq_eq, huniq, by rw [measure_singleton]; exact zero_ne_one,
    by rw [hq_eq, hcdf_eq, hcdf_eq]; dsimp only [α]; norm_num,
    fun _ hn _ hx ↦ sup_abs_empiricalQuantile_sub_tail_bound hX hindep hlaw
      (by norm_num : (0 : ℝ) < α) (by norm_num : α < 1) huniq' hn hx,
    fun _ hn _ hx ↦ abs_empiricalQuantile_sub_tail_bound hX hindep hlaw
      (by norm_num : (0 : ℝ) < α) (by norm_num : α < 1) huniq' hn hx,
    fun _ hn _ hx ↦ sup_abs_largestEmpiricalQuantile_sub_tail_bound hX hindep hlaw
      (by norm_num : (0 : ℝ) < α) (by norm_num : α < 1) huniq' hn hx⟩

end Papers.arxiv_2311_17623
