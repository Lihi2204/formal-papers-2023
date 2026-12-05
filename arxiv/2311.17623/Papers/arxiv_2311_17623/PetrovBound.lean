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

public import Papers.arxiv_2311_17623.Basic
public import Papers.arxiv_2311_17623.ExponentialBounds
public import Papers.arxiv_2311_17623.PolynomialBounds
public import Papers.arxiv_2311_17623.ReverseMartingale

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Independence.Integration

/-!
# Petrov Strong-Law Tail Rate (`Proposition 1`)

This module formalizes the Petrov–Katz strong-law tail rate and Proposition 1 of
Section 6 in Dietmar Ferger, "Supremal inequalities for convex M-estimators with applications to
complete and quick convergence" (`arXiv:2311.17623v1`, lines 912–927) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`); largest-minimizer duals reside in
`LargestMinimizerPolynomial.lean`:

* **Petrov–Katz strong-law tail rate and Proposition 1**:
  `tendsto_rpow_mul_measureReal_exists_cesaroAverage_gt_zero` and
  `tendsto_rpow_mul_sup_abs_smallestConvexMEstimator_sub_zero`: under `s > 1` and local `s`-th
  right-derivative moments, `n^{s - 1} P(sup_{k ≥ n} |m̂_k - m| > x) → 0` as `n → ∞`.

## Main declarations

* `Papers.arxiv_2311_17623.tendsto_rpow_mul_measureReal_exists_cesaroAverage_gt_zero`: Petrov–Katz
  `o(n^{-s+1})` tail rate for Cesàro averages of i.i.d. centered `L^s` random variables (`s > 1`).
* `Papers.arxiv_2311_17623.tendsto_rpow_mul_sup_abs_smallestConvexMEstimator_sub_zero`:
  Proposition 1.

## Source correspondence

* `supremal.tex`, Section 6 (`\label{Thm2}`, lines 912–927).

## Formalization notes

* None in Proposition 1 (Section 6 counterexamples for `(59)` and `(68)` live in
  `ErrataCounterexamples.lean`, and `(65)` lives in `HeavyTailErrata.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_17623

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Petrov–Katz `o(n^{-s+1})` tail rate for Cesàro averages (`Proposition 1` backbone) -/

section PetrovTailRate

private lemma hasLaw_comp_of_measurable_petrov {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω] {P : Measure Ω} {Q : Measure S} {Y : Ω → S} (hY : Measurable Y)
    (hYt : HasLaw Y Q P) {g : S → ℝ} (hg : Measurable g) :
    HasLaw (fun ω ↦ g (Y ω)) (Q.map g) P :=
  ⟨(hg.comp hY).aemeasurable, by
    change P.map (g ∘ Y) = Q.map g; rw [← Measure.map_map hg hY, hYt.map_eq]⟩

private lemma measureReal_mono_ae_petrov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (h : A ≤ᵐ[P] B) :
    P.real A ≤ P.real B :=
  ENNReal.toReal_mono (measure_ne_top P B) (measure_mono_ae h)

private lemma memLp_of_integrable_abs_rpow_petrov {S : Type*} [MeasurableSpace S] {Q : Measure S}
    {f : S → ℝ} (hf : Measurable f) {s : ℝ} (hs : 1 ≤ s)
    (hint : Integrable (fun y ↦ |f y| ^ s) Q) :
    MemLp f (ENNReal.ofReal s) Q := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  refine (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hs0) ENNReal.ofReal_ne_top).mp ?_
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hs0.le] using hint

private lemma integrable_abs_rpow_of_memLp_petrov {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {s : ℝ} (hs : 0 < s) (hf : MemLp f (ENNReal.ofReal s) P) :
    Integrable (fun ω ↦ |f ω| ^ s) P := by
  have h1 := (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hs) ENNReal.ofReal_ne_top).mpr hf
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hs.le] using h1

private lemma abs_integral_rpow_le_petrov {S : Type*} [MeasurableSpace S]
    {Q : Measure S} [IsProbabilityMeasure Q] {f : S → ℝ} (hf : Measurable f)
    {s : ℝ} (hs : 1 ≤ s) (hint : Integrable (fun y ↦ |f y| ^ s) Q) :
    |∫ y, f y ∂Q| ^ s ≤ ∫ y, |f y| ^ s ∂Q := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hint_f : Integrable f Q :=
    ((memLp_of_integrable_abs_rpow_petrov hf hs hint).mono_exponent
      (by simpa using ENNReal.ofReal_le_ofReal hs)).integrable le_rfl
  have hconv : ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ s) := convexOn_rpow hs
  have hjensen := hconv.map_integral_le
    (continuous_id.rpow_const fun _ ↦ Or.inr hs0.le).continuousOn isClosed_Ici
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_f.norm hint
  exact (Real.rpow_le_rpow (abs_nonneg _) abs_integral_le_integral_abs hs0.le).trans hjensen

private lemma integral_abs_sub_integral_rpow_le_petrov {S : Type*} [MeasurableSpace S]
    {Q : Measure S} [IsProbabilityMeasure Q] {f : S → ℝ} (hf : Measurable f)
    {s : ℝ} (hs : 1 ≤ s) (hint : Integrable (fun y ↦ |f y| ^ s) Q) :
    ∫ y, |f y - ∫ z, f z ∂Q| ^ s ∂Q ≤ (2 : ℝ) ^ s * ∫ y, |f y| ^ s ∂Q := by
  set μ : ℝ := ∫ z, f z ∂Q
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hint_lhs : Integrable (fun y ↦ |f y - μ| ^ s) Q :=
    integrable_abs_rpow_of_memLp_petrov hs0
      ((memLp_of_integrable_abs_rpow_petrov hf hs hint).sub (memLp_const μ))
  have hconv : ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ s) := convexOn_rpow hs
  have hpt : ∀ y, |f y - μ| ^ s ≤ (2 : ℝ) ^ (s - 1) * (|f y| ^ s + |μ| ^ s) := by
    intro y
    have htri : |f y - μ| ≤ |f y| + |μ| := abs_sub (f y) μ
    have h1 := hconv.2 (mem_Ici.mpr (abs_nonneg (f y))) (mem_Ici.mpr (abs_nonneg μ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h1
    have hmid : (1 / 2 : ℝ) * |f y| + (1 / 2 : ℝ) * |μ| = (|f y| + |μ|) / 2 := by ring
    rw [hmid, Real.div_rpow (add_nonneg (abs_nonneg _) (abs_nonneg _))
      (by norm_num : (0 : ℝ) ≤ 2)] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s)
    rw [mul_div_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) s).ne'] at hmul
    refine (Real.rpow_le_rpow (abs_nonneg _) htri hs0.le).trans (hmul.trans_eq ?_)
    have hsplit : (2 : ℝ) ^ s = (2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (1 : ℝ) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
    rw [hsplit, Real.rpow_one]; ring
  have h1 := integral_mono hint_lhs ((hint.add (integrable_const (|μ| ^ s))).const_mul _) hpt
  rw [integral_const_mul] at h1
  simp only [Pi.add_apply, integral_add hint (integrable_const _), integral_const, probReal_univ,
    one_smul] at h1
  have hj := abs_integral_rpow_le_petrov hf hs hint
  have h2 : (2 : ℝ) ^ (s - 1) * ((∫ y, |f y| ^ s ∂Q) + |μ| ^ s) ≤
      (2 : ℝ) ^ (s - 1) * (2 * ∫ y, |f y| ^ s ∂Q) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  refine h1.trans (h2.trans_eq ?_)
  have hsplit : (2 : ℝ) ^ s = (2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (1 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [hsplit, Real.rpow_one]; ring

private lemma measureReal_exists_abs_cesaroAverage_gt_le_moment
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) ν P) (hint : Integrable id ν)
    {q : ℝ} (hq : 1 ≤ q) (hmemLp : MemLp id (ENNReal.ofReal q) ν)
    {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    P.real {ω | ∃ k ≥ n, r < |cesaroAverage ξ (k - 1) ω|} ≤
      2 * (r ^ (-q)) * ((n : ℝ) ^ (-q)) * ∫ ω, |∑ i ∈ Finset.range n, ξ i ω| ^ q ∂P := by
  have hunion : {ω | ∃ k ≥ n, r < |cesaroAverage ξ (k - 1) ω|} ⊆
      {ω | ∃ k ≥ n, r < cesaroAverage ξ (k - 1) ω} ∪
        {ω | ∃ k ≥ n, r < cesaroAverage (fun i ω ↦ -ξ i ω) (k - 1) ω} := by
    rintro ω ⟨k, hk, hlt⟩
    rw [lt_abs] at hlt
    rcases hlt with hpos | hneg
    · exact Or.inl ⟨k, hk, hpos⟩
    · refine Or.inr ⟨k, hk, ?_⟩
      have hneg_ca : cesaroAverage (fun i ω ↦ -ξ i ω) (k - 1) ω = -cesaroAverage ξ (k - 1) ω := by
        simp [cesaroAverage_def, Finset.sum_neg_distrib]
      rw [hneg_ca]; exact hneg
  have hpos_b := measureReal_exists_cesaroAverage_gt_le_moment hξ hindep hlaw hint hq hmemLp hn hr
  have hneg_law : ∀ i, HasLaw (fun ω ↦ -ξ i ω) (ν.map Neg.neg) P := fun i ↦
    hasLaw_comp_of_measurable_petrov (hξ i) (hlaw i) measurable_neg
  have hneg_int : Integrable id (ν.map Neg.neg) :=
    (integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable).mpr hint.neg
  have hneg_memLp : MemLp id (ENNReal.ofReal q) (ν.map Neg.neg) :=
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_neg.aemeasurable).mpr hmemLp.neg
  have hneg_b := measureReal_exists_cesaroAverage_gt_le_moment
    (fun i ↦ (hξ i).neg) (hindep.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg))
    hneg_law hneg_int hq hneg_memLp hn hr
  have hneg_b' : P.real {ω | ∃ k ≥ n, r < cesaroAverage (fun i ω ↦ -ξ i ω) (k - 1) ω} ≤
      r ^ (-q) * ((n : ℝ) ^ (-q)) * ∫ ω, |∑ i ∈ Finset.range n, ξ i ω| ^ q ∂P := by
    refine hneg_b.trans_eq ?_
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
    simp [Finset.sum_neg_distrib]
  exact (measureReal_mono hunion).trans ((measureReal_union_le _ _).trans (by linarith))

private def rosenthalEvenConst (m : ℕ) : ℝ :=
  (((2 * m) ^ (2 * m) : ℕ) : ℝ) + 1

private lemma rosenthalEvenConst_pos (m : ℕ) : 0 < rosenthalEvenConst m := by
  unfold rosenthalEvenConst
  positivity

private lemma abs_prod_le_sum_pow_two_mul_petrov {m : ℕ} (hm : 1 ≤ m) (a : Fin (2 * m) → ℝ) :
    |∏ j : Fin (2 * m), a j| ≤ ∑ j : Fin (2 * m), (a j) ^ (2 * m) := by
  have hne : (Finset.univ : Finset (Fin (2 * m))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |a j|) hne
  calc |∏ j : Fin (2 * m), a j|
      = ∏ j : Fin (2 * m), |a j| := Finset.abs_prod _ _
    _ ≤ ∏ _j : Fin (2 * m), |a j₀| :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun j _ ↦ hj₀ j (Finset.mem_univ j))
    _ = |a j₀| ^ (2 * m) := by simp
    _ = (a j₀) ^ (2 * m) := (even_two_mul m).pow_abs _
    _ ≤ ∑ j : Fin (2 * m), (a j) ^ (2 * m) :=
        Finset.single_le_sum (fun j _ ↦ (even_two_mul m).pow_nonneg (a j)) (Finset.mem_univ j₀)

private lemma integrable_pow_of_integrable_pow_two_mul_petrov {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {m c : ℕ}
    (hX1 : Integrable X P) (hX2m : Integrable (fun ω ↦ (X ω) ^ (2 * m)) P)
    (hc : c ≤ 2 * m) :
    Integrable (fun ω ↦ (X ω) ^ c) P := by
  refine (hX2m.add (integrable_const (1 : ℝ))).mono' (hX1.aestronglyMeasurable.pow c)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  simp only [Pi.add_apply]
  by_cases h1 : |X ω| ≤ 1
  · have hle : |X ω| ^ c ≤ 1 := pow_le_one₀ (abs_nonneg _) h1
    have hnn : 0 ≤ (X ω) ^ (2 * m) := (even_two_mul m).pow_nonneg _
    linarith
  · have hgt : 1 ≤ |X ω| := (not_le.mp h1).le
    have hle : |X ω| ^ c ≤ |X ω| ^ (2 * m) := pow_le_pow_right₀ hgt hc
    rw [(even_two_mul m).pow_abs] at hle
    linarith

private lemma sum_integral_abs_pow_le_rosenthal {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {s : Finset ι}
    {m c : ℕ} (hm : 2 ≤ m) (hc2 : 2 ≤ c) (hc2m : c ≤ 2 * m)
    (hint1 : ∀ i ∈ s, Integrable (ξ i) P)
    (hint2m : ∀ i ∈ s, Integrable (fun ω ↦ (ξ i ω) ^ (2 * m)) P) :
    let A : ℝ := ∑ i ∈ s, ∫ ω, (ξ i ω) ^ 2 ∂P
    let B : ℝ := ∑ i ∈ s, ∫ ω, (ξ i ω) ^ (2 * m) ∂P
    let α : ℝ := ((2 * m - c : ℕ) : ℝ) / ((2 * m - 2 : ℕ) : ℝ)
    let β : ℝ := ((c - 2 : ℕ) : ℝ) / ((2 * m - 2 : ℕ) : ℝ)
    ∑ i ∈ s, ∫ ω, |ξ i ω| ^ c ∂P ≤ A ^ α * B ^ β := by
  intro A B α β
  have hden : (0 : ℝ) < ((2 * m - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m - 2)
  have hα : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hden.le
  have hβ : 0 ≤ β := div_nonneg (Nat.cast_nonneg _) hden.le
  have hαβ : α + β = 1 := by
    dsimp only [α, β]
    rw [← add_div, ← Nat.cast_add, show (2 * m - c) + (c - 2) = 2 * m - 2 by omega,
      div_self hden.ne']
  have hint2 : ∀ i ∈ s, Integrable (fun ω ↦ (ξ i ω) ^ 2) P := fun i hi ↦
    integrable_pow_of_integrable_pow_two_mul_petrov (hint1 i hi) (hint2m i hi) (by omega)
  have hintc : ∀ i ∈ s, Integrable (fun ω ↦ |ξ i ω| ^ c) P := fun i hi ↦ by
    have h := (integrable_pow_of_integrable_pow_two_mul_petrov (hint1 i hi) (hint2m i hi) hc2m).abs
    simpa only [abs_pow] using h
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (ξ i ω)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ ↦
    integral_nonneg fun ω ↦ (even_two_mul m).pow_nonneg (ξ i ω)
  by_cases hA0 : A = 0
  · have hzero : ∀ i ∈ s, ∫ ω, |ξ i ω| ^ c ∂P = 0 := fun i hi ↦ by
      have hi2 : ∫ ω, (ξ i ω) ^ 2 ∂P = 0 :=
        le_antisymm
          ((Finset.single_le_sum (fun j _ ↦ integral_nonneg fun ω ↦ sq_nonneg (ξ j ω)) hi).trans
            hA0.le)
          (integral_nonneg fun ω ↦ sq_nonneg (ξ i ω))
      have hae : (fun ω ↦ (ξ i ω) ^ 2) =ᵐ[P] 0 :=
        (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (ξ i ω)) (hint2 i hi)).mp hi2
      have haec : (fun ω ↦ |ξ i ω| ^ c) =ᵐ[P] 0 := by
        filter_upwards [hae] with ω hω
        have hξ0 : ξ i ω = 0 := sq_eq_zero_iff.mp hω
        simp [hξ0, zero_pow (by omega : c ≠ 0)]
      rw [integral_congr_ae haec]
      simp
    rw [Finset.sum_eq_zero hzero]
    positivity
  · by_cases hB0 : B = 0
    · have hzero : ∀ i ∈ s, ∫ ω, |ξ i ω| ^ c ∂P = 0 := fun i hi ↦ by
        have hi2m : ∫ ω, (ξ i ω) ^ (2 * m) ∂P = 0 :=
          le_antisymm
            ((Finset.single_le_sum
              (fun j _ ↦ integral_nonneg fun ω ↦ (even_two_mul m).pow_nonneg (ξ j ω)) hi).trans
              hB0.le)
            (integral_nonneg fun ω ↦ (even_two_mul m).pow_nonneg (ξ i ω))
        have hae : (fun ω ↦ (ξ i ω) ^ (2 * m)) =ᵐ[P] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun ω ↦ (even_two_mul m).pow_nonneg (ξ i ω))
            (hint2m i hi)).mp hi2m
        have haec : (fun ω ↦ |ξ i ω| ^ c) =ᵐ[P] 0 := by
          filter_upwards [hae] with ω hω
          have hξ0 : ξ i ω = 0 := eq_zero_of_pow_eq_zero hω
          simp [hξ0, zero_pow (by omega : c ≠ 0)]
        rw [integral_congr_ae haec]
        simp
      rw [Finset.sum_eq_zero hzero]
      positivity
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
      have hpt : ∀ x : ℝ,
          |x| ^ c ≤ A ^ α * B ^ β * (α * (x ^ 2 / A) + β * (x ^ (2 * m) / B)) := fun x ↦ by
        by_cases hx : x = 0
        · rw [hx, abs_zero, zero_pow (by omega : c ≠ 0)]
          have h1 : 0 ≤ (0 : ℝ) ^ (2 * m) := (even_two_mul m).pow_nonneg 0
          positivity
        · have hx_pos : 0 < |x| := abs_pos.mpr hx
          have ham := Real.geom_mean_le_arith_mean2_weighted hα hβ
            (div_nonneg (sq_nonneg x) hA_pos.le)
            (div_nonneg ((even_two_mul m).pow_nonneg x) hB_pos.le) hαβ
          have hscale : 0 < A ^ α * B ^ β :=
            mul_pos (Real.rpow_pos_of_pos hA_pos α) (Real.rpow_pos_of_pos hB_pos β)
          have hmul := mul_le_mul_of_nonneg_left ham hscale.le
          have hlhs :
              A ^ α * B ^ β * ((x ^ 2 / A) ^ α * (x ^ (2 * m) / B) ^ β) = |x| ^ c := by
            rw [Real.div_rpow (sq_nonneg x) hA_pos.le,
              Real.div_rpow ((even_two_mul m).pow_nonneg x) hB_pos.le]
            have hAα : A ^ α ≠ 0 := (Real.rpow_pos_of_pos hA_pos α).ne'
            have hBβ : B ^ β ≠ 0 := (Real.rpow_pos_of_pos hB_pos β).ne'
            have hcancel :
                A ^ α * B ^ β * (((x ^ 2) ^ α / A ^ α) * ((x ^ (2 * m)) ^ β / B ^ β)) =
                  (x ^ 2) ^ α * (x ^ (2 * m)) ^ β := by
              field_simp [hAα, hBβ]
            rw [hcancel, ← sq_abs x, ← (even_two_mul m).pow_abs x, ← Real.rpow_natCast |x| 2,
              ← Real.rpow_natCast |x| (2 * m), ← Real.rpow_mul hx_pos.le,
              ← Real.rpow_mul hx_pos.le, ← Real.rpow_add hx_pos]
            have hexp : (2 : ℕ) * α + (2 * m : ℕ) * β = (c : ℝ) := by
              dsimp only [α, β]
              have h1 : ((2 * m - c : ℕ) : ℝ) = (2 * m : ℝ) - c := by
                rw [Nat.cast_sub hc2m, Nat.cast_mul, Nat.cast_ofNat]
              have h2 : ((c - 2 : ℕ) : ℝ) = (c : ℝ) - 2 := by
                rw [Nat.cast_sub hc2, Nat.cast_ofNat]
              have h3 : ((2 * m - 2 : ℕ) : ℝ) = (2 * m : ℝ) - 2 := by
                rw [Nat.cast_sub (by omega : 2 ≤ 2 * m), Nat.cast_mul, Nat.cast_ofNat]
              rw [h1, h2, h3]
              push_cast
              have hm1 : (m : ℝ) - 1 ≠ 0 := by
                have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                linarith
              rw [show (2 : ℝ) * m - 2 = 2 * ((m : ℝ) - 1) by ring]
              field_simp [hm1]
              ring
            rw [hexp, Real.rpow_natCast]
          exact hlhs ▸ hmul
      have hterm : ∀ i ∈ s,
          ∫ ω, |ξ i ω| ^ c ∂P ≤
            A ^ α * B ^ β *
              (α * ((∫ ω, (ξ i ω) ^ 2 ∂P) / A) + β * ((∫ ω, (ξ i ω) ^ (2 * m) ∂P) / B)) := by
        intro i hi
        have hrhs_int : Integrable
            (fun ω ↦ A ^ α * B ^ β *
              (α * ((ξ i ω) ^ 2 / A) + β * ((ξ i ω) ^ (2 * m) / B))) P :=
          (((hint2 i hi).div_const A).const_mul α |>.add
            (((hint2m i hi).div_const B).const_mul β)).const_mul (A ^ α * B ^ β)
        calc ∫ ω, |ξ i ω| ^ c ∂P
            ≤ ∫ ω, A ^ α * B ^ β *
                (α * ((ξ i ω) ^ 2 / A) + β * ((ξ i ω) ^ (2 * m) / B)) ∂P :=
              integral_mono (hintc i hi) hrhs_int (fun ω ↦ hpt (ξ i ω))
          _ = A ^ α * B ^ β *
                (α * ((∫ ω, (ξ i ω) ^ 2 ∂P) / A) +
                  β * ((∫ ω, (ξ i ω) ^ (2 * m) ∂P) / B)) := by
              rw [integral_const_mul, integral_add (((hint2 i hi).div_const A).const_mul α)
                (((hint2m i hi).div_const B).const_mul β),
                integral_const_mul, integral_const_mul, integral_div, integral_div]
      calc ∑ i ∈ s, ∫ ω, |ξ i ω| ^ c ∂P
          ≤ ∑ i ∈ s, A ^ α * B ^ β *
              (α * ((∫ ω, (ξ i ω) ^ 2 ∂P) / A) +
                β * ((∫ ω, (ξ i ω) ^ (2 * m) ∂P) / B)) :=
            Finset.sum_le_sum hterm
        _ = A ^ α * B ^ β *
              (α * ((∑ i ∈ s, ∫ ω, (ξ i ω) ^ 2 ∂P) / A) +
                β * ((∑ i ∈ s, ∫ ω, (ξ i ω) ^ (2 * m) ∂P) / B)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
              ← Finset.sum_div, ← Finset.sum_div]
        _ = A ^ α * B ^ β * (α * (A / A) + β * (B / B)) := rfl
        _ = A ^ α * B ^ β := by rw [div_self hA_pos.ne', div_self hB_pos.ne', mul_one, mul_one,
            hαβ, mul_one]

private lemma prod_sum_integral_abs_pow_le_rosenthal {ι κ Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ} {s : Finset ι}
    {m : ℕ} (hm : 1 ≤ m) {K : Finset κ} {mult : κ → ℕ}
    (hint1 : ∀ i ∈ s, Integrable (ξ i) P)
    (hint2m : ∀ i ∈ s, Integrable (fun ω ↦ (ξ i ω) ^ (2 * m)) P)
    (hsum_mult : ∑ r ∈ K, mult r = 2 * m)
    (hge2 : ∀ r ∈ K, 2 ≤ mult r)
    (hle2m : ∀ r ∈ K, mult r ≤ 2 * m)
    (hK_pos : 1 ≤ K.card) (hK_le : K.card ≤ m) :
    ∏ r ∈ K, ∑ i ∈ s, ∫ ω, |ξ i ω| ^ mult r ∂P ≤
      (∑ i ∈ s, ∫ ω, (ξ i ω) ^ 2 ∂P) ^ m + ∑ i ∈ s, ∫ ω, (ξ i ω) ^ (2 * m) ∂P := by
  set A : ℝ := ∑ i ∈ s, ∫ ω, (ξ i ω) ^ 2 ∂P
  set B : ℝ := ∑ i ∈ s, ∫ ω, (ξ i ω) ^ (2 * m) ∂P
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (ξ i ω)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ ↦
    integral_nonneg fun ω ↦ (even_two_mul m).pow_nonneg (ξ i ω)
  by_cases hm1 : m = 1
  · subst hm1
    have hK1 : K.card = 1 := by omega
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hK1
    have hmult2 : mult r₀ = 2 := by
      rw [hr₀, Finset.sum_singleton] at hsum_mult
      exact hsum_mult
    rw [hr₀, Finset.prod_singleton, hmult2]
    have hsq : ∑ i ∈ s, ∫ ω, |ξ i ω| ^ 2 ∂P = A := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp_rw [sq_abs]
    rw [hsq, pow_one]
    linarith
  · have hm2 : 2 ≤ m := by omega
    let α : κ → ℝ := fun r ↦ ((2 * m - mult r : ℕ) : ℝ) / ((2 * m - 2 : ℕ) : ℝ)
    let β : κ → ℝ := fun r ↦ ((mult r - 2 : ℕ) : ℝ) / ((2 * m - 2 : ℕ) : ℝ)
    have hbound_r : ∀ r ∈ K, ∑ i ∈ s, ∫ ω, |ξ i ω| ^ mult r ∂P ≤ A ^ α r * B ^ β r :=
      fun r hr ↦ sum_integral_abs_pow_le_rosenthal hm2 (hge2 r hr) (hle2m r hr) hint1 hint2m
    have hprod_le :
        ∏ r ∈ K, ∑ i ∈ s, ∫ ω, |ξ i ω| ^ mult r ∂P ≤ ∏ r ∈ K, (A ^ α r * B ^ β r) :=
      Finset.prod_le_prod₀
        (fun r _ ↦ Finset.sum_nonneg fun i _ ↦
          integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) _)
        hbound_r
    have hden : ((2 * m - 2 : ℕ) : ℝ) = 2 * ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * m), Nat.cast_sub (by omega : 1 ≤ m)]
      push_cast; ring
    have hm1_ne : ((m - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : m - 1 ≠ 0)
    have hsum_α : ∑ r ∈ K, α r = (m : ℝ) * (((K.card - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
      have hsub : ∀ r ∈ K, ((2 * m - mult r : ℕ) : ℝ) = (2 * m : ℝ) - (mult r : ℝ) :=
        fun r hr ↦ by rw [Nat.cast_sub (hle2m r hr), Nat.cast_mul, Nat.cast_ofNat]
      have hKsub : ((K.card - 1 : ℕ) : ℝ) = (K.card : ℝ) - 1 := by
        rw [Nat.cast_sub hK_pos, Nat.cast_one]
      calc ∑ r ∈ K, α r
          = (∑ r ∈ K, ((2 * m - mult r : ℕ) : ℝ)) / ((2 * m - 2 : ℕ) : ℝ) := by
            simp only [α, Finset.sum_div]
        _ = (∑ r ∈ K, ((2 * m : ℝ) - (mult r : ℝ))) / (2 * ((m - 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_congr rfl hsub, hden]
        _ = ((K.card : ℝ) * (2 * m : ℝ) - (2 * m : ℝ)) / (2 * ((m - 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum,
              hsum_mult, Nat.cast_mul, Nat.cast_ofNat]
        _ = (m : ℝ) * (((K.card - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
            rw [hKsub]
            field_simp [hm1_ne]
    have hsum_β : ∑ r ∈ K, β r = ((m - K.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by
      have hsub : ∀ r ∈ K, ((mult r - 2 : ℕ) : ℝ) = (mult r : ℝ) - 2 :=
        fun r hr ↦ by rw [Nat.cast_sub (hge2 r hr), Nat.cast_ofNat]
      have hmsub : ((m - K.card : ℕ) : ℝ) = (m : ℝ) - (K.card : ℝ) := by
        rw [Nat.cast_sub hK_le]
      calc ∑ r ∈ K, β r
          = (∑ r ∈ K, ((mult r - 2 : ℕ) : ℝ)) / ((2 * m - 2 : ℕ) : ℝ) := by
            simp only [β, Finset.sum_div]
        _ = (∑ r ∈ K, ((mult r : ℝ) - 2)) / (2 * ((m - 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_congr rfl hsub, hden]
        _ = ((2 * m : ℝ) - (K.card : ℝ) * 2) / (2 * ((m - 1 : ℕ) : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Nat.cast_sum,
              hsum_mult, Nat.cast_mul, Nat.cast_ofNat]
        _ = ((m - K.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by
            rw [hmsub]
            field_simp [hm1_ne]
    let θ : ℝ := ((K.card - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)
    let η : ℝ := ((m - K.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)
    have hθ_nn : 0 ≤ θ := by positivity
    have hη_nn : 0 ≤ η := by positivity
    have hθη : θ + η = 1 := by
      dsimp only [θ, η]
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
      rw [← add_div, ← Nat.cast_add, show (K.card - 1) + (m - K.card) = m - 1 by omega,
        div_self hm1_pos.ne']
    have hprod_AB : ∏ r ∈ K, (A ^ α r * B ^ β r) ≤ (A ^ m) ^ θ * B ^ η := by
      rw [Finset.prod_mul_distrib]
      have hA_part : ∏ r ∈ K, A ^ α r ≤ (A ^ m) ^ θ := by
        by_cases hA0 : A = 0
        · rw [hA0]
          by_cases hK1 : K.card = 1
          · have hθ0 : θ = 0 := by simp [θ, hK1]
            have hle1 : ∀ r ∈ K, (0 : ℝ) ^ α r ≤ 1 := fun r _ ↦ by
              by_cases h0 : α r = 0
              · simp [h0]
              · rw [Real.zero_rpow h0]; exact zero_le_one
            calc ∏ r ∈ K, (0 : ℝ) ^ α r ≤ ∏ _r ∈ K, (1 : ℝ) :=
                  Finset.prod_le_prod₀ (fun r _ ↦ Real.rpow_nonneg le_rfl _) hle1
              _ = 1 := by simp
              _ = ((0 : ℝ) ^ m) ^ θ := by rw [hθ0, Real.rpow_zero]
          · have hne0 : ∃ r ∈ K, α r ≠ 0 := by
              by_contra hall
              push Not at hall
              have hs0 : ∑ r ∈ K, α r = 0 := Finset.sum_eq_zero hall
              rw [hsum_α] at hs0
              have h1 : (0 : ℝ) < ((K.card - 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : 0 < K.card - 1)
              have h2 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : 0 < m - 1)
              have hpos : 0 < (m : ℝ) * (((K.card - 1 : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
                positivity
              linarith
            obtain ⟨r₀, hr₀K, hr₀ne⟩ := hne0
            rw [Finset.prod_eq_zero hr₀K (Real.zero_rpow hr₀ne)]
            exact Real.rpow_nonneg (pow_nonneg le_rfl m) θ
        · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
          rw [← Real.rpow_sum_of_pos hA_pos, hsum_α, ← Real.rpow_natCast A m,
            ← Real.rpow_mul hA_pos.le]
      have hB_part : ∏ r ∈ K, B ^ β r ≤ B ^ η := by
        by_cases hB0 : B = 0
        · rw [hB0]
          by_cases hKm : K.card = m
          · have hη0 : η = 0 := by simp [η, hKm]
            have hle1 : ∀ r ∈ K, (0 : ℝ) ^ β r ≤ 1 := fun r _ ↦ by
              by_cases h0 : β r = 0
              · simp [h0]
              · rw [Real.zero_rpow h0]; exact zero_le_one
            calc ∏ r ∈ K, (0 : ℝ) ^ β r ≤ ∏ _r ∈ K, (1 : ℝ) :=
                  Finset.prod_le_prod₀ (fun r _ ↦ Real.rpow_nonneg le_rfl _) hle1
              _ = 1 := by simp
              _ = (0 : ℝ) ^ η := by rw [hη0, Real.rpow_zero]
          · have hne0 : ∃ r ∈ K, β r ≠ 0 := by
              by_contra hall
              push Not at hall
              have hs0 : ∑ r ∈ K, β r = 0 := Finset.sum_eq_zero hall
              rw [hsum_β] at hs0
              have h1 : (0 : ℝ) < ((m - K.card : ℕ) : ℝ) := by
                exact_mod_cast (by omega : 0 < m - K.card)
              have h2 : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : 0 < m - 1)
              have hpos : 0 < ((m - K.card : ℕ) : ℝ) / ((m - 1 : ℕ) : ℝ) := by positivity
              linarith
            obtain ⟨r₀, hr₀K, hr₀ne⟩ := hne0
            rw [Finset.prod_eq_zero hr₀K (Real.zero_rpow hr₀ne)]
            exact Real.rpow_nonneg le_rfl η
        · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
          rw [← Real.rpow_sum_of_pos hB_pos, hsum_β]
      exact mul_le_mul hA_part hB_part
        (Finset.prod_nonneg fun r _ ↦ Real.rpow_nonneg hB_nn _)
        (Real.rpow_nonneg (pow_nonneg hA_nn m) θ)
    have ham := Real.geom_mean_le_arith_mean2_weighted hθ_nn hη_nn
      (pow_nonneg hA_nn m) hB_nn hθη
    have hθ_le : θ ≤ 1 := by linarith
    have hη_le : η ≤ 1 := by linarith
    calc ∏ r ∈ K, ∑ i ∈ s, ∫ ω, |ξ i ω| ^ mult r ∂P
        ≤ ∏ r ∈ K, (A ^ α r * B ^ β r) := hprod_le
      _ ≤ (A ^ m) ^ θ * B ^ η := hprod_AB
      _ ≤ θ * A ^ m + η * B := ham
      _ ≤ 1 * A ^ m + 1 * B := by gcongr
      _ = A ^ m + B := by ring

private lemma sum_prod_le_prod_sum_of_injOn {α β κ : Type*} [Fintype κ] [Fintype β]
    {S : Finset α} (e : α → κ → β) (he : Set.InjOn e S)
    (w : κ → β → ℝ) (hw : ∀ r b, 0 ≤ w r b) :
    ∑ a ∈ S, ∏ r : κ, w r (e a r) ≤ ∏ r : κ, ∑ b : β, w r b := by
  classical
  calc ∑ a ∈ S, ∏ r : κ, w r (e a r)
      = ∑ g ∈ S.image e, ∏ r : κ, w r (g r) :=
        (Finset.sum_image (f := fun g ↦ ∏ r : κ, w r (g r)) (fun x hx y hy h ↦ he hx hy h)).symm
    _ ≤ ∑ g : κ → β, ∏ r : κ, w r (g r) :=
        Finset.sum_le_univ_sum_of_nonneg fun g ↦ Finset.prod_nonneg fun r _ ↦ hw r (g r)
    _ = ∏ r : κ, ∑ b : β, w r b := (Fintype.prod_sum w).symm

private lemma integral_sum_pow_two_mul_le {ι Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ι → Ω → ℝ}
    (hindep : iIndepFun ξ P) {m : ℕ} (hm : 1 ≤ m) (s : Finset ι)
    (hint1 : ∀ i ∈ s, Integrable (ξ i) P)
    (hint2m : ∀ i ∈ s, Integrable (fun ω ↦ (ξ i ω) ^ (2 * m)) P)
    (hmean : ∀ i ∈ s, ∫ ω, ξ i ω ∂P = 0) :
    ∫ ω, (∑ i ∈ s, ξ i ω) ^ (2 * m) ∂P ≤
      rosenthalEvenConst m *
        ((∑ i ∈ s, ∫ ω, (ξ i ω) ^ 2 ∂P) ^ m + ∑ i ∈ s, ∫ ω, (ξ i ω) ^ (2 * m) ∂P) := by
  classical
  set A : ℝ := ∑ i ∈ s, ∫ ω, (ξ i ω) ^ 2 ∂P
  set B : ℝ := ∑ i ∈ s, ∫ ω, (ξ i ω) ^ (2 * m) ∂P
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ integral_nonneg fun ω ↦ sq_nonneg (ξ i ω)
  have hB_nn : 0 ≤ B := Finset.sum_nonneg fun i _ ↦
    integral_nonneg fun ω ↦ (even_two_mul m).pow_nonneg (ξ i ω)
  have hexpand : ∀ ω, (∑ i ∈ s, ξ i ω) ^ (2 * m) =
      ∑ f : Fin (2 * m) → s, ∏ j : Fin (2 * m), ξ (f j).1 ω := fun ω ↦ by
    have hsum : ∑ i ∈ s, ξ i ω = ∑ i : s, ξ i.1 ω := (Finset.sum_coe_sort s (fun i ↦ ξ i ω)).symm
    rw [hsum, Fintype.sum_pow]
  have hint_prod : ∀ f : Fin (2 * m) → s,
      Integrable (fun ω ↦ ∏ j : Fin (2 * m), ξ (f j).1 ω) P := fun f ↦ by
    have hdom : Integrable (fun ω ↦ ∑ j : Fin (2 * m), (ξ (f j).1 ω) ^ (2 * m)) P :=
      integrable_finsetSum Finset.univ fun j _ ↦ hint2m (f j).1 (f j).2
    refine hdom.mono' (Finset.aestronglyMeasurable_fun_prod Finset.univ
      fun j _ ↦ (hint1 (f j).1 (f j).2).aestronglyMeasurable) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact abs_prod_le_sum_pow_two_mul_petrov hm (fun j ↦ ξ (f j).1 ω)
  simp_rw [hexpand]
  rw [integral_finsetSum Finset.univ fun f _ ↦ hint_prod f]
  let kerMap : (Fin (2 * m) → s) → (Fin (2 * m) → Fin (2 * m)) := fun f j ↦
    (Finset.univ.filter (fun k : Fin (2 * m) ↦ f k = f j)).min' ⟨j, by simp⟩
  have hker_eq : ∀ (f : Fin (2 * m) → s) (j : Fin (2 * m)), f (kerMap f j) = f j := fun f j ↦ by
    have hmem := Finset.min'_mem (Finset.univ.filter (fun k : Fin (2 * m) ↦ f k = f j))
      ⟨j, by simp⟩
    exact (Finset.mem_filter.mp hmem).2
  have hker_iff : ∀ (f : Fin (2 * m) → s) (j₁ j₂ : Fin (2 * m)),
      kerMap f j₁ = kerMap f j₂ ↔ f j₁ = f j₂ := fun f j₁ j₂ ↦ by
    constructor
    · intro h
      rw [← hker_eq f j₁, h, hker_eq f j₂]
    · intro h
      dsimp only [kerMap]
      congr 1
      ext k
      simp [h]
  have hker_idem : ∀ (f : Fin (2 * m) → s) (j : Fin (2 * m)),
      kerMap f (kerMap f j) = kerMap f j := fun f j ↦
    (hker_iff f (kerMap f j) j).mpr (hker_eq f j)
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := kerMap) (t := (Finset.univ : Finset (Fin (2 * m) → Fin (2 * m))))
    (fun _ _ ↦ Finset.mem_univ _)]
  have hfiber_bound : ∀ π : Fin (2 * m) → Fin (2 * m),
      ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * m) → s ↦ kerMap f = π),
        ∫ ω, ∏ j : Fin (2 * m), ξ (f j).1 ω ∂P ≤ A ^ m + B := by
    intro π
    let K : Finset (Fin (2 * m)) := Finset.univ.image π
    let mult : Fin (2 * m) → ℕ := fun r ↦ (Finset.univ.filter (fun j : Fin (2 * m) ↦ π j = r)).card
    have hsum_mult : ∑ r ∈ K, mult r = 2 * m := by
      have h := Finset.card_eq_sum_card_fiberwise
        (f := π) (s := Finset.univ) (t := K)
        (fun j _ ↦ Finset.mem_image_of_mem π (Finset.mem_univ j))
      simpa [mult] using h.symm
    have hfactor : ∀ f : Fin (2 * m) → s, kerMap f = π →
        ∫ ω, ∏ j : Fin (2 * m), ξ (f j).1 ω ∂P =
          ∏ r : K, ∫ ω, (ξ (f r.1).1 ω) ^ mult r.1 ∂P := by
      intro f hfπ
      have hprod_eq : ∀ ω, ∏ j : Fin (2 * m), ξ (f j).1 ω =
          ∏ r : K, (ξ (f r.1).1 ω) ^ mult r.1 := fun ω ↦ by
        rw [← Finset.prod_fiberwise_of_maps_to (g := π) (t := K)
          (fun j _ ↦ Finset.mem_image_of_mem π (Finset.mem_univ j)),
          ← Finset.prod_coe_sort K]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        have hconst : ∀ j ∈ Finset.univ.filter (fun j : Fin (2 * m) ↦ π j = r.1),
            ξ (f j).1 ω = ξ (f r.1).1 ω := fun j hj ↦ by
          have hπj : π j = r.1 := (Finset.mem_filter.mp hj).2
          have hfj : f j = f r.1 := by
            rw [← hker_eq f j, hfπ, hπj]
          rw [hfj]
        rw [Finset.prod_congr rfl hconst, Finset.prod_const]
      simp_rw [hprod_eq]
      have hinj : Function.Injective (fun r : K ↦ (f r.1).1) := by
        intro r₁ r₂ hfeq
        have hsub : f r₁.1 = f r₂.1 := Subtype.ext hfeq
        obtain ⟨a₁, _, ha₁⟩ := Finset.mem_image.mp r₁.2
        obtain ⟨a₂, _, ha₂⟩ := Finset.mem_image.mp r₂.2
        have hr₁ : kerMap f r₁.1 = r₁.1 := by rw [← ha₁, ← hfπ, hker_idem]
        have hr₂ : kerMap f r₂.1 = r₂.1 := by rw [← ha₂, ← hfπ, hker_idem]
        exact Subtype.ext (by rw [← hr₁, ← hr₂, (hker_iff f r₁.1 r₂.1).mpr hsub])
      have hindepK : iIndepFun (fun r : K ↦ ξ (f r.1).1) P := hindep.precomp hinj
      exact hindepK.integral_fun_prod_comp
        (fun r ↦ (hint1 (f r.1).1 (f r.1).2).aestronglyMeasurable.aemeasurable)
        (fun r ↦ (continuous_pow (mult r.1)).aestronglyMeasurable)
    by_cases hsing : ∃ r ∈ K, mult r = 1
    · obtain ⟨r₀, hr₀K, hr₀1⟩ := hsing
      have hzero : ∀ f ∈ Finset.univ.filter (fun f : Fin (2 * m) → s ↦ kerMap f = π),
          ∫ ω, ∏ j : Fin (2 * m), ξ (f j).1 ω ∂P = 0 := fun f hf ↦ by
        rw [hfactor f (Finset.mem_filter.mp hf).2]
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨r₀, hr₀K⟩ : K)) ?_
        simp [hr₀1, hmean (f r₀).1 (f r₀).2]
      rw [Finset.sum_eq_zero hzero]
      positivity
    · have hge2 : ∀ r ∈ K, 2 ≤ mult r := fun r hr ↦ by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hr
        have hpos : 0 < mult r := Finset.card_pos.mpr ⟨j, by simp [hj]⟩
        have hne1 : mult r ≠ 1 := fun h1 ↦ hsing ⟨r, hr, h1⟩
        omega
      have hle2m : ∀ r ∈ K, mult r ≤ 2 * m := fun r _ ↦
        (Finset.card_filter_le _ _).trans (by simp)
      have hK_pos : 1 ≤ K.card := by
        have hne : K.Nonempty := ⟨π ⟨0, by omega⟩, Finset.mem_image_of_mem π (Finset.mem_univ _)⟩
        exact Finset.card_pos.mpr hne
      have hK_le : K.card ≤ m := by
        have h2 : 2 * K.card ≤ ∑ r ∈ K, mult r := by
          calc 2 * K.card = ∑ _r ∈ K, 2 := by simp [mul_comm]
            _ ≤ ∑ r ∈ K, mult r := Finset.sum_le_sum hge2
        omega
      set Sπ := Finset.univ.filter (fun f : Fin (2 * m) → s ↦ kerMap f = π)
      have hstep1 :
          ∑ f ∈ Sπ, ∫ ω, ∏ j : Fin (2 * m), ξ (f j).1 ω ∂P ≤
            ∑ f ∈ Sπ, ∏ r : K, ∫ ω, |ξ (f r.1).1 ω| ^ mult r.1 ∂P := by
        refine Finset.sum_le_sum fun f hf ↦ ?_
        rw [hfactor f (Finset.mem_filter.mp hf).2]
        calc ∏ r : K, ∫ ω, (ξ (f r.1).1 ω) ^ mult r.1 ∂P
            ≤ |∏ r : K, ∫ ω, (ξ (f r.1).1 ω) ^ mult r.1 ∂P| := le_abs_self _
          _ = ∏ r : K, |∫ ω, (ξ (f r.1).1 ω) ^ mult r.1 ∂P| := Finset.abs_prod _ _
          _ ≤ ∏ r : K, ∫ ω, |ξ (f r.1).1 ω| ^ mult r.1 ∂P := by
              refine Finset.prod_le_prod₀ (fun r _ ↦ abs_nonneg _) fun r _ ↦ ?_
              simpa only [Real.norm_eq_abs, abs_pow] using
                norm_integral_le_integral_norm (fun ω ↦ (ξ (f r.1).1 ω) ^ mult r.1)
      let restrict : (Fin (2 * m) → s) → (K → s) := fun f r ↦ f r.1
      have hrestrict_inj : Set.InjOn restrict Sπ := by
        intro f₁ hf₁ f₂ hf₂ hEq
        have hπ₁ : kerMap f₁ = π := (Finset.mem_filter.mp hf₁).2
        have hπ₂ : kerMap f₂ = π := (Finset.mem_filter.mp hf₂).2
        ext j
        have hmem : π j ∈ K := Finset.mem_image_of_mem π (Finset.mem_univ j)
        have h1 : f₁ j = f₁ (π j) := by rw [← hπ₁, hker_eq f₁ j]
        have h2 : f₂ j = f₂ (π j) := by rw [← hπ₂, hker_eq f₂ j]
        have h3 : f₁ (π j) = f₂ (π j) := congrFun hEq ⟨π j, hmem⟩
        exact congrArg Subtype.val (by rw [h1, h3, ← h2])
      have hstep2 :
          ∑ f ∈ Sπ, ∏ r : K, ∫ ω, |ξ (f r.1).1 ω| ^ mult r.1 ∂P ≤
            ∏ r ∈ K, ∑ i ∈ s, ∫ ω, |ξ i ω| ^ mult r ∂P := by
        have hle := sum_prod_le_prod_sum_of_injOn restrict hrestrict_inj
          (fun (r : K) (i : s) ↦ ∫ ω, |ξ i.1 ω| ^ mult r.1 ∂P)
          (fun _ _ ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) _)
        refine hle.trans_eq ?_
        calc ∏ r : K, ∑ i : s, ∫ ω, |ξ i.1 ω| ^ mult r.1 ∂P
            = ∏ r : K, ∑ i ∈ s, ∫ ω, |ξ i ω| ^ mult r.1 ∂P :=
              Finset.prod_congr rfl fun r _ ↦
                Finset.sum_coe_sort s (fun i ↦ ∫ ω, |ξ i ω| ^ mult r.1 ∂P)
          _ = ∏ r ∈ K, ∑ i ∈ s, ∫ ω, |ξ i ω| ^ mult r ∂P :=
              Finset.prod_coe_sort K (fun r ↦ ∑ i ∈ s, ∫ ω, |ξ i ω| ^ mult r ∂P)
      have hstep3 : ∏ r ∈ K, ∑ i ∈ s, ∫ ω, |ξ i ω| ^ mult r ∂P ≤ A ^ m + B :=
        prod_sum_integral_abs_pow_le_rosenthal hm hint1 hint2m hsum_mult hge2 hle2m hK_pos hK_le
      exact hstep1.trans (hstep2.trans hstep3)
  calc ∑ π : Fin (2 * m) → Fin (2 * m),
        ∑ f ∈ Finset.univ.filter (fun f : Fin (2 * m) → s ↦ kerMap f = π),
          ∫ ω, ∏ j : Fin (2 * m), ξ (f j).1 ω ∂P
      ≤ ∑ _π : Fin (2 * m) → Fin (2 * m), (A ^ m + B) :=
        Finset.sum_le_sum fun π _ ↦ hfiber_bound π
    _ = (((2 * m) ^ (2 * m) : ℕ) : ℝ) * (A ^ m + B) := by
        simp [Fintype.card_pi]; ring
    _ ≤ rosenthalEvenConst m * (A ^ m + B) := by
        unfold rosenthalEvenConst
        have hnn : 0 ≤ A ^ m + B := add_nonneg (pow_nonneg hA_nn m) hB_nn
        nlinarith

private lemma integral_abs_sum_rpow_le_rosenthal_two_term
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hindep : iIndepFun ξ P)
    (hident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P)
    (hmean : ∀ i, ∫ ω, ξ i ω ∂P = 0)
    {m : ℕ} (hm : 1 ≤ m) (hmemLp : MemLp (ξ 0) (ENNReal.ofReal ((2 * m : ℕ) : ℝ)) P)
    (n : ℕ) :
    ∫ ω, |∑ i ∈ Finset.range n, ξ i ω| ^ ((2 * m : ℕ) : ℝ) ∂P ≤
      rosenthalEvenConst m *
        (((n : ℝ) * ∫ ω, |ξ 0 ω| ^ 2 ∂P) ^ m +
          (n : ℝ) * ∫ ω, |ξ 0 ω| ^ ((2 * m : ℕ) : ℝ) ∂P) := by
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have h1_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * m : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * m)
    simpa using ENNReal.ofReal_le_ofReal this
  have hLp_i : ∀ i, MemLp (ξ i) (ENNReal.ofReal ((2 * m : ℕ) : ℝ)) P := fun i ↦
    (hident i).memLp_iff.mpr hmemLp
  have hint1 : ∀ i ∈ Finset.range n, Integrable (ξ i) P := fun i _ ↦
    (hLp_i i).integrable h1_le
  have hint2m : ∀ i ∈ Finset.range n, Integrable (fun ω ↦ (ξ i ω) ^ (2 * m)) P := fun i _ ↦ by
    have h1 := integrable_abs_rpow_of_memLp_petrov h2m_pos (hLp_i i)
    simp_rw [Real.rpow_natCast, (even_two_mul m).pow_abs] at h1
    exact h1
  have hros := integral_sum_pow_two_mul_le hindep hm (Finset.range n)
    hint1 hint2m (fun i _ ↦ hmean i)
  have heq_lhs : ∫ ω, (∑ i ∈ Finset.range n, ξ i ω) ^ (2 * m) ∂P =
      ∫ ω, |∑ i ∈ Finset.range n, ξ i ω| ^ ((2 * m : ℕ) : ℝ) ∂P := by
    simp_rw [Real.rpow_natCast, (even_two_mul m).pow_abs]
  have heq_2 : ∑ i ∈ Finset.range n, ∫ ω, (ξ i ω) ^ 2 ∂P =
      (n : ℝ) * ∫ ω, |ξ 0 ω| ^ 2 ∂P := by
    have hid2 : ∀ i, ∫ ω, (ξ i ω) ^ 2 ∂P = ∫ ω, |ξ 0 ω| ^ 2 ∂P := fun i ↦ by
      have hcomp := ((hident i).comp (continuous_pow 2).measurable).integral_eq
      dsimp only [Function.comp_def] at hcomp
      rw [hcomp]
      simp_rw [sq_abs]
    simp_rw [hid2, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have heq_2m : ∑ i ∈ Finset.range n, ∫ ω, (ξ i ω) ^ (2 * m) ∂P =
      (n : ℝ) * ∫ ω, |ξ 0 ω| ^ ((2 * m : ℕ) : ℝ) ∂P := by
    have hid2m : ∀ i, ∫ ω, (ξ i ω) ^ (2 * m) ∂P =
        ∫ ω, |ξ 0 ω| ^ ((2 * m : ℕ) : ℝ) ∂P := fun i ↦ by
      have hcomp := ((hident i).comp (continuous_pow (2 * m)).measurable).integral_eq
      dsimp only [Function.comp_def] at hcomp
      rw [hcomp]
      simp_rw [Real.rpow_natCast, (even_two_mul m).pow_abs]
    simp_rw [hid2m, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [heq_lhs, heq_2, heq_2m] at hros
  exact hros

private lemma petrov_tail_part_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) ν P)
    {s : ℝ} (hs : 1 < s) (hint_id : Integrable id ν) (hint_s : Integrable (fun x : ℝ ↦ |x| ^ s) ν)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    let M : ℝ := δ * (n : ℝ)
    let g_tail : ℝ → ℝ := fun x ↦
      (Set.Icc (-M) M)ᶜ.indicator id x - ∫ y, (Set.Icc (-M) M)ᶜ.indicator id y ∂ν
    (n : ℝ) ^ (s - 1) *
      P.real {ω | ∃ k ≥ n, η / 2 < |cesaroAverage (fun i ω ↦ g_tail (ξ i ω)) (k - 1) ω|} ≤
      2 * ((η / 2) ^ (-1 : ℝ)) * 2 * (δ ^ (1 - s)) *
        ∫ x, (Set.Icc (-M) M)ᶜ.indicator (fun y : ℝ ↦ |y| ^ s) x ∂ν := by
  dsimp only
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set M : ℝ := δ * (n : ℝ)
  have hM_pos : 0 < M := mul_pos hδ hn_pos
  let f_out : ℝ → ℝ := (Set.Icc (-M) M)ᶜ.indicator id
  have hfout_meas : Measurable f_out := measurable_id.indicator measurableSet_Icc.compl
  have hfout_int : Integrable f_out ν := hint_id.indicator measurableSet_Icc.compl
  let g_tail : ℝ → ℝ := fun x ↦ f_out x - ∫ y, f_out y ∂ν
  have hgt_meas : Measurable g_tail := hfout_meas.sub measurable_const
  have hgt_int : Integrable g_tail ν := hfout_int.sub (integrable_const _)
  have hgt_memLp1 : MemLp id (ENNReal.ofReal 1) (ν.map g_tail) := by
    rw [ENNReal.ofReal_one, memLp_one_iff_integrable]
    exact (integrable_map_measure aestronglyMeasurable_id hgt_meas.aemeasurable).mpr hgt_int
  have hb1 := measureReal_exists_abs_cesaroAverage_gt_le_moment
    (fun i ↦ hgt_meas.comp (hξ i)) (hindep.comp (fun _ ↦ g_tail) (fun _ ↦ hgt_meas))
    (fun i ↦ hasLaw_comp_of_measurable_petrov (hξ i) (hlaw i) hgt_meas)
    ((integrable_map_measure aestronglyMeasurable_id hgt_meas.aemeasurable).mpr hgt_int)
    le_rfl hgt_memLp1 hn (half_pos hη)
  have hsum1 : ∫ ω, |∑ i ∈ Finset.range n, g_tail (ξ i ω)| ^ (1 : ℝ) ∂P ≤
      (n : ℝ) * (2 * ∫ x, |f_out x| ∂ν) := by
    simp_rw [Real.rpow_one]
    have hint_i : ∀ i, Integrable (fun ω ↦ |g_tail (ξ i ω)|) P := fun i ↦ by
      have h1 := ((hlaw i).integrable_comp hgt_int).norm
      simpa only [Function.comp_def, Real.norm_eq_abs] using h1
    have htri_sum : ∫ ω, |∑ i ∈ Finset.range n, g_tail (ξ i ω)| ∂P ≤
        ∫ ω, ∑ i ∈ Finset.range n, |g_tail (ξ i ω)| ∂P :=
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (integrable_finsetSum _ fun i _ ↦ hint_i i)
        (Eventually.of_forall fun ω ↦ Finset.abs_sum_le_sum_abs _ _)
    rw [integral_finsetSum _ fun i _ ↦ hint_i i] at htri_sum
    have hi_eq : ∀ i, ∫ ω, |g_tail (ξ i ω)| ∂P = ∫ x, |g_tail x| ∂ν := fun i ↦ by
      have h1 := (hlaw i).integral_comp hgt_meas.norm.aestronglyMeasurable
      simpa only [Function.comp_def, Real.norm_eq_abs] using h1
    simp_rw [hi_eq, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htri_sum
    have hgt_L1 : ∫ x, |g_tail x| ∂ν ≤ 2 * ∫ x, |f_out x| ∂ν := by
      have h1 := integral_abs_sub_integral_rpow_le_petrov hfout_meas le_rfl
        (by simpa using hfout_int.norm)
      simpa using h1
    exact htri_sum.trans (mul_le_mul_of_nonneg_left hgt_L1 hn_pos.le)
  have hfout_L1 : ∫ x, |f_out x| ∂ν ≤
      (M ^ (1 - s)) * ∫ x, (Set.Icc (-M) M)ᶜ.indicator (fun y : ℝ ↦ |y| ^ s) x ∂ν := by
    rw [← integral_const_mul]
    refine integral_mono hfout_int.norm
      ((hint_s.indicator measurableSet_Icc.compl).const_mul _) fun x ↦ ?_
    dsimp [f_out]
    by_cases hx : x ∈ Set.Icc (-M) M
    · simp [Set.notMem_compl_iff.mpr hx]
    · rw [Set.indicator_of_mem (Set.mem_compl hx), Set.indicator_of_mem (Set.mem_compl hx)]
      simp only [id_eq]
      have hx_gt : M < |x| := by
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
        rcases hx with h1 | h2 <;> rw [lt_abs]
        · exact Or.inr (by linarith)
        · exact Or.inl h2
      have hx_pos : 0 < |x| := hM_pos.trans hx_gt
      have h1 : |x| ^ (1 - s) ≤ M ^ (1 - s) :=
        Real.rpow_le_rpow_of_nonpos hM_pos hx_gt.le (by linarith)
      calc |x| = |x| ^ (1 - s) * |x| ^ s := by
            rw [← Real.rpow_add hx_pos]; ring_nf; exact (Real.rpow_one _).symm
        _ ≤ M ^ (1 - s) * |x| ^ s :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le s)
  have hn_cancel : (n : ℝ) ^ (s - 1) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ)) * (M ^ (1 - s)) =
      δ ^ (1 - s) := by
    rw [Real.rpow_neg_one, inv_mul_cancel₀ hn_pos.ne', mul_one]
    dsimp [M]
    rw [Real.mul_rpow hδ.le hn_pos.le, mul_comm (δ ^ (1 - s)), ← mul_assoc,
      ← Real.rpow_add hn_pos]
    ring_nf; simp
  calc (n : ℝ) ^ (s - 1) *
          P.real {ω | ∃ k ≥ n, η / 2 < |cesaroAverage (fun i ω ↦ g_tail (ξ i ω)) (k - 1) ω|}
      ≤ (n : ℝ) ^ (s - 1) * (2 * ((η / 2) ^ (-1 : ℝ)) * ((n : ℝ) ^ (-1 : ℝ)) *
          ((n : ℝ) * (2 * ((M ^ (1 - s)) *
            ∫ x, (Set.Icc (-M) M)ᶜ.indicator (fun y : ℝ ↦ |y| ^ s) x ∂ν)))) :=
        mul_le_mul_of_nonneg_left
          (hb1.trans (mul_le_mul_of_nonneg_left
            (hsum1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfout_L1
              (by norm_num)) hn_pos.le)) (by positivity)))
          (Real.rpow_nonneg hn_pos.le _)
    _ = 2 * ((η / 2) ^ (-1 : ℝ)) * 2 *
          ((n : ℝ) ^ (s - 1) * ((n : ℝ) ^ (-1 : ℝ) * (n : ℝ)) * (M ^ (1 - s))) *
          ∫ x, (Set.Icc (-M) M)ᶜ.indicator (fun y : ℝ ↦ |y| ^ s) x ∂ν := by ring
    _ = 2 * ((η / 2) ^ (-1 : ℝ)) * 2 * (δ ^ (1 - s)) *
          ∫ x, (Set.Icc (-M) M)ᶜ.indicator (fun y : ℝ ↦ |y| ^ s) x ∂ν := by rw [hn_cancel]

private lemma petrov_trunc_part_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) ν P)
    {s : ℝ} (hs : 1 < s) (hmemLp : MemLp id (ENNReal.ofReal s) ν)
    {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) {n : ℕ} (hn : 1 ≤ n) :
    let m : ℕ := max 1 (Nat.ceil s)
    let p : ℝ := ((2 * m : ℕ) : ℝ)
    let M_s : ℝ := ∫ x, |x| ^ s ∂ν
    let M : ℝ := δ * (n : ℝ)
    let g_trunc : ℝ → ℝ := fun x ↦
      (Set.Icc (-M) M).indicator id x - ∫ y, (Set.Icc (-M) M).indicator id y ∂ν
    (n : ℝ) ^ (s - 1) *
      P.real {ω | ∃ k ≥ n, η / 2 < |cesaroAverage (fun i ω ↦ g_trunc (ξ i ω)) (k - 1) ω|} ≤
      2 * ((η / 2) ^ (-p)) * rosenthalEvenConst m * ((2 : ℝ) ^ p) * M_s *
        (δ ^ (p - s)) +
      if 2 ≤ s then
        2 * ((η / 2) ^ (-p)) * rosenthalEvenConst m *
          ((4 * ∫ x, |x| ^ 2 ∂ν) ^ (p / 2)) * ((n : ℝ) ^ (s - 1 - p / 2))
      else
        2 * ((η / 2) ^ (-p)) * rosenthalEvenConst m *
          ((4 * (δ ^ (2 - s)) * M_s) ^ (p / 2)) * ((n : ℝ) ^ (s - 1 + p / 2 - s * p / 2)) := by
  dsimp only
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hint_id : Integrable id ν :=
    (hmemLp.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hs.le)).integrable le_rfl
  have hint_s : Integrable (fun x : ℝ ↦ |x| ^ s) ν :=
    integrable_abs_rpow_of_memLp_petrov hs0 hmemLp
  set m : ℕ := max 1 (Nat.ceil s)
  have hm1 : 1 ≤ m := le_max_left _ _
  set p : ℝ := ((2 * m : ℕ) : ℝ)
  have hp2 : 2 ≤ p := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hp_eq : p = 2 * (m : ℝ) := by push_cast [p]; ring
    linarith
  have hp_ge_2s : 2 * s ≤ p := by
    have hm_ge : s ≤ (m : ℝ) :=
      (Nat.le_ceil s).trans (by exact_mod_cast le_max_right 1 (Nat.ceil s))
    have hp_eq : p = 2 * (m : ℝ) := by push_cast [p]; ring
    linarith
  have h2s : s < 2 * s := by linarith
  have hp_gt_s : s < p := h2s.trans_le hp_ge_2s
  have hp0 : 0 < p := by linarith [hp2]
  set M_s : ℝ := ∫ x, |x| ^ s ∂ν
  have hMs_nn : 0 ≤ M_s := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) s
  set M : ℝ := δ * (n : ℝ)
  have hM_pos : 0 < M := mul_pos hδ hn_pos
  let f_in : ℝ → ℝ := (Set.Icc (-M) M).indicator id
  have hfin_meas : Measurable f_in := measurable_id.indicator measurableSet_Icc
  have hfin_int : Integrable f_in ν := hint_id.indicator measurableSet_Icc
  let g_trunc : ℝ → ℝ := fun x ↦ f_in x - ∫ y, f_in y ∂ν
  have hgtr_meas : Measurable g_trunc := hfin_meas.sub measurable_const
  have hgtr_bdd : ∀ x : ℝ, |g_trunc x| ≤ 2 * M := fun x ↦ by
    have hfin_le : ∀ y : ℝ, |f_in y| ≤ M := fun y ↦ by
      dsimp [f_in]
      by_cases hy : y ∈ Set.Icc (-M) M
      · rw [Set.indicator_of_mem hy, id_eq]; exact abs_le.mpr hy
      · rw [Set.indicator_of_notMem hy, abs_zero]; exact hM_pos.le
    have hint_le : |∫ y, f_in y ∂ν| ≤ M :=
      abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
        (Eventually.of_forall fun _ ↦ abs_nonneg _) (integrable_const M)
        (Eventually.of_forall hfin_le)).trans_eq (by simp))
    dsimp [g_trunc]
    linarith [abs_sub (f_in x) (∫ y, f_in y ∂ν), hfin_le x]
  have hgtr_memLp : MemLp g_trunc (ENNReal.ofReal p) ν :=
    MemLp.of_bound hgtr_meas.aestronglyMeasurable (2 * M) (Eventually.of_forall hgtr_bdd)
  have hgtr_int : Integrable g_trunc ν :=
    hgtr_memLp.integrable (by simp; linarith)
  have hgtr_mean : ∫ x, g_trunc x ∂ν = 0 := by
    dsimp [g_trunc]; rw [integral_sub hfin_int (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hgtr_memLp_map : MemLp id (ENNReal.ofReal p) (ν.map g_trunc) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hgtr_meas.aemeasurable).mpr hgtr_memLp
  have hb_p := measureReal_exists_abs_cesaroAverage_gt_le_moment
    (fun i ↦ hgtr_meas.comp (hξ i)) (hindep.comp (fun _ ↦ g_trunc) (fun _ ↦ hgtr_meas))
    (fun i ↦ hasLaw_comp_of_measurable_petrov (hξ i) (hlaw i) hgtr_meas)
    ((integrable_map_measure aestronglyMeasurable_id hgtr_meas.aemeasurable).mpr hgtr_int)
    (by linarith [hp2] : 1 ≤ p) hgtr_memLp_map hn (half_pos hη)
  have hZ_law : ∀ i, HasLaw (fun ω ↦ g_trunc (ξ i ω)) (ν.map g_trunc) P := fun i ↦
    hasLaw_comp_of_measurable_petrov (hξ i) (hlaw i) hgtr_meas
  have hZ0_memLp : MemLp (fun ω ↦ g_trunc (ξ 0 ω)) (ENNReal.ofReal p) P := by
    have h1 : MemLp id (ENNReal.ofReal p) (P.map (fun ω ↦ g_trunc (ξ 0 ω))) := by
      rwa [(hZ_law 0).map_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id
      (hgtr_meas.comp (hξ 0)).aemeasurable).mp h1
  have hros := integral_abs_sum_rpow_le_rosenthal_two_term
    (hindep.comp (fun _ ↦ g_trunc) (fun _ ↦ hgtr_meas))
    (fun i ↦ (hZ_law i).identDistrib (hZ_law 0))
    (fun i ↦ by
      dsimp only [Function.comp_def]
      rw [(hZ_law i).integral_eq]; change ∫ y, id y ∂(ν.map g_trunc) = 0
      rw [integral_map hgtr_meas.aemeasurable measurable_id.aestronglyMeasurable]; exact hgtr_mean)
    hm1 hZ0_memLp n
  have hZ0_mom : ∀ q : ℝ, ∫ ω, |(g_trunc ∘ ξ 0) ω| ^ q ∂P = ∫ x, |g_trunc x| ^ q ∂ν := fun q ↦ by
    have hqm : Measurable (fun x : ℝ ↦ |g_trunc x| ^ q) := hgtr_meas.norm.pow_const q
    rw [show (fun ω ↦ |(g_trunc ∘ ξ 0) ω| ^ q) = (fun x ↦ |g_trunc x| ^ q) ∘ ξ 0 from rfl,
      (hlaw 0).integral_comp hqm.aestronglyMeasurable]
  have hZ0_mom2 : ∫ ω, |(g_trunc ∘ ξ 0) ω| ^ 2 ∂P = ∫ x, |g_trunc x| ^ 2 ∂ν := by
    simpa using hZ0_mom 2
  dsimp only [Function.comp_def] at hros hZ0_mom hZ0_mom2
  rw [hZ0_mom2, hZ0_mom p] at hros
  have hm_half : (m : ℝ) = p / 2 := by push_cast [p]; ring
  have hm_rpow : ((n : ℝ) * ∫ x, |g_trunc x| ^ 2 ∂ν) ^ m =
      ((n : ℝ) * ∫ x, |g_trunc x| ^ 2 ∂ν) ^ (p / 2) := by
    rw [← Real.rpow_natCast, hm_half]
  rw [hm_rpow] at hros
  have hfin_rpow_int : ∀ q : ℝ, 1 ≤ q → Integrable (fun x : ℝ ↦ |f_in x| ^ q) ν := by
    intro q hq1
    refine Integrable.of_bound (hfin_meas.norm.pow_const q).aestronglyMeasurable (M ^ q)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
    refine Real.rpow_le_rpow (abs_nonneg _) ?_ (by linarith)
    dsimp [f_in]
    by_cases hx : x ∈ Set.Icc (-M) M
    · rw [Set.indicator_of_mem hx, id_eq]; exact abs_le.mpr hx
    · rw [Set.indicator_of_notMem hx, abs_zero]; exact hM_pos.le
  have hp_term : ∫ x, |g_trunc x| ^ p ∂ν ≤ (2 : ℝ) ^ p * ((M ^ (p - s)) * M_s) := by
    refine (integral_abs_sub_integral_rpow_le_petrov hfin_meas (by linarith)
      (hfin_rpow_int p (by linarith))).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (by norm_num) p))
    rw [← integral_const_mul]
    refine integral_mono (hfin_rpow_int p (by linarith)) (hint_s.const_mul _) fun x ↦ ?_
    dsimp [f_in]
    by_cases hx : x ∈ Set.Icc (-M) M
    · rw [Set.indicator_of_mem hx, id_eq]
      have hx_le : |x| ≤ M := abs_le.mpr hx
      by_cases hx0 : x = 0
      · simp [hx0, Real.zero_rpow hp0.ne', Real.zero_rpow hs0.ne']
      · have hxp : 0 < |x| := abs_pos.mpr hx0
        calc |x| ^ p = |x| ^ (p - s) * |x| ^ s := by rw [← Real.rpow_add hxp]; ring_nf
          _ ≤ M ^ (p - s) * |x| ^ s :=
              mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow (abs_nonneg _) hx_le (sub_pos.mpr hp_gt_s).le)
                (Real.rpow_nonneg (abs_nonneg _) s)
    · rw [Set.indicator_of_notMem hx, abs_zero, Real.zero_rpow hp0.ne']
      exact mul_nonneg (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg (abs_nonneg _) s)
  have hM_pow_ps : M ^ (p - s) = (δ ^ (p - s)) * ((n : ℝ) ^ (p - s)) :=
    Real.mul_rpow hδ.le hn_pos.le
  have hn_cancel_ps :
      (n : ℝ) ^ (s - 1) * ((n : ℝ) ^ (-p) * ((n : ℝ) * ((n : ℝ) ^ (p - s)))) = 1 := by
    calc (n : ℝ) ^ (s - 1) * ((n : ℝ) ^ (-p) * ((n : ℝ) * ((n : ℝ) ^ (p - s))))
        = (n : ℝ) ^ (s - 1) * ((n : ℝ) ^ (-p) * ((n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (p - s)))) := by
          rw [Real.rpow_one]
      _ = (n : ℝ) ^ (s - 1 + (-p + (1 + (p - s)))) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
      _ = 1 := by
          have hexp : s - 1 + (-p + (1 + (p - s))) = 0 := by ring
          rw [hexp, Real.rpow_zero]
  have hp_scaled : (n : ℝ) ^ (s - 1) *
      (2 * ((η / 2) ^ (-p)) * ((n : ℝ) ^ (-p)) *
        (rosenthalEvenConst m * ((n : ℝ) * ∫ x, |g_trunc x| ^ p ∂ν))) ≤
      2 * ((η / 2) ^ (-p)) * rosenthalEvenConst m * ((2 : ℝ) ^ p) * M_s *
        (δ ^ (p - s)) := by
    have hmz_nn := (rosenthalEvenConst_pos m).le
    calc (n : ℝ) ^ (s - 1) *
            (2 * ((η / 2) ^ (-p)) * ((n : ℝ) ^ (-p)) *
              (rosenthalEvenConst m * ((n : ℝ) * ∫ x, |g_trunc x| ^ p ∂ν)))
        ≤ (n : ℝ) ^ (s - 1) *
            (2 * ((η / 2) ^ (-p)) * ((n : ℝ) ^ (-p)) *
              (rosenthalEvenConst m *
                ((n : ℝ) * ((2 : ℝ) ^ p * ((M ^ (p - s)) * M_s))))) := by
          gcongr
      _ = 2 * ((η / 2) ^ (-p)) * rosenthalEvenConst m * ((2 : ℝ) ^ p) * M_s *
            (δ ^ (p - s)) *
            ((n : ℝ) ^ (s - 1) * ((n : ℝ) ^ (-p) * ((n : ℝ) * ((n : ℝ) ^ (p - s))))) := by
          rw [hM_pow_ps]; ring
      _ = 2 * ((η / 2) ^ (-p)) * rosenthalEvenConst m * ((2 : ℝ) ^ p) * M_s *
            (δ ^ (p - s)) := by rw [hn_cancel_ps, mul_one]
  have hfin_sq_int : Integrable (fun x : ℝ ↦ |f_in x| ^ 2) ν := by
    simpa using hfin_rpow_int 2 (by norm_num)
  have hg2_le : ∫ x, |g_trunc x| ^ 2 ∂ν ≤ 4 * ∫ x, |f_in x| ^ 2 ∂ν := by
    have h1 := integral_abs_sub_integral_rpow_le_petrov hfin_meas (by norm_num : (1 : ℝ) ≤ 2)
      (hfin_rpow_int 2 (by norm_num))
    simpa [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using h1
  have hb_comb := hb_p.trans (mul_le_mul_of_nonneg_left hros (by positivity))
  have hsplit_main : (n : ℝ) ^ (s - 1) *
      P.real {ω | ∃ k ≥ n, η / 2 < |cesaroAverage (fun i ω ↦ g_trunc (ξ i ω)) (k - 1) ω|} ≤
      (n : ℝ) ^ (s - 1) *
        (2 * ((η / 2) ^ (-p)) * ((n : ℝ) ^ (-p)) *
          (rosenthalEvenConst m * ((n : ℝ) * ∫ x, |g_trunc x| ^ p ∂ν))) +
      (n : ℝ) ^ (s - 1) *
        (2 * ((η / 2) ^ (-p)) * ((n : ℝ) ^ (-p)) *
          (rosenthalEvenConst m * (((n : ℝ) * ∫ x, |g_trunc x| ^ 2 ∂ν) ^ (p / 2)))) := by
    calc (n : ℝ) ^ (s - 1) *
            P.real {ω | ∃ k ≥ n, η / 2 < |cesaroAverage (fun i ω ↦ g_trunc (ξ i ω)) (k - 1) ω|}
        ≤ (n : ℝ) ^ (s - 1) *
            (2 * ((η / 2) ^ (-p)) * ((n : ℝ) ^ (-p)) *
              (rosenthalEvenConst m *
                (((n : ℝ) * ∫ x, |g_trunc x| ^ 2 ∂ν) ^ (p / 2) +
                  (n : ℝ) * ∫ x, |g_trunc x| ^ p ∂ν))) :=
          mul_le_mul_of_nonneg_left hb_comb (Real.rpow_nonneg hn_pos.le _)
      _ = _ := by ring
  refine hsplit_main.trans (add_le_add hp_scaled ?_)
  have hmz_nn := (rosenthalEvenConst_pos m).le
  split_ifs with hs2
  · have hint_2 : Integrable (fun x : ℝ ↦ |x| ^ 2) ν := by
      simpa using integrable_abs_rpow_of_memLp_petrov (by norm_num : (0 : ℝ) < 2)
        (hmemLp.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hs2))
    have hf2_le : ∫ x, |f_in x| ^ 2 ∂ν ≤ ∫ x, |x| ^ 2 ∂ν :=
      integral_mono hfin_sq_int hint_2 fun x ↦ by
        dsimp [f_in]
        by_cases hx : x ∈ Set.Icc (-M) M
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx, sq_nonneg]
    have h2_rpow : ((n : ℝ) * ∫ x, |g_trunc x| ^ 2 ∂ν) ^ (p / 2) ≤
        ((4 * ∫ x, |x| ^ 2 ∂ν) ^ (p / 2)) * ((n : ℝ) ^ (p / 2)) := by
      have hbase : (n : ℝ) * ∫ x, |g_trunc x| ^ 2 ∂ν ≤ (4 * ∫ x, |x| ^ 2 ∂ν) * (n : ℝ) := by
        nlinarith
      refine (Real.rpow_le_rpow (mul_nonneg hn_pos.le (integral_nonneg fun _ ↦ sq_nonneg _))
        hbase (half_pos hp0).le).trans_eq ?_
      rw [Real.mul_rpow (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
        hn_pos.le]
    have hn_comb : (n : ℝ) ^ (s - 1) * ((n : ℝ) ^ (-p) * ((n : ℝ) ^ (p / 2))) =
        (n : ℝ) ^ (s - 1 - p / 2) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    calc (n : ℝ) ^ (s - 1) *
            (2 * ((η / 2) ^ (-p)) * ((n : ℝ) ^ (-p)) *
              (rosenthalEvenConst m * (((n : ℝ) * ∫ x, |g_trunc x| ^ 2 ∂ν) ^ (p / 2))))
        ≤ (n : ℝ) ^ (s - 1) *
            (2 * ((η / 2) ^ (-p)) * ((n : ℝ) ^ (-p)) *
              (rosenthalEvenConst m *
                (((4 * ∫ x, |x| ^ 2 ∂ν) ^ (p / 2)) * ((n : ℝ) ^ (p / 2))))) := by gcongr
      _ = 2 * ((η / 2) ^ (-p)) * rosenthalEvenConst m *
            ((4 * ∫ x, |x| ^ 2 ∂ν) ^ (p / 2)) *
            ((n : ℝ) ^ (s - 1) * ((n : ℝ) ^ (-p) * ((n : ℝ) ^ (p / 2)))) := by ring
      _ = 2 * ((η / 2) ^ (-p)) * rosenthalEvenConst m *
            ((4 * ∫ x, |x| ^ 2 ∂ν) ^ (p / 2)) * ((n : ℝ) ^ (s - 1 - p / 2)) := by rw [hn_comb]
  · push Not at hs2
    have hf2_le : ∫ x, |f_in x| ^ 2 ∂ν ≤ (M ^ (2 - s)) * M_s := by
      rw [← integral_const_mul]
      refine integral_mono hfin_sq_int (hint_s.const_mul _) fun x ↦ ?_
      dsimp [f_in]
      by_cases hx : x ∈ Set.Icc (-M) M
      · rw [Set.indicator_of_mem hx, id_eq]
        have hx_le : |x| ≤ M := abs_le.mpr hx
        by_cases hx0 : x = 0
        · simp [hx0, Real.zero_rpow hs0.ne']
        · have hxp : 0 < |x| := abs_pos.mpr hx0
          calc |x| ^ (2 : ℕ) = |x| ^ (2 : ℝ) := (Real.rpow_natCast |x| 2).symm
            _ = |x| ^ (2 - s) * |x| ^ s := by rw [← Real.rpow_add hxp]; ring_nf
            _ ≤ M ^ (2 - s) * |x| ^ s :=
                mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (abs_nonneg _) hx_le (by linarith))
                  (Real.rpow_nonneg (abs_nonneg _) s)
      · rw [Set.indicator_of_notMem hx, abs_zero]
        norm_num
        exact mul_nonneg (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg (abs_nonneg _) s)
    have hM_pow_2s : M ^ (2 - s) = (δ ^ (2 - s)) * ((n : ℝ) ^ (2 - s)) :=
      Real.mul_rpow hδ.le hn_pos.le
    have hn_3s : (n : ℝ) * ((n : ℝ) ^ (2 - s)) = (n : ℝ) ^ (3 - s) := by
      calc (n : ℝ) * ((n : ℝ) ^ (2 - s)) = (n : ℝ) ^ (1 : ℝ) * ((n : ℝ) ^ (2 - s)) := by
            rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 + (2 - s)) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (3 - s) := by congr 1; ring
    have h2_rpow : ((n : ℝ) * ∫ x, |g_trunc x| ^ 2 ∂ν) ^ (p / 2) ≤
        ((4 * (δ ^ (2 - s)) * M_s) ^ (p / 2)) * ((n : ℝ) ^ ((3 - s) * (p / 2))) := by
      have hbase : (n : ℝ) * ∫ x, |g_trunc x| ^ 2 ∂ν ≤
          (4 * (δ ^ (2 - s)) * M_s) * ((n : ℝ) ^ (3 - s)) := by
        calc (n : ℝ) * ∫ x, |g_trunc x| ^ 2 ∂ν
            ≤ (n : ℝ) * (4 * ((M ^ (2 - s)) * M_s)) :=
              mul_le_mul_of_nonneg_left (hg2_le.trans (mul_le_mul_of_nonneg_left hf2_le
                (by norm_num))) hn_pos.le
          _ = (4 * (δ ^ (2 - s)) * M_s) * ((n : ℝ) * ((n : ℝ) ^ (2 - s))) := by
              rw [hM_pow_2s]; ring
          _ = (4 * (δ ^ (2 - s)) * M_s) * ((n : ℝ) ^ (3 - s)) := by rw [hn_3s]
      refine (Real.rpow_le_rpow (mul_nonneg hn_pos.le (integral_nonneg fun _ ↦ sq_nonneg _))
        hbase (half_pos hp0).le).trans_eq ?_
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn_pos.le _),
        ← Real.rpow_mul hn_pos.le]
    have hn_comb : (n : ℝ) ^ (s - 1) * ((n : ℝ) ^ (-p) * ((n : ℝ) ^ ((3 - s) * (p / 2)))) =
        (n : ℝ) ^ (s - 1 + p / 2 - s * p / 2) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
    calc (n : ℝ) ^ (s - 1) *
            (2 * ((η / 2) ^ (-p)) * ((n : ℝ) ^ (-p)) *
              (rosenthalEvenConst m * (((n : ℝ) * ∫ x, |g_trunc x| ^ 2 ∂ν) ^ (p / 2))))
        ≤ (n : ℝ) ^ (s - 1) *
            (2 * ((η / 2) ^ (-p)) * ((n : ℝ) ^ (-p)) *
              (rosenthalEvenConst m *
                (((4 * (δ ^ (2 - s)) * M_s) ^ (p / 2)) *
                  ((n : ℝ) ^ ((3 - s) * (p / 2)))))) := by gcongr
      _ = 2 * ((η / 2) ^ (-p)) * rosenthalEvenConst m *
            ((4 * (δ ^ (2 - s)) * M_s) ^ (p / 2)) *
            ((n : ℝ) ^ (s - 1) * ((n : ℝ) ^ (-p) * ((n : ℝ) ^ ((3 - s) * (p / 2))))) := by ring
      _ = 2 * ((η / 2) ^ (-p)) * rosenthalEvenConst m *
            ((4 * (δ ^ (2 - s)) * M_s) ^ (p / 2)) * ((n : ℝ) ^ (s - 1 + p / 2 - s * p / 2)) := by
          rw [hn_comb]

/-- **Petrov–Katz strong-law tail rate** (Petrov 1975, *Sums of Independent Random Variables*,
Chapter IX, Theorem 28; Ferger `arXiv:2311.17623v1`, line 923): for i.i.d. centered real random
variables `ξ_i` with `E[|ξ_0|^s] < ∞` (`s > 1`) and every `η > 0`,
`n^{s - 1} P(sup_{k ≥ n} |cesaroAverage ξ (k - 1)| > η) → 0` as `n → ∞`. -/
theorem tendsto_rpow_mul_measureReal_exists_cesaroAverage_gt_zero
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : ℕ → Ω → ℝ} (hξ : ∀ i, Measurable (ξ i))
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hindep : iIndepFun ξ P) (hlaw : ∀ i, HasLaw (ξ i) ν P)
    (hmean : ∫ x, x ∂ν = 0)
    {s : ℝ} (hs : 1 < s) (hmemLp : MemLp id (ENNReal.ofReal s) ν)
    {η : ℝ} (hη : 0 < η) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (s - 1) *
      P.real {ω | ∃ k ≥ n, η < |cesaroAverage ξ (k - 1) ω|}) atTop (𝓝 0) := by
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hint_id : Integrable id ν :=
    (hmemLp.mono_exponent (by simpa using ENNReal.ofReal_le_ofReal hs.le)).integrable le_rfl
  have hint_s : Integrable (fun x : ℝ ↦ |x| ^ s) ν :=
    integrable_abs_rpow_of_memLp_petrov hs0 hmemLp
  set m : ℕ := max 1 (Nat.ceil s)
  set p : ℝ := ((2 * m : ℕ) : ℝ)
  have hp_ge_2s : 2 * s ≤ p := by
    have hm_ge : s ≤ (m : ℝ) :=
      (Nat.le_ceil s).trans (by exact_mod_cast le_max_right 1 (Nat.ceil s))
    have hp_eq : p = 2 * (m : ℝ) := by push_cast [p]; ring
    linarith
  have h2s : s < 2 * s := by linarith
  have hp_gt_s : s < p := h2s.trans_le hp_ge_2s
  let M_s : ℝ := ∫ x, |x| ^ s ∂ν
  have hMs_nn : 0 ≤ M_s := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) s
  let C_trunc : ℝ := 2 * ((η / 2) ^ (-p)) * rosenthalEvenConst m * ((2 : ℝ) ^ p) * M_s
  have hC_trunc_nn : 0 ≤ C_trunc := by
    have := (rosenthalEvenConst_pos m).le
    positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ_small⟩ : ∃ δ : ℝ, 0 < δ ∧ C_trunc * (δ ^ (p - s)) < ε / 2 := by
    by_cases hC0 : C_trunc = 0
    · exact ⟨1, zero_lt_one, by simp [hC0, half_pos hε]⟩
    · have hC_pos : 0 < C_trunc := lt_of_le_of_ne hC_trunc_nn (Ne.symm hC0)
      have hps_pos : 0 < p - s := sub_pos.mpr hp_gt_s
      let δ : ℝ := (ε / (4 * C_trunc)) ^ (1 / (p - s))
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hε (by positivity)) _
      refine ⟨δ, hδ_pos, ?_⟩
      have hpow : δ ^ (p - s) = ε / (4 * C_trunc) := by
        dsimp [δ]; rw [← Real.rpow_mul (div_nonneg hε.le (by positivity)),
          one_div_mul_cancel hps_pos.ne', Real.rpow_one]
      rw [hpow, show C_trunc * (ε / (4 * C_trunc)) = ε / 4 by field_simp [hC_pos.ne']]
      linarith
  let tailInt : ℕ → ℝ := fun n ↦
    ∫ x, (Set.Icc (-(δ * (n : ℝ))) (δ * (n : ℝ)))ᶜ.indicator (fun y : ℝ ↦ |y| ^ s) x ∂ν
  have htailInt_lim : Tendsto tailInt atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) ∂ν := by simp
    rw [h0]
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ |x| ^ s)
      (fun n ↦ (hint_s.aestronglyMeasurable.indicator measurableSet_Icc.compl)) hint_s
      (fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg
        (Set.indicator_nonneg (fun y _ ↦ Real.rpow_nonneg (abs_nonneg y) s) _)]
      by_cases hx : x ∈ Set.Icc (-(δ * (n : ℝ))) (δ * (n : ℝ)) <;>
        simp [hx, Real.rpow_nonneg]
    · obtain ⟨N, hN⟩ := exists_nat_ge (|x| / δ)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hle : |x| ≤ δ * (n : ℝ) := by
        have := (div_le_iff₀' hδ_pos).mp (hN.trans (Nat.cast_le.mpr hn))
        linarith
      exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (abs_le.mp hle)) _
  let rem1 : ℕ → ℝ := fun n ↦ 2 * ((η / 2) ^ (-1 : ℝ)) * 2 * (δ ^ (1 - s)) * tailInt n
  have hrem1_lim : Tendsto rem1 atTop (𝓝 0) := by
    have h1 := htailInt_lim.const_mul (2 * ((η / 2) ^ (-1 : ℝ)) * 2 * (δ ^ (1 - s)))
    rwa [mul_zero] at h1
  let rem2 : ℕ → ℝ := fun n ↦
    if 2 ≤ s then
      2 * ((η / 2) ^ (-p)) * rosenthalEvenConst m *
        ((4 * ∫ x, |x| ^ 2 ∂ν) ^ (p / 2)) * ((n : ℝ) ^ (s - 1 - p / 2))
    else
      2 * ((η / 2) ^ (-p)) * rosenthalEvenConst m *
        ((4 * (δ ^ (2 - s)) * M_s) ^ (p / 2)) * ((n : ℝ) ^ (s - 1 + p / 2 - s * p / 2))
  have hrem2_lim : Tendsto rem2 atTop (𝓝 0) := by
    dsimp [rem2]
    split_ifs with hs2
    · have hexp : s - 1 - p / 2 < 0 := by linarith
      have h1 := ((tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp
        tendsto_natCast_atTop_atTop).const_mul
        (2 * ((η / 2) ^ (-p)) * rosenthalEvenConst m *
          ((4 * ∫ x, |x| ^ 2 ∂ν) ^ (p / 2)))
      rw [mul_zero] at h1
      refine h1.congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      congr 1; ring_nf
    · have hexp : s - 1 + p / 2 - s * p / 2 < 0 := by
        have hpos1 : 0 < s - 1 := by linarith
        have hpos2 : 0 < p / 2 - 1 := by linarith
        nlinarith
      have h1 := ((tendsto_rpow_neg_atTop (neg_pos.mpr hexp)).comp
        tendsto_natCast_atTop_atTop).const_mul
        (2 * ((η / 2) ^ (-p)) * rosenthalEvenConst m *
          ((4 * (δ ^ (2 - s)) * M_s) ^ (p / 2)))
      rw [mul_zero] at h1
      refine h1.congr fun n ↦ ?_
      dsimp only [Function.comp_def]
      congr 1; ring_nf
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((hrem1_lim.add hrem2_lim).eventually (eventually_lt_nhds (by linarith : (0 : ℝ) + 0 < ε / 2)))
  refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  set M : ℝ := δ * (n : ℝ)
  let S_in : Set ℝ := Set.Icc (-M) M
  let f_in : ℝ → ℝ := S_in.indicator id
  let f_out : ℝ → ℝ := S_inᶜ.indicator id
  have hfin_int : Integrable f_in ν := hint_id.indicator measurableSet_Icc
  have hfout_int : Integrable f_out ν := hint_id.indicator measurableSet_Icc.compl
  let g_trunc : ℝ → ℝ := fun x ↦ f_in x - ∫ y, f_in y ∂ν
  let g_tail : ℝ → ℝ := fun x ↦ f_out x - ∫ y, f_out y ∂ν
  have hg_sum : ∀ x : ℝ, g_trunc x + g_tail x = x := by
    intro x
    have hf_sum : f_in x + f_out x = x := congr_fun (Set.indicator_self_add_compl S_in id) x
    have hint_sum : ∫ y, f_in y ∂ν + ∫ y, f_out y ∂ν = 0 := by
      rw [← integral_add hfin_int hfout_int]
      convert hmean using 2
      exact funext fun a ↦ congr_fun (Set.indicator_self_add_compl S_in id) a
    dsimp [g_trunc, g_tail]; linarith
  have hsplit_set : {ω | ∃ k ≥ n, η < |cesaroAverage ξ (k - 1) ω|} ⊆
      {ω | ∃ k ≥ n, η / 2 < |cesaroAverage (fun i ω ↦ g_trunc (ξ i ω)) (k - 1) ω|} ∪
        {ω | ∃ k ≥ n, η / 2 < |cesaroAverage (fun i ω ↦ g_tail (ξ i ω)) (k - 1) ω|} := by
    rintro ω ⟨k, hk, hlt⟩
    have hca_sum : cesaroAverage ξ (k - 1) ω =
        cesaroAverage (fun i ω ↦ g_trunc (ξ i ω)) (k - 1) ω +
          cesaroAverage (fun i ω ↦ g_tail (ξ i ω)) (k - 1) ω := by
      simp only [cesaroAverage_def]
      rw [← mul_add, ← Finset.sum_add_distrib]
      simp_rw [hg_sum]
    rw [hca_sum] at hlt
    have htri := hlt.trans_le (abs_add_le _ _)
    by_cases h1 : η / 2 < |cesaroAverage (fun i ω ↦ g_trunc (ξ i ω)) (k - 1) ω|
    · exact Or.inl ⟨k, hk, h1⟩
    · exact Or.inr ⟨k, hk, by linarith⟩
  have htail_bound := petrov_tail_part_bound hξ hindep hlaw hs hint_id hint_s hη hδ_pos hn1
  have htrunc_bound := petrov_trunc_part_bound hξ hindep hlaw hs hmemLp hη hδ_pos hn1
  have hunion_bound : (n : ℝ) ^ (s - 1) *
      P.real {ω | ∃ k ≥ n, η < |cesaroAverage ξ (k - 1) ω|} ≤
      C_trunc * (δ ^ (p - s)) + (rem1 n + rem2 n) := by
    have h1 := mul_le_mul_of_nonneg_left
      ((measureReal_mono hsplit_set).trans
        (measureReal_union_le (μ := P)
          {ω | ∃ k ≥ n, η / 2 < |cesaroAverage (fun i ω ↦ g_trunc (ξ i ω)) (k - 1) ω|}
          {ω | ∃ k ≥ n, η / 2 < |cesaroAverage (fun i ω ↦ g_tail (ξ i ω)) (k - 1) ω|}))
      (Real.rpow_nonneg hn_pos.le (s - 1))
    rw [mul_add] at h1
    dsimp only at htail_bound htrunc_bound
    linarith
  have hrem_lt : rem1 n + rem2 n < ε / 2 := hN₀ n ((le_max_right 1 N₀).trans hn)
  have hu_nn : 0 ≤ (n : ℝ) ^ (s - 1) * P.real {ω | ∃ k ≥ n, η < |cesaroAverage ξ (k - 1) ω|} :=
    mul_nonneg (Real.rpow_nonneg hn_pos.le _) measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hu_nn]
  linarith

end PetrovTailRate

/-! ### 2. Proposition 1 (`\label{Thm2}`, `supremal.tex`, lines 914–926) -/

section Proposition1

/-- **Proposition 1** (Ferger `arXiv:2311.17623v1`, lines 914–918): if `m` is the
unique minimizer of `M` and `HasLocalRightDerivMoment Q h m s x₀` holds for some `s > 1`, then for
every `x > 0`, `n^{s - 1} P(sup_{k ≥ n} |m̂_k - m| > x) → 0` as `n → ∞` (i.e.
`P(sup_{k ≥ n} |m̂_k - m| > x) = o(n^{-s+1})`). -/
theorem tendsto_rpow_mul_sup_abs_smallestConvexMEstimator_sub_zero
    {S Ω : Type*} [MeasurableSpace S] [mΩ : MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {s x₀ : ℝ} (hs : 1 < s) (hmom : HasLocalRightDerivMoment Q h m s x₀)
    {x : ℝ} (hx : 0 < x) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (s - 1) *
      P.real {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h t₀ X k ω - m|}) atTop (𝓝 0) := by
  obtain ⟨hx₀_pos, hmom_int⟩ := (hasLocalRightDerivMoment_def Q h m s x₀).mp hmom
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  let y : ℝ := min x x₀
  have hy_pos : 0 < y := lt_min hx hx₀_pos
  have hy_le_x : y ≤ x := min_le_left x x₀
  have hy_le_x0 : y ≤ x₀ := min_le_right x x₀
  have hd_pos := min_rightDeriv_pos_of_unique_argmin hM_cvx huniq hy_pos
  set η₁ : ℝ := rightDeriv (criterionFun Q h t₀) (m + y)
  set η₂ : ℝ := -rightDeriv (criterionFun Q h t₀) (m - y)
  have hη₁_pos : 0 < η₁ := lt_of_lt_of_le hd_pos (min_le_left _ _)
  have hη₂_pos : 0 < η₂ := lt_of_lt_of_le hd_pos (min_le_right _ _)
  let g₁ : S → ℝ := fun z ↦ -(rightDeriv (h z) (m + y) - η₁)
  let g₂ : S → ℝ := fun z ↦ rightDeriv (h z) (m - y) + η₂
  have hg₁_meas : Measurable g₁ :=
    ((measurable_rightDeriv hmeas hcvx (m + y)).sub measurable_const).neg
  have hg₂_meas : Measurable g₂ :=
    (measurable_rightDeriv hmeas hcvx (m - y)).add measurable_const
  have hg₁_mean : ∫ z, g₁ z ∂Q = 0 := by
    dsimp [g₁, η₁]
    rw [integral_neg, integral_sub (hint (m + y)).1 (integrable_const _),
      rightDeriv_criterionFun Q h hmeas hcvx hint t₀ (m + y), integral_const,
      probReal_univ, one_smul, sub_self, neg_zero]
  have hg₂_mean : ∫ z, g₂ z ∂Q = 0 := by
    dsimp [g₂, η₂]
    rw [integral_add (hint (m - y)).1 (integrable_const _),
      rightDeriv_criterionFun Q h hmeas hcvx hint t₀ (m - y), integral_const,
      probReal_univ, one_smul]
    ring
  have hg₁_memLp : MemLp id (ENNReal.ofReal s) (Q.map g₁) := by
    refine (memLp_map_measure_iff aestronglyMeasurable_id hg₁_meas.aemeasurable).mpr ?_
    exact (memLp_of_integrable_abs_rpow_petrov (measurable_rightDeriv hmeas hcvx (m + y)) hs.le
      (hmom_int y ⟨by linarith [hy_pos, hx₀_pos], hy_le_x0⟩) |>.sub (memLp_const η₁)).neg
  have hg₂_memLp : MemLp id (ENNReal.ofReal s) (Q.map g₂) := by
    refine (memLp_map_measure_iff aestronglyMeasurable_id hg₂_meas.aemeasurable).mpr ?_
    exact (memLp_of_integrable_abs_rpow_petrov (measurable_rightDeriv hmeas hcvx (m - y)) hs.le
      (hmom_int (-y) ⟨neg_le_neg hy_le_x0, by linarith [hy_pos, hx₀_pos]⟩)).add (memLp_const η₂)
  have htend₁ := tendsto_rpow_mul_measureReal_exists_cesaroAverage_gt_zero
    (fun i ↦ hg₁_meas.comp (hX i)) (hindep.comp (fun _ ↦ g₁) (fun _ ↦ hg₁_meas))
    (fun i ↦ hasLaw_comp_of_measurable_petrov (hX i) (hlaw i) hg₁_meas)
    (by
      change ∫ z, id z ∂(Q.map g₁) = 0
      rw [integral_map hg₁_meas.aemeasurable measurable_id.aestronglyMeasurable]; exact hg₁_mean)
    hs hg₁_memLp hη₁_pos
  have htend₂ := tendsto_rpow_mul_measureReal_exists_cesaroAverage_gt_zero
    (fun i ↦ hg₂_meas.comp (hX i)) (hindep.comp (fun _ ↦ g₂) (fun _ ↦ hg₂_meas))
    (fun i ↦ hasLaw_comp_of_measurable_petrov (hX i) (hlaw i) hg₂_meas)
    (by
      change ∫ z, id z ∂(Q.map g₂) = 0
      rw [integral_map hg₂_meas.aemeasurable measurable_id.aestronglyMeasurable]; exact hg₂_mean)
    hs hg₂_memLp (half_pos hη₂_pos)
  dsimp only [Function.comp_def] at htend₁ htend₂
  have hsum_lim : Tendsto (fun n : ℕ ↦
      (n : ℝ) ^ (s - 1) *
        P.real {ω | ∃ k ≥ n, η₁ < |cesaroAverage (fun i ω ↦ g₁ (X i ω)) (k - 1) ω|} +
      (n : ℝ) ^ (s - 1) *
        P.real {ω | ∃ k ≥ n, η₂ / 2 < |cesaroAverage (fun i ω ↦ g₂ (X i ω)) (k - 1) ω|})
      atTop (𝓝 0) := by
    simpa using htend₁.add htend₂
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
    (fun n ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) measureReal_nonneg) ?_
  intro n
  dsimp only
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [Real.zero_rpow (sub_pos.mpr hs).ne']
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hsub : {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h t₀ X k ω - m|} ≤ᵐ[P]
      {ω | ∃ k ≥ n, η₁ < |cesaroAverage (fun i ω ↦ g₁ (X i ω)) (k - 1) ω|} ∪
        {ω | ∃ k ≥ n, η₂ / 2 < |cesaroAverage (fun i ω ↦ g₂ (X i ω)) (k - 1) ω|} := by
    have hall : ∀ᵐ ω ∂P, ∀ k ≥ n,
        (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
          BddBelow (argminSet (empiricalCriterion h t₀ X k ω)) :=
      ae_all_iff.mpr fun k ↦
        if hk : n ≤ k then (hemp k (hn.trans_le hk)).mono fun ω hω _ ↦ hω
        else Eventually.of_forall fun _ h ↦ absurd h hk
    filter_upwards [hall] with ω hω ⟨k, hk, hlt⟩
    have hk1 : 1 ≤ k := hn.trans_le hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlt_y : y < |smallestConvexMEstimator h t₀ X k ω - m| := hy_le_x.trans_lt hlt
    rw [lt_abs] at hlt_y
    rcases hlt_y with hpos | hneg
    · left
      have hgt : m + y < smallestConvexMEstimator h t₀ X k ω := by linarith
      rw [smallestConvexMEstimator_def,
        lt_smallestArgmin_iff_rightDeriv_neg (convexOn_empiricalCriterion h t₀ X hcvx k ω)
          (hω k hk).1 (hω k hk).2 (m + y),
        rightDeriv_empiricalCriterion h t₀ X hcvx k ω] at hgt
      refine ⟨k, hk, lt_abs.mpr (Or.inl ?_)⟩
      have h_gt : η₁ < cesaroAverage (fun i ω ↦ g₁ (X i ω)) (k - 1) ω := by
        rw [cesaroAverage_def, Nat.sub_add_cancel hk1, one_div, inv_mul_eq_div, lt_div_iff₀ hk_pos]
        have hsum_neg : ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m + y) < 0 := by
          nlinarith [div_pos one_pos hk_pos]
        have hsum_eq : ∑ i ∈ Finset.range k, g₁ (X i ω) =
            (k : ℝ) * η₁ - ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m + y) := by
          simp only [g₁, neg_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul]
        rw [hsum_eq]; linarith
      linarith
    · right
      have hle_m : smallestConvexMEstimator h t₀ X k ω ≤ m - y := by linarith
      rw [smallestConvexMEstimator_def,
        smallestArgmin_le_iff_rightDeriv_nonneg (convexOn_empiricalCriterion h t₀ X hcvx k ω)
          (hω k hk).1 (hω k hk).2 (m - y),
        rightDeriv_empiricalCriterion h t₀ X hcvx k ω] at hle_m
      refine ⟨k, hk, lt_abs.mpr (Or.inl ?_)⟩
      have h_ge : η₂ ≤ cesaroAverage (fun i ω ↦ g₂ (X i ω)) (k - 1) ω := by
        rw [cesaroAverage_def, Nat.sub_add_cancel hk1, one_div, inv_mul_eq_div, le_div_iff₀ hk_pos]
        have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m - y) := by
          nlinarith [div_pos one_pos hk_pos]
        have hsum_eq : ∑ i ∈ Finset.range k, g₂ (X i ω) =
            ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m - y) + (k : ℝ) * η₂ := by
          simp only [g₂, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [hsum_eq]; linarith
      linarith
  have hprob := (measureReal_mono_ae_petrov hsub).trans (measureReal_union_le (μ := P) _ _)
  have hmul := mul_le_mul_of_nonneg_left hprob (Real.rpow_nonneg hn_pos.le (s - 1))
  rw [mul_add] at hmul
  exact hmul

end Proposition1

end Papers.arxiv_2311_17623
