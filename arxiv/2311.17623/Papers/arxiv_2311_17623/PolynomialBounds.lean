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

public import Mathlib.Data.EReal.Basic
public import Papers.arxiv_2311_17623.Basic
public import Papers.arxiv_2311_17623.ConvergenceRates
public import Papers.arxiv_2311_17623.ExponentialBounds
public import Papers.arxiv_2311_17623.ReverseMartingale

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Polynomial Supremal Tail Inequalities and Moment Rates for Convex M-Estimators

This module formalizes Theorem 2 and Corollaries 5–7 of Section 6 in Dietmar Ferger, "Supremal
inequalities for convex M-estimators with applications to complete and quick convergence"
(`arXiv:2311.17623v1`, equations `(57)`–`(68)`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Local `s`-th absolute right-derivative moments (`(57)`, `(64)`)**:
   `rightDerivMoment`, `HasLocalRightDerivMoment`, `supRightDerivMoment`, and
   `HasUniformRightDerivMoment`.
2. **Theorem 2 (`\label{poly}`, `(58)`–`(60)`)**: polynomial supremal tail bounds
   `sup_smallestConvexMEstimator_sub_poly_bound`, `inf_smallestConvexMEstimator_sub_poly_bound`
   (with the repaired argument `R_s(-x)` in `(59)`), and
   `sup_abs_smallestConvexMEstimator_sub_poly_bound`.
3. **Corollaries 5, 6, and 7 (`(65)`–`(68)`)**:
   * `convergesRCompletely_of_uniformMoment`: `r`-complete convergence rate `o(n^{-γ})` for
     `γ < 1 / 2` and `0 < r < (1 / 2 - max γ 0) * s` (`Corollary 5`).
   * `convergesRQuickly_of_localMoment`: Strassen `r`-quick convergence for `r ∈ (0, s / 2)`
     (`Corollary 6`).
   * `limsup_poly_tail_bounds_of_scaled_rightDeriv`: asymptotic polynomial tail bounds under
     `√n D^+ M(m + x / a_n) → δ(x)` (`Corollary 7`, with `0 < K_s` and repaired exponent `-s` in
     `(68)`), plus tightness (`tight_poly_sup_abs_of_tendsto_atTop`,
     `tight_poly_sup_and_inf_of_tendsto_atTop`, analogue of Remark `\label{conj}`).

## Main declarations

* `Papers.arxiv_2311_17623.rightDerivMoment`,
  `Papers.arxiv_2311_17623.HasLocalRightDerivMoment`,
  `Papers.arxiv_2311_17623.supRightDerivMoment`,
  `Papers.arxiv_2311_17623.HasUniformRightDerivMoment`,
  `Papers.arxiv_2311_17623.rightDerivMoment_pos_of_unique_argmin`,
  `Papers.arxiv_2311_17623.supRightDerivMoment_pos_of_unique_argmin`: local and uniform `s`-th
  right-derivative moments and their positivity under minimizer uniqueness.
* `Papers.arxiv_2311_17623.sup_smallestConvexMEstimator_sub_poly_bound`,
  `Papers.arxiv_2311_17623.inf_smallestConvexMEstimator_sub_poly_bound`,
  `Papers.arxiv_2311_17623.sup_abs_smallestConvexMEstimator_sub_poly_bound`: Theorem 2.
* `Papers.arxiv_2311_17623.convergesRCompletely_of_uniformMoment`,
  `Papers.arxiv_2311_17623.convergesRQuickly_of_localMoment`,
  `Papers.arxiv_2311_17623.limsup_poly_tail_bounds_of_scaled_rightDeriv`,
  `Papers.arxiv_2311_17623.tight_poly_sup_abs_of_tendsto_atTop`,
  `Papers.arxiv_2311_17623.tight_poly_sup_and_inf_of_tendsto_atTop`: Corollaries 5–7 and
  Remark `\label{conj}` tightness analogue.

## Source correspondence

* `supremal.tex`, Section 6.

## Formalization notes

* `supremal.tex`, line 822, equation `(59)`: the compiled RHS writes `R_s(x)` instead of
  `R_s(-x)`. Repaired in `inf_smallestConvexMEstimator_sub_poly_bound` (counterexample in
  `ErrataCounterexamples.lean`).
* `supremal.tex`, line 864, Corollary 5 (`\label{gamma}`, `(65)`): for `γ < 0`, the bound
  `r < (1 / 2 - γ) * s` exceeds `s / 2`. Repaired to `r < (1 / 2 - max γ 0) * s` in
  `convergesRCompletely_of_uniformMoment` (counterexample `counterexample_corollary_5_neg_gamma` in
  `HeavyTailErrata.lean`).
* `supremal.tex`, line 901, equation `(68)`: the compiled RHS writes `2 K_s \Delta(x)^2` instead
  of `2 K_s \Delta(x)^{-s}`. Repaired in `limsup_poly_tail_bounds_of_scaled_rightDeriv`
  (counterexample in `ErrataCounterexamples.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_17623

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

/-! ### 1. Local and uniform `s`-th right-derivative moments (`Section 6`, `(57)`, `(64)`) -/

section RightDerivMoments

/-- The `s`-th absolute right-derivative moment `R_s(x) = ∫ |D^+ h(y, m + x)|^s dQ(y)`
(Ferger `arXiv:2311.17623v1`, Section 6, `(57)`). -/
@[expose] def rightDerivMoment {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x : ℝ) : ℝ :=
  ∫ y, |rightDeriv (h y) (m + x)| ^ s ∂Q

/-- Unfolding lemma for `rightDerivMoment`. -/
theorem rightDerivMoment_def {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x : ℝ) :
    rightDerivMoment Q h m s x = ∫ y, |rightDeriv (h y) (m + x)| ^ s ∂Q := rfl

/-- Local `s`-th absolute right-derivative moment condition `(57)`: there exists `x₀ > 0` such
that `|D^+ h(y, m + x)|^s` is `Q`-integrable for all `x ∈ [-x₀, x₀]`. -/
def HasLocalRightDerivMoment {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x₀ : ℝ) : Prop :=
  0 < x₀ ∧ ∀ x ∈ Set.Icc (-x₀) x₀, Integrable (fun y ↦ |rightDeriv (h y) (m + x)| ^ s) Q

/-- Unfolding lemma for `HasLocalRightDerivMoment`. -/
theorem hasLocalRightDerivMoment_def {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x₀ : ℝ) :
    HasLocalRightDerivMoment Q h m s x₀ ↔
      0 < x₀ ∧ ∀ x ∈ Set.Icc (-x₀) x₀, Integrable (fun y ↦ |rightDeriv (h y) (m + x)| ^ s) Q :=
  Iff.rfl

/-- Uniform supremum `L_s = sup_{|x| ≤ x₀} R_s(x)` (Ferger `arXiv:2311.17623v1`, `(64)`). -/
@[expose] def supRightDerivMoment {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x₀ : ℝ) : ℝ :=
  sSup ((fun x ↦ rightDerivMoment Q h m s x) '' Set.Icc (-x₀) x₀)

/-- Unfolding lemma for `supRightDerivMoment`. -/
theorem supRightDerivMoment_def {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x₀ : ℝ) :
    supRightDerivMoment Q h m s x₀ =
      sSup ((fun x ↦ rightDerivMoment Q h m s x) '' Set.Icc (-x₀) x₀) := rfl

/-- Uniform `s`-th absolute right-derivative moment condition `(64)`: `HasLocalRightDerivMoment`
together with boundedness above of `{R_s(x) | x ∈ [-x₀, x₀]}`. -/
def HasUniformRightDerivMoment {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x₀ : ℝ) : Prop :=
  HasLocalRightDerivMoment Q h m s x₀ ∧
    BddAbove ((fun x ↦ rightDerivMoment Q h m s x) '' Set.Icc (-x₀) x₀)

/-- Unfolding lemma for `HasUniformRightDerivMoment`. -/
theorem hasUniformRightDerivMoment_def {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x₀ : ℝ) :
    HasUniformRightDerivMoment Q h m s x₀ ↔
      HasLocalRightDerivMoment Q h m s x₀ ∧
        BddAbove ((fun x ↦ rightDerivMoment Q h m s x) '' Set.Icc (-x₀) x₀) :=
  Iff.rfl

/-- `rightDerivMoment Q h m s x` is always nonnegative. -/
theorem rightDerivMoment_nonneg {S : Type*} [MeasurableSpace S] (Q : Measure S)
    (h : S → ℝ → ℝ) (m s x : ℝ) :
    0 ≤ rightDerivMoment Q h m s x :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) s

/-- Under `HasUniformRightDerivMoment`,
`rightDerivMoment Q h m s x ≤ supRightDerivMoment Q h m s x₀` for every `x ∈ [-x₀, x₀]`. -/
theorem rightDerivMoment_le_supRightDerivMoment {S : Type*} [MeasurableSpace S]
    {Q : Measure S} {h : S → ℝ → ℝ} {m s x₀ : ℝ}
    (hunif : HasUniformRightDerivMoment Q h m s x₀) {x : ℝ} (hx : x ∈ Set.Icc (-x₀) x₀) :
    rightDerivMoment Q h m s x ≤ supRightDerivMoment Q h m s x₀ :=
  le_csSup hunif.2 (mem_image_of_mem _ hx)

/-- Under `HasUniformRightDerivMoment`, `0 ≤ supRightDerivMoment Q h m s x₀`. -/
theorem supRightDerivMoment_nonneg {S : Type*} [MeasurableSpace S]
    {Q : Measure S} {h : S → ℝ → ℝ} {m s x₀ : ℝ}
    (hunif : HasUniformRightDerivMoment Q h m s x₀) :
    0 ≤ supRightDerivMoment Q h m s x₀ :=
  (rightDerivMoment_nonneg Q h m s 0).trans
    (rightDerivMoment_le_supRightDerivMoment hunif ⟨by linarith [hunif.1.1], hunif.1.1.le⟩)

end RightDerivMoments

/-! ### 2. Private analytic and probabilistic helpers -/

section Helpers

private lemma hasLaw_comp_of_measurable {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω} {Q : Measure S} {Y : Ω → S} (hY : Measurable Y) (hYt : HasLaw Y Q P)
    {g : S → ℝ} (hg : Measurable g) :
    HasLaw (fun ω ↦ g (Y ω)) (Q.map g) P :=
  ⟨(hg.comp hY).aemeasurable, by
    change P.map (g ∘ Y) = Q.map g; rw [← Measure.map_map hg hY, hYt.map_eq]⟩

private lemma measureReal_mono_ae_of_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A B : Set Ω} (h : A ≤ᵐ[P] B) :
    P.real A ≤ P.real B :=
  ENNReal.toReal_mono (measure_ne_top P B) (measure_mono_ae h)

private lemma memLp_of_integrable_abs_rpow {S : Type*} [MeasurableSpace S] {Q : Measure S}
    {f : S → ℝ} (hf : Measurable f) {s : ℝ} (hs : 1 ≤ s)
    (hint : Integrable (fun y ↦ |f y| ^ s) Q) :
    MemLp f (ENNReal.ofReal s) Q := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  refine (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hs0) ENNReal.ofReal_ne_top).mp ?_
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hs0.le] using hint

private lemma integrable_abs_rpow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : Ω → ℝ} {s : ℝ} (hs : 0 < s) (hf : MemLp f (ENNReal.ofReal s) P) :
    Integrable (fun ω ↦ |f ω| ^ s) P := by
  have h1 := (integrable_norm_rpow_iff hf.aestronglyMeasurable
    (ENNReal.ofReal_ne_zero_iff.mpr hs) ENNReal.ofReal_ne_top).mpr hf
  simpa [Real.norm_eq_abs, ENNReal.toReal_ofReal hs.le] using h1

private lemma abs_integral_rpow_le_integral_abs_rpow {S : Type*} [MeasurableSpace S]
    {Q : Measure S} [IsProbabilityMeasure Q] {f : S → ℝ} (hf : Measurable f)
    {s : ℝ} (hs : 1 ≤ s) (hint : Integrable (fun y ↦ |f y| ^ s) Q) :
    |∫ y, f y ∂Q| ^ s ≤ ∫ y, |f y| ^ s ∂Q := by
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hint_f : Integrable f Q :=
    ((memLp_of_integrable_abs_rpow hf hs hint).mono_exponent
      (by simpa using ENNReal.ofReal_le_ofReal hs)).integrable le_rfl
  have hconv : ConvexOn ℝ (Ici 0) (fun x : ℝ ↦ x ^ s) := convexOn_rpow hs
  have hjensen := hconv.map_integral_le
    (continuous_id.rpow_const fun _ ↦ Or.inr hs0.le).continuousOn isClosed_Ici
    (Eventually.of_forall fun _ ↦ abs_nonneg _) hint_f.norm hint
  exact (Real.rpow_le_rpow (abs_nonneg _) abs_integral_le_integral_abs hs0.le).trans hjensen

private lemma integral_abs_sub_integral_rpow_le {S : Type*} [MeasurableSpace S]
    {Q : Measure S} [IsProbabilityMeasure Q] {f : S → ℝ} (hf : Measurable f)
    {s : ℝ} (hs : 1 ≤ s) (hint : Integrable (fun y ↦ |f y| ^ s) Q) :
    ∫ y, |f y - ∫ z, f z ∂Q| ^ s ∂Q ≤ (2 : ℝ) ^ s * ∫ y, |f y| ^ s ∂Q := by
  set μ : ℝ := ∫ z, f z ∂Q
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hint_lhs : Integrable (fun y ↦ |f y - μ| ^ s) Q :=
    integrable_abs_rpow_of_memLp hs0 ((memLp_of_integrable_abs_rpow hf hs hint).sub (memLp_const μ))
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
  have hj := abs_integral_rpow_le_integral_abs_rpow hf hs hint
  have h2 : (2 : ℝ) ^ (s - 1) * ((∫ y, |f y| ^ s ∂Q) + |μ| ^ s) ≤
      (2 : ℝ) ^ (s - 1) * (2 * ∫ y, |f y| ^ s ∂Q) :=
    mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  refine h1.trans (h2.trans_eq ?_)
  have hsplit : (2 : ℝ) ^ s = (2 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (1 : ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring
  rw [hsplit, Real.rpow_one]; ring

private lemma unique_argmin_of_linearRightDerivLowerBound {M : ℝ → ℝ} (hM : ConvexOn ℝ univ M)
    {m c δ : ℝ} (hm : m ∈ argminSet M) (hlb : HasLinearRightDerivLowerBound M m c δ) :
    argminSet M = {m} := by
  obtain ⟨hc_pos, hδ_pos, _⟩ := (hasLinearRightDerivLowerBound_def _ _ _ _).mp hlb
  ext t; rw [mem_singleton_iff]
  refine ⟨fun ht ↦ ?_, fun htm ↦ htm ▸ hm⟩
  by_contra hne
  rcases lt_trichotomy t m with hlt | rfl | hgt
  · set x : ℝ := min (m - t) δ
    have hx_pos : 0 < x := lt_min (sub_pos.mpr hlt) hδ_pos
    have hdlb := min_rightDeriv_ge_of_linearLowerBound hM hm hlb ⟨hx_pos, min_le_right _ _⟩
    have hneg_pos : 0 < -rightDeriv M (m - x) :=
      (mul_pos hc_pos hx_pos).trans_le (hdlb.trans (min_le_right _ _))
    have ht_le : t ≤ m - x := by have : x ≤ m - t := min_le_left _ _; linarith
    have hmono := monotone_rightDeriv hM ht_le
    have ht_nn : 0 ≤ rightDeriv M t := ((mem_argminSet_iff_deriv hM t).mp ht).2
    linarith
  · exact hne rfl
  · set x : ℝ := min (t - m) δ / 2
    have hx_pos : 0 < x := half_pos (lt_min (sub_pos.mpr hgt) hδ_pos)
    have hx_le_δ : x ≤ δ := (half_le_self (lt_min (sub_pos.mpr hgt) hδ_pos).le).trans
      (min_le_right _ _)
    have hdlb := min_rightDeriv_ge_of_linearLowerBound hM hm hlb ⟨hx_pos, hx_le_δ⟩
    have hpos : 0 < rightDeriv M (m + x) :=
      (mul_pos hc_pos hx_pos).trans_le (hdlb.trans (min_le_left _ _))
    have hmx_lt : m + x < t := by
      have h1 : x < min (t - m) δ := half_lt_self (lt_min (sub_pos.mpr hgt) hδ_pos)
      have h2 : min (t - m) δ ≤ t - m := min_le_left _ _
      linarith
    have hle_ld := rightDeriv_le_leftDeriv_of_lt hM hmx_lt
    have hld_np : leftDeriv M t ≤ 0 := ((mem_argminSet_iff_deriv hM t).mp ht).1
    linarith

private lemma limsup_le_of_eventually_le_tendsto {u v : ℕ → ℝ} {L : ℝ}
    (hu_nn : ∀ n, 0 ≤ u n) (hu_le : ∀ n, u n ≤ 1)
    (huv : ∀ᶠ n in atTop, u n ≤ v n) (hv : Tendsto v atTop (𝓝 L)) :
    limsup u atTop ≤ L := by
  have hb_above : IsBoundedUnder (· ≤ ·) atTop u :=
    ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ hu_le n⟩⟩
  have hb_below : IsCoboundedUnder (· ≤ ·) atTop u :=
    ⟨0, fun a ha ↦ by
      obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp ha
      exact (hu_nn n₀).trans (hn₀ n₀ le_rfl)⟩
  exact (limsup_le_limsup huv hb_below hv.isBoundedUnder_le).trans_eq hv.limsup_eq

end Helpers

/-! ### 3. Theorem 2: Polynomial supremal tail inequalities (`\label{poly}`, `(58)`–`(60)`) -/

section PolynomialTailBounds

private lemma cesaroAverage_moment_poly_bound
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    {g : S → ℝ} (hg_meas : Measurable g) (hg_int : Integrable g Q)
    (hg_mean : ∫ y, g y ∂Q = 0)
    {s R : ℝ} (hs : 2 ≤ s) (hg_rpow : Integrable (fun y ↦ |g y| ^ s) Q)
    (hg_mom : ∫ y, |g y| ^ s ∂Q ≤ (2 : ℝ) ^ s * R)
    {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hη : 0 < η) :
    P.real {ω | ∃ k ≥ n, η ≤ cesaroAverage (fun i ω ↦ g (X i ω)) (k - 1) ω} ≤
      (2 : ℝ) ^ s * marcinkiewiczZygmundConst s * R * (η ^ (-s)) * ((n : ℝ) ^ (-s / 2)) := by
  have hs1 : 1 ≤ s := by linarith
  let ξ : ℕ → Ω → ℝ := fun i ω ↦ g (X i ω)
  have hξ_meas : ∀ i, Measurable (ξ i) := fun i ↦ hg_meas.comp (hX i)
  have hξ_indep : iIndepFun ξ P := hindep.comp (fun _ ↦ g) (fun _ ↦ hg_meas)
  have hξ_law : ∀ i, HasLaw (ξ i) (Q.map g) P := fun i ↦
    hasLaw_comp_of_measurable (hX i) (hlaw i) hg_meas
  have hξ_ident : ∀ i, IdentDistrib (ξ i) (ξ 0) P P := fun i ↦ (hξ_law i).identDistrib (hξ_law 0)
  have hg_memLp : MemLp g (ENNReal.ofReal s) Q :=
    memLp_of_integrable_abs_rpow hg_meas hs1 hg_rpow
  have hg_int_Q : Integrable id (Q.map g) :=
    (integrable_map_measure aestronglyMeasurable_id hg_meas.aemeasurable).mpr hg_int
  have hξ_mean : ∀ i, ∫ ω, ξ i ω ∂P = 0 := by
    intro i; rw [(hξ_law i).integral_eq]; change ∫ y, id y ∂(Q.map g) = 0
    rw [integral_map hg_meas.aemeasurable measurable_id.aestronglyMeasurable]; exact hg_mean
  have hid_memLp : MemLp id (ENNReal.ofReal s) (Q.map g) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hg_meas.aemeasurable).mpr hg_memLp
  have hξ0_memLp : MemLp (ξ 0) (ENNReal.ofReal s) P := by
    have hmap : MemLp id (ENNReal.ofReal s) (P.map (ξ 0)) := by
      rwa [(hξ_law 0).map_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id (hξ_meas 0).aemeasurable).mp hmap
  have hmax := measureReal_exists_cesaroAverage_ge_le_moment hξ_meas hξ_indep hξ_law hg_int_Q
    hs1 hid_memLp hn hη
  have hmz := integral_abs_sum_rpow_le_mz hξ_indep hξ_ident hξ_mean hs hξ0_memLp n
  have hξ0_mom : ∫ ω, |ξ 0 ω| ^ s ∂P ≤ (2 : ℝ) ^ s * R := by
    have hmeas_rpow : Measurable (fun u : ℝ ↦ |u| ^ s) := continuous_abs.measurable.pow_const s
    rw [show (fun ω ↦ |ξ 0 ω| ^ s) = (fun u : ℝ ↦ |u| ^ s) ∘ ξ 0 from rfl,
      (hξ_law 0).integral_comp hmeas_rpow.aestronglyMeasurable,
      integral_map hg_meas.aemeasurable hmeas_rpow.aestronglyMeasurable]
    exact hg_mom
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  refine hmax.trans ?_
  have hstep1 : η ^ (-s) * (n : ℝ) ^ (-s) * ∫ ω, |∑ i ∈ Finset.range n, ξ i ω| ^ s ∂P ≤
      η ^ (-s) * (n : ℝ) ^ (-s) *
        (marcinkiewiczZygmundConst s * (n : ℝ) ^ (s / 2) * ((2 : ℝ) ^ s * R)) :=
    mul_le_mul_of_nonneg_left (hmz.trans (mul_le_mul_of_nonneg_left hξ0_mom
      (mul_nonneg (marcinkiewiczZygmundConst_pos hs).le (Real.rpow_nonneg hn_pos.le _))))
      (by positivity)
  refine hstep1.trans_eq ?_
  have hn_combine : (n : ℝ) ^ (-s) * (n : ℝ) ^ (s / 2) = (n : ℝ) ^ (-s / 2) := by
    rw [← Real.rpow_add hn_pos]; congr 1; ring
  calc η ^ (-s) * (n : ℝ) ^ (-s) *
          (marcinkiewiczZygmundConst s * (n : ℝ) ^ (s / 2) * ((2 : ℝ) ^ s * R))
      = (2 : ℝ) ^ s * marcinkiewiczZygmundConst s * R * η ^ (-s) *
          ((n : ℝ) ^ (-s) * (n : ℝ) ^ (s / 2)) := by ring
    _ = (2 : ℝ) ^ s * marcinkiewiczZygmundConst s * R * η ^ (-s) * ((n : ℝ) ^ (-s / 2)) := by
        rw [hn_combine]

/-- **Theorem 2, inequality `(58)`** (Ferger `arXiv:2311.17623v1`):
upper-tail polynomial supremal bound for `sup_{k ≥ n} (m̂_k - m)`. -/
theorem sup_smallestConvexMEstimator_sub_poly_bound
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
    {s x₀ : ℝ} (hs : 2 ≤ s) (hmom : HasLocalRightDerivMoment Q h m s x₀)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioc 0 x₀) :
    P.real {ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m} ≤
      (2 : ℝ) ^ s * marcinkiewiczZygmundConst s * rightDerivMoment Q h m s x *
        ((rightDeriv (criterionFun Q h t₀) (m + x)) ^ (-s)) * ((n : ℝ) ^ (-s / 2)) := by
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  set η : ℝ := rightDeriv (criterionFun Q h t₀) (m + x)
  have hη_pos : 0 < η :=
    lt_of_lt_of_le (min_rightDeriv_pos_of_unique_argmin hM_cvx huniq hx.1) (min_le_left _ _)
  have hs1 : 1 ≤ s := by linarith
  have hint_rpow := hmom.2 x ⟨by linarith [hx.1, hmom.1], hx.2⟩
  let g : S → ℝ := fun y ↦ -(rightDeriv (h y) (m + x) - η)
  have hg_meas : Measurable g :=
    ((measurable_rightDeriv hmeas hcvx (m + x)).sub measurable_const).neg
  have hg_int : Integrable g Q := ((hint (m + x)).1.sub (integrable_const η)).neg
  have hg_mean : ∫ y, g y ∂Q = 0 := by
    dsimp [g, η]
    rw [integral_neg, integral_sub (hint (m + x)).1 (integrable_const _),
      rightDeriv_criterionFun Q h hmeas hcvx hint t₀ (m + x), integral_const,
      probReal_univ, one_smul, sub_self, neg_zero]
  have hg_rpow : Integrable (fun y ↦ |g y| ^ s) Q := by
    have hfun : (fun y ↦ |g y| ^ s) = fun y ↦ |rightDeriv (h y) (m + x) - η| ^ s := by
      ext y; dsimp [g]; rw [abs_neg]
    rw [hfun]
    exact integrable_abs_rpow_of_memLp (by linarith)
      ((memLp_of_integrable_abs_rpow (measurable_rightDeriv hmeas hcvx (m + x)) hs1 hint_rpow).sub
        (memLp_const η))
  have hg_mom : ∫ y, |g y| ^ s ∂Q ≤ (2 : ℝ) ^ s * rightDerivMoment Q h m s x := by
    have hfun : (fun y : S ↦ |g y| ^ s) =
        fun y : S ↦ |rightDeriv (h y) (m + x) - ∫ z, rightDeriv (h z) (m + x) ∂Q| ^ s := by
      ext y; dsimp [g, η]; rw [abs_neg, rightDeriv_criterionFun Q h hmeas hcvx hint t₀ (m + x)]
    rw [hfun, rightDerivMoment_def]
    exact integral_abs_sub_integral_rpow_le (measurable_rightDeriv hmeas hcvx (m + x)) hs1 hint_rpow
  have h_ae_sub : {ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m} ≤ᵐ[P]
      {ω | ∃ k ≥ n, η ≤ cesaroAverage (fun i ω ↦ g (X i ω)) (k - 1) ω} := by
    have hall : ∀ᵐ ω ∂P, ∀ k ≥ n,
        (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
          BddBelow (argminSet (empiricalCriterion h t₀ X k ω)) :=
      ae_all_iff.mpr fun k ↦
        if hk : n ≤ k then (hemp k (hn.trans hk)).mono fun ω hω _ ↦ hω
        else Eventually.of_forall fun _ h ↦ absurd h hk
    filter_upwards [hall] with ω hω ⟨k, hk, hlt⟩
    have hk1 : 1 ≤ k := hn.trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hlt' : m + x < smallestConvexMEstimator h t₀ X k ω := by linarith
    rw [smallestConvexMEstimator_def,
      lt_smallestArgmin_iff_rightDeriv_neg (convexOn_empiricalCriterion h t₀ X hcvx k ω)
        (hω k hk).1 (hω k hk).2 (m + x),
      rightDeriv_empiricalCriterion h t₀ X hcvx k ω] at hlt'
    refine ⟨k, hk, ?_⟩
    rw [cesaroAverage_def, Nat.sub_add_cancel hk1, one_div, inv_mul_eq_div, le_div_iff₀ hk_pos]
    have hsum_neg : ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m + x) < 0 := by
      nlinarith [div_pos one_pos hk_pos]
    have hsum_eq : ∑ i ∈ Finset.range k, g (X i ω) =
        (k : ℝ) * η - ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m + x) := by
      simp only [g, neg_sub, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    rw [hsum_eq]; linarith
  exact (measureReal_mono_ae_of_le h_ae_sub).trans
    (cesaroAverage_moment_poly_bound hX hindep hlaw hg_meas hg_int hg_mean hs hg_rpow hg_mom hn
      hη_pos)

/-- **Theorem 2, repaired inequality `(59)`** (Ferger `arXiv:2311.17623v1`):
lower-tail polynomial supremal bound for `inf_{k ≥ n} (m̂_k - m)`, with the repaired moment
factor `R_s(-x) = rightDerivMoment Q h m s (-x)`. -/
theorem inf_smallestConvexMEstimator_sub_poly_bound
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
    {s x₀ : ℝ} (hs : 2 ≤ s) (hmom : HasLocalRightDerivMoment Q h m s x₀)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioc 0 x₀) :
    P.real {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x} ≤
      (2 : ℝ) ^ s * marcinkiewiczZygmundConst s * rightDerivMoment Q h m s (-x) *
        ((-rightDeriv (criterionFun Q h t₀) (m - x)) ^ (-s)) * ((n : ℝ) ^ (-s / 2)) := by
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  set η : ℝ := -rightDeriv (criterionFun Q h t₀) (m - x)
  have hη_pos : 0 < η :=
    lt_of_lt_of_le (min_rightDeriv_pos_of_unique_argmin hM_cvx huniq hx.1) (min_le_right _ _)
  have hs1 : 1 ≤ s := by linarith
  have hint_rpow : Integrable (fun y ↦ |rightDeriv (h y) (m - x)| ^ s) Q := by
    simpa [sub_eq_add_neg] using hmom.2 (-x) ⟨neg_le_neg hx.2, by linarith [hx.1, hmom.1]⟩
  let g : S → ℝ := fun y ↦ rightDeriv (h y) (m - x) - rightDeriv (criterionFun Q h t₀) (m - x)
  have hg_meas : Measurable g :=
    (measurable_rightDeriv hmeas hcvx (m - x)).sub measurable_const
  have hg_int : Integrable g Q := (hint (m - x)).1.sub (integrable_const _)
  have hg_mean : ∫ y, g y ∂Q = 0 := by
    dsimp [g]
    rw [integral_sub (hint (m - x)).1 (integrable_const _),
      rightDeriv_criterionFun Q h hmeas hcvx hint t₀ (m - x), integral_const,
      probReal_univ, one_smul, sub_self]
  have hg_rpow : Integrable (fun y ↦ |g y| ^ s) Q :=
    integrable_abs_rpow_of_memLp (by linarith)
      ((memLp_of_integrable_abs_rpow (measurable_rightDeriv hmeas hcvx (m - x)) hs1 hint_rpow).sub
        (memLp_const _))
  have hg_mom : ∫ y, |g y| ^ s ∂Q ≤ (2 : ℝ) ^ s * rightDerivMoment Q h m s (-x) := by
    have hfun : (fun y : S ↦ |g y| ^ s) =
        fun y : S ↦ |rightDeriv (h y) (m - x) - ∫ z, rightDeriv (h z) (m - x) ∂Q| ^ s := by
      ext y; dsimp [g]; rw [rightDeriv_criterionFun Q h hmeas hcvx hint t₀ (m - x)]
    rw [hfun, rightDerivMoment_def]
    simpa [sub_eq_add_neg] using
      integral_abs_sub_integral_rpow_le (measurable_rightDeriv hmeas hcvx (m - x)) hs1 hint_rpow
  have h_ae_sub : {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x} ≤ᵐ[P]
      {ω | ∃ k ≥ n, η ≤ cesaroAverage (fun i ω ↦ g (X i ω)) (k - 1) ω} := by
    have hall : ∀ᵐ ω ∂P, ∀ k ≥ n,
        (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
          BddBelow (argminSet (empiricalCriterion h t₀ X k ω)) :=
      ae_all_iff.mpr fun k ↦
        if hk : n ≤ k then (hemp k (hn.trans hk)).mono fun ω hω _ ↦ hω
        else Eventually.of_forall fun _ h ↦ absurd h hk
    filter_upwards [hall] with ω hω ⟨k, hk, hlt⟩
    have hk1 : 1 ≤ k := hn.trans hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hle : smallestConvexMEstimator h t₀ X k ω ≤ m - x := by linarith
    rw [smallestConvexMEstimator_def,
      smallestArgmin_le_iff_rightDeriv_nonneg (convexOn_empiricalCriterion h t₀ X hcvx k ω)
        (hω k hk).1 (hω k hk).2 (m - x),
      rightDeriv_empiricalCriterion h t₀ X hcvx k ω] at hle
    refine ⟨k, hk, ?_⟩
    rw [cesaroAverage_def, Nat.sub_add_cancel hk1, one_div, inv_mul_eq_div, le_div_iff₀ hk_pos]
    have hsum_nn : 0 ≤ ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m - x) := by
      nlinarith [div_pos one_pos hk_pos]
    have hsum_eq : ∑ i ∈ Finset.range k, g (X i ω) =
        ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) (m - x) + (k : ℝ) * η := by
      simp only [g, η, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
    rw [hsum_eq]; linarith
  exact (measureReal_mono_ae_of_le h_ae_sub).trans
    (cesaroAverage_moment_poly_bound hX hindep hlaw hg_meas hg_int hg_mean hs hg_rpow hg_mom hn
      hη_pos)

/-- **Theorem 2, inequality `(60)`** (Ferger `arXiv:2311.17623v1`):
two-sided polynomial supremal tail bound for `sup_{k ≥ n} |m̂_k - m|`. -/
theorem sup_abs_smallestConvexMEstimator_sub_poly_bound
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
    {s x₀ : ℝ} (hs : 2 ≤ s) (hmom : HasLocalRightDerivMoment Q h m s x₀)
    {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : x ∈ Set.Ioc 0 x₀) :
    P.real {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h t₀ X k ω - m|} ≤
      (2 : ℝ) ^ (s + 1) * marcinkiewiczZygmundConst s *
        max (rightDerivMoment Q h m s x) (rightDerivMoment Q h m s (-x)) *
        ((min (rightDeriv (criterionFun Q h t₀) (m + x))
          (-rightDeriv (criterionFun Q h t₀) (m - x))) ^ (-s)) *
        ((n : ℝ) ^ (-s / 2)) := by
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  set μ : ℝ := max (rightDerivMoment Q h m s x) (rightDerivMoment Q h m s (-x))
  set d : ℝ := min (rightDeriv (criterionFun Q h t₀) (m + x))
    (-rightDeriv (criterionFun Q h t₀) (m - x))
  have hd_pos : 0 < d := min_rightDeriv_pos_of_unique_argmin hM_cvx huniq hx.1
  have hB_nn : 0 ≤ marcinkiewiczZygmundConst s := (marcinkiewiczZygmundConst_pos hs).le
  have h2s_nn : 0 ≤ (2 : ℝ) ^ s := Real.rpow_nonneg (by norm_num) s
  have hn_nn : 0 ≤ (n : ℝ) ^ (-s / 2) := Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hunion : {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h t₀ X k ω - m|} ⊆
      {ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m} ∪
        {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x} := by
    rintro ω ⟨k, hk, hlt⟩; rw [lt_abs] at hlt
    rcases hlt with h1 | h2
    · exact Or.inl ⟨k, hk, h1⟩
    · exact Or.inr ⟨k, hk, by linarith⟩
  have h1 := sup_smallestConvexMEstimator_sub_poly_bound hmeas hcvx hint huniq hX hindep hlaw
    hemp hs hmom hn hx
  have h2 := inf_smallestConvexMEstimator_sub_poly_bound hmeas hcvx hint huniq hX hindep hlaw
    hemp hs hmom hn hx
  have hmon1 :
      (2 : ℝ) ^ s * marcinkiewiczZygmundConst s * rightDerivMoment Q h m s x *
        ((rightDeriv (criterionFun Q h t₀) (m + x)) ^ (-s)) * ((n : ℝ) ^ (-s / 2)) ≤
      (2 : ℝ) ^ s * marcinkiewiczZygmundConst s * μ * (d ^ (-s)) * ((n : ℝ) ^ (-s / 2)) := by
    have hprod := mul_le_mul (le_max_left _ _ : rightDerivMoment Q h m s x ≤ μ)
      (Real.rpow_le_rpow_of_nonpos hd_pos (min_le_left _ _) (by linarith [hs] : -s ≤ 0))
      (Real.rpow_nonneg (lt_of_lt_of_le hd_pos (min_le_left _ _)).le _)
      ((rightDerivMoment_nonneg Q h m s x).trans (le_max_left _ _))
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hB_nn) h2s_nn
    exact mul_le_mul_of_nonneg_right (by simpa [mul_assoc] using h3) hn_nn
  have hmon2 :
      (2 : ℝ) ^ s * marcinkiewiczZygmundConst s * rightDerivMoment Q h m s (-x) *
        ((-rightDeriv (criterionFun Q h t₀) (m - x)) ^ (-s)) * ((n : ℝ) ^ (-s / 2)) ≤
      (2 : ℝ) ^ s * marcinkiewiczZygmundConst s * μ * (d ^ (-s)) * ((n : ℝ) ^ (-s / 2)) := by
    have hprod := mul_le_mul (le_max_right _ _ : rightDerivMoment Q h m s (-x) ≤ μ)
      (Real.rpow_le_rpow_of_nonpos hd_pos (min_le_right _ _) (by linarith [hs] : -s ≤ 0))
      (Real.rpow_nonneg (lt_of_lt_of_le hd_pos (min_le_right _ _)).le _)
      ((rightDerivMoment_nonneg Q h m s (-x)).trans (le_max_right _ _))
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hB_nn) h2s_nn
    exact mul_le_mul_of_nonneg_right (by simpa [mul_assoc] using h3) hn_nn
  calc P.real {ω | ∃ k ≥ n, x < |smallestConvexMEstimator h t₀ X k ω - m|}
      ≤ P.real ({ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m} ∪
          {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x}) :=
        measureReal_mono hunion
    _ ≤ P.real {ω | ∃ k ≥ n, x < smallestConvexMEstimator h t₀ X k ω - m} +
          P.real {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -x} :=
        measureReal_union_le _ _
    _ ≤ (2 : ℝ) ^ s * marcinkiewiczZygmundConst s * μ * (d ^ (-s)) * ((n : ℝ) ^ (-s / 2)) +
          (2 : ℝ) ^ s * marcinkiewiczZygmundConst s * μ * (d ^ (-s)) * ((n : ℝ) ^ (-s / 2)) :=
        add_le_add (h1.trans hmon1) (h2.trans hmon2)
    _ = (2 : ℝ) ^ (s + 1) * marcinkiewiczZygmundConst s * μ * (d ^ (-s)) *
          ((n : ℝ) ^ (-s / 2)) := by
        rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one]; ring

end PolynomialTailBounds

/-! ### 4. Corollaries 5, 6, and 7 (`Section 6`, `(65)`–`(68)`) -/

section PolynomialCorollaries

private lemma measurable_smallestConvexMEstimator_of_all
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {P : Measure Ω}
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) {t₀ : ℝ}
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω))) (k : ℕ) :
    AEMeasurable (smallestConvexMEstimator h t₀ X k) P := by
  by_cases hk : k = 0
  · subst hk
    have hconst : smallestConvexMEstimator h t₀ X 0 = fun _ ↦ smallestArgmin (fun _ ↦ 0) := by
      ext ω; simp only [smallestConvexMEstimator_def]; congr 1; ext t; simp [empiricalCriterion_def]
    rw [hconst]; exact aemeasurable_const
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    suffices hnull : NullMeasurable (smallestConvexMEstimator h t₀ X k) P from hnull.aemeasurable
    intro s hs
    have hgen : MeasurableSet[MeasurableSpace.generateFrom (Set.range Set.Ioi)] s := by
      rwa [← borel_eq_generateFrom_Ioi]
    refine MeasurableSpace.generateFrom_induction
      (p := fun u _ ↦ NullMeasurableSet ((smallestConvexMEstimator h t₀ X k) ⁻¹' u) P)
      (range Ioi) ?_ ?_ ?_ ?_ s hgen
    · rintro _ ⟨t, rfl⟩ _
      have hrd_meas : Measurable (fun ω ↦ rightDeriv (empiricalCriterion h t₀ X k ω) t) := by
        have heq : (fun ω ↦ rightDeriv (empiricalCriterion h t₀ X k ω) t) =
            fun ω ↦ (1 / (k : ℝ)) * ∑ i ∈ Finset.range k, rightDeriv (h (X i ω)) t := by
          ext ω; exact rightDeriv_empiricalCriterion h t₀ X hcvx k ω t
        rw [heq]
        exact measurable_const.mul (Finset.measurable_fun_sum _ fun i _ ↦
          (measurable_rightDeriv hmeas hcvx t).comp (hX i))
      have hae_set : (smallestConvexMEstimator h t₀ X k) ⁻¹' Ioi t =ᵐ[P]
          {ω | rightDeriv (empiricalCriterion h t₀ X k ω) t < 0} := by
        filter_upwards [hemp k hk1] with ω hω
        simp only [mem_preimage, mem_Ioi, smallestConvexMEstimator_def]
        exact lt_smallestArgmin_iff_rightDeriv_neg
          (convexOn_empiricalCriterion h t₀ X hcvx k ω) hω.1 hω.2 t
      exact (hrd_meas measurableSet_Iio).nullMeasurableSet.congr hae_set.symm
    · exact nullMeasurableSet_empty
    · intro u _ ih; exact ih.compl
    · intro f _ ih
      rw [Set.preimage_iUnion]
      exact NullMeasurableSet.iUnion ih

private lemma aemeasurable_lastExitTime_of_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Z : ℕ → Ω → ℝ} (hZ : ∀ k, AEMeasurable (Z k) P) (m ε : ℝ) :
    AEMeasurable (lastExitTime Z m ε) P := by
  suffices hnull : NullMeasurable (lastExitTime Z m ε) P from hnull.aemeasurable
  have hge_null : ∀ N : ℕ, 1 ≤ N → NullMeasurableSet {ω | (N : ℕ∞) ≤ lastExitTime Z m ε ω} P := by
    intro N hN1
    have heq : {ω | (N : ℕ∞) ≤ lastExitTime Z m ε ω} =
        ⋃ (k : ℕ) (_ : N ≤ k + 1), {ω | ε < |Z k ω - m|} := by
      ext ω; simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
      exact coe_le_lastExitTime_iff Z m ε ω hN1
    rw [heq]
    refine NullMeasurableSet.iUnion fun k ↦ NullMeasurableSet.iUnion fun _ ↦ ?_
    exact ((continuous_abs.measurable.comp (measurable_id.sub measurable_const)).comp_aemeasurable
      (hZ k)).nullMeasurable measurableSet_Ioi
  have hpt_null : ∀ x : ℕ∞, NullMeasurableSet ((lastExitTime Z m ε) ⁻¹' {x}) P := by
    intro x
    induction x with
    | top =>
      have heq : (lastExitTime Z m ε) ⁻¹' {⊤} =
          ⋂ n : ℕ, {ω | ((n + 1 : ℕ) : ℕ∞) ≤ lastExitTime Z m ε ω} := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_ofPred_eq]
        refine ⟨fun h n ↦ by simp [h], fun hall ↦ ?_⟩
        by_contra hne
        have h1 := hall (lastExitTime Z m ε ω).toNat
        rw [← ENat.natCast_toNat hne] at h1
        have h2 : (lastExitTime Z m ε ω).toNat + 1 ≤ (lastExitTime Z m ε ω).toNat :=
          Nat.cast_le.mp h1
        omega
      rw [heq]
      exact NullMeasurableSet.iInter fun n ↦ hge_null (n + 1) (Nat.le_add_left 1 n)
    | coe n =>
      by_cases hn : n = 0
      · subst hn
        have heq : (lastExitTime Z m ε) ⁻¹' {((0 : ℕ) : ℕ∞)} =
            {ω | (1 : ℕ∞) ≤ lastExitTime Z m ε ω}ᶜ := by
          ext ω
          simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_ofPred_eq, not_le]
          refine ⟨fun h ↦ by simp [h], fun hlt ↦ ?_⟩
          cases hval : lastExitTime Z m ε ω with
          | top => rw [hval] at hlt; exact absurd hlt (not_lt.mpr le_top)
          | coe k =>
            rw [hval] at hlt
            have hk0 : k = 0 := by have : k < 1 := Nat.cast_lt.mp hlt; omega
            subst hk0; rfl
        rw [heq]; exact (hge_null 1 le_rfl).compl
      · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        have heq : (lastExitTime Z m ε) ⁻¹' {(n : ℕ∞)} =
            {ω | (n : ℕ∞) ≤ lastExitTime Z m ε ω} \
              {ω | ((n + 1 : ℕ) : ℕ∞) ≤ lastExitTime Z m ε ω} := by
          ext ω
          simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff]
          refine ⟨fun h ↦ ?_, ?_⟩
          · change (n : ℕ∞) ≤ lastExitTime Z m ε ω ∧ ¬ (((n + 1 : ℕ) : ℕ∞) ≤ lastExitTime Z m ε ω)
            rw [h]; exact ⟨le_rfl, not_le.mpr (Nat.cast_lt.mpr (by omega))⟩
          · rintro ⟨hle, hlt⟩
            change (n : ℕ∞) ≤ lastExitTime Z m ε ω at hle
            change ¬ (((n + 1 : ℕ) : ℕ∞) ≤ lastExitTime Z m ε ω) at hlt
            cases hval : lastExitTime Z m ε ω with
            | top => rw [hval] at hlt; exact absurd le_top hlt
            | coe k =>
              rw [hval] at hle hlt
              have h1 : n ≤ k := Nat.cast_le.mp hle
              have h2 : k < n + 1 := Nat.cast_lt.mp (not_le.mp hlt)
              have h3 : k = n := by omega
              subst h3; rfl
        rw [heq]; exact (hge_null n hn1).diff (hge_null (n + 1) (by omega))
  intro s _
  have hunion : (lastExitTime Z m ε) ⁻¹' s = ⋃ x ∈ s, (lastExitTime Z m ε) ⁻¹' {x} := by
    ext ω; simp
  rw [hunion]
  exact NullMeasurableSet.biUnion (Set.to_countable s) fun x _ ↦ hpt_null x

private lemma integrable_nonneg_of_summable_tail {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → ℝ}
    (hmeas : AEStronglyMeasurable Y P) (hnonneg : ∀ ω, 0 ≤ Y ω)
    (htail : Summable fun n : ℕ ↦ P.real {ω | ((n + 1 : ℕ) : ℝ) ≤ Y ω}) :
    Integrable Y P := by
  refine ⟨hmeas, ?_⟩
  let E : ℕ → Set Ω := fun n ↦ {ω | ((n + 1 : ℕ) : ℝ) ≤ Y ω}
  let E' : ℕ → Set Ω := fun n ↦ toMeasurable P (E n)
  have hE'_meas : ∀ n : ℕ, MeasurableSet (E' n) := fun n ↦ measurableSet_toMeasurable P (E n)
  have hpt : ∀ ω : Ω,
      ‖Y ω‖ₑ ≤ (1 : ℝ≥0∞) + ∑' n : ℕ, (E' n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
    intro ω
    rw [Real.eNorm_eq_ofReal (hnonneg ω)]
    let m : ℕ := ⌊Y ω⌋₊
    have hle_m : ENNReal.ofReal (Y ω) ≤ (m : ℝ≥0∞) + 1 := by
      have h1 : ENNReal.ofReal (Y ω) ≤ ENNReal.ofReal ((m : ℝ) + 1) :=
        ENNReal.ofReal_le_ofReal (Nat.lt_floor_add_one (Y ω)).le
      rwa [ENNReal.ofReal_add (Nat.cast_nonneg m) zero_le_one,
        ENNReal.ofReal_natCast, ENNReal.ofReal_one] at h1
    have hsum_ge : (m : ℝ≥0∞) ≤ ∑' n : ℕ, (E' n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := by
      have hfin : ∑ n ∈ Finset.range m, (E' n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = (m : ℝ≥0∞) := by
        have hall : ∀ n ∈ Finset.range m, (E' n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω = 1 := by
          intro n hn
          refine indicator_of_mem (subset_toMeasurable P (E n) ?_) _
          have hcast : ((n + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hn
          exact hcast.trans (Nat.floor_le (hnonneg ω))
        rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      rw [← hfin]
      exact sum_le_tsum (Finset.range m)
    calc ENNReal.ofReal (Y ω) ≤ (m : ℝ≥0∞) + 1 := hle_m
      _ = 1 + (m : ℝ≥0∞) := add_comm _ _
      _ ≤ 1 + ∑' n : ℕ, (E' n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω := add_le_add_right hsum_ge 1
  have hlint_bound : (∫⁻ ω, ‖Y ω‖ₑ ∂P) ≤
      (∫⁻ _ : Ω, (1 : ℝ≥0∞) ∂P) + ∑' n : ℕ, ∫⁻ ω, (E' n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P := by
    refine (lintegral_mono hpt).trans ?_
    rw [lintegral_add_left measurable_const,
      lintegral_tsum fun n ↦ (measurable_const.indicator (hE'_meas n)).aemeasurable]
  refine lt_of_le_of_lt hlint_bound (ENNReal.add_lt_top.mpr ⟨by simp, ?_⟩)
  have heq : (fun n : ℕ ↦ ∫⁻ ω, (E' n).indicator (fun _ ↦ (1 : ℝ≥0∞)) ω ∂P) =
      fun n : ℕ ↦ P (E n) := funext fun n ↦ by
    rw [lintegral_indicator_const (hE'_meas n), one_mul, measure_toMeasurable (E n)]
  rw [heq]
  have hne : (∑' n : ℕ, P (E n)) ≠ ∞ := by
    have hof : (fun n : ℕ ↦ P (E n)) = fun n : ℕ ↦ ENNReal.ofReal (P.real (E n)) :=
      funext fun n ↦ (ENNReal.ofReal_toReal (measure_ne_top P (E n))).symm
    rw [hof, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ measureReal_nonneg) htail]
    exact ENNReal.ofReal_ne_top
  exact lt_top_iff_ne_top.mpr hne

/-- **Corollary 5** (Ferger `arXiv:2311.17623v1`, `(65)`): under a linear
right-derivative lower bound `(39)` and uniform `s`-th right-derivative moment `(64)` with `s > 2`,
`((n + 1)^γ) sup_{k ≥ n} |m̂_k - m| → 0` `P`-`r`-completely for all `γ < 1 / 2` and
`0 < r < (1 / 2 - max γ 0) * s` (repairing the upper range `(1 / 2 - γ) * s` for `γ < 0`). -/
theorem convergesRCompletely_of_uniformMoment
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (hm : m ∈ argminSet (criterionFun Q h t₀))
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {c δ : ℝ} (hlb : HasLinearRightDerivLowerBound (criterionFun Q h t₀) m c δ)
    {s x₀ : ℝ} (hs : 2 < s) (hunif : HasUniformRightDerivMoment Q h m s x₀)
    {γ r : ℝ} (hγ : γ < 1 / 2) (hr₀ : 0 < r) (hr : r < (1 / 2 - max γ 0) * s)
    {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (r - 1)) *
      P.real {ω | ∃ k ≥ n, ε < ((n + 1 : ℝ) ^ γ) * |smallestConvexMEstimator h t₀ X k ω - m|} := by
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  have huniq := unique_argmin_of_linearRightDerivLowerBound hM_cvx hm hlb
  have hpos_case : ∀ {γ' : ℝ}, 0 < γ' → γ' < 1 / 2 → r < (1 / 2 - γ') * s →
      Summable fun n : ℕ ↦ ((n + 1 : ℝ) ^ (r - 1)) *
        P.real {ω | ∃ k ≥ n,
          ε < ((n + 1 : ℝ) ^ γ') * |smallestConvexMEstimator h t₀ X k ω - m|} := by
    intro γ' hγ'_pos hγ'_lt hr'
    obtain ⟨hc_pos, hδ_pos, _⟩ := (hasLinearRightDerivLowerBound_def _ _ _ _).mp hlb
    have hx₀_pos : 0 < x₀ := hunif.1.1
    let L : ℝ := supRightDerivMoment Q h m s x₀
    have hL_nn : 0 ≤ L := supRightDerivMoment_nonneg hunif
    let x : ℕ → ℝ := fun n ↦ ε * ((n + 1 : ℝ) ^ (-γ'))
    have hx_pos : ∀ n, 0 < x n := fun n ↦ by dsimp [x]; positivity
    have hx_tend : Tendsto x atTop (𝓝 0) := by
      have h0 : (0 : ℝ) = ε * 0 := (mul_zero ε).symm
      rw [h0]
      exact tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hγ'_pos).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
    obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
      (hx_tend.eventually (eventually_le_nhds (lt_min hδ_pos hx₀_pos)))
    let N : ℕ := max 1 N₀
    let D : ℝ := (2 : ℝ) ^ (s + 1) * marcinkiewiczZygmundConst s * L * (c ^ (-s)) * (ε ^ (-s)) *
      ((2 : ℝ) ^ (s / 2))
    have hD_nn : 0 ≤ D := by
      have := (marcinkiewiczZygmundConst_pos (by linarith : 2 ≤ s)).le; positivity
    let p : ℝ := r - 1 + s * (γ' - 1 / 2)
    have hp_lt : p < -1 := by dsimp [p]; linarith
    rw [← summable_nat_add_iff N]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (((Real.summable_nat_rpow.mpr hp_lt).comp_injective
        (fun a b hab ↦ by dsimp at hab; omega :
          Function.Injective (fun n : ℕ ↦ n + N + 1))).mul_left D)
    have hnN : N₀ ≤ n + N := (le_max_right 1 N₀).trans (Nat.le_add_left N n)
    have hn1 : 1 ≤ n + N := (le_max_left 1 N₀).trans (Nat.le_add_left N n)
    have hx_le := hN₀ (n + N) hnN
    have hx_le_δ : x (n + N) ≤ δ := hx_le.trans (min_le_left _ _)
    have hx_le_x₀ : x (n + N) ≤ x₀ := hx_le.trans (min_le_right _ _)
    have hnx_eq : {ω | ∃ k ≥ n + N,
        ε < (((n + N : ℕ) + 1 : ℝ) ^ γ') * |smallestConvexMEstimator h t₀ X k ω - m|} =
        {ω | ∃ k ≥ n + N, x (n + N) < |smallestConvexMEstimator h t₀ X k ω - m|} := by
      ext ω; simp only [mem_ofPred_eq, x]
      refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
      have hm_pos : (0 : ℝ) < ((n + N : ℕ) + 1 : ℝ) ^ γ' := by positivity
      rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, div_lt_iff₀ hm_pos, mul_comm]
    rw [hnx_eq]
    have hpoly := sup_abs_smallestConvexMEstimator_sub_poly_bound hmeas hcvx hint huniq hX hindep
      hlaw hemp (by linarith : 2 ≤ s) hunif.1 hn1 ⟨hx_pos (n + N), hx_le_x₀⟩
    have hμ_le : max (rightDerivMoment Q h m s (x (n + N)))
        (rightDerivMoment Q h m s (-x (n + N))) ≤ L :=
      max_le (rightDerivMoment_le_supRightDerivMoment hunif
          ⟨by linarith [hx_pos (n + N), hx₀_pos], hx_le_x₀⟩)
        (rightDerivMoment_le_supRightDerivMoment hunif
          ⟨neg_le_neg hx_le_x₀, by linarith [hx_pos (n + N), hx₀_pos]⟩)
    have hdlb := min_rightDeriv_ge_of_linearLowerBound hM_cvx hm hlb ⟨hx_pos (n + N), hx_le_δ⟩
    have hd_pos : 0 < c * x (n + N) := mul_pos hc_pos (hx_pos (n + N))
    have hd_inv : (min (rightDeriv (criterionFun Q h t₀) (m + x (n + N)))
        (-rightDeriv (criterionFun Q h t₀) (m - x (n + N)))) ^ (-s) ≤
        (c * x (n + N)) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hd_pos hdlb (by linarith)
    have hn_half : (1 / 2 : ℝ) * (((n + N : ℕ) + 1 : ℝ)) ≤ ((n + N : ℕ) : ℝ) := by
      have : (1 : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast hn1
      push_cast at this ⊢; linarith
    have hn_pos : (0 : ℝ) < ((n + N : ℕ) + 1 : ℝ) := by positivity
    have hn_pow : (((n + N : ℕ) : ℝ) ^ (-s / 2)) ≤
        (2 : ℝ) ^ (s / 2) * (((n + N : ℕ) + 1 : ℝ) ^ (-s / 2)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hn_half (by linarith : -s / 2 ≤ 0)
      refine h1.trans_eq ?_
      rw [Real.mul_rpow (by norm_num) hn_pos.le,
        show (1 / 2 : ℝ) ^ (-s / 2) = (2 : ℝ) ^ (s / 2) by
          rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf]
    have hcx_pow : (c * x (n + N)) ^ (-s) =
        c ^ (-s) * ε ^ (-s) * (((n + N : ℕ) + 1 : ℝ) ^ (s * γ')) := by
      dsimp [x]
      rw [Real.mul_rpow hc_pos.le (by positivity), Real.mul_rpow hε.le (by positivity),
        ← Real.rpow_mul hn_pos.le, show -γ' * -s = s * γ' by ring, mul_assoc]
    have htail_le :
        P.real {ω | ∃ k ≥ n + N, x (n + N) < |smallestConvexMEstimator h t₀ X k ω - m|} ≤
          D * (((n + N : ℕ) + 1 : ℝ) ^ (s * (γ' - 1 / 2))) := by
      have hB_nn := (marcinkiewiczZygmundConst_pos (by linarith : 2 ≤ s)).le
      have h2s_nn : 0 ≤ (2 : ℝ) ^ (s + 1) := Real.rpow_nonneg (by norm_num) _
      have hd_min_nn : 0 ≤ min (rightDeriv (criterionFun Q h t₀) (m + x (n + N)))
          (-rightDeriv (criterionFun Q h t₀) (m - x (n + N))) :=
        (min_rightDeriv_pos_of_unique_argmin hM_cvx huniq (hx_pos (n + N))).le
      have h1 : (2 : ℝ) ^ (s + 1) * marcinkiewiczZygmundConst s *
          max (rightDerivMoment Q h m s (x (n + N))) (rightDerivMoment Q h m s (-x (n + N))) *
          ((min (rightDeriv (criterionFun Q h t₀) (m + x (n + N)))
            (-rightDeriv (criterionFun Q h t₀) (m - x (n + N)))) ^ (-s)) *
          (((n + N : ℕ) : ℝ) ^ (-s / 2)) ≤
          (2 : ℝ) ^ (s + 1) * marcinkiewiczZygmundConst s * L *
            ((c * x (n + N)) ^ (-s)) *
            ((2 : ℝ) ^ (s / 2) * (((n + N : ℕ) + 1 : ℝ) ^ (-s / 2))) := by
        have ha := mul_le_mul hμ_le hd_inv (Real.rpow_nonneg hd_min_nn _) hL_nn
        have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha hB_nn) h2s_nn
        exact mul_le_mul (by simpa [mul_assoc] using hb) hn_pow
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by positivity)
      refine (hpoly.trans h1).trans_eq ?_
      rw [hcx_pow]
      have hcomb : (((n + N : ℕ) + 1 : ℝ) ^ (s * γ')) * (((n + N : ℕ) + 1 : ℝ) ^ (-s / 2)) =
          (((n + N : ℕ) + 1 : ℝ) ^ (s * (γ' - 1 / 2))) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      dsimp [D]
      calc (2 : ℝ) ^ (s + 1) * marcinkiewiczZygmundConst s * L *
              (c ^ (-s) * ε ^ (-s) * (((n + N : ℕ) + 1 : ℝ) ^ (s * γ'))) *
              ((2 : ℝ) ^ (s / 2) * (((n + N : ℕ) + 1 : ℝ) ^ (-s / 2)))
          = (2 : ℝ) ^ (s + 1) * marcinkiewiczZygmundConst s * L * c ^ (-s) * ε ^ (-s) *
              (2 : ℝ) ^ (s / 2) *
              ((((n + N : ℕ) + 1 : ℝ) ^ (s * γ')) * (((n + N : ℕ) + 1 : ℝ) ^ (-s / 2))) := by
            ring
        _ = _ := by rw [hcomb]
    have hmul := mul_le_mul_of_nonneg_left htail_le (Real.rpow_nonneg hn_pos.le (r - 1))
    refine hmul.trans_eq ?_
    have hcomb2 : (((n + N : ℕ) + 1 : ℝ) ^ (r - 1)) *
        (((n + N : ℕ) + 1 : ℝ) ^ (s * (γ' - 1 / 2))) =
        (((n + N + 1 : ℕ) : ℝ) ^ p) := by
      have hcast : (((n + N : ℕ) + 1 : ℝ)) = ((n + N + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, ← Real.rpow_add (by positivity)]
    calc (((n + N : ℕ) + 1 : ℝ) ^ (r - 1)) *
            (D * (((n + N : ℕ) + 1 : ℝ) ^ (s * (γ' - 1 / 2))))
        = D * ((((n + N : ℕ) + 1 : ℝ) ^ (r - 1)) *
            (((n + N : ℕ) + 1 : ℝ) ^ (s * (γ' - 1 / 2)))) := by ring
      _ = D * (((n + N + 1 : ℕ) : ℝ) ^ p) := by rw [hcomb2]
  rcases le_or_gt γ 0 with hγ_le | hγ_pos
  · have hr_half : r < (1 / 2 : ℝ) * s := by
      simpa [max_eq_right hγ_le] using hr
    have hs_pos : 0 < s := by linarith
    let γ' : ℝ := (1 / 2 - r / s) / 2
    have hγ'_pos : 0 < γ' := by
      have : r / s < 1 / 2 := (div_lt_iff₀ hs_pos).mpr (by linarith)
      dsimp [γ']; linarith
    have hγ'_lt : γ' < 1 / 2 := by
      have : 0 < r / s := div_pos hr₀ hs_pos
      dsimp [γ']; linarith
    have hr' : r < (1 / 2 - γ') * s := by
      have : γ' * s = (s / 2 - r) / 2 := by
        dsimp [γ']; field_simp [hs_pos.ne']
      linarith
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      (hpos_case hγ'_pos hγ'_lt hr')
    refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by positivity)
    rintro ω ⟨k, hk, hlt⟩
    refine ⟨k, hk, hlt.trans_le ?_⟩
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn1 (hγ_le.trans hγ'_pos.le)) (abs_nonneg _)
  · refine hpos_case hγ_pos hγ ?_
    simpa [max_eq_left hγ_pos.le] using hr

/-- **Corollary 6** (Ferger `arXiv:2311.17623v1`, Section 6, line 883): if `m` is the unique
minimizer of `M` and `HasLocalRightDerivMoment Q h m s x₀` holds with `s > 2`, then
`smallestConvexMEstimator` converges `P`-`r`-quickly to `m` for every `r ∈ (0, s / 2)`. -/
theorem convergesRQuickly_of_localMoment
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {s x₀ : ℝ} (hs : 2 < s) (hmom : HasLocalRightDerivMoment Q h m s x₀)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 (s / 2)) :
    ConvergesRQuickly P r (smallestConvexMEstimator h t₀ X) m := by
  rw [convergesRQuickly_def]
  intro ε hε
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  let ε₀ : ℝ := min ε x₀
  have hε₀_mem : ε₀ ∈ Set.Ioc 0 x₀ := ⟨lt_min hε hmom.1, min_le_right ε x₀⟩
  let C : ℝ := (2 : ℝ) ^ (s + 1) * marcinkiewiczZygmundConst s *
    max (rightDerivMoment Q h m s ε₀) (rightDerivMoment Q h m s (-ε₀)) *
    ((min (rightDeriv (criterionFun Q h t₀) (m + ε₀))
      (-rightDeriv (criterionFun Q h t₀) (m - ε₀))) ^ (-s))
  have hC_nn : 0 ≤ C := by
    have := (marcinkiewiczZygmundConst_pos (by linarith : 2 ≤ s)).le
    have := rightDerivMoment_nonneg Q h m s ε₀
    have := (min_rightDeriv_pos_of_unique_argmin hM_cvx huniq hε₀_mem.1).le
    positivity
  have hbound_ge1 : ∀ N ≥ 1,
      P.real {ω | ∃ k ≥ N, ε < |smallestConvexMEstimator h t₀ X k ω - m|} ≤
        C * ((N : ℝ) ^ (-s / 2)) := by
    intro N hN
    refine (measureReal_mono ?_).trans
      (sup_abs_smallestConvexMEstimator_sub_poly_bound hmeas hcvx hint huniq hX hindep hlaw
        hemp (by linarith : 2 ≤ s) hmom hN hε₀_mem)
    rintro ω ⟨k, hk, hlt⟩
    exact ⟨k, hk, (min_le_left ε x₀).trans_lt hlt⟩
  let L : Ω → ℕ∞ := lastExitTime (smallestConvexMEstimator h t₀ X) m ε
  have hcc : Summable fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, ε < |smallestConvexMEstimator h t₀ X k ω - m|} := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun n ↦ hbound_ge1 (n + 1) (Nat.le_add_left 1 n)) ?_
    have hsum_rpow : Summable fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-s / 2) :=
      (Real.summable_nat_rpow.mpr (by linarith : -s / 2 < -1)).comp_injective
        (fun a b hab ↦ by dsimp at hab; omega : Function.Injective (fun n : ℕ ↦ n + 1))
    exact hsum_rpow.mul_left C
  have hae_fin : ∀ᵐ ω ∂P, L ω ≠ ⊤ := by
    have htop_zero : P.real {ω | L ω = ⊤} = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      refine ge_of_tendsto' hcc.tendsto_atTop_zero fun n ↦ measureReal_mono fun ω hω ↦ ?_
      rw [mem_ofPred_eq] at hω ⊢
      have hge : ((n + 1 : ℕ) : ℕ∞) ≤ L ω := by simp [hω]
      obtain ⟨k, hk, hgt⟩ := (coe_le_lastExitTime_iff _ m ε ω (Nat.le_add_left 1 n)).mp hge
      exact ⟨k, by omega, hgt⟩
    rw [ae_iff]
    simp only [ne_eq, Decidable.not_not]
    exact (measureReal_eq_zero_iff (measure_ne_top P _)).mp htop_zero
  refine ⟨hae_fin, ?_⟩
  let Y : Ω → ℝ := fun ω ↦ ((L ω).toNat : ℝ) ^ r
  have hY_meas : AEStronglyMeasurable Y P :=
    (Measurable.of_discrete (f := fun x : ℕ∞ ↦ (x.toNat : ℝ) ^ r).comp_aemeasurable
      (aemeasurable_lastExitTime_of_aemeasurable
        (measurable_smallestConvexMEstimator_of_all hmeas hcvx hX hemp) m ε)).aestronglyMeasurable
  refine integrable_nonneg_of_summable_tail hY_meas
    (fun ω ↦ Real.rpow_nonneg (Nat.cast_nonneg _) r) ?_
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop (one_div_pos.mpr hr.1)).comp
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
      |>.eventually (eventually_ge_atTop (4 : ℝ)))
  rw [← summable_nat_add_iff N₀]
  let D : ℝ := C * ((2 : ℝ) ^ (s / 2))
  have hD_nn : 0 ≤ D := by positivity
  have hsum_tail : Summable fun n : ℕ ↦ ((n + N₀ + 1 : ℕ) : ℝ) ^ (-s / (2 * r)) :=
    (Real.summable_nat_rpow.mpr (by
      rw [div_lt_iff₀ (mul_pos zero_lt_two hr.1)]
      linarith [hr.2])).comp_injective
      (fun a b hab ↦ by dsimp at hab; omega : Function.Injective (fun n : ℕ ↦ n + N₀ + 1))
  refine Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
    (hsum_tail.mul_left D)
  have hn_pos : (0 : ℝ) < (((n + N₀ : ℕ) + 1 : ℝ)) := by positivity
  set z : ℝ := (((n + N₀ : ℕ) + 1 : ℝ)) ^ (1 / r)
  have hz_ge4 : 4 ≤ z := hN₀ (n + N₀) (Nat.le_add_left N₀ n)
  have hz_pos : 0 < z := by linarith
  have hceil_pos : 1 ≤ ⌈z⌉₊ := Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hz_pos).ne'
  have hN1 : 1 ≤ ⌈z⌉₊ - 1 := by
    have h4 : (4 : ℝ) ≤ (⌈z⌉₊ : ℝ) := hz_ge4.trans (Nat.le_ceil z)
    have h4n : 4 ≤ ⌈z⌉₊ := by exact_mod_cast h4
    omega
  have hae_sub : {ω | (((n + N₀ : ℕ) + 1 : ℝ)) ≤ Y ω} ≤ᵐ[P]
      {ω | ∃ k ≥ ⌈z⌉₊ - 1, ε < |smallestConvexMEstimator h t₀ X k ω - m|} := by
    filter_upwards [hae_fin] with ω hω hle
    dsimp [Y] at hle
    have h1 : z ≤ ((L ω).toNat : ℝ) := by
      have hpow : (((n + N₀ : ℕ) + 1 : ℝ) ^ (1 / r)) ≤ (((L ω).toNat : ℝ) ^ r) ^ (1 / r) :=
        Real.rpow_le_rpow hn_pos.le hle (one_div_nonneg.mpr hr.1.le)
      rwa [← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div_cancel hr.1.ne',
        Real.rpow_one] at hpow
    have h3 : (⌈z⌉₊ : ℕ∞) ≤ L ω := by
      rw [← ENat.natCast_toNat hω]; exact Nat.cast_le.mpr (Nat.ceil_le.mpr h1)
    obtain ⟨k, hk, hgt⟩ := (coe_le_lastExitTime_iff _ m ε ω hceil_pos).mp h3
    exact ⟨k, by omega, hgt⟩
  have hgoal_set : {ω | ((n + N₀ + 1 : ℕ) : ℝ) ≤ Y ω} = {ω | (((n + N₀ : ℕ) + 1 : ℝ)) ≤ Y ω} := by
    ext ω; simp only [mem_ofPred_eq]; push_cast; rfl
  rw [hgoal_set]
  refine (measureReal_mono_ae_of_le hae_sub).trans ((hbound_ge1 (⌈z⌉₊ - 1) hN1).trans ?_)
  have hceil_half : (1 / 2 : ℝ) * z ≤ ((⌈z⌉₊ - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hceil_pos]; push_cast
    linarith [Nat.le_ceil z]
  have hrpow_le : (((⌈z⌉₊ - 1 : ℕ) : ℝ) ^ (-s / 2)) ≤
      (2 : ℝ) ^ (s / 2) * (z ^ (-s / 2)) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hceil_half (by linarith : -s / 2 ≤ 0)
    refine h1.trans_eq ?_
    rw [Real.mul_rpow (by norm_num) hz_pos.le,
      show (1 / 2 : ℝ) ^ (-s / 2) = (2 : ℝ) ^ (s / 2) by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf]
  have hz_pow : z ^ (-s / 2) = ((n + N₀ + 1 : ℕ) : ℝ) ^ (-s / (2 * r)) := by
    dsimp [z]
    have hcast : (((n + N₀ : ℕ) + 1 : ℝ)) = ((n + N₀ + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hcast, ← Real.rpow_mul (by positivity)]
    congr 1; field_simp [hr.1.ne']
  calc C * (((⌈z⌉₊ - 1 : ℕ) : ℝ) ^ (-s / 2))
      ≤ C * ((2 : ℝ) ^ (s / 2) * (z ^ (-s / 2))) := mul_le_mul_of_nonneg_left hrpow_le hC_nn
    _ = D * ((n + N₀ + 1 : ℕ) : ℝ) ^ (-s / (2 * r)) := by dsimp [D]; rw [hz_pow]; ring

/-- Under uniqueness of the population minimizer `m` and local `s`-th moment control with `1 ≤ s`,
`0 < rightDeriv M (m + x) ≤ (rightDerivMoment Q h m s x) ^ (1 / s)` for every `x ∈ (0, x₀]`, and
hence `0 < rightDerivMoment Q h m s x`. -/
theorem rightDerivMoment_pos_of_unique_argmin
    {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {s x₀ : ℝ} (hs : 1 ≤ s) (hmom : HasLocalRightDerivMoment Q h m s x₀)
    {x : ℝ} (hx : x ∈ Set.Ioc 0 x₀) :
    0 < rightDeriv (criterionFun Q h t₀) (m + x) ∧
      rightDeriv (criterionFun Q h t₀) (m + x) ≤ (rightDerivMoment Q h m s x) ^ (1 / s) ∧
      0 < rightDerivMoment Q h m s x := by
  have hM_cvx := convexOn_criterionFun Q h hmeas hcvx hint t₀
  have hrd_pos : 0 < rightDeriv (criterionFun Q h t₀) (m + x) :=
    lt_of_lt_of_le (min_rightDeriv_pos_of_unique_argmin hM_cvx huniq hx.1) (min_le_left _ _)
  have hint_x := hmom.2 x ⟨by linarith [hx.1, hmom.1], hx.2⟩
  have hj := abs_integral_rpow_le_integral_abs_rpow
    (measurable_rightDeriv hmeas hcvx (m + x)) hs hint_x
  rw [← rightDeriv_criterionFun Q h hmeas hcvx hint t₀ (m + x),
    abs_of_pos hrd_pos, ← rightDerivMoment_def] at hj
  have hs_pos : 0 < s := by linarith
  have hrd_le :
      rightDeriv (criterionFun Q h t₀) (m + x) ≤ (rightDerivMoment Q h m s x) ^ (1 / s) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hrd_pos.le s) hj (one_div_nonneg.mpr hs_pos.le)
    rwa [← Real.rpow_mul hrd_pos.le, mul_one_div_cancel hs_pos.ne', Real.rpow_one] at hpow
  exact ⟨hrd_pos, hrd_le, lt_of_lt_of_le (Real.rpow_pos_of_pos hrd_pos s) hj⟩

/-- Under uniqueness of the population minimizer `m` and uniform `s`-th moment control with
`1 ≤ s`, `0 < supRightDerivMoment Q h m s x₀`. -/
theorem supRightDerivMoment_pos_of_unique_argmin
    {S : Type*} [MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {s x₀ : ℝ} (hs : 1 ≤ s) (hunif : HasUniformRightDerivMoment Q h m s x₀) :
    0 < supRightDerivMoment Q h m s x₀ := by
  have hx : min x₀ 1 ∈ Set.Ioc 0 x₀ := ⟨lt_min hunif.1.1 zero_lt_one, min_le_left _ _⟩
  have hmom_pos := (rightDerivMoment_pos_of_unique_argmin hmeas hcvx hint huniq hs hunif.1 hx).2.2
  exact hmom_pos.trans_le
    (rightDerivMoment_le_supRightDerivMoment hunif ⟨by linarith [hx.1, hunif.1.1], hx.2⟩)

/-- **Corollary 7** (Ferger `arXiv:2311.17623v1`, Section 6, `(66)`–`(68)`): asymptotic
polynomial supremal tail bounds under `√n D^+ M(m + x / a_n) → δ(x)` in `[-∞, ∞]` (`EReal`,
covering Smirnov Types 1–4), with `0 < K_s` and the repaired exponent `-s` in `(68)`. -/
theorem limsup_poly_tail_bounds_of_scaled_rightDeriv
    {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t))
    (hcvx : ∀ s, ConvexOn ℝ univ (h s)) (hint : HasIntegrableOneSidedDerivs Q h)
    {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) = {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i))
    (hindep : iIndepFun X P) (hlaw : ∀ i, HasLaw (X i) Q P)
    (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {s x₀ : ℝ} (hs : 2 ≤ s) (hunif : HasUniformRightDerivMoment Q h m s x₀)
    {a_seq : ℕ → ℝ} (ha_pos : ∀ n, 0 < a_seq n) (ha_top : Tendsto a_seq atTop atTop)
    {δ : ℝ → EReal} (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x))) :
    ∃ K_s : ℝ, 0 < K_s ∧
      (∀ x > 0, (0 : EReal) < δ x →
        limsup (fun n : ℕ ↦
          P.real {ω | ∃ k ≥ n, x < a_seq n * (smallestConvexMEstimator h t₀ X k ω - m)}) atTop ≤
          if δ x = ⊤ then 0 else K_s * (δ x).toReal ^ (-s)) ∧
      (∀ x < 0, (0 : EReal) < -δ x →
        limsup (fun n : ℕ ↦
          P.real {ω | ∃ k ≥ n, a_seq n * (smallestConvexMEstimator h t₀ X k ω - m) < x}) atTop ≤
          if δ x = ⊥ then 0 else K_s * (-δ x).toReal ^ (-s)) ∧
      (∀ x > 0, (0 : EReal) < δ x → (0 : EReal) < -δ (-x) →
        limsup (fun n : ℕ ↦
          P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h t₀ X k ω - m|}) atTop ≤
          if min (δ x) (-δ (-x)) = ⊤ then 0
          else 2 * K_s * (min (δ x) (-δ (-x))).toReal ^ (-s)) := by
  set K_s : ℝ := (2 : ℝ) ^ s * marcinkiewiczZygmundConst s * supRightDerivMoment Q h m s x₀
  have hs_pos : 0 < s := by linarith
  have hK_pos : 0 < K_s := by
    have := marcinkiewiczZygmundConst_pos hs
    have := supRightDerivMoment_pos_of_unique_argmin hmeas hcvx hint huniq (by linarith) hunif
    positivity
  have hK_nn : 0 ≤ K_s := hK_pos.le
  have hsup_bound : ∀ x > 0, (0 : EReal) < δ x →
      limsup (fun n : ℕ ↦
        P.real {ω | ∃ k ≥ n, x < a_seq n * (smallestConvexMEstimator h t₀ X k ω - m)}) atTop ≤
        if δ x = ⊤ then 0 else K_s * (δ x).toReal ^ (-s) := by
    intro x hx hxδ
    let y : ℕ → ℝ := fun n ↦ x / a_seq n
    have hy_pos : ∀ n, 0 < y n := fun n ↦ div_pos hx (ha_pos n)
    have hy_tend : Tendsto y atTop (𝓝 0) := tendsto_const_nhds.div_atTop ha_top
    have hpow_eq : ∀ᶠ n : ℕ in atTop,
        K_s * ((rightDeriv (criterionFun Q h t₀) (m + y n)) ^ (-s)) * ((n : ℝ) ^ (-s / 2)) =
          K_s * (Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + y n)) ^ (-s) := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hrd_pos : 0 < rightDeriv (criterionFun Q h t₀) (m + y n) :=
        lt_of_lt_of_le (min_rightDeriv_pos_of_unique_argmin
          (convexOn_criterionFun Q h hmeas hcvx hint t₀) huniq (hy_pos n)) (min_le_left _ _)
      have hsqrt_pow : (Real.sqrt (n : ℝ)) ^ (-s) = (n : ℝ) ^ (-s / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      rw [Real.mul_rpow (Real.sqrt_nonneg _) hrd_pos.le, hsqrt_pow]; ring
    have htail_le : ∀ᶠ n : ℕ in atTop,
        P.real {ω | ∃ k ≥ n, x < a_seq n * (smallestConvexMEstimator h t₀ X k ω - m)} ≤
          K_s * ((rightDeriv (criterionFun Q h t₀) (m + y n)) ^ (-s)) * ((n : ℝ) ^ (-s / 2)) := by
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hy_tend.eventually (eventually_le_nhds hunif.1.1))
      refine eventually_atTop.mpr ⟨max 1 N₀, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
      have hy_le : y n ≤ x₀ := hN₀ n ((le_max_right 1 N₀).trans hn)
      have hev : {ω | ∃ k ≥ n, x < a_seq n * (smallestConvexMEstimator h t₀ X k ω - m)} =
          {ω | ∃ k ≥ n, y n < smallestConvexMEstimator h t₀ X k ω - m} := by
        ext ω; simp only [mem_ofPred_eq, y, div_lt_iff₀' (ha_pos n)]
      rw [hev]
      refine (sup_smallestConvexMEstimator_sub_poly_bound hmeas hcvx hint huniq hX hindep hlaw hemp
        hs hunif.1 hn1 ⟨hy_pos n, hy_le⟩).trans ?_
      have hmom_le := rightDerivMoment_le_supRightDerivMoment hunif
        ⟨by linarith [hy_pos n, hunif.1.1], hy_le⟩
      have hrd_pow_nn : 0 ≤ (rightDeriv (criterionFun Q h t₀) (m + y n)) ^ (-s) :=
        Real.rpow_nonneg (lt_of_lt_of_le (min_rightDeriv_pos_of_unique_argmin
          (convexOn_criterionFun Q h hmeas hcvx hint t₀) huniq (hy_pos n)) (min_le_left _ _)).le _
      have h0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmom_le
        (marcinkiewiczZygmundConst_pos hs).le) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by simpa [K_s, mul_assoc] using h0) hrd_pow_nn)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    split_ifs with htop
    · have hprod_top : Tendsto (fun n : ℕ ↦
          Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + y n)) atTop atTop :=
        tendsto_atTop.mpr fun B ↦
          ((EReal.tendsto_nhds_top_iff_real.mp (htop ▸ hδ x)) B).mono fun _ h ↦
            (EReal.coe_lt_coe_iff.mp h).le
      have hlim_zero : Tendsto (fun n : ℕ ↦
          K_s * (Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + y n)) ^ (-s))
          atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def] using
          tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hs_pos).comp hprod_top)
      exact limsup_le_of_eventually_le_tendsto (fun _ ↦ measureReal_nonneg)
        (fun _ ↦ (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P)))
        htail_le (hlim_zero.congr' (hpow_eq.mono fun _ h ↦ h.symm))
    · have hbot : δ x ≠ ⊥ := fun h ↦ by rw [h] at hxδ; exact not_lt_of_ge bot_le hxδ
      have hδ_pos : 0 < (δ x).toReal := EReal.toReal_pos hxδ htop
      have hprod : Tendsto (fun n : ℕ ↦
          Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + y n))
          atTop (𝓝 (δ x).toReal) :=
        EReal.tendsto_coe.mp ((EReal.coe_toReal htop hbot).symm ▸ hδ x)
      exact limsup_le_of_eventually_le_tendsto (fun _ ↦ measureReal_nonneg)
        (fun _ ↦ (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P)))
        htail_le ((tendsto_const_nhds.mul
          (hprod.rpow_const (p := -s) (Or.inl hδ_pos.ne'))).congr'
            (hpow_eq.mono fun _ h ↦ h.symm))
  have hinf_bound : ∀ x < 0, (0 : EReal) < -δ x →
      limsup (fun n : ℕ ↦
        P.real {ω | ∃ k ≥ n, a_seq n * (smallestConvexMEstimator h t₀ X k ω - m) < x}) atTop ≤
        if δ x = ⊥ then 0 else K_s * (-δ x).toReal ^ (-s) := by
    intro x hx hxδ
    let y : ℕ → ℝ := fun n ↦ (-x) / a_seq n
    have hy_pos : ∀ n, 0 < y n := fun n ↦ div_pos (neg_pos.mpr hx) (ha_pos n)
    have hy_tend : Tendsto y atTop (𝓝 0) := tendsto_const_nhds.div_atTop ha_top
    have hneg_y : ∀ n, m - y n = m + x / a_seq n := fun n ↦ by dsimp [y]; ring
    have hpow_eq : ∀ᶠ n : ℕ in atTop,
        K_s * ((-rightDeriv (criterionFun Q h t₀) (m - y n)) ^ (-s)) * ((n : ℝ) ^ (-s / 2)) =
          K_s * (Real.sqrt (n : ℝ) * (-rightDeriv (criterionFun Q h t₀) (m - y n))) ^ (-s) := by
      refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hrd_pos : 0 < -rightDeriv (criterionFun Q h t₀) (m - y n) :=
        lt_of_lt_of_le (min_rightDeriv_pos_of_unique_argmin
          (convexOn_criterionFun Q h hmeas hcvx hint t₀) huniq (hy_pos n)) (min_le_right _ _)
      have hsqrt_pow : (Real.sqrt (n : ℝ)) ^ (-s) = (n : ℝ) ^ (-s / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]; congr 1; ring
      rw [Real.mul_rpow (Real.sqrt_nonneg _) hrd_pos.le, hsqrt_pow]; ring
    have htail_le : ∀ᶠ n : ℕ in atTop,
        P.real {ω | ∃ k ≥ n, a_seq n * (smallestConvexMEstimator h t₀ X k ω - m) < x} ≤
          K_s * ((-rightDeriv (criterionFun Q h t₀) (m - y n)) ^ (-s)) * ((n : ℝ) ^ (-s / 2)) := by
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hy_tend.eventually (eventually_le_nhds hunif.1.1))
      refine eventually_atTop.mpr ⟨max 1 N₀, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := (le_max_left 1 N₀).trans hn
      have hy_le : y n ≤ x₀ := hN₀ n ((le_max_right 1 N₀).trans hn)
      have hev : {ω | ∃ k ≥ n, a_seq n * (smallestConvexMEstimator h t₀ X k ω - m) < x} =
          {ω | ∃ k ≥ n, smallestConvexMEstimator h t₀ X k ω - m < -y n} := by
        ext ω; simp only [mem_ofPred_eq, y]
        refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
        rw [← neg_div, lt_div_iff₀' (ha_pos n)]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
      rw [hev]
      refine (inf_smallestConvexMEstimator_sub_poly_bound hmeas hcvx hint huniq hX hindep hlaw hemp
        hs hunif.1 hn1 ⟨hy_pos n, hy_le⟩).trans ?_
      have hmom_le := rightDerivMoment_le_supRightDerivMoment hunif
        ⟨neg_le_neg hy_le, by linarith [hy_pos n, hunif.1.1]⟩
      have hrd_pow_nn : 0 ≤ (-rightDeriv (criterionFun Q h t₀) (m - y n)) ^ (-s) :=
        Real.rpow_nonneg (lt_of_lt_of_le (min_rightDeriv_pos_of_unique_argmin
          (convexOn_criterionFun Q h hmeas hcvx hint t₀) huniq (hy_pos n)) (min_le_right _ _)).le _
      have h0 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmom_le
        (marcinkiewiczZygmundConst_pos hs).le) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) s)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by simpa [K_s, mul_assoc] using h0) hrd_pow_nn)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hδ_neg : Tendsto (fun n : ℕ ↦
        ((Real.sqrt (n : ℝ) * (-rightDeriv (criterionFun Q h t₀) (m - y n)) : ℝ) : EReal))
        atTop (𝓝 (-δ x)) := by
      have heq : (fun n : ℕ ↦
          ((Real.sqrt (n : ℝ) * (-rightDeriv (criterionFun Q h t₀) (m - y n)) : ℝ) : EReal)) =
          fun n : ℕ ↦ -((Real.sqrt (n : ℝ) *
            rightDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal) :=
        funext fun n ↦ by rw [← EReal.coe_neg, ← hneg_y n, mul_neg]
      rw [heq]; exact (hδ x).neg
    split_ifs with hbot
    · have htop : -δ x = ⊤ := by rw [hbot]; simp
      have hprod_top : Tendsto (fun n : ℕ ↦
          Real.sqrt (n : ℝ) * (-rightDeriv (criterionFun Q h t₀) (m - y n))) atTop atTop :=
        tendsto_atTop.mpr fun B ↦
          ((EReal.tendsto_nhds_top_iff_real.mp (htop ▸ hδ_neg)) B).mono fun _ h ↦
            (EReal.coe_lt_coe_iff.mp h).le
      have hlim_zero : Tendsto (fun n : ℕ ↦
          K_s * (Real.sqrt (n : ℝ) * (-rightDeriv (criterionFun Q h t₀) (m - y n))) ^ (-s))
          atTop (𝓝 0) := by
        simpa only [mul_zero, Function.comp_def] using
          tendsto_const_nhds.mul ((tendsto_rpow_neg_atTop hs_pos).comp hprod_top)
      exact limsup_le_of_eventually_le_tendsto (fun _ ↦ measureReal_nonneg)
        (fun _ ↦ (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P)))
        htail_le (hlim_zero.congr' (hpow_eq.mono fun _ h ↦ h.symm))
    · have htop : -δ x ≠ ⊤ := fun h ↦ hbot (by simpa using congrArg Neg.neg h)
      have hbot' : -δ x ≠ ⊥ := fun h ↦ by rw [h] at hxδ; exact not_lt_of_ge bot_le hxδ
      have hδ_pos : 0 < (-δ x).toReal := EReal.toReal_pos hxδ htop
      have hprod : Tendsto (fun n : ℕ ↦
          Real.sqrt (n : ℝ) * (-rightDeriv (criterionFun Q h t₀) (m - y n)))
          atTop (𝓝 (-δ x).toReal) :=
        EReal.tendsto_coe.mp ((EReal.coe_toReal htop hbot').symm ▸ hδ_neg)
      exact limsup_le_of_eventually_le_tendsto (fun _ ↦ measureReal_nonneg)
        (fun _ ↦ (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P)))
        htail_le ((tendsto_const_nhds.mul
          (hprod.rpow_const (p := -s) (Or.inl hδ_pos.ne'))).congr'
            (hpow_eq.mono fun _ h ↦ h.symm))
  refine ⟨K_s, hK_pos, hsup_bound, hinf_bound, fun x hx hxδ_pos hxδ_neg ↦ ?_⟩
  set Δ : EReal := min (δ x) (-δ (-x))
  have hΔ_pos : (0 : EReal) < Δ := lt_min hxδ_pos hxδ_neg
  let u : ℕ → ℝ := fun n ↦
    P.real {ω | ∃ k ≥ n, x < a_seq n * (smallestConvexMEstimator h t₀ X k ω - m)}
  let v : ℕ → ℝ := fun n ↦
    P.real {ω | ∃ k ≥ n, a_seq n * (smallestConvexMEstimator h t₀ X k ω - m) < -x}
  have hu_le1 : ∀ n, u n ≤ 1 := fun _ ↦
    (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P))
  have hv_le1 : ∀ n, v n ≤ 1 := fun _ ↦
    (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P))
  have hsub_add : ∀ n : ℕ,
      P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h t₀ X k ω - m|} ≤
        u n + v n := by
    intro n
    refine (measureReal_mono ?_).trans (measureReal_union_le _ _)
    rintro ω ⟨k, hk, hlt⟩
    rw [← abs_of_pos (ha_pos n), ← abs_mul, lt_abs] at hlt
    rcases hlt with hpos | hneg
    · exact Or.inl ⟨k, hk, hpos⟩
    · exact Or.inr ⟨k, hk, by linarith⟩
  have hcob : ∀ f : ℕ → ℝ, (∀ n, 0 ≤ f n) → IsCoboundedUnder (· ≤ ·) atTop f := fun f h0 ↦
    ⟨0, fun _ ha ↦ let ⟨n₀, hn₀⟩ := eventually_atTop.mp ha; (h0 n₀).trans (hn₀ n₀ le_rfl)⟩
  have hls_mono : limsup (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h t₀ X k ω - m|}) atTop ≤
      limsup (u + v) atTop :=
    limsup_le_limsup (Eventually.of_forall hsub_add) (hcob _ fun _ ↦ measureReal_nonneg)
      ⟨2, eventually_atTop.mpr ⟨0, fun n _ ↦
        (add_le_add (hu_le1 n) (hv_le1 n)).trans_eq (by norm_num)⟩⟩
  have hls_add : limsup (u + v) atTop ≤ limsup u atTop + limsup v atTop :=
    limsup_add_le ⟨0, eventually_atTop.mpr ⟨0, fun _ _ ↦ measureReal_nonneg⟩⟩
      ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ hu_le1 n⟩⟩ (hcob v fun _ ↦ measureReal_nonneg)
      ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ hv_le1 n⟩⟩
  have h1_raw := hsup_bound x hx hxδ_pos
  have h2_raw := hinf_bound (-x) (neg_lt_zero.mpr hx) hxδ_neg
  change limsup _ atTop ≤ if Δ = ⊤ then 0 else 2 * K_s * Δ.toReal ^ (-s)
  split_ifs with hΔ_top
  · have hδx_top : δ x = ⊤ := eq_top_iff.mpr (hΔ_top ▸ min_le_left _ _)
    have hδnx_bot : δ (-x) = ⊥ := by
      simpa using congrArg Neg.neg (eq_top_iff.mpr (hΔ_top ▸ min_le_right _ _) : -δ (-x) = ⊤)
    simp only [hδx_top, ↓reduceIte] at h1_raw
    simp only [hδnx_bot, ↓reduceIte] at h2_raw
    exact hls_mono.trans (hls_add.trans ((add_le_add h1_raw h2_raw).trans_eq (add_zero 0)))
  · have hΔ_bot : Δ ≠ ⊥ := fun h ↦ by rw [h] at hΔ_pos; exact not_lt_of_ge bot_le hΔ_pos
    have hΔ_real_pos : 0 < Δ.toReal := EReal.toReal_pos hΔ_pos hΔ_top
    have h1 : limsup u atTop ≤ K_s * Δ.toReal ^ (-s) := by
      split_ifs at h1_raw with htop1
      · exact h1_raw.trans (mul_nonneg hK_nn (Real.rpow_nonneg hΔ_real_pos.le _))
      · have hδ_bot1 : δ x ≠ ⊥ := fun h ↦ by rw [h] at hxδ_pos; exact not_lt_of_ge bot_le hxδ_pos
        exact h1_raw.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hΔ_real_pos
          (EReal.toReal_le_toReal (min_le_left _ _) hΔ_bot htop1) (by linarith)) hK_nn)
    have h2 : limsup v atTop ≤ K_s * Δ.toReal ^ (-s) := by
      split_ifs at h2_raw with hbot2
      · exact h2_raw.trans (mul_nonneg hK_nn (Real.rpow_nonneg hΔ_real_pos.le _))
      · have htop2 : -δ (-x) ≠ ⊤ := fun h ↦ hbot2 (by simpa using congrArg Neg.neg h)
        have hbot2' : -δ (-x) ≠ ⊥ := fun h ↦ by rw [h] at hxδ_neg; exact not_lt_of_ge bot_le hxδ_neg
        exact h2_raw.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hΔ_real_pos
          (EReal.toReal_le_toReal (min_le_right _ _) hΔ_bot htop2) (by linarith)) hK_nn)
    exact hls_mono.trans (hls_add.trans ((add_le_add h1 h2).trans_eq (by ring)))

private lemma tendsto_min_delta_top {δ : ℝ → EReal}
    (hδ_top : Tendsto δ atTop (𝓝 ⊤)) (hδ_bot : Tendsto δ atBot (𝓝 ⊥)) :
    Tendsto (fun x : ℝ ↦ min (δ x) (-δ (-x))) atTop (𝓝 ⊤) := by
  rw [EReal.tendsto_nhds_top_iff_real]; intro B
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp ((EReal.tendsto_nhds_top_iff_real.mp hδ_top) B)
  obtain ⟨R₂, hR₂⟩ := eventually_atBot.mp ((EReal.tendsto_nhds_bot_iff_real.mp hδ_bot) (-B))
  refine eventually_atTop.mpr ⟨max R₁ (-R₂), fun x hx ↦ lt_min (hR₁ x ((le_max_left _ _).trans hx))
    (EReal.lt_neg_comm.mp (EReal.coe_neg B ▸
      hR₂ (-x) (by linarith [(le_max_right R₁ (-R₂)).trans hx])))⟩

/-- **Remark** (Ferger `arXiv:2311.17623v1`, Section 6, line 909, analogue of `\label{conj}`):
under the hypotheses of Corollary 7, if `δ(x) → +∞` as `x → +∞` and `δ(x) → -∞` as `x → -∞` in
`EReal`, then `lim_{x → ∞} limsup_{n → ∞} P(a_n sup_{k ≥ n} |m̂_k - m| > x) = 0`. -/
theorem tight_poly_sup_abs_of_tendsto_atTop {S Ω : Type*} [MeasurableSpace S] [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t)) (hcvx : ∀ s, ConvexOn ℝ univ (h s))
    (hint : HasIntegrableOneSidedDerivs Q h) {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) =
      {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) Q P) (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {s x₀ : ℝ} (hs : 2 ≤ s) (hunif : HasUniformRightDerivMoment Q h m s x₀)
    {a_seq : ℕ → ℝ} (ha_pos : ∀ n, 0 < a_seq n) (ha_top : Tendsto a_seq atTop atTop)
    {δ : ℝ → EReal} (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x))) (hδ_top : Tendsto δ atTop (𝓝 ⊤)) (hδ_bot : Tendsto δ atBot (𝓝 ⊥)) :
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h t₀ X k ω - m|}) atTop)
      atTop (𝓝 0) := by
  obtain ⟨K_s, hK_pos, _, _, htail⟩ := limsup_poly_tail_bounds_of_scaled_rightDeriv hmeas hcvx
    hint huniq hX hindep hlaw hemp hs hunif ha_pos ha_top hδ
  have hB_lim : Tendsto (fun B : ℝ ↦ 2 * K_s * B ^ (-s)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      (tendsto_const_nhds (x := 2 * K_s)).mul (tendsto_rpow_neg_atTop (by linarith))
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨B₀, hB₀⟩ := eventually_atTop.mp (hB_lim.eventually (eventually_lt_nhds hε))
  set B : ℝ := max B₀ 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right B₀ 1)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    ((EReal.tendsto_nhds_top_iff_real.mp (tendsto_min_delta_top hδ_top hδ_bot)) B)
  refine ⟨max R 1, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := zero_lt_one.trans_le ((le_max_right R 1).trans hx)
  have hΔ_gt : (B : EReal) < min (δ x) (-δ (-x)) := hR x ((le_max_left R 1).trans hx)
  have hΔ_pos : (0 : EReal) < min (δ x) (-δ (-x)) := (EReal.coe_pos.mpr hB_pos).trans hΔ_gt
  have hls_nn : 0 ≤ limsup (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * |smallestConvexMEstimator h t₀ X k ω - m|}) atTop :=
    le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ measureReal_nonneg)
      ⟨1, eventually_atTop.mpr ⟨0, fun _ _ ↦
        (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P))⟩⟩
  have hls_le := htail x hx_pos (lt_of_lt_of_le hΔ_pos (min_le_left _ _))
    (lt_of_lt_of_le hΔ_pos (min_le_right _ _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hls_nn]
  split_ifs at hls_le with hinf
  · exact hls_le.trans_lt hε
  · have hΔ_bot : min (δ x) (-δ (-x)) ≠ ⊥ := fun h ↦ by
      rw [h] at hΔ_pos; exact not_lt_of_ge bot_le hΔ_pos
    have hB_le : B ≤ (min (δ x) (-δ (-x))).toReal := by
      have h1 := hΔ_gt; rw [← EReal.coe_toReal hinf hΔ_bot, EReal.coe_lt_coe_iff] at h1; exact h1.le
    exact (hls_le.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hB_pos hB_le (by linarith)) (by positivity))).trans_lt
      (hB₀ B (le_max_left B₀ 1))

private lemma tendsto_zero_of_le_abs_tight {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℕ → Ω → ℝ} {a_seq : ℕ → ℝ}
    (ha_pos : ∀ n, 0 < a_seq n) {m : ℝ}
    (htight : Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
      P.real {ω | ∃ k ≥ n, x < a_seq n * |Z k ω - m|}) atTop) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
      P.real {ω | (∃ k ≥ n, x < a_seq n * (Z k ω - m)) ∨
        (∀ k ≥ n, a_seq n * (Z k ω - m) < -x)}) atTop) atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
      P.real {ω | (∃ k ≥ n, a_seq n * (Z k ω - m) < -x) ∨
        (∀ k ≥ n, x < a_seq n * (Z k ω - m))}) atTop) atTop (𝓝 0) := by
  have hbd : ∀ {E : ℕ → Set Ω}, 0 ≤ limsup (fun n ↦ P.real (E n)) atTop ∧
      IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ P.real (E n)) ∧
      IsBoundedUnder (· ≤ ·) atTop (fun n ↦ P.real (E n)) := fun {E} ↦
    let h1 : ∀ n, P.real (E n) ≤ 1 := fun _ ↦
      (measureReal_mono (subset_univ _)).trans_eq (probReal_univ (μ := P))
    ⟨le_limsup_of_frequently_le (Frequently.of_forall fun _ ↦ measureReal_nonneg)
        ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ h1 n⟩⟩,
      ⟨0, fun _ ha ↦ let ⟨n₀, hn₀⟩ :=
        eventually_atTop.mp ha; measureReal_nonneg.trans (hn₀ n₀ le_rfl)⟩,
      ⟨1, eventually_atTop.mpr ⟨0, fun n _ ↦ h1 n⟩⟩⟩
  refine ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htight
      ((eventually_gt_atTop 0).mono fun _ _ ↦ hbd.1)
      ((eventually_gt_atTop 0).mono fun x _ ↦ limsup_le_limsup (Eventually.of_forall fun n ↦
        measureReal_mono fun ω hω ↦ by
          rcases hω with ⟨k, hk, h⟩ | h
          · exact ⟨k, hk, h.trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) (ha_pos n).le)⟩
          · have h1 : x < a_seq n * -(Z n ω - m) := by have := h n le_rfl; linarith
            exact ⟨n, le_rfl,
              h1.trans_le (mul_le_mul_of_nonneg_left (neg_le_abs _) (ha_pos n).le)⟩)
        hbd.2.1 hbd.2.2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htight
      ((eventually_gt_atTop 0).mono fun _ _ ↦ hbd.1)
      ((eventually_gt_atTop 0).mono fun x _ ↦ limsup_le_limsup (Eventually.of_forall fun n ↦
        measureReal_mono fun ω hω ↦ by
          rcases hω with ⟨k, hk, h⟩ | h
          · have h1 : x < a_seq n * -(Z k ω - m) := by linarith
            exact ⟨k, hk,
              h1.trans_le (mul_le_mul_of_nonneg_left (neg_le_abs _) (ha_pos n).le)⟩
          · exact ⟨n, le_rfl,
              (h n le_rfl).trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) (ha_pos n).le)⟩)
        hbd.2.1 hbd.2.2)⟩

/-- **Remark** (Ferger `arXiv:2311.17623v1`, Section 6, line 909, analogue of `\label{conj}`):
under the assumptions of `tight_poly_sup_abs_of_tendsto_atTop`, the rescaled supremum
`a_n sup_{k ≥ n} (m̂_k - m)` and infimum `a_n inf_{k ≥ n} (m̂_k - m)` both satisfy two-sided
tightness (both upper- and lower-tail events vanish in `limsup` as `x → ∞`). -/
theorem tight_poly_sup_and_inf_of_tendsto_atTop {S Ω : Type*} [MeasurableSpace S]
    [MeasurableSpace Ω]
    {Q : Measure S} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : S → ℝ → ℝ} (hmeas : ∀ t, Measurable (fun s ↦ h s t)) (hcvx : ∀ s, ConvexOn ℝ univ (h s))
    (hint : HasIntegrableOneSidedDerivs Q h) {t₀ m : ℝ} (huniq : argminSet (criterionFun Q h t₀) =
      {m})
    {X : ℕ → Ω → S} (hX : ∀ i, Measurable (X i)) (hindep : iIndepFun X P)
    (hlaw : ∀ i, HasLaw (X i) Q P) (hemp : ∀ k ≥ 1, ∀ᵐ ω ∂P,
      (argminSet (empiricalCriterion h t₀ X k ω)).Nonempty ∧
        BddBelow (argminSet (empiricalCriterion h t₀ X k ω)))
    {s x₀ : ℝ} (hs : 2 ≤ s) (hunif : HasUniformRightDerivMoment Q h m s x₀)
    {a_seq : ℕ → ℝ} (ha_pos : ∀ n, 0 < a_seq n) (ha_top : Tendsto a_seq atTop atTop)
    {δ : ℝ → EReal} (hδ : ∀ x : ℝ, Tendsto (fun n : ℕ ↦
      ((Real.sqrt (n : ℝ) * rightDeriv (criterionFun Q h t₀) (m + x / a_seq n) : ℝ) : EReal))
      atTop (𝓝 (δ x))) (hδ_top : Tendsto δ atTop (𝓝 ⊤)) (hδ_bot : Tendsto δ atBot (𝓝 ⊥)) :
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
      P.real {ω | (∃ k ≥ n, x < a_seq n * (smallestConvexMEstimator h t₀ X k ω - m)) ∨
        (∀ k ≥ n, a_seq n * (smallestConvexMEstimator h t₀ X k ω - m) < -x)}) atTop)
      atTop (𝓝 0) ∧
    Tendsto (fun x : ℝ ↦ limsup (fun n : ℕ ↦
      P.real {ω | (∃ k ≥ n, a_seq n * (smallestConvexMEstimator h t₀ X k ω - m) < -x) ∨
        (∀ k ≥ n, x < a_seq n * (smallestConvexMEstimator h t₀ X k ω - m))}) atTop)
      atTop (𝓝 0) :=
  tendsto_zero_of_le_abs_tight ha_pos
    (tight_poly_sup_abs_of_tendsto_atTop hmeas hcvx hint huniq hX hindep hlaw hemp hs
      hunif ha_pos ha_top hδ hδ_top hδ_bot)

end PolynomialCorollaries

end Papers.arxiv_2311_17623
