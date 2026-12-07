module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Okano, Masaaki Imaizumi,
   "Distribution-on-Distribution Regression with Wasserstein Metric: Multivariate Gaussian
   Case", arXiv:2307.06137 (v3), https://arxiv.org/abs/2307.06137. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.RealAlgebraic.SignPatterns
public import PaperLib.Probability.EmpiricalProcess.Chaining
public import TauCeti.Topology.MetricSpace.CoveringNumbers
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.L2

/-!
# Metric Entropy and Packing Bounds for Bounded Polynomial Images

This module establishes quantitative metric entropy, packing-number, and quartic Dudley entropy
integral bounds for subsets of the unit ball in a finite-dimensional Euclidean space that lie in
the image of a multivariate polynomial map of bounded total degree, proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

In `arXiv:2307.06137v3`, the low-rank regression model of Section 3.2.2 and Theorem 2
(`draft_arXiv.tex:845-855`) parameterizes predicted tangent vectors as degree-$4$ multivariate
polynomials of $p \le 6 K (d_1 + d_2)$ scalar parameters. Replacing the faulty norm-like volume
ratio step in Appendix A (Theorem 2 proof, `draft_arXiv.tex:1266-1306`) with this
polynomial-image packing bound yields the logarithmic-factor-free Dudley entropy bound
$\mathcal{O}(\sqrt{p})$ needed for Theorem 2.

## Main declarations

- `log_finset_card_le_of_isSeparated_polyImage`: cardinality bound for any finite
  `ε`-separated subset (`0 < ε ≤ 1`) of `Set.range P ∩ Metric.closedBall 0 1`, via Paley–Zygmund
  and Markov inequalities on Gaussian linear observables, uniform threshold separation, and
  Warren's strict sign-pattern bound `MvPolynomial.card_strictSignPatterns_le_warren`.
- `packingNumber_polyImage_ne_top`, `log_packingNumber_polyImage_le`: finiteness and explicit
  upper bound on the `ε`-packing number for `0 < ε ≤ 1`.
- `coveringNumber_subset_polyImage_ne_top`, `log_coveringNumber_subset_polyImage_le`,
  `log_coveringNumber_polyImage_le`: covering number bounds on `(0, 2]` for subsets of
  `Set.range P ∩ Metric.closedBall 0 1`.
- `dudleyEntropyIntegral_polyImage_quartic_le`: explicit quartic (`d ≤ 4`) Dudley entropy
  integral bound `dudleyEntropyIntegral 2 F ≤ 19 * √(2 * (p : ℝ))`.
- `polyImage_quartic_separation_and_dudley_witness`: concrete non-vacuity witness on
  `EuclideanSpace ℝ (Fin 1)` with `p = 1` and `d = 1`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2307_06137

/-! ### 1. Gaussian and Uniform Separation Probabilities -/

section SeparationProbability

/-- Normalized uniform probability measure on `Set.Icc (-4 : ℝ) 4`. -/
private def unifIcc4 : Measure ℝ :=
  (8 : ℝ≥0∞)⁻¹ • (volume.restrict (Set.Icc (-4 : ℝ) 4))

private lemma isProbabilityMeasure_unifIcc4 : IsProbabilityMeasure unifIcc4 := by
  refine ⟨?_⟩
  rw [unifIcc4, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  have h8 : ENNReal.ofReal (4 - (-4 : ℝ)) = 8 := by norm_num
  rw [h8, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

private lemma unifIcc4_Ioo_ge {a b δ : ℝ} (ha : -4 ≤ a) (hb : b ≤ 4) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ b - a) :
    ENNReal.ofReal (δ / 8) ≤ unifIcc4 (Set.Ioo a b) := by
  have hsub : Set.Ioo a b ⊆ Set.Icc (-4 : ℝ) 4 := fun x hx ↦
    ⟨ha.trans hx.1.le, hx.2.le.trans hb⟩
  have hle : a ≤ b := by linarith
  rw [unifIcc4, smul_apply, smul_eq_mul,
    Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub, Real.volume_Ioo]
  have heq : (8 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (b - a) = ENNReal.ofReal ((b - a) / 8) := by
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [heq]
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hδ (by norm_num))

private lemma measurable_inner_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (u : E) :
    Measurable (fun y : E ↦ ⟪u, y⟫) :=
  (continuous_const.inner continuous_id).measurable

private lemma paley_zygmund_inner_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {u : E} (hu : 0 < ‖u‖) :
    (3 / 16 : ℝ) ≤ (stdGaussian E).real {y : E | ‖u‖ / 2 ≤ |⟪u, y⟫|} := by
  let μ : Measure E := stdGaussian E
  let A : Set E := {y : E | ‖u‖ / 2 ≤ |⟪u, y⟫|}
  have hm : Measurable (fun y : E ↦ ⟪u, y⟫) := measurable_inner_right u
  have hm_abs : Measurable (fun y : E ↦ |⟪u, y⟫|) :=
    (continuous_abs.comp (continuous_const.inner continuous_id)).measurable
  have hA : MeasurableSet A := measurableSet_le measurable_const hm_abs
  have hf2 : Integrable (fun y : E ↦ ⟪u, y⟫ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (TauCeti.Probability.memLp_inner_stdGaussian u 2 (by simp)).integrable_norm_pow
        (by norm_num)
  have hf4 : Integrable (fun y : E ↦ ⟪u, y⟫ ^ 4) μ := by
    simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
      (TauCeti.Probability.memLp_inner_stdGaussian u 4 (by simp)).integrable_norm_pow
        (by norm_num)
  have hint2 : (∫ y, ⟪u, y⟫ ^ 2 ∂μ) = ‖u‖ ^ 2 :=
    TauCeti.Probability.integral_sq_inner_stdGaussian u
  have hint4 : (∫ y, ⟪u, y⟫ ^ 4 ∂μ) = 3 * ‖u‖ ^ 4 :=
    TauCeti.Probability.integral_pow_four_inner_stdGaussian u
  have hsplit : (∫ y, ⟪u, y⟫ ^ 2 ∂μ) =
      (∫ y in A, ⟪u, y⟫ ^ 2 ∂μ) + ∫ y in Aᶜ, ⟪u, y⟫ ^ 2 ∂μ :=
    (integral_add_compl hA hf2).symm
  have hcompl : ∫ y in Aᶜ, ⟪u, y⟫ ^ 2 ∂μ ≤ ‖u‖ ^ 2 / 4 := by
    have hbd : ∀ y ∈ Aᶜ, ⟪u, y⟫ ^ 2 ≤ ‖u‖ ^ 2 / 4 := by
      intro y hy
      have hlt : |⟪u, y⟫| < ‖u‖ / 2 := not_le.mp hy
      have hsq : |⟪u, y⟫| ^ 2 ≤ (‖u‖ / 2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hlt.le 2
      simpa only [sq_abs, div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using hsq
    calc
      ∫ y in Aᶜ, ⟪u, y⟫ ^ 2 ∂μ ≤ ∫ _ in Aᶜ, (‖u‖ ^ 2 / 4) ∂μ :=
        setIntegral_mono_on hf2.integrableOn
          (integrableOn_const (hs := measure_ne_top μ _)) hA.compl hbd
      _ = μ.real Aᶜ * (‖u‖ ^ 2 / 4) := by
        rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * (‖u‖ ^ 2 / 4) :=
        mul_le_mul_of_nonneg_right measureReal_le_one (by positivity)
      _ = ‖u‖ ^ 2 / 4 := one_mul _
  have hgood : (3 / 4 : ℝ) * ‖u‖ ^ 2 ≤ ∫ y in A, ⟪u, y⟫ ^ 2 ∂μ := by linarith
  have hmem1 : MemLp (A.indicator (1 : E → ℝ)) 2 μ :=
    (memLp_const (1 : ℝ)).indicator hA.nullMeasurableSet
  have hmem2 : MemLp (fun y : E ↦ ⟪u, y⟫ ^ 2) 2 μ := by
    rw [memLp_two_iff_integrable_sq (hm.pow_const 2).aestronglyMeasurable]
    simpa only [← pow_mul] using hf4
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hmem1 hmem2
  have hmul : ∫ y, A.indicator (1 : E → ℝ) y * ⟪u, y⟫ ^ 2 ∂μ =
      ∫ y in A, ⟪u, y⟫ ^ 2 ∂μ := by
    rw [← integral_indicator hA]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ A <;> simp [hy]
  have hind2 : ∫ y, (A.indicator (1 : E → ℝ) y) ^ 2 ∂μ = μ.real A := by
    have heq : (fun y : E ↦ (A.indicator (1 : E → ℝ) y) ^ 2) = A.indicator (1 : E → ℝ) := by
      ext y
      by_cases hy : y ∈ A <;> simp [hy]
    rw [heq, integral_indicator hA]
    simp [smul_eq_mul]
  have hpow4 : ∫ y, (⟪u, y⟫ ^ 2) ^ 2 ∂μ = 3 * ‖u‖ ^ 4 := by
    simpa only [← pow_mul] using hint4
  rw [hmul, hind2, hpow4] at hcs
  have hsq_le : ((3 / 4 : ℝ) * ‖u‖ ^ 2) ^ 2 ≤ μ.real A * (3 * ‖u‖ ^ 4) :=
    (pow_le_pow_left₀ (by positivity) hgood 2).trans hcs
  have hu4 : 0 < 3 * ‖u‖ ^ 4 := by positivity
  nlinarith

private lemma markov_abs_inner_ge_four_stdGaussian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a : E} (ha : ‖a‖ ≤ 1) :
    (stdGaussian E).real {y : E | 4 ≤ |⟪a, y⟫|} ≤ 3 / 256 := by
  let μ : Measure E := stdGaussian E
  have hf4 : Integrable (fun y : E ↦ ⟪a, y⟫ ^ 4) μ := by
    simpa only [Real.norm_eq_abs, (by decide : Even 4).pow_abs] using
      (TauCeti.Probability.memLp_inner_stdGaussian a 4 (by simp)).integrable_norm_pow
        (by norm_num)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun y ↦ (pow_nonneg (sq_nonneg _) 2).trans_eq (by ring))
    hf4 (256 : ℝ)
  have hset : {y : E | 4 ≤ |⟪a, y⟫|} ⊆ {y : E | (256 : ℝ) ≤ ⟪a, y⟫ ^ 4} := by
    intro y hy
    have h4 : (4 : ℝ) ^ 4 ≤ |⟪a, y⟫| ^ 4 := pow_le_pow_left₀ (by norm_num) hy 4
    have hev : |⟪a, y⟫| ^ 4 = ⟪a, y⟫ ^ 4 := (by decide : Even 4).pow_abs _
    norm_num at h4
    change 256 ≤ ⟪a, y⟫ ^ 4
    rw [← hev]
    exact h4
  have hm_le : μ.real {y : E | 4 ≤ |⟪a, y⟫|} ≤ μ.real {y : E | (256 : ℝ) ≤ ⟪a, y⟫ ^ 4} :=
    measureReal_mono hset
  have hint : ∫ y, ⟪a, y⟫ ^ 4 ∂μ ≤ 3 := by
    rw [TauCeti.Probability.integral_pow_four_inner_stdGaussian a]
    have ha4 : ‖a‖ ^ 4 ≤ 1 := pow_le_one₀ (norm_nonneg a) ha
    linarith
  linarith

private lemma prod_stdGaussian_unifIcc4_inner_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (a : E) :
    ((stdGaussian E).prod unifIcc4) {p : E × ℝ | ⟪a, p.1⟫ = p.2} = 0 := by
  have : IsProbabilityMeasure unifIcc4 := isProbabilityMeasure_unifIcc4
  have hm : MeasurableSet {p : E × ℝ | ⟪a, p.1⟫ = p.2} := by
    have hsub : {p : E × ℝ | ⟪a, p.1⟫ = p.2} =
        (fun p : E × ℝ ↦ ⟪a, p.1⟫ - p.2) ⁻¹' {0} := by
      ext p; simp [sub_eq_zero]
    rw [hsub]
    exact (measurableSet_singleton 0).preimage
      (((measurable_inner_right a).comp measurable_fst).sub measurable_snd)
  rw [Measure.prod_apply hm]
  refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left hm)).mpr
    (Filter.Eventually.of_forall fun y ↦ ?_)
  have hpre : Prod.mk y ⁻¹' {p : E × ℝ | ⟪a, p.1⟫ = p.2} = {⟪a, y⟫} := by
    ext c; simp [eq_comm]
  dsimp only
  rw [Pi.zero_apply, hpre, unifIcc4, smul_apply, smul_eq_mul,
    Measure.restrict_apply (measurableSet_singleton _)]
  have hle : volume ({⟪a, y⟫} ∩ Set.Icc (-4 : ℝ) 4) ≤ volume ({⟪a, y⟫} : Set ℝ) :=
    measure_mono Set.inter_subset_left
  rw [Real.volume_singleton] at hle
  rw [le_zero_iff.mp hle, mul_zero]

private lemma measurableSet_sepSet {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] (a b : E) :
    MeasurableSet
      {p : E × ℝ | p.2 ∈ Set.Ioo (min ⟪a, p.1⟫ ⟪b, p.1⟫) (max ⟪a, p.1⟫ ⟪b, p.1⟫)} :=
  (measurableSet_lt
    (((measurable_inner_right a).comp measurable_fst).min
      ((measurable_inner_right b).comp measurable_fst)) measurable_snd).inter
    (measurableSet_lt measurable_snd
      (((measurable_inner_right a).comp measurable_fst).max
        ((measurable_inner_right b).comp measurable_fst)))

private lemma prod_stdGaussian_unifIcc4_sep_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {a b : E} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) {ε : ℝ} (hε0 : 0 < ε) (hεab : ε ≤ ‖a - b‖) :
    ε / 100 < ((stdGaussian E).prod unifIcc4).real
      {p : E × ℝ | p.2 ∈ Set.Ioo (min ⟪a, p.1⟫ ⟪b, p.1⟫) (max ⟪a, p.1⟫ ⟪b, p.1⟫)} := by
  let μG : Measure E := stdGaussian E
  have : IsProbabilityMeasure unifIcc4 := isProbabilityMeasure_unifIcc4
  let μP : Measure (E × ℝ) := μG.prod unifIcc4
  let Sep : Set (E × ℝ) :=
    {p : E × ℝ | p.2 ∈ Set.Ioo (min ⟪a, p.1⟫ ⟪b, p.1⟫) (max ⟪a, p.1⟫ ⟪b, p.1⟫)}
  let Gab : Set E :=
    {y : E | ‖a - b‖ / 2 ≤ |⟪a - b, y⟫| ∧ |⟪a, y⟫| < 4 ∧ |⟪b, y⟫| < 4}
  have hSep : MeasurableSet Sep := measurableSet_sepSet a b
  have hsub : {y : E | ‖a - b‖ / 2 ≤ |⟪a - b, y⟫|} ⊆
      Gab ∪ {y : E | 4 ≤ |⟪a, y⟫|} ∪ {y : E | 4 ≤ |⟪b, y⟫|} := by
    intro y hy
    by_cases hya : 4 ≤ |⟪a, y⟫|
    · exact Or.inl (Or.inr hya)
    · by_cases hyb : 4 ≤ |⟪b, y⟫|
      · exact Or.inr hyb
      · exact Or.inl (Or.inl ⟨hy, not_le.mp hya, not_le.mp hyb⟩)
  have hpz := paley_zygmund_inner_stdGaussian (lt_of_lt_of_le hε0 hεab)
  have hma := markov_abs_inner_ge_four_stdGaussian ha
  have hmb := markov_abs_inner_ge_four_stdGaussian hb
  have hunion1 : μG.real (Gab ∪ {y : E | 4 ≤ |⟪a, y⟫|}) ≤
      μG.real Gab + μG.real {y : E | 4 ≤ |⟪a, y⟫|} :=
    measureReal_union_le _ _
  have hunion2 : μG.real (Gab ∪ {y : E | 4 ≤ |⟪a, y⟫|} ∪ {y : E | 4 ≤ |⟪b, y⟫|}) ≤
      μG.real (Gab ∪ {y : E | 4 ≤ |⟪a, y⟫|}) + μG.real {y : E | 4 ≤ |⟪b, y⟫|} :=
    measureReal_union_le _ _
  have hunion : μG.real {y : E | ‖a - b‖ / 2 ≤ |⟪a - b, y⟫|} ≤
      μG.real Gab + μG.real {y : E | 4 ≤ |⟪a, y⟫|} + μG.real {y : E | 4 ≤ |⟪b, y⟫|} := by
    have hm := measureReal_mono (μ := μG) hsub
    linarith
  have hGab_real : (21 / 128 : ℝ) ≤ μG.real Gab := by linarith
  have hslice : ∀ y ∈ Gab, ENNReal.ofReal (ε / 16) ≤ unifIcc4 (Prod.mk y ⁻¹' Sep) := by
    intro y ⟨hy_diff, hy_a, hy_b⟩
    have ha4 : -4 ≤ min ⟪a, y⟫ ⟪b, y⟫ :=
      le_min (abs_lt.mp hy_a).1.le (abs_lt.mp hy_b).1.le
    have hb4 : max ⟪a, y⟫ ⟪b, y⟫ ≤ 4 :=
      max_le (abs_lt.mp hy_a).2.le (abs_lt.mp hy_b).2.le
    have hgap : ε / 2 ≤ max ⟪a, y⟫ ⟪b, y⟫ - min ⟪a, y⟫ ⟪b, y⟫ := by
      have hdiff : max ⟪a, y⟫ ⟪b, y⟫ - min ⟪a, y⟫ ⟪b, y⟫ = |⟪a - b, y⟫| := by
        rw [inner_sub_left, max_sub_min_eq_abs, abs_sub_comm]
      linarith
    have h16 : (ε / 2) / 8 = ε / 16 := by ring
    have hIoo := unifIcc4_Ioo_ge ha4 hb4 (by positivity) hgap
    rw [h16] at hIoo
    exact hIoo
  have hprod_ge : ENNReal.ofReal (ε / 16) * μG Gab ≤ μP Sep := by
    rw [Measure.prod_apply hSep]
    calc
      ENNReal.ofReal (ε / 16) * μG Gab = ∫⁻ _ in Gab, ENNReal.ofReal (ε / 16) ∂μG := by
        rw [setLIntegral_const]
      _ ≤ ∫⁻ y in Gab, unifIcc4 (Prod.mk y ⁻¹' Sep) ∂μG :=
        setLIntegral_mono_ae (measurable_measure_prodMk_left hSep).aemeasurable
          (Filter.Eventually.of_forall hslice)
      _ ≤ ∫⁻ y, unifIcc4 (Prod.mk y ⁻¹' Sep) ∂μG :=
        setLIntegral_le_lintegral _ _
  have hreal_ge : (ε / 16) * μG.real Gab ≤ μP.real Sep := by
    have hfin : ENNReal.ofReal (ε / 16) * μG Gab =
        ENNReal.ofReal ((ε / 16) * μG.real Gab) := by
      rw [ENNReal.ofReal_mul (by positivity), measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μG _)]
    rw [hfin] at hprod_ge
    have hle := ENNReal.toReal_mono (measure_ne_top μP Sep) hprod_ge
    rwa [ENNReal.toReal_ofReal (by positivity), measureReal_def] at hle
  have h21 : (ε / 16) * (21 / 128 : ℝ) ≤ (ε / 16) * μG.real Gab :=
    mul_le_mul_of_nonneg_left hGab_real (by positivity)
  linarith

end SeparationProbability

/-! ### 2. Separated Finset Cardinality Bound via Warren's Theorem -/

section FinsetSeparatedBound

private lemma totalDegree_sum_le {ι : Type*} [Fintype ι] {p d : ℕ}
    (f : ι → MvPolynomial (Fin p) ℝ) (hf : ∀ i, (f i).totalDegree ≤ d) :
    (∑ i : ι, f i).totalDegree ≤ d := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hf a) ih)

private lemma exists_poly_strictSign_sep_of_isSeparated {ι : Type*} [Fintype ι] {p d : ℕ}
    (Q : ι → MvPolynomial (Fin p) ℝ) (hdeg : ∀ i, (Q i).totalDegree ≤ d)
    {ε : ℝ≥0} (hε0 : 0 < ε) {s : Finset (EuclideanSpace ℝ ι)} (hs2 : 2 ≤ s.card)
    (hs : (s : Set (EuclideanSpace ℝ ι)) ⊆
      Set.range (fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (Q i)) ∩
        Metric.closedBall 0 1)
    (hsep : Metric.IsSeparated ε (s : Set (EuclideanSpace ℝ ι))) :
    let k : ℕ := max p ⌈300 * Real.log (s.card : ℝ) / (ε : ℝ)⌉₊
    ∃ R : Fin k → MvPolynomial (Fin p) ℝ,
      (∀ l, (R l).totalDegree ≤ d) ∧
      s.card ≤ Nat.card (PaperLib.MvPolynomial.strictSignPatterns R) := by
  classical
  intro k
  let E := EuclideanSpace ℝ ι
  have : IsProbabilityMeasure unifIcc4 := isProbabilityMeasure_unifIcc4
  let μP : Measure (E × ℝ) := (stdGaussian E).prod unifIcc4
  let μK : Measure (Fin k → E × ℝ) := Measure.pi (fun _ : Fin k ↦ μP)
  let zeroEv : Fin k → E → Set (Fin k → E × ℝ) := fun l a ↦
    (Function.eval l) ⁻¹' {q : E × ℝ | ⟪a, q.1⟫ = q.2}
  let sepSet : E → E → Set (E × ℝ) := fun a b ↦
    {q : E × ℝ | q.2 ∈ Set.Ioo (min ⟪a, q.1⟫ ⟪b, q.1⟫) (max ⟪a, q.1⟫ ⟪b, q.1⟫)}
  let failEv : E → E → Set (Fin k → E × ℝ) := fun a b ↦
    Set.univ.pi (fun _ : Fin k ↦ (sepSet a b)ᶜ)
  let M : ℕ := s.card
  let e : Fin M ≃ s := s.equivFin.symm
  let pairs : Finset (Fin M × Fin M) :=
    (Finset.univ : Finset (Fin M × Fin M)).filter (fun q ↦ q.1 < q.2)
  let badZero : Set (Fin k → E × ℝ) := ⋃ l : Fin k, ⋃ a ∈ s, zeroEv l a
  let badFail : Set (Fin k → E × ℝ) := ⋃ q ∈ pairs, failEv (e q.1).1 (e q.2).1
  have hbadZero : μK badZero = 0 :=
    measure_iUnion_null fun l ↦ (measure_biUnion_null_iff s.countable_toSet).mpr fun a _ ↦
      Measure.pi_eval_preimage_null (fun _ : Fin k ↦ μP)
        (prod_stdGaussian_unifIcc4_inner_eq_zero a)
  have hpairs_card : (pairs.card : ℝ) ≤ (M : ℝ) ^ 2 / 2 := by
    let pairsOpp : Finset (Fin M × Fin M) :=
      (Finset.univ : Finset (Fin M × Fin M)).filter (fun q ↦ q.2 < q.1)
    have hdisj : Disjoint pairs pairsOpp := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [pairs, pairsOpp, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
    have hcard_eq : pairs.card = pairsOpp.card :=
      Finset.card_bij (fun q _ ↦ (q.2, q.1))
        (fun q hq ↦ by
          simp only [pairs, pairsOpp, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact hq)
        (fun q₁ _ q₂ _ h ↦ Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1)
        (fun q hq ↦ ⟨(q.2, q.1), by
          simp only [pairs, pairsOpp, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
          exact hq, rfl⟩)
    have hle : 2 * pairs.card ≤ M * M := by
      calc
        2 * pairs.card = pairs.card + pairsOpp.card := by omega
        _ = (pairs ∪ pairsOpp).card := (Finset.card_union_of_disjoint hdisj).symm
        _ ≤ (Finset.univ : Finset (Fin M × Fin M)).card :=
          Finset.card_le_card (Finset.subset_univ _)
        _ = M * M := by simp
    have hleR : (2 : ℝ) * (pairs.card : ℝ) ≤ (M : ℝ) ^ 2 := by
      exact_mod_cast (hle.trans_eq (sq M).symm)
    linarith
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr (lt_of_lt_of_le (by norm_num) hs2)
  have hfail_bound : ∀ q ∈ pairs, μK.real (failEv (e q.1).1 (e q.2).1) ≤ 1 / (M : ℝ) ^ 3 := by
    intro q hq
    let a : E := (e q.1).1
    let b : E := (e q.2).1
    have ha_mem : a ∈ s := (e q.1).2
    have hb_mem : b ∈ s := (e q.2).2
    have ha_norm : ‖a‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (hs ha_mem).2
    have hb_norm : ‖b‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using (hs hb_mem).2
    have hq_lt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
    have hab_ne : a ≠ b := fun h ↦ hq_lt.ne (e.injective (Subtype.ext h))
    have hsep_ab : (ε : ℝ) ≤ ‖a - b‖ := by
      have h1 : (ε : ℝ≥0∞) < edist a b := hsep ha_mem hb_mem hab_ne
      rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, dist_eq_norm] at h1
      exact h1.le
    have hεr : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε0
    have hsep_prob : (ε : ℝ) / 100 < μP.real (sepSet a b) :=
      prod_stdGaussian_unifIcc4_sep_ge ha_norm hb_norm hεr hsep_ab
    have hcompl_prob : μP.real (sepSet a b)ᶜ ≤ Real.exp (-((ε : ℝ) / 100)) := by
      rw [measureReal_compl (measurableSet_sepSet a b), measureReal_def, measure_univ,
        ENNReal.toReal_one]
      have hexp := Real.add_one_le_exp (-((ε : ℝ) / 100))
      linarith
    have hpi : μK (failEv a b) = μP (sepSet a b)ᶜ ^ k := by
      change μK (Set.univ.pi fun _ : Fin k ↦ (sepSet a b)ᶜ) = _
      rw [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hpi_real : μK.real (failEv a b) = (μP.real (sepSet a b)ᶜ) ^ k := by
      rw [measureReal_def, hpi, ENNReal.toReal_pow, measureReal_def]
    have hk_ge : 300 * Real.log (M : ℝ) / (ε : ℝ) ≤ (k : ℝ) := by
      have h1 : 300 * Real.log (M : ℝ) / (ε : ℝ) ≤
          (⌈300 * Real.log (M : ℝ) / (ε : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈300 * Real.log (M : ℝ) / (ε : ℝ)⌉₊ : ℝ) ≤ (k : ℝ) := by
        exact_mod_cast (le_max_right p _)
      exact h1.trans h2
    have hexp_ge : 3 * Real.log (M : ℝ) ≤ (k : ℝ) * ((ε : ℝ) / 100) := by
      have hmul := mul_le_mul_of_nonneg_right hk_ge
        (div_nonneg hεr.le (by norm_num : (0 : ℝ) ≤ 100))
      have heq : (300 * Real.log (M : ℝ) / (ε : ℝ)) * ((ε : ℝ) / 100) =
          3 * Real.log (M : ℝ) := by
        field_simp [hεr.ne']
        ring
      exact heq ▸ hmul
    calc
      μK.real (failEv a b) = (μP.real (sepSet a b)ᶜ) ^ k := hpi_real
      _ ≤ (Real.exp (-((ε : ℝ) / 100))) ^ k :=
        pow_le_pow_left₀ measureReal_nonneg hcompl_prob k
      _ = Real.exp ((k : ℝ) * (-((ε : ℝ) / 100))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-(3 * Real.log (M : ℝ))) :=
        Real.exp_le_exp.mpr (by linarith)
      _ = 1 / (M : ℝ) ^ 3 := by
        rw [Real.exp_neg, show (3 : ℝ) * Real.log (M : ℝ) = ((3 : ℕ) : ℝ) * Real.log (M : ℝ) by
          norm_num, Real.exp_nat_mul, Real.exp_log hM_pos, one_div]
  have hbadFail : μK.real badFail ≤ 1 / 4 := by
    have hbi : μK badFail ≤ ∑ q ∈ pairs, μK (failEv (e q.1).1 (e q.2).1) :=
      measure_biUnion_finset_le _ _
    have hbi_real : μK.real badFail ≤ ∑ q ∈ pairs, μK.real (failEv (e q.1).1 (e q.2).1) := by
      rw [measureReal_def]
      refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ ↦ measure_ne_top μK _) hbi)
        |>.trans_eq ?_
      rw [ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top μK _)]
      rfl
    have hsum_le : ∑ q ∈ pairs, μK.real (failEv (e q.1).1 (e q.2).1) ≤
        (pairs.card : ℝ) * (1 / (M : ℝ) ^ 3) := by
      calc
        ∑ q ∈ pairs, μK.real (failEv (e q.1).1 (e q.2).1) ≤
            ∑ _ ∈ pairs, (1 / (M : ℝ) ^ 3) := Finset.sum_le_sum hfail_bound
        _ = (pairs.card : ℝ) * (1 / (M : ℝ) ^ 3) := by simp
    have hprod : (pairs.card : ℝ) * (1 / (M : ℝ) ^ 3) ≤ 1 / (2 * (M : ℝ)) := by
      calc
        (pairs.card : ℝ) * (1 / (M : ℝ) ^ 3) ≤ ((M : ℝ) ^ 2 / 2) * (1 / (M : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hpairs_card (by positivity)
        _ = 1 / (2 * (M : ℝ)) := by
          field_simp [hM_pos.ne']
    have hM2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hs2
    have h14 : 1 / (2 * (M : ℝ)) ≤ 1 / 4 := by
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hbad_lt : μK (badZero ∪ badFail) < 1 := by
    have hle : μK (badZero ∪ badFail) ≤ μK badFail :=
      (measure_union_le badZero badFail).trans_eq (by rw [hbadZero, zero_add])
    have hfin : μK badFail < 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μK badFail), ← measureReal_def,
        ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by linarith)
    exact lt_of_le_of_lt hle hfin
  have hex_good : ∃ ω : Fin k → E × ℝ, ω ∉ badZero ∪ badFail := by
    by_contra! h_all
    have huniv : badZero ∪ badFail = Set.univ := Set.eq_univ_iff_forall.mpr h_all
    rw [huniv, measure_univ] at hbad_lt
    exact lt_irrefl 1 hbad_lt
  obtain ⟨ω, hω⟩ := hex_good
  have hω_zero : ω ∉ badZero := fun h ↦ hω (Or.inl h)
  have hω_fail : ω ∉ badFail := fun h ↦ hω (Or.inr h)
  let R : Fin k → MvPolynomial (Fin p) ℝ := fun l ↦
    (∑ i : ι, MvPolynomial.C ((ω l).1.ofLp i) * Q i) + MvPolynomial.C (-(ω l).2)
  have hR_deg : ∀ l, (R l).totalDegree ≤ d := by
    intro l
    refine (MvPolynomial.totalDegree_add _ _).trans
      (max_le ?_ (by simpa only [MvPolynomial.totalDegree_C] using Nat.zero_le d))
    refine totalDegree_sum_le _ fun i ↦ (MvPolynomial.totalDegree_mul _ _).trans ?_
    simpa [MvPolynomial.totalDegree_C] using hdeg i
  have hmem_range : ∀ v ∈ s, ∃ x : Fin p → ℝ,
      (WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (Q i)) = v := fun v hv ↦ (hs hv).1
  choose xv hxv using fun v : s ↦ hmem_range v.1 v.2
  have heval_R : ∀ (v : s) (l : Fin k),
      MvPolynomial.eval (xv v) (R l) = ⟪v.1, (ω l).1⟫ - (ω l).2 := by
    intro v l
    simp only [R, map_add, map_sum, map_mul, MvPolynomial.eval_C, sub_eq_add_neg, add_left_inj]
    rw [PiLp.inner_apply, ← hxv v]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [RCLike.inner_apply]
  have hne_zero : ∀ (v : s) (l : Fin k), MvPolynomial.eval (xv v) (R l) ≠ 0 := by
    intro v l heq
    rw [heval_R, sub_eq_zero] at heq
    exact hω_zero (Set.mem_iUnion.mpr ⟨l, Set.mem_iUnion₂.mpr ⟨v.1, v.2, heq⟩⟩)
  let φ : s → PaperLib.MvPolynomial.strictSignPatterns R := fun v ↦
    ⟨PaperLib.MvPolynomial.strictSignVector R (xv v),
      (PaperLib.MvPolynomial.mem_strictSignPatterns_iff R _).mpr ⟨xv v, hne_zero v, rfl⟩⟩
  have hφ_inj : Function.Injective φ := by
    intro v₁ v₂ hEq
    by_contra hne
    have hidx : e.symm v₁ ≠ e.symm v₂ := fun h ↦ hne (e.symm.injective h)
    have hsep_pair : ∀ {u w : s}, e.symm u < e.symm w →
        ∃ l : Fin k, (ω l) ∈ sepSet u.1 w.1 := by
      intro u w hlt
      have hmem : (e.symm u, e.symm w) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      have hnot : ω ∉ failEv u.1 w.1 := by
        intro hf
        apply hω_fail
        refine Set.mem_iUnion₂.mpr ⟨(e.symm u, e.symm w), hmem, ?_⟩
        simpa only [Equiv.apply_symm_apply] using hf
      by_contra! h_all
      exact hnot fun l _ ↦ h_all l
    have hdiff_sign : ∀ {u w : s}, (∃ l : Fin k, (ω l) ∈ sepSet u.1 w.1) →
        PaperLib.MvPolynomial.strictSignVector R (xv u) ≠
          PaperLib.MvPolynomial.strictSignVector R (xv w) := by
      rintro u w ⟨l, hl⟩ hvec
      have hval := congrFun hvec l
      rw [PaperLib.MvPolynomial.strictSignVector_apply,
        PaperLib.MvPolynomial.strictSignVector_apply, heval_R, heval_R] at hval
      change (ω l).2 ∈ Set.Ioo (min ⟪u.1, (ω l).1⟫ ⟪w.1, (ω l).1⟫)
        (max ⟪u.1, (ω l).1⟫ ⟪w.1, (ω l).1⟫) at hl
      rcases lt_trichotomy ⟪u.1, (ω l).1⟫ ⟪w.1, (ω l).1⟫ with hlt | heq | hgt
      · rw [min_eq_left hlt.le, max_eq_right hlt.le] at hl
        have ha' : ¬ 0 < ⟪u.1, (ω l).1⟫ - (ω l).2 := by linarith [hl.1]
        have hb' : 0 < ⟪w.1, (ω l).1⟫ - (ω l).2 := by linarith [hl.2]
        simp [ha', hb'] at hval
      · rw [heq, min_self, max_self] at hl
        linarith [hl.1, hl.2]
      · rw [min_eq_right hgt.le, max_eq_left hgt.le] at hl
        have ha' : 0 < ⟪u.1, (ω l).1⟫ - (ω l).2 := by linarith [hl.2]
        have hb' : ¬ 0 < ⟪w.1, (ω l).1⟫ - (ω l).2 := by linarith [hl.1]
        simp [ha', hb'] at hval
    have hvec_eq : PaperLib.MvPolynomial.strictSignVector R (xv v₁) =
        PaperLib.MvPolynomial.strictSignVector R (xv v₂) := congrArg Subtype.val hEq
    rcases lt_or_gt_of_ne hidx with hlt | hgt
    · exact hdiff_sign (hsep_pair hlt) hvec_eq
    · exact hdiff_sign (hsep_pair hgt) hvec_eq.symm
  have _ : Finite (PaperLib.MvPolynomial.strictSignPatterns R) :=
    (PaperLib.MvPolynomial.strictSignPatterns_finite R).to_subtype
  have hcard := Nat.card_le_card_of_injective φ hφ_inj
  rw [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  exact ⟨R, hR_deg, hcard⟩

private lemma one_lt_exp_one : (1 : ℝ) < Real.exp 1 :=
  Real.one_lt_exp_iff.mpr one_pos

private lemma exp_one_lt_three : Real.exp 1 < 3 := by
  have h : (5 / 6 : ℝ) < Real.exp (-(1 / 6 : ℝ)) := by
    have h1 := Real.add_one_lt_exp (by norm_num : -(1 / 6 : ℝ) ≠ 0)
    linarith
  have hpow : (5 / 6 : ℝ) ^ 6 < (Real.exp (-(1 / 6 : ℝ))) ^ 6 :=
    pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  have hexp : (Real.exp (-(1 / 6 : ℝ))) ^ 6 = (Real.exp 1)⁻¹ := by
    rw [← Real.exp_nat_mul, show ((6 : ℕ) : ℝ) * -(1 / 6 : ℝ) = -1 by norm_num, Real.exp_neg]
  rw [hexp] at hpow
  have hmul := mul_lt_mul_of_pos_right hpow (Real.exp_pos 1)
  rw [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at hmul
  norm_num at hmul
  linarith

/-- Cardinality bound for any finite `ε`-separated subset (`0 < ε ≤ 1`) of a degree-`d`
polynomial image intersected with the closed unit ball in `EuclideanSpace ℝ ι`. -/
theorem log_finset_card_le_of_isSeparated_polyImage {ι : Type*} [Fintype ι] {p d : ℕ}
    (hp : 1 ≤ p) (hd : 1 ≤ d) (Q : ι → MvPolynomial (Fin p) ℝ)
    (hdeg : ∀ i, (Q i).totalDegree ≤ d) {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {s : Finset (EuclideanSpace ℝ ι)}
    (hs : (s : Set (EuclideanSpace ℝ ι)) ⊆
      Set.range (fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (Q i)) ∩
        Metric.closedBall 0 1)
    (hsep : Metric.IsSeparated ε (s : Set (EuclideanSpace ℝ ι))) :
    Real.log (s.card : ℝ) ≤
      2 * (p : ℝ) * Real.log (604 * Real.exp 1 * (d : ℝ) ^ 2 / (ε : ℝ)) := by
  have hεr_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε0
  have hεr_le1 : (ε : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hε1
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
  have he_gt1 : (1 : ℝ) < Real.exp 1 := one_lt_exp_one
  have hbase_gt1 : (1 : ℝ) < 604 * Real.exp 1 * (d : ℝ) ^ 2 / (ε : ℝ) := by
    have hnum : (604 : ℝ) ≤ 604 * Real.exp 1 * (d : ℝ) ^ 2 := by
      have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd_ge1
      nlinarith
    rw [lt_div_iff₀ hεr_pos]
    linarith
  have hlog_base_nonneg : 0 ≤ Real.log (604 * Real.exp 1 * (d : ℝ) ^ 2 / (ε : ℝ)) :=
    (Real.log_pos hbase_gt1).le
  by_cases hs1 : s.card ≤ 1
  · have hlog_le0 : Real.log (s.card : ℝ) ≤ 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hs1 with h0 | h1
      · simp [h0]
      · simp [h1]
    exact hlog_le0.trans (mul_nonneg (by positivity) hlog_base_nonneg)
  · have hs2 : 2 ≤ s.card := by omega
    let k : ℕ := max p ⌈300 * Real.log (s.card : ℝ) / (ε : ℝ)⌉₊
    obtain ⟨R, hR_deg, hcard⟩ :=
      exists_poly_strictSign_sep_of_isSeparated Q hdeg hε0 hs2 hs hsep
    have hwarren :=
      PaperLib.MvPolynomial.card_strictSignPatterns_le_warren hd hp (le_max_left p _) R hR_deg
    have hM_le : (s.card : ℝ) ≤ (Real.exp 1 * (d : ℝ) ^ 2 * (k : ℝ) / (p : ℝ)) ^ p :=
      (Nat.cast_le.mpr hcard).trans hwarren
    have hM2 : (2 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs2
    have hM_pos : (0 : ℝ) < (s.card : ℝ) := by linarith
    by_cases hk_case : ⌈300 * Real.log (s.card : ℝ) / (ε : ℝ)⌉₊ ≤ p
    · have hk_eq : k = p := max_eq_left hk_case
      rw [hk_eq, mul_div_cancel_right₀ _ hp_pos.ne'] at hM_le
      have hlog_le : Real.log (s.card : ℝ) ≤
          (p : ℝ) * Real.log (Real.exp 1 * (d : ℝ) ^ 2) := by
        have hpos_base : 0 < Real.exp 1 * (d : ℝ) ^ 2 := by positivity
        have h := Real.log_le_log hM_pos hM_le
        rwa [Real.log_pow] at h
      have hmono : Real.log (Real.exp 1 * (d : ℝ) ^ 2) ≤
          Real.log (604 * Real.exp 1 * (d : ℝ) ^ 2 / (ε : ℝ)) := by
        refine Real.log_le_log (by positivity) ?_
        have h604 : Real.exp 1 * (d : ℝ) ^ 2 ≤ 604 * Real.exp 1 * (d : ℝ) ^ 2 := by
          have : 0 ≤ Real.exp 1 * (d : ℝ) ^ 2 := by positivity
          linarith
        exact h604.trans (le_div_self (by positivity) hεr_pos hεr_le1)
      have hmul1 : (p : ℝ) * Real.log (Real.exp 1 * (d : ℝ) ^ 2) ≤
          (p : ℝ) * Real.log (604 * Real.exp 1 * (d : ℝ) ^ 2 / (ε : ℝ)) :=
        mul_le_mul_of_nonneg_left hmono hp_pos.le
      have hmul2 : (p : ℝ) * Real.log (604 * Real.exp 1 * (d : ℝ) ^ 2 / (ε : ℝ)) ≤
          2 * (p : ℝ) * Real.log (604 * Real.exp 1 * (d : ℝ) ^ 2 / (ε : ℝ)) := by
        have : 0 ≤ (p : ℝ) * Real.log (604 * Real.exp 1 * (d : ℝ) ^ 2 / (ε : ℝ)) :=
          mul_nonneg hp_pos.le hlog_base_nonneg
        linarith
      exact hlog_le.trans (hmul1.trans hmul2)
    · have hk_gt : p < ⌈300 * Real.log (s.card : ℝ) / (ε : ℝ)⌉₊ := not_le.mp hk_case
      have hk_eq : k = ⌈300 * Real.log (s.card : ℝ) / (ε : ℝ)⌉₊ := max_eq_right hk_gt.le
      have hlog2 : 1 < 2 * Real.log 2 := by
        have hlt4 : Real.exp 1 < (4 : ℝ) := exp_one_lt_three.trans (by norm_num)
        have hlog4 := Real.log_lt_log (Real.exp_pos 1) hlt4
        rw [Real.log_exp, show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow] at hlog4
        simpa using hlog4
      have hlogM_ge : Real.log 2 ≤ Real.log (s.card : ℝ) :=
        Real.log_le_log (by norm_num) hM2
      have h1_le : 1 ≤ 2 * Real.log (s.card : ℝ) / (ε : ℝ) := by
        have h2log : 1 ≤ 2 * Real.log (s.card : ℝ) := by linarith
        exact h2log.trans (le_div_self (by linarith) hεr_pos hεr_le1)
      have hk_lt : (k : ℝ) < 300 * Real.log (s.card : ℝ) / (ε : ℝ) + 1 := by
        rw [hk_eq]
        exact Nat.ceil_lt_add_one (by
          have : 0 ≤ Real.log (s.card : ℝ) := (Real.log_pos (by linarith)).le
          positivity)
      have hk_bd : (k : ℝ) ≤ 302 * Real.log (s.card : ℝ) / (ε : ℝ) := by
        have : 300 * Real.log (s.card : ℝ) / (ε : ℝ) + 1 ≤
            302 * Real.log (s.card : ℝ) / (ε : ℝ) := by
          rw [show (302 : ℝ) * Real.log (s.card : ℝ) / (ε : ℝ) =
            300 * Real.log (s.card : ℝ) / (ε : ℝ) + 2 * Real.log (s.card : ℝ) / (ε : ℝ) by ring]
          linarith
        exact hk_lt.le.trans this
      let C : ℝ := 302 * Real.exp 1 * (d : ℝ) ^ 2 / (ε : ℝ)
      let x : ℝ := Real.log (s.card : ℝ) / (p : ℝ)
      have hx_pos : 0 < x := div_pos (Real.log_pos (by linarith)) hp_pos
      have hC_pos : 0 < C := by positivity
      have hbase_le : Real.exp 1 * (d : ℝ) ^ 2 * (k : ℝ) / (p : ℝ) ≤ C * x := by
        have hmul := mul_le_mul_of_nonneg_left hk_bd
          (show 0 ≤ Real.exp 1 * (d : ℝ) ^ 2 by positivity)
        have hdiv := div_le_div_of_nonneg_right hmul hp_pos.le
        refine hdiv.trans_eq ?_
        simp only [C, x]
        ring
      have hM_pow : (s.card : ℝ) ≤ (C * x) ^ p :=
        hM_le.trans (pow_le_pow_left₀ (by positivity) hbase_le p)
      have hlog_pow : Real.log (s.card : ℝ) ≤ (p : ℝ) * Real.log (C * x) := by
        have h := Real.log_le_log hM_pos hM_pow
        rwa [Real.log_pow] at h
      have hx_le : x ≤ Real.log (C * x) := by
        rw [div_le_iff₀ hp_pos]
        linarith
      have hx_half : Real.log (C * x) ≤ Real.log (2 * C) + x / 2 := by
        have heq : C * x = (2 * C) * (x / 2) := by ring
        rw [heq, Real.log_mul (by positivity) (by positivity)]
        have hsub1 := Real.log_le_sub_one_of_pos (div_pos hx_pos (by norm_num : (0 : ℝ) < 2))
        linarith
      have hx_bd : x ≤ 2 * Real.log (2 * C) := by linarith
      have h2C : 2 * C = 604 * Real.exp 1 * (d : ℝ) ^ 2 / (ε : ℝ) := by
        simp only [C]; ring
      rw [h2C] at hx_bd
      have hp_bd := mul_le_mul_of_nonneg_left hx_bd hp_pos.le
      have hpx : (p : ℝ) * x = Real.log (s.card : ℝ) := by
        simp only [x]
        exact mul_div_cancel₀ _ hp_pos.ne'
      linarith

end FinsetSeparatedBound

/-! ### 3. Packing and Covering Number Bounds -/

section PackingAndCovering

/-- Finiteness of the `ε`-packing number (`0 < ε ≤ 1`) for a bounded polynomial image. -/
theorem packingNumber_polyImage_ne_top {ι : Type*} [Fintype ι] {p d : ℕ}
    (hp : 1 ≤ p) (hd : 1 ≤ d) (Q : ι → MvPolynomial (Fin p) ℝ)
    (hdeg : ∀ i, (Q i).totalDegree ≤ d) {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Metric.packingNumber ε
      (Set.range (fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (Q i)) ∩
        Metric.closedBall 0 1) ≠ ⊤ := by
  let S : Set (EuclideanSpace ℝ ι) :=
    Set.range (fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (Q i)) ∩ Metric.closedBall 0 1
  let B : ℝ := (604 * Real.exp 1 * (d : ℝ) ^ 2 / (ε : ℝ)) ^ (2 * p)
  have hB_pos : 0 < B := by positivity
  have hpack : (Metric.packingNumber ε S : ℝ≥0∞) ≤ ENNReal.ofReal B := by
    refine TauCeti.packingNumber_le_of_forall_finset_card_le ENNReal.ofReal_ne_top
      fun s hs hsep ↦ ?_
    by_cases hs0 : s.card = 0
    · simp [hs0]
    · have hs_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hs0)
      have hlog := log_finset_card_le_of_isSeparated_polyImage hp hd Q hdeg hε0 hε1 hs hsep
      have hexp := Real.exp_le_exp.mpr hlog
      have hrw : 2 * (p : ℝ) * Real.log (604 * Real.exp 1 * (d : ℝ) ^ 2 / (ε : ℝ)) =
          ((2 * p : ℕ) : ℝ) * Real.log (604 * Real.exp 1 * (d : ℝ) ^ 2 / (ε : ℝ)) := by
        push_cast; ring
      rw [Real.exp_log hs_pos, hrw, Real.exp_nat_mul, Real.exp_log (by positivity)] at hexp
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hexp
  intro htop
  rw [htop] at hpack
  exact (lt_irrefl (⊤ : ℝ≥0∞)) (lt_of_le_of_lt hpack ENNReal.ofReal_lt_top)

/-- Logarithmic `ε`-packing number bound (`0 < ε ≤ 1`) for a bounded polynomial image. -/
theorem log_packingNumber_polyImage_le {ι : Type*} [Fintype ι] {p d : ℕ}
    (hp : 1 ≤ p) (hd : 1 ≤ d) (Q : ι → MvPolynomial (Fin p) ℝ)
    (hdeg : ∀ i, (Q i).totalDegree ≤ d) {ε : ℝ≥0} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    Real.log ((Metric.packingNumber ε
      (Set.range (fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (Q i)) ∩
        Metric.closedBall 0 1)).toNat : ℝ) ≤
      2 * (p : ℝ) * Real.log (604 * Real.exp 1 * (d : ℝ) ^ 2 / (ε : ℝ)) := by
  let S : Set (EuclideanSpace ℝ ι) :=
    Set.range (fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (Q i)) ∩ Metric.closedBall 0 1
  have hne : Metric.packingNumber ε S ≠ ⊤ :=
    packingNumber_polyImage_ne_top hp hd Q hdeg hε0 hε1
  by_cases h0 : (Metric.packingNumber ε S).toNat = 0
  · have hεr_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε0
    have hεr_le1 : (ε : ℝ) ≤ 1 := NNReal.coe_le_coe.mpr hε1
    have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have hbase_gt1 : (1 : ℝ) < 604 * Real.exp 1 * (d : ℝ) ^ 2 / (ε : ℝ) := by
      have he : 1 < Real.exp 1 := one_lt_exp_one
      have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd_ge1
      rw [lt_div_iff₀ hεr_pos]
      nlinarith
    rw [h0]
    simp only [Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_pos hbase_gt1).le
  · obtain ⟨C, hC_sub, hC_fin, hC_sep, hC_card⟩ := Metric.exists_set_encard_eq_packingNumber hne
    have hfinset : (hC_fin.toFinset.card : ℝ) = ((Metric.packingNumber ε S).toNat : ℝ) := by
      have henc : (hC_fin.toFinset.card : ℕ∞) = Metric.packingNumber ε S := by
        rw [← hC_fin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at hC_card
        exact hC_card
      have hnat : hC_fin.toFinset.card = (Metric.packingNumber ε S).toNat := by
        rw [← henc, ENat.toNat_natCast]
      exact_mod_cast hnat
    rw [← hfinset]
    exact log_finset_card_le_of_isSeparated_polyImage hp hd Q hdeg hε0 hε1
      (by simpa [S] using hC_sub) (by simpa using hC_sep)

/-- Finiteness of the `ε`-covering number (`0 < ε ≤ 2`) for any subset of a bounded
polynomial image. -/
theorem coveringNumber_subset_polyImage_ne_top {ι : Type*} [Fintype ι] {p d : ℕ}
    (hp : 1 ≤ p) (hd : 1 ≤ d) (Q : ι → MvPolynomial (Fin p) ℝ)
    (hdeg : ∀ i, (Q i).totalDegree ≤ d) {F : Set (EuclideanSpace ℝ ι)}
    (hF : F ⊆ Set.range (fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (Q i)) ∩
      Metric.closedBall 0 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2) :
    Metric.coveringNumber (Real.toNNReal ε) F ≠ ⊤ := by
  let r : ℝ≥0 := Real.toNNReal ε
  have hr0 : 0 < r / 2 := div_pos (Real.toNNReal_pos.mpr hε0) (by norm_num)
  have hr1 : r / 2 ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_div, Real.coe_toNNReal ε hε0.le]
    norm_num
    linarith
  have hle : Metric.coveringNumber r F ≤
      Metric.packingNumber (r / 2)
        (Set.range (fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (Q i)) ∩
          Metric.closedBall 0 1) :=
    (Metric.coveringNumber_subset_le hF).trans (Metric.coveringNumber_le_packingNumber _ _)
  have hpack := packingNumber_polyImage_ne_top hp hd Q hdeg hr0 hr1
  exact ne_top_of_le_ne_top hpack hle

/-- Logarithmic `ε`-covering number bound (`0 < ε ≤ 2`) for any subset of a bounded
polynomial image. -/
theorem log_coveringNumber_subset_polyImage_le {ι : Type*} [Fintype ι] {p d : ℕ}
    (hp : 1 ≤ p) (hd : 1 ≤ d) (Q : ι → MvPolynomial (Fin p) ℝ)
    (hdeg : ∀ i, (Q i).totalDegree ≤ d) {F : Set (EuclideanSpace ℝ ι)}
    (hF : F ⊆ Set.range (fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (Q i)) ∩
      Metric.closedBall 0 1)
    {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2) :
    Real.log ((Metric.coveringNumber (Real.toNNReal ε) F).toNat : ℝ) ≤
      2 * (p : ℝ) * Real.log (1208 * Real.exp 1 * (d : ℝ) ^ 2 / ε) := by
  let S : Set (EuclideanSpace ℝ ι) :=
    Set.range (fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (Q i)) ∩ Metric.closedBall 0 1
  let r : ℝ≥0 := Real.toNNReal ε
  have hr_coe : (r : ℝ) = ε := Real.coe_toNNReal ε hε0.le
  have hr0 : 0 < r / 2 := div_pos (Real.toNNReal_pos.mpr hε0) (by norm_num)
  have hr1 : r / 2 ≤ 1 := by
    rw [← NNReal.coe_le_coe, NNReal.coe_div, hr_coe]
    norm_num
    linarith
  have hpack_ne : Metric.packingNumber (r / 2) S ≠ ⊤ :=
    packingNumber_polyImage_ne_top hp hd Q hdeg hr0 hr1
  have hle : Metric.coveringNumber r F ≤ Metric.packingNumber (r / 2) S :=
    (Metric.coveringNumber_subset_le hF).trans (Metric.coveringNumber_le_packingNumber _ _)
  have hcov_ne : Metric.coveringNumber r F ≠ ⊤ := ne_top_of_le_ne_top hpack_ne hle
  have hnat_le : (Metric.coveringNumber r F).toNat ≤ (Metric.packingNumber (r / 2) S).toNat :=
    ENat.toNat_le_toNat hle hpack_ne
  have hdiv_eq : 604 * Real.exp 1 * (d : ℝ) ^ 2 / ((r / 2 : ℝ≥0) : ℝ) =
      1208 * Real.exp 1 * (d : ℝ) ^ 2 / ε := by
    rw [NNReal.coe_div, hr_coe]
    norm_num
    ring
  by_cases h0 : (Metric.coveringNumber r F).toNat = 0
  · have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr hd
    have hbase_gt1 : (1 : ℝ) < 1208 * Real.exp 1 * (d : ℝ) ^ 2 / ε := by
      have he : 1 < Real.exp 1 := one_lt_exp_one
      have hd2 : (1 : ℝ) ≤ (d : ℝ) ^ 2 := one_le_pow₀ hd_ge1
      rw [lt_div_iff₀ hε0]
      nlinarith
    rw [h0]
    simp only [Nat.cast_zero, Real.log_zero]
    exact mul_nonneg (by positivity) (Real.log_pos hbase_gt1).le
  · have hcov_pos : (0 : ℝ) < ((Metric.coveringNumber r F).toNat : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hlog_le : Real.log ((Metric.coveringNumber r F).toNat : ℝ) ≤
        Real.log ((Metric.packingNumber (r / 2) S).toNat : ℝ) :=
      Real.log_le_log hcov_pos (Nat.cast_le.mpr hnat_le)
    have hpack_log := log_packingNumber_polyImage_le hp hd Q hdeg hr0 hr1
    rw [hdiv_eq] at hpack_log
    exact hlog_le.trans hpack_log

/-- Logarithmic `ε`-covering number bound (`0 < ε ≤ 2`) for a bounded polynomial image. -/
theorem log_coveringNumber_polyImage_le {ι : Type*} [Fintype ι] {p d : ℕ}
    (hp : 1 ≤ p) (hd : 1 ≤ d) (Q : ι → MvPolynomial (Fin p) ℝ)
    (hdeg : ∀ i, (Q i).totalDegree ≤ d) {ε : ℝ} (hε0 : 0 < ε) (hε2 : ε ≤ 2) :
    Real.log ((Metric.coveringNumber (Real.toNNReal ε)
      (Set.range (fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (Q i)) ∩
        Metric.closedBall 0 1)).toNat : ℝ) ≤
      2 * (p : ℝ) * Real.log (1208 * Real.exp 1 * (d : ℝ) ^ 2 / ε) :=
  log_coveringNumber_subset_polyImage_le hp hd Q hdeg Set.Subset.rfl hε0 hε2

end PackingAndCovering

/-! ### 4. Quartic Dudley Entropy Integral Bound -/

section DudleyQuartic

/-- Explicit universal bound on the Dudley entropy integral at diameter `2` for any subset of
a quartic (`d ≤ 4`) polynomial image inside the closed unit ball of `EuclideanSpace ℝ ι`. -/
theorem dudleyEntropyIntegral_polyImage_quartic_le {ι : Type*} [Fintype ι] {p d : ℕ}
    (hp : 1 ≤ p) (hd : d ≤ 4) (Q : ι → MvPolynomial (Fin p) ℝ)
    (hdeg : ∀ i, (Q i).totalDegree ≤ d) {F : Set (EuclideanSpace ℝ ι)}
    (hF : F ⊆ Set.range (fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (Q i)) ∩
      Metric.closedBall 0 1) :
    ProbabilityTheory.dudleyEntropyIntegral 2 F ≤ 19 * √(2 * (p : ℝ)) := by
  have hdeg4 : ∀ i, (Q i).totalDegree ≤ 4 := fun i ↦ (hdeg i).trans hd
  let A : ℝ := 1208 * Real.exp 1 * (4 : ℝ) ^ 2
  let g : ℝ → ℝ := fun ε ↦ √(Real.log ((Metric.coveringNumber (Real.toNNReal ε) F).toNat : ℝ))
  let h : ℝ → ℝ := fun ε ↦ 2 * √(2 * (p : ℝ)) * A ^ (1 / 8 : ℝ) * ε ^ (-(1 / 8 : ℝ))
  have hA_pos : 0 < A := by positivity
  have hpt : ∀ ε ∈ Set.Ioc (0 : ℝ) 2, g ε ≤ h ε := by
    intro ε ⟨hε0, hε2⟩
    have hcov := log_coveringNumber_subset_polyImage_le hp (by norm_num : 1 ≤ 4) Q hdeg4
      hF hε0 hε2
    have hu_pos : 0 < A / ε := div_pos hA_pos hε0
    have hlog_u : Real.log (A / ε) ≤ 4 * (A / ε) ^ (1 / 4 : ℝ) := by
      have hrpow := Real.log_rpow hu_pos (1 / 4 : ℝ)
      have hsub1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (1 / 4 : ℝ))
      linarith
    have hlog_mul : Real.log ((Metric.coveringNumber (Real.toNNReal ε) F).toNat : ℝ) ≤
        4 * (2 * (p : ℝ) * (A / ε) ^ (1 / 4 : ℝ)) := by
      have hp0 : 0 ≤ 2 * (p : ℝ) := by positivity
      calc
        Real.log ((Metric.coveringNumber (Real.toNNReal ε) F).toNat : ℝ) ≤
            2 * (p : ℝ) * Real.log (A / ε) := by simpa [A] using hcov
        _ ≤ 2 * (p : ℝ) * (4 * (A / ε) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hlog_u hp0
        _ = 4 * (2 * (p : ℝ) * (A / ε) ^ (1 / 4 : ℝ)) := by ring
    have hsqrt : g ε ≤ 2 * √(2 * (p : ℝ)) * √((A / ε) ^ (1 / 4 : ℝ)) := by
      calc
        g ε ≤ √(4 * (2 * (p : ℝ) * (A / ε) ^ (1 / 4 : ℝ))) := Real.sqrt_le_sqrt hlog_mul
        _ = √4 * √(2 * (p : ℝ) * (A / ε) ^ (1 / 4 : ℝ)) := Real.sqrt_mul (by norm_num) _
        _ = 2 * √(2 * (p : ℝ)) * √((A / ε) ^ (1 / 4 : ℝ)) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num),
            Real.sqrt_mul (by positivity), mul_assoc]
    have hrpow_eq : √((A / ε) ^ (1 / 4 : ℝ)) = A ^ (1 / 8 : ℝ) * ε ^ (-(1 / 8 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hu_pos.le,
        show (1 / 4 : ℝ) * (1 / 2 : ℝ) = 1 / 8 by norm_num,
        Real.div_rpow hA_pos.le hε0.le, div_eq_mul_inv, ← Real.rpow_neg hε0.le]
    rw [hrpow_eq] at hsqrt
    exact hsqrt.trans_eq (by simp only [h]; ring)
  have hh_int : IntegrableOn h (Set.Ioc (0 : ℝ) 2) := by
    have h0 := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 2) (r := -(1 / 8 : ℝ))
      (by norm_num)).1
    exact h0.const_mul (2 * √(2 * (p : ℝ)) * A ^ (1 / 8 : ℝ))
  have hg_anti : AntitoneOn g (Set.Ioc (0 : ℝ) 2) := by
    intro ε₁ hε₁ ε₂ hε₂ hle
    have hne1 : Metric.coveringNumber (Real.toNNReal ε₁) F ≠ ⊤ :=
      coveringNumber_subset_polyImage_ne_top hp (by norm_num : 1 ≤ 4) Q hdeg4 hF hε₁.1 hε₁.2
    have hcov_le : Metric.coveringNumber (Real.toNNReal ε₂) F ≤
        Metric.coveringNumber (Real.toNNReal ε₁) F :=
      Metric.coveringNumber_anti (Real.toNNReal_mono hle)
    have hnat_le : (Metric.coveringNumber (Real.toNNReal ε₂) F).toNat ≤
        (Metric.coveringNumber (Real.toNNReal ε₁) F).toNat :=
      ENat.toNat_le_toNat hcov_le hne1
    refine Real.sqrt_le_sqrt ?_
    by_cases h0 : (Metric.coveringNumber (Real.toNNReal ε₂) F).toNat = 0
    · rw [h0]
      simp only [Nat.cast_zero, Real.log_zero]
      by_cases h1 : (Metric.coveringNumber (Real.toNNReal ε₁) F).toNat = 0
      · simp [h1]
      · exact Real.log_nonneg (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero h1))
    · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) (Nat.cast_le.mpr hnat_le)
  have hg_aemeas : AEStronglyMeasurable g (volume.restrict (Set.Ioc (0 : ℝ) 2)) :=
    (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc hg_anti).aestronglyMeasurable
  have hg_int : IntegrableOn g (Set.Ioc (0 : ℝ) 2) := by
    refine Integrable.mono' hh_int hg_aemeas ?_
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun ε hε ↦ ?_
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact hpt ε hε
  have hint_le : ∫ ε in Set.Ioc (0 : ℝ) 2, g ε ≤ ∫ ε in Set.Ioc (0 : ℝ) 2, h ε :=
    setIntegral_mono_on hg_int hh_int measurableSet_Ioc hpt
  have hrpow_val : ∫ ε in (0 : ℝ)..2, ε ^ (-(1 / 8 : ℝ)) = (8 / 7 : ℝ) * (2 : ℝ) ^ (7 / 8 : ℝ) := by
    rw [integral_rpow (Or.inl (by norm_num))]
    have h78 : -(1 / 8 : ℝ) + 1 = 7 / 8 := by norm_num
    rw [h78, Real.zero_rpow (by norm_num), sub_zero]
    ring
  have hh_val : ∫ ε in Set.Ioc (0 : ℝ) 2, h ε =
      2 * √(2 * (p : ℝ)) * A ^ (1 / 8 : ℝ) * ((8 / 7 : ℝ) * (2 : ℝ) ^ (7 / 8 : ℝ)) := by
    calc
      ∫ ε in Set.Ioc (0 : ℝ) 2, h ε =
          2 * √(2 * (p : ℝ)) * A ^ (1 / 8 : ℝ) * ∫ ε in Set.Ioc (0 : ℝ) 2, ε ^ (-(1 / 8 : ℝ)) := by
        simpa only [h] using integral_const_mul _ (fun ε : ℝ ↦ ε ^ (-(1 / 8 : ℝ)))
      _ = 2 * √(2 * (p : ℝ)) * A ^ (1 / 8 : ℝ) * ∫ ε in (0 : ℝ)..2, ε ^ (-(1 / 8 : ℝ)) := by
        rw [intervalIntegral.integral_of_le (by norm_num)]
      _ = 2 * √(2 * (p : ℝ)) * A ^ (1 / 8 : ℝ) * ((8 / 7 : ℝ) * (2 : ℝ) ^ (7 / 8 : ℝ)) := by
        rw [hrpow_val]
  have hA_bd : A ^ (1 / 8 : ℝ) ≤ 4 := by
    have hA_lt : A ≤ (4 : ℝ) ^ (8 : ℝ) := by
      have he3 : Real.exp 1 < 3 := exp_one_lt_three
      have hA_eq : A = 19328 * Real.exp 1 := by simp only [A]; ring
      rw [hA_eq]
      norm_num
      linarith
    calc
      A ^ (1 / 8 : ℝ) ≤ ((4 : ℝ) ^ (8 : ℝ)) ^ (1 / 8 : ℝ) :=
        Real.rpow_le_rpow hA_pos.le hA_lt (by norm_num)
      _ = 4 := by
        rw [← Real.rpow_mul (by norm_num), show (8 : ℝ) * (1 / 8 : ℝ) = 1 by norm_num,
          Real.rpow_one]
  have h2_bd : (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 2 := by
    calc
      (2 : ℝ) ^ (7 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one 2
  have hconst_le : 2 * A ^ (1 / 8 : ℝ) * ((8 / 7 : ℝ) * (2 : ℝ) ^ (7 / 8 : ℝ)) ≤ 19 := by
    have h1 : 2 * A ^ (1 / 8 : ℝ) ≤ 8 := by linarith
    have h2 : (8 / 7 : ℝ) * (2 : ℝ) ^ (7 / 8 : ℝ) ≤ 16 / 7 := by linarith
    calc
      2 * A ^ (1 / 8 : ℝ) * ((8 / 7 : ℝ) * (2 : ℝ) ^ (7 / 8 : ℝ)) ≤ 8 * (16 / 7) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
      _ ≤ 19 := by norm_num
  rw [ProbabilityTheory.dudleyEntropyIntegral_def]
  calc
    ∫ ε in Set.Ioc (0 : ℝ) 2, g ε ≤ ∫ ε in Set.Ioc (0 : ℝ) 2, h ε := hint_le
    _ = (2 * A ^ (1 / 8 : ℝ) * ((8 / 7 : ℝ) * (2 : ℝ) ^ (7 / 8 : ℝ))) * √(2 * (p : ℝ)) := by
      rw [hh_val]; ring
    _ ≤ 19 * √(2 * (p : ℝ)) :=
      mul_le_mul_of_nonneg_right hconst_le (Real.sqrt_nonneg _)

end DudleyQuartic

/-! ### 5. Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete non-vacuity witness on `EuclideanSpace ℝ (Fin 1)` (`p = 1`, `d = 1`): the set
`{-1, 0, 1}` is `1/2`-separated of cardinality `3` inside `Set.range P ∩ Metric.closedBall 0 1`,
and satisfies both `log_finset_card_le_of_isSeparated_polyImage` and
`dudleyEntropyIntegral_polyImage_quartic_le`. -/
theorem polyImage_quartic_separation_and_dudley_witness :
    let Q : Fin 1 → MvPolynomial (Fin 1) ℝ := fun _ ↦ MvPolynomial.X 0
    let vNeg : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
    let vPos : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let s : Finset (EuclideanSpace ℝ (Fin 1)) := {vNeg, 0, vPos}
    let S : Set (EuclideanSpace ℝ (Fin 1)) :=
      Set.range (fun x ↦ WithLp.toLp 2 fun i ↦ MvPolynomial.eval x (Q i)) ∩
        Metric.closedBall 0 1
    (∀ i, (Q i).totalDegree ≤ 1) ∧
    (s : Set (EuclideanSpace ℝ (Fin 1))) ⊆ S ∧
    Metric.IsSeparated (1 / 2 : ℝ≥0) (s : Set (EuclideanSpace ℝ (Fin 1))) ∧
    s.card = 3 ∧
    Real.log (s.card : ℝ) ≤
      2 * (1 : ℝ) * Real.log (604 * Real.exp 1 * (1 : ℝ) ^ 2 / ((1 / 2 : ℝ≥0) : ℝ)) ∧
    ProbabilityTheory.dudleyEntropyIntegral 2 (s : Set (EuclideanSpace ℝ (Fin 1))) ≤
      19 * √(2 * (1 : ℝ)) := by
  intro Q vNeg vPos s S
  have hdeg : ∀ i, (Q i).totalDegree ≤ 1 := fun _ ↦ (MvPolynomial.totalDegree_X (0 : Fin 1)).le
  have hvNeg_mem : vNeg ∈ S := by
    refine ⟨⟨fun _ ↦ -1, ?_⟩, ?_⟩
    · ext i; simp [Q, vNeg]
    · simp only [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
        Real.norm_eq_abs, vNeg]
      norm_num
  have hv0_mem : (0 : EuclideanSpace ℝ (Fin 1)) ∈ S := by
    refine ⟨⟨fun _ ↦ 0, ?_⟩, Metric.mem_closedBall_self zero_le_one⟩
    ext i; simp [Q]
  have hvPos_mem : vPos ∈ S := by
    refine ⟨⟨fun _ ↦ 1, ?_⟩, ?_⟩
    · ext i; simp [Q, vPos]
    · simp only [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one,
        Real.norm_eq_abs, vPos]
      norm_num
  have hsub : (s : Set (EuclideanSpace ℝ (Fin 1))) ⊆ S := by
    intro v hv
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact hvNeg_mem
    · exact hv0_mem
    · exact hvPos_mem
  have hdist_neg_zero : (1 / 2 : ℝ) < dist vNeg 0 := by
    rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    norm_num [vNeg]
  have hdist_pos_zero : (1 / 2 : ℝ) < dist vPos 0 := by
    rw [dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_one]
    norm_num [vPos]
  have hdist_neg_pos : (1 / 2 : ℝ) < dist vNeg vPos := by
    rw [EuclideanSpace.dist_eq, Fin.sum_univ_one]
    norm_num [vNeg, vPos, Real.dist_eq]
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hsep : Metric.IsSeparated (1 / 2 : ℝ≥0) (s : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro a ha b hb hab
    rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist]
    simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · simpa using hdist_neg_zero
    · simpa using hdist_neg_pos
    · simpa [dist_comm] using hdist_neg_zero
    · exact absurd rfl hab
    · simpa [dist_comm] using hdist_pos_zero
    · simpa [dist_comm] using hdist_neg_pos
    · simpa using hdist_pos_zero
    · exact absurd rfl hab
  have hne1 : vNeg ≠ (0 : EuclideanSpace ℝ (Fin 1)) := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    norm_num [vNeg] at this
  have hne2 : vNeg ≠ vPos := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    norm_num [vNeg, vPos] at this
  have hne3 : (0 : EuclideanSpace ℝ (Fin 1)) ≠ vPos := fun h ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) h
    norm_num [vPos] at this
  have hcard : s.card = 3 := by
    simp [s, Finset.card_insert_of_notMem, hne1, hne2, hne3]
  have hlog := log_finset_card_le_of_isSeparated_polyImage (p := 1) (d := 1)
    le_rfl le_rfl Q hdeg (by norm_num) (by norm_num) hsub hsep
  have hdud := dudleyEntropyIntegral_polyImage_quartic_le (p := 1) (d := 1)
    le_rfl (by norm_num) Q hdeg hsub
  exact ⟨hdeg, hsub, hsep, hcard, by simpa using hlog, by simpa using hdud⟩

end NonVacuityWitness

end Papers.arxiv_2307_06137
