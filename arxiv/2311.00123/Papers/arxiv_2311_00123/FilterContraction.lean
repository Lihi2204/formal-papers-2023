module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ali Devran Kara and Serdar Yuksel, "Q-Learning for Stochastic Control under General Information
Structures and Non-Markovian Environments", arXiv:2311.00123 (2023),
https://arxiv.org/abs/2311.00123v2. Original paper copyright (c) 2023 Ali Devran Kara and Serdar
Yuksel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.Probability.Coupling.DoeblinMinorization
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.BoundedLipschitz
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Borel
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Complete
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import PaperLib.Probability.Coupling.MaximalCoupling
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.MeasureTheory.Measure.TotalVariation.Countable

/-!
# Probability Metrics and Dobrushin Ergodicity Coefficient

This module formalizes the bounded-Lipschitz metric, 1-Wasserstein metric, total-variation
comparison inequalities, and Dobrushin's ergodicity coefficient from Section 1.1 and Section 3.4
of Kara and Yüksel (`arXiv:2311.00123`).

## Main declarations

* `Papers.arxiv_2311_00123.w1Dist`: real-valued 1-Wasserstein distance via
  `TauCeti.wassersteinEDist`.
* `Papers.arxiv_2311_00123.boundedLipschitzDist`: the bounded-Lipschitz metric
  `ρ_{BL}(μ, ν) = sup_{‖f‖_∞ + Lip(f) ≤ 1} |∫ f dμ - ∫ f dν|`.
* `Papers.arxiv_2311_00123.abs_integral_sub_integral_le_mul_tvDist`,
  `Papers.arxiv_2311_00123.w1Dist_le_diam_half_mul_tvDist`,
  `Papers.arxiv_2311_00123.w1Dist_le_diam`: total-variation bounds on bounded measurable
  integrals and 1-Wasserstein distance on compact metric spaces.
* `Papers.arxiv_2311_00123.IsMeasurablePartition`,
  `Papers.arxiv_2311_00123.dobrushinErgodicCoeff`,
  `Papers.arxiv_2311_00123.dobrushinErgodicCoeff_eq_one_sub_dobrushinCoeff`,
  `Papers.arxiv_2311_00123.tvDist_comp_le_one_sub_dobrushinErgodicCoeff`,
  `Papers.arxiv_2311_00123.infDobrushinCoeff`: Dobrushin's ergodicity coefficient `δ(K)` via
  finite measurable partitions, its exact identity `δ(K) = 1 - ProbabilityTheory.dobrushinCoeff K`,
  and the infimal coefficient `δ̃(T)`.

## Source correspondence

`NonMarkov_arxiv2.tex`:
* Section 1.1 (`\label{BLmetric}`, lines 210–239): `boundedLipschitzDist`,
  `boundedLipschitzDist_nonneg`, `boundedLipschitzDist_symm`, `boundedLipschitzDist_self`,
  `boundedLipschitzDist_triangle`, `boundedLipschitzDist_le_w1Dist`,
  `boundedLipschitzDist_le_tvDist`, `tendsto_probabilityMeasure_iff_boundedLipschitzDist`,
  `w1Dist`, `abs_integral_sub_integral_le_mul_tvDist`, `w1Dist_le_diam_half_mul_tvDist`,
  `w1Dist_le_diam`.
* Section 3.4 (`\label{dob_def}`, lines 786–799): `IsMeasurablePartition`,
  `dobrushinErgodicCoeff`, `dobrushinErgodicCoeff_nonneg`, `dobrushinErgodicCoeff_le_one`,
  `dobrushinErgodicCoeff_eq_one_sub_dobrushinCoeff`, `tvDist_comp_le_one_sub_dobrushinErgodicCoeff`,
  `infDobrushinCoeff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2311_00123

/-! ### Section 1.1: Bounded-Lipschitz, 1-Wasserstein, and Total Variation Metrics -/

section ProbabilityMetrics

/-- The real-valued first-order Wasserstein distance between two measures on a space with an
extended distance, defined as `(TauCeti.wassersteinEDist 1 μ ν).toReal`. -/
def w1Dist {X : Type*} [MeasurableSpace X] [EDist X] (μ ν : Measure X) : ℝ :=
  (wassersteinEDist 1 μ ν).toReal

/-- Definitional unfolding of `w1Dist`. -/
theorem w1Dist_def {X : Type*} [MeasurableSpace X] [EDist X] (μ ν : Measure X) :
    w1Dist μ ν = (wassersteinEDist 1 μ ν).toReal := by rfl

@[simp]
theorem w1Dist_nonneg {X : Type*} [MeasurableSpace X] [EDist X] (μ ν : Measure X) :
    0 ≤ w1Dist μ ν :=
  ENNReal.toReal_nonneg

@[simp]
theorem w1Dist_self {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X] [MeasurableEq X]
    (μ : Measure X) : w1Dist μ μ = 0 := by
  simp [w1Dist_def]

/-- Symmetry of `w1Dist` when the ground extended distance is measurable. -/
theorem w1Dist_comm {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (μ ν : Measure X) :
    w1Dist μ ν = w1Dist ν μ := by
  simp [w1Dist_def, wassersteinEDist_comm hd]

/-- Triangle inequality for `w1Dist` on a standard Borel space when both pairwise distances are
finite. -/
theorem w1Dist_triangle {X : Type*} [MeasurableSpace X] [PseudoEMetricSpace X]
    [StandardBorelSpace X] (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (μ ν ρ : Measure X) [IsFiniteMeasure ν]
    (hμν : wassersteinEDist 1 μ ν ≠ ∞) (hνρ : wassersteinEDist 1 ν ρ ≠ ∞) :
    w1Dist μ ρ ≤ w1Dist μ ν + w1Dist ν ρ := by
  rw [w1Dist_def, w1Dist_def, w1Dist_def, ← ENNReal.toReal_add hμν hνρ]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hμν, hνρ⟩)
    (wassersteinEDist_triangle hd le_rfl μ ν ρ)

/-- Any bounded measurable function `g` with `|g x| ≤ M` satisfies
`|∫ g dμ - ∫ g dν| ≤ M * tvDist μ ν` for finite measures `μ` and `ν`. -/
theorem abs_integral_sub_integral_le_mul_tvDist {X : Type*} [MeasurableSpace X]
    {μ ν : Measure X} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {g : X → ℝ} (hg : AEStronglyMeasurable g μ) (hg' : AEStronglyMeasurable g ν)
    {M : ℝ} (hM : ∀ x, |g x| ≤ M) :
    |∫ x, g x ∂μ - ∫ x, g x ∂ν| ≤ M * tvDist μ ν := by
  rcases isEmpty_or_nonempty X with hX | ⟨x₀⟩
  · have : IsEmpty X := hX
    simp [Measure.eq_zero_of_isEmpty]
  let σ : Measure X := μ ⊓ ν
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le μ inf_le_left
  let P : Measure X := μ - σ
  let N : Measure X := ν - σ
  have : IsFiniteMeasure P := isFiniteMeasure_of_le μ Measure.sub_le
  have : IsFiniteMeasure N := isFiniteMeasure_of_le ν Measure.sub_le
  have hP_add : σ + P = μ := add_comm σ P ▸ Measure.sub_add_cancel_of_le inf_le_left
  have hN_add : σ + N = ν := add_comm σ N ▸ Measure.sub_add_cancel_of_le inf_le_right
  have hgσ : Integrable g σ := Integrable.of_bound (hg.mono_measure inf_le_left) M
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
  have hgP : Integrable g P := Integrable.of_bound (hg.mono_measure Measure.sub_le) M
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
  have hgN : Integrable g N := Integrable.of_bound (hg'.mono_measure Measure.sub_le) M
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
  have hμ_int : ∫ x, g x ∂μ = ∫ x, g x ∂σ + ∫ x, g x ∂P := by
    rw [← hP_add, integral_add_measure hgσ hgP]
  have hν_int : ∫ x, g x ∂ν = ∫ x, g x ∂σ + ∫ x, g x ∂N := by
    rw [← hN_add, integral_add_measure hgσ hgN]
  have hP_le : |∫ x, g x ∂P| ≤ M * P.real univ := by
    calc |∫ x, g x ∂P|
        ≤ ∫ x, |g x| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _, M ∂P := integral_mono hgP.abs (integrable_const M) hM
      _ = M * P.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have hN_le : |∫ x, g x ∂N| ≤ M * N.real univ := by
    calc |∫ x, g x ∂N|
        ≤ ∫ x, |g x| ∂N := abs_integral_le_integral_abs
      _ ≤ ∫ _, M ∂N := integral_mono hgN.abs (integrable_const M) hM
      _ = M * N.real univ := by rw [integral_const, smul_eq_mul, mul_comm]
  have htv : tvDist μ ν = P.real univ + N.real univ := tvDist_eq_sub_inf_real_univ_add
  calc |∫ x, g x ∂μ - ∫ x, g x ∂ν|
      = |∫ x, g x ∂P - ∫ x, g x ∂N| := by
        rw [hμ_int, hν_int, add_sub_add_left_eq_sub]
    _ ≤ |∫ x, g x ∂P| + |∫ x, g x ∂N| := abs_sub _ _
    _ ≤ M * P.real univ + M * N.real univ := add_le_add hP_le hN_le
    _ = M * tvDist μ ν := by rw [htv, mul_add]

/-- The **Bounded-Lipschitz metric** `ρ_{BL}(μ, ν) = sup_{‖f‖_{BL} ≤ 1} |∫ f dμ - ∫ f dν|`, where
`‖f‖_{BL} = ‖f‖_∞ + Lip(f)`. -/
def boundedLipschitzDist {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : ℝ :=
  sSup {r : ℝ | ∃ (f : X →ᵇ ℝ) (K : ℝ≥0),
    LipschitzWith K f ∧ ‖f‖ + (K : ℝ) ≤ 1 ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|}

/-- Definitional unfolding of `boundedLipschitzDist`. -/
theorem boundedLipschitzDist_def {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) :
    boundedLipschitzDist μ ν =
      sSup {r : ℝ | ∃ (f : X →ᵇ ℝ) (K : ℝ≥0),
        LipschitzWith K f ∧ ‖f‖ + (K : ℝ) ≤ 1 ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} := by rfl

private lemma boundedLipschitzSet_nonempty {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) :
    {r : ℝ | ∃ (f : X →ᵇ ℝ) (K : ℝ≥0),
      LipschitzWith K f ∧ ‖f‖ + (K : ℝ) ≤ 1 ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|}.Nonempty :=
  ⟨0, 0, 0, by simp, by norm_num, by simp⟩

private lemma boundedLipschitzSet_bddAbove {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    BddAbove {r : ℝ | ∃ (f : X →ᵇ ℝ) (K : ℝ≥0),
      LipschitzWith K f ∧ ‖f‖ + (K : ℝ) ≤ 1 ∧ r = |∫ x, f x ∂μ - ∫ x, f x ∂ν|} := by
  refine ⟨μ.real univ + ν.real univ, ?_⟩
  rintro r ⟨f, K, _, hK, rfl⟩
  have hf1 : ‖f‖ ≤ 1 := by linarith [K.coe_nonneg]
  have hμ : |∫ x, f x ∂μ| ≤ μ.real univ := by
    have h := f.norm_integral_le_mul_norm μ
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_of_le_one_right measureReal_nonneg hf1)
  have hν : |∫ x, f x ∂ν| ≤ ν.real univ := by
    have h := f.norm_integral_le_mul_norm ν
    rw [Real.norm_eq_abs] at h
    exact h.trans (mul_le_of_le_one_right measureReal_nonneg hf1)
  calc |∫ x, f x ∂μ - ∫ x, f x ∂ν|
      ≤ |∫ x, f x ∂μ| + |∫ x, f x ∂ν| := abs_sub _ _
    _ ≤ μ.real univ + ν.real univ := add_le_add hμ hν

/-- Nonnegativity of `boundedLipschitzDist`. -/
@[simp]
theorem boundedLipschitzDist_nonneg {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : 0 ≤ boundedLipschitzDist μ ν := by
  rw [boundedLipschitzDist_def]
  exact Real.sSup_nonneg fun r ⟨_, _, _, _, hr⟩ ↦ hr ▸ abs_nonneg _

/-- Symmetry of `boundedLipschitzDist`. -/
theorem boundedLipschitzDist_symm {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ ν : Measure X) : boundedLipschitzDist μ ν = boundedLipschitzDist ν μ := by
  rw [boundedLipschitzDist_def, boundedLipschitzDist_def]
  congr 1
  ext r
  simp only [mem_ofPred_eq, abs_sub_comm]

/-- Self-distance vanishes for `boundedLipschitzDist`. -/
@[simp]
theorem boundedLipschitzDist_self {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) : boundedLipschitzDist μ μ = 0 := by
  refine le_antisymm ?_ (boundedLipschitzDist_nonneg μ μ)
  rw [boundedLipschitzDist_def]
  refine csSup_le (boundedLipschitzSet_nonempty μ μ) ?_
  rintro r ⟨_, _, _, _, rfl⟩
  simp

/-- Triangle inequality for `boundedLipschitzDist` on finite measures. -/
theorem boundedLipschitzDist_triangle {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ ν ρ : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    boundedLipschitzDist μ ρ ≤ boundedLipschitzDist μ ν + boundedLipschitzDist ν ρ := by
  rw [boundedLipschitzDist_def]
  refine csSup_le (boundedLipschitzSet_nonempty μ ρ) ?_
  rintro r ⟨f, K, hKf, hK1, rfl⟩
  have h1 : |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ boundedLipschitzDist μ ν := by
    rw [boundedLipschitzDist_def]
    exact le_csSup (boundedLipschitzSet_bddAbove μ ν) ⟨f, K, hKf, hK1, rfl⟩
  have h2 : |∫ x, f x ∂ν - ∫ x, f x ∂ρ| ≤ boundedLipschitzDist ν ρ := by
    rw [boundedLipschitzDist_def]
    exact le_csSup (boundedLipschitzSet_bddAbove ν ρ) ⟨f, K, hKf, hK1, rfl⟩
  exact (abs_sub_le _ _ _).trans (add_le_add h1 h2)

/-- Extended comparison `ENNReal.ofReal (ρ_{BL}(μ, ν)) ≤ W_1(μ, ν)` for finite measures. -/
theorem ofReal_boundedLipschitzDist_le_wassersteinEDist {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ENNReal.ofReal (boundedLipschitzDist μ ν) ≤ wassersteinEDist 1 μ ν := by
  by_cases htop : wassersteinEDist 1 μ ν = ∞
  · simp [htop]
  rw [ENNReal.ofReal_le_iff_le_toReal htop, boundedLipschitzDist_def]
  refine csSup_le (boundedLipschitzSet_nonempty μ ν) ?_
  rintro r ⟨f, K, hKf, hK1, rfl⟩
  have hK_le : K ≤ 1 := by
    exact_mod_cast (show (K : ℝ) ≤ 1 by linarith [norm_nonneg f])
  have hLip1 : LipschitzWith 1 f := hKf.weaken hK_le
  have hpos : ENNReal.ofReal (∫ x, f x ∂μ - ∫ x, f x ∂ν) ≤ wassersteinEDist 1 μ ν :=
    ofReal_integral_sub_integral_le_wassersteinEDist_one hLip1 (f.integrable μ) (f.integrable ν)
  have hneg : ENNReal.ofReal (∫ x, (-f) x ∂μ - ∫ x, (-f) x ∂ν) ≤ wassersteinEDist 1 μ ν :=
    ofReal_integral_sub_integral_le_wassersteinEDist_one hLip1.neg
      ((-f).integrable μ) ((-f).integrable ν)
  have habs : ENNReal.ofReal |∫ x, f x ∂μ - ∫ x, f x ∂ν| ≤ wassersteinEDist 1 μ ν := by
    rcases le_total (∫ x, f x ∂μ) (∫ x, f x ∂ν) with hle | hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      have hneg' : ∫ x, (-f) x ∂μ - ∫ x, (-f) x ∂ν = -(∫ x, f x ∂μ - ∫ x, f x ∂ν) := by
        simp only [FunLike.coe_neg, Pi.neg_apply, integral_neg]
        ring
      rwa [← hneg']
    · rwa [abs_of_nonneg (sub_nonneg.mpr hle)]
  exact (ENNReal.ofReal_le_iff_le_toReal htop).mp habs

/-- Upper bound `ρ_{BL}(μ, ν) ≤ W_1(μ, ν)` for finite measures at finite 1-Wasserstein distance. -/
theorem boundedLipschitzDist_le_w1Dist {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hW : wassersteinEDist 1 μ ν ≠ ∞) :
    boundedLipschitzDist μ ν ≤ w1Dist μ ν := by
  rw [w1Dist_def]
  exact (ENNReal.ofReal_le_iff_le_toReal hW).mp
    (ofReal_boundedLipschitzDist_le_wassersteinEDist μ ν)

/-- Upper bound `ρ_{BL}(μ, ν) ≤ ‖μ - ν‖_{TV}` for finite measures. -/
theorem boundedLipschitzDist_le_tvDist {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    boundedLipschitzDist μ ν ≤ tvDist μ ν := by
  rw [boundedLipschitzDist_def]
  refine csSup_le (boundedLipschitzSet_nonempty μ ν) ?_
  rintro r ⟨f, K, _, hK1, rfl⟩
  have hf1 : ∀ x, |f x| ≤ 1 := fun x ↦ by
    have hx := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at hx
    linarith [K.coe_nonneg]
  simpa only [one_mul] using
    abs_integral_sub_integral_le_mul_tvDist f.continuous.aestronglyMeasurable
      f.continuous.aestronglyMeasurable hf1

/-- **Bounded-Lipschitz metrization of weak convergence on Polish spaces**: a net of probability
measures converges weakly to `μ` iff `boundedLipschitzDist (μs i) μ → 0`. -/
theorem tendsto_probabilityMeasure_iff_boundedLipschitzDist {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [PolishSpace X] [BorelSpace X] {ι : Type*} {l : Filter ι}
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} :
    Tendsto μs l (𝓝 μ) ↔
      Tendsto (fun i ↦ boundedLipschitzDist (μs i : Measure X) (μ : Measure X)) l (𝓝 0) := by
  rw [TauCeti.tendsto_probabilityMeasure_iff_iSup_abs_integral_sub_integral_boundedLipschitz
    (R := 1) one_pos]
  let S (i : ι) : ℝ≥0∞ :=
    ⨆ (f : X → ℝ) (_ : LipschitzWith 1 f) (_ : ∀ x, ‖f x‖ ≤ (1 : ℝ)),
      ENNReal.ofReal |∫ x, f x ∂(μs i : Measure X) - ∫ x, f x ∂(μ : Measure X)|
  have hle_S : ∀ i, ENNReal.ofReal (boundedLipschitzDist (μs i : Measure X) (μ : Measure X)) ≤
      S i := by
    intro i
    by_cases htop : S i = ∞
    · simp [htop]
    rw [ENNReal.ofReal_le_iff_le_toReal htop, boundedLipschitzDist_def]
    refine csSup_le (boundedLipschitzSet_nonempty _ _) ?_
    rintro r ⟨f, K, hKf, hK1, rfl⟩
    have hK_le : K ≤ 1 := by
      exact_mod_cast (show (K : ℝ) ≤ 1 by linarith [norm_nonneg f])
    have hLip1 : LipschitzWith 1 (f : X → ℝ) := hKf.weaken hK_le
    have hbound : ∀ x, ‖f x‖ ≤ (1 : ℝ) := fun x ↦
      (f.norm_coe_le_norm x).trans (by linarith [K.coe_nonneg])
    have hmem : ENNReal.ofReal |∫ x, f x ∂(μs i : Measure X) - ∫ x, f x ∂(μ : Measure X)| ≤ S i :=
      le_iSup_of_le (f : X → ℝ) (le_iSup_of_le hLip1 (le_iSup_of_le hbound le_rfl))
    exact (ENNReal.ofReal_le_iff_le_toReal htop).mp hmem
  have hS_le : ∀ i,
      S i ≤ ENNReal.ofReal (2 * boundedLipschitzDist (μs i : Measure X) (μ : Measure X)) := by
    intro i
    refine iSup_le fun f ↦ iSup_le fun hf ↦ iSup_le fun hfb ↦ ?_
    let g : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound
      ⟨fun x ↦ (1 / 2 : ℝ) * f x, continuous_const.mul hf.continuous⟩ 1 fun x y ↦ by
        change |(1 / 2 : ℝ) * f x - (1 / 2 : ℝ) * f y| ≤ 1
        rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
        have hx : |f x| ≤ 1 := by simpa [Real.norm_eq_abs] using hfb x
        have hy : |f y| ≤ 1 := by simpa [Real.norm_eq_abs] using hfb y
        have hsub : |f x - f y| ≤ 2 := (abs_sub _ _).trans (by linarith)
        linarith
    have hg_norm : ‖g‖ ≤ 1 / 2 := by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun x ↦ ?_
      change ‖(1 / 2 : ℝ) * f x‖ ≤ 1 / 2
      rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      nlinarith [hfb x]
    have hg_lip : LipschitzWith (2⁻¹ : ℝ≥0) g := by
      refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
      change |(1 / 2 : ℝ) * f x - (1 / 2 : ℝ) * f y| ≤ ((2⁻¹ : ℝ≥0) : ℝ) * dist x y
      rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      have hxy := hf.dist_le_mul x y
      rw [Real.dist_eq, NNReal.coe_one, one_mul] at hxy
      have hcoe : ((2⁻¹ : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      rw [hcoe]
      exact mul_le_mul_of_nonneg_left hxy (by positivity)
    have hg_bl : ‖g‖ + ((2⁻¹ : ℝ≥0) : ℝ) ≤ 1 := by
      have hcoe : ((2⁻¹ : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
      linarith
    have hg_le : |∫ x, g x ∂(μs i : Measure X) - ∫ x, g x ∂(μ : Measure X)| ≤
        boundedLipschitzDist (μs i : Measure X) (μ : Measure X) := by
      rw [boundedLipschitzDist_def]
      exact le_csSup (boundedLipschitzSet_bddAbove _ _) ⟨g, 2⁻¹, hg_lip, hg_bl, rfl⟩
    have hscale : |∫ x, g x ∂(μs i : Measure X) - ∫ x, g x ∂(μ : Measure X)| =
        (1 / 2 : ℝ) * |∫ x, f x ∂(μs i : Measure X) - ∫ x, f x ∂(μ : Measure X)| := by
      change |∫ x, (1 / 2 : ℝ) * f x ∂(μs i : Measure X) -
          ∫ x, (1 / 2 : ℝ) * f x ∂(μ : Measure X)| = _
      rw [integral_const_mul, integral_const_mul, ← mul_sub, abs_mul,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  constructor
  · intro hS
    have hof : Tendsto (fun i ↦
        ENNReal.ofReal (boundedLipschitzDist (μs i : Measure X) (μ : Measure X))) l (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hS (fun _ ↦ zero_le) hle_S
    have hreal : Tendsto (fun i ↦
        (ENNReal.ofReal (boundedLipschitzDist (μs i : Measure X) (μ : Measure X))).toReal)
        l (𝓝 0) := by
      have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hof
      simpa only [Function.comp_def, ENNReal.toReal_zero] using h
    exact hreal.congr fun i ↦ ENNReal.toReal_ofReal (boundedLipschitzDist_nonneg _ _)
  · intro hBL
    have h2 : Tendsto (fun i ↦
        ENNReal.ofReal (2 * boundedLipschitzDist (μs i : Measure X) (μ : Measure X))) l (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal (hBL.const_mul 2)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ zero_le) hS_le

/-- On a compact pseudometric space with measurable open sets, the 1-Wasserstein distance between
probability measures is bounded by `(diam X / 2) * tvDist μ ν`. -/
theorem w1Dist_le_diam_half_mul_tvDist {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    w1Dist μ ν ≤ (Metric.diam (univ : Set X) / 2) * tvDist μ ν := by
  have hnonempty : Nonempty X := μ.nonempty_of_neZero
  set D : ℝ := Metric.diam (univ : Set X)
  have hD0 : 0 ≤ D := Metric.diam_nonneg
  have hE : wassersteinEDist 1 μ ν ≤ ENNReal.ofReal ((D / 2) * tvDist μ ν) := by
    rw [wassersteinEDist_one_eq_iSup_of_compactSpace]
    refine iSup₂_le fun f hf ↦ ENNReal.ofReal_le_ofReal ?_
    have hcomp : IsCompact (range f) := isCompact_range hf.continuous
    have hne : (range f).Nonempty := range_nonempty f
    set a : ℝ := sInf (range f)
    set b : ℝ := sSup (range f)
    set m : ℝ := (a + b) / 2 with hm_def
    have hosc : ∀ x y : X, f x - f y ≤ D := fun x y ↦ by
      have h1 : f x - f y ≤ dist (f x) (f y) := by
        rw [Real.dist_eq]
        exact le_abs_self _
      have h2 := hf.dist_le_mul x y
      rw [NNReal.coe_one, one_mul] at h2
      have h3 : dist x y ≤ D := Metric.dist_le_diam_of_mem isCompact_univ.isBounded
        (mem_univ x) (mem_univ y)
      linarith
    have hb_le : ∀ y : X, b ≤ f y + D := fun y ↦
      csSup_le hne fun _ ⟨x, hx⟩ ↦ hx ▸ by linarith [hosc x y]
    have hba : b - a ≤ D := by
      have ha_ge : b - D ≤ a := le_csInf hne fun _ ⟨y, hy⟩ ↦ hy ▸ by linarith [hb_le y]
      linarith
    have hbound : ∀ x : X, |f x - m| ≤ D / 2 := fun x ↦ by
      have hax : a ≤ f x := csInf_le hcomp.bddBelow ⟨x, rfl⟩
      have hxb : f x ≤ b := le_csSup hcomp.bddAbove ⟨x, rfl⟩
      rw [abs_le, hm_def]
      constructor <;> linarith
    have hfμ : Integrable f μ := hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hfν : Integrable f ν := hf.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hshift : ∫ x, f x ∂μ - ∫ x, f x ∂ν =
        ∫ x, (f x - m) ∂μ - ∫ x, (f x - m) ∂ν := by
      rw [integral_sub hfμ (integrable_const m), integral_sub hfν (integrable_const m)]
      simp only [integral_const, probReal_univ, one_smul, sub_sub_sub_cancel_right]
    rw [hshift]
    have hg_cont : Continuous fun x : X ↦ f x - m := hf.continuous.sub continuous_const
    exact (le_abs_self _).trans
      (abs_integral_sub_integral_le_mul_tvDist hg_cont.aestronglyMeasurable
        hg_cont.aestronglyMeasurable hbound)
  rw [w1Dist_def]
  exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (div_nonneg hD0 zero_le_two) tvDist_nonneg) hE

/-- On a compact pseudometric space, the 1-Wasserstein distance between probability measures is
bounded by the diameter of the space. -/
theorem w1Dist_le_diam {X : Type*} [PseudoMetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    w1Dist μ ν ≤ Metric.diam (univ : Set X) := by
  have htv : tvDist μ ν ≤ 2 := tvDist_le_add.trans_eq (by norm_num [Measure.real, measure_univ])
  calc w1Dist μ ν
      ≤ (Metric.diam (univ : Set X) / 2) * tvDist μ ν := w1Dist_le_diam_half_mul_tvDist
    _ ≤ (Metric.diam (univ : Set X) / 2) * 2 :=
        mul_le_mul_of_nonneg_left htv (div_nonneg Metric.diam_nonneg zero_le_two)
    _ = Metric.diam (univ : Set X) := by ring

end ProbabilityMetrics

/-! ### Section 3.3 (Definition 3.1): Dobrushin Ergodicity Coefficient -/

section DobrushinCoeff

/-- A finite measurable partition of `S` indexed by `Fin n`: every part is measurable, distinct
parts are disjoint, and their union is `Set.univ`. -/
def IsMeasurablePartition {S : Type*} [MeasurableSpace S] {n : ℕ} (A : Fin n → Set S) : Prop :=
  (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧ (⋃ i, A i) = univ

/-- Definitional unfolding of `IsMeasurablePartition`. -/
theorem isMeasurablePartition_def {S : Type*} [MeasurableSpace S] {n : ℕ} (A : Fin n → Set S) :
    IsMeasurablePartition A =
      ((∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧ (⋃ i, A i) = univ) := by rfl

/-- Defining characterization of `IsMeasurablePartition`. -/
@[simp, grind =]
theorem isMeasurablePartition_iff {S : Type*} [MeasurableSpace S] {n : ℕ} (A : Fin n → Set S) :
    IsMeasurablePartition A ↔
      (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧ (⋃ i, A i) = univ := by rfl

/-- The **Dobrushin ergodicity coefficient** of a transition kernel `K : Kernel S₁ S₂`, defined
directly by `\label{Dob_def}`:
`δ(K) = inf_{x, y, {A_i}} ∑ i, min ((K x).real (A i)) ((K y).real (A i))`. -/
def dobrushinErgodicCoeff {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (K : Kernel S₁ S₂) : ℝ :=
  sInf {r : ℝ | ∃ (x y : S₁) (n : ℕ) (A : Fin n → Set S₂),
    IsMeasurablePartition A ∧ r = ∑ i, min ((K x).real (A i)) ((K y).real (A i))}

/-- Definitional unfolding of `dobrushinErgodicCoeff`. -/
theorem dobrushinErgodicCoeff_def {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (K : Kernel S₁ S₂) :
    dobrushinErgodicCoeff K =
      sInf {r : ℝ | ∃ (x y : S₁) (n : ℕ) (A : Fin n → Set S₂),
        IsMeasurablePartition A ∧ r = ∑ i, min ((K x).real (A i)) ((K y).real (A i))} := by rfl

private lemma dobrushinSet_bddBelow {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (K : Kernel S₁ S₂) :
    BddBelow {r : ℝ | ∃ (x y : S₁) (n : ℕ) (A : Fin n → Set S₂),
      IsMeasurablePartition A ∧ r = ∑ i, min ((K x).real (A i)) ((K y).real (A i))} := by
  refine ⟨0, ?_⟩
  rintro r ⟨x, y, n, A, _, rfl⟩
  exact Finset.sum_nonneg fun i _ ↦ le_min measureReal_nonneg measureReal_nonneg

private lemma isMeasurablePartition_univ {S₂ : Type*} [MeasurableSpace S₂] :
    IsMeasurablePartition (fun _ : Fin 1 ↦ (univ : Set S₂)) :=
  ⟨fun _ ↦ MeasurableSet.univ, fun i j hij ↦ (hij (Subsingleton.elim i j)).elim,
    iUnion_const (univ : Set S₂)⟩

private lemma isMeasurablePartition_compl {S₂ : Type*} [MeasurableSpace S₂] {B : Set S₂}
    (hB : MeasurableSet B) :
    IsMeasurablePartition (fun i : Fin 2 ↦ if i = 0 then B else Bᶜ) := by
  refine ⟨fun i ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · fin_cases i
    · simpa using hB
    · simpa using hB.compl
  · fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · simpa [Function.onFun] using disjoint_compl_right
    · simpa [Function.onFun] using disjoint_compl_left
    · exact (hij rfl).elim
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx : x ∈ B
    · exact ⟨0, by simpa using hx⟩
    · exact ⟨1, by simpa using hx⟩

/-- Nonnegativity of `dobrushinErgodicCoeff`. -/
@[simp]
theorem dobrushinErgodicCoeff_nonneg {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (K : Kernel S₁ S₂) : 0 ≤ dobrushinErgodicCoeff K := by
  rw [dobrushinErgodicCoeff_def]
  exact Real.sInf_nonneg fun r ⟨_, _, _, _, _, hr⟩ ↦
    hr ▸ Finset.sum_nonneg fun _ _ ↦ le_min measureReal_nonneg measureReal_nonneg

/-- For every Markov kernel `K`, `dobrushinErgodicCoeff K ≤ 1`. -/
theorem dobrushinErgodicCoeff_le_one {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
    (K : Kernel S₁ S₂) [IsMarkovKernel K] : dobrushinErgodicCoeff K ≤ 1 := by
  rcases isEmpty_or_nonempty S₁ with hS₁ | hS₁
  · have : IsEmpty S₁ := hS₁
    have hempty : {r : ℝ | ∃ (x y : S₁) (n : ℕ) (A : Fin n → Set S₂),
        IsMeasurablePartition A ∧ r = ∑ i, min ((K x).real (A i)) ((K y).real (A i))} = ∅ := by
      ext r
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨x, _⟩
      exact isEmptyElim x
    rw [dobrushinErgodicCoeff_def, hempty, Real.sInf_empty]
    exact zero_le_one
  · obtain ⟨x₀⟩ := hS₁
    rw [dobrushinErgodicCoeff_def]
    refine csInf_le (dobrushinSet_bddBelow K) ?_
    refine ⟨x₀, x₀, 1, fun _ ↦ univ, isMeasurablePartition_univ, ?_⟩
    simp

/-- **Exact identity relating Dobrushin's ergodicity coefficient to the TV contraction
coefficient**: for every Markov kernel `K : Kernel S₁ S₂` on a nonempty domain `S₁`,
`dobrushinErgodicCoeff K = 1 - ProbabilityTheory.dobrushinCoeff K`. -/
theorem dobrushinErgodicCoeff_eq_one_sub_dobrushinCoeff {S₁ S₂ : Type*} [MeasurableSpace S₁]
    [MeasurableSpace S₂] [Nonempty S₁] (K : Kernel S₁ S₂) [IsMarkovKernel K] :
    dobrushinErgodicCoeff K = 1 - ProbabilityTheory.dobrushinCoeff K := by
  have hne : {r : ℝ | ∃ (x y : S₁) (n : ℕ) (A : Fin n → Set S₂),
      IsMeasurablePartition A ∧ r = ∑ i, min ((K x).real (A i)) ((K y).real (A i))}.Nonempty := by
    obtain ⟨x₀⟩ := ‹Nonempty S₁›
    exact ⟨1, x₀, x₀, 1, fun _ ↦ univ, isMeasurablePartition_univ, by simp⟩
  refine le_antisymm ?_ ?_
  · have hc0 : 0 ≤ 1 - dobrushinErgodicCoeff K := sub_nonneg.mpr (dobrushinErgodicCoeff_le_one K)
    have hcoeff : ProbabilityTheory.dobrushinCoeff K ≤ 1 - dobrushinErgodicCoeff K := by
      refine (ProbabilityTheory.dobrushinCoeff_le_iff hc0).mpr fun x y ↦ ?_
      obtain ⟨H, hH⟩ := exists_isHahnDecomposition (K x) (K y)
      have hpart := isMeasurablePartition_compl hH.measurableSet
      have hle : dobrushinErgodicCoeff K ≤
          ∑ i : Fin 2, min ((K x).real (if i = 0 then H else Hᶜ))
            ((K y).real (if i = 0 then H else Hᶜ)) := by
        rw [dobrushinErgodicCoeff_def]
        exact csInf_le (dobrushinSet_bddBelow K) ⟨x, y, 2, _, hpart, rfl⟩
      have hxyH : (K x).real H ≤ (K y).real H := by
        have h1 : (K x) H ≤ (K y) H := by
          simpa only [Measure.restrict_apply_self] using hH.le_on H
        exact ENNReal.toReal_mono (measure_ne_top _ _) h1
      have hyxHc : (K y).real Hᶜ ≤ (K x).real Hᶜ := by
        have h1 : (K y) Hᶜ ≤ (K x) Hᶜ := by
          simpa only [Measure.restrict_apply_self] using hH.ge_on_compl Hᶜ
        exact ENNReal.toReal_mono (measure_ne_top _ _) h1
      have hsum2 : ∑ i : Fin 2, min ((K x).real (if i = 0 then H else Hᶜ))
            ((K y).real (if i = 0 then H else Hᶜ)) = (K x).real H + (K y).real Hᶜ := by
        rw [Fin.sum_univ_two]
        simp [min_eq_left hxyH, min_eq_right hyxHc]
      have htv := hH.tvDist_eq
      have hμ_add : (K x).real H + (K x).real Hᶜ = 1 := by
        simpa only [probReal_univ] using
          measureReal_add_measureReal_compl (μ := K x) hH.measurableSet
      have hν_add : (K y).real H + (K y).real Hᶜ = 1 := by
        simpa only [probReal_univ] using
          measureReal_add_measureReal_compl (μ := K y) hH.measurableSet
      linarith
    linarith
  · rw [dobrushinErgodicCoeff_def]
    refine le_csInf hne ?_
    rintro r ⟨x, y, n, A, ⟨hAm, hAdisj, hAuniv⟩, rfl⟩
    have hinf_fin : IsFiniteMeasure (K x ⊓ K y) := isFiniteMeasure_of_le (K x) inf_le_left
    have hinf_sum : (K x ⊓ K y).real univ = ∑ i : Fin n, (K x ⊓ K y).real (A i) := by
      rw [← hAuniv, measureReal_iUnion_fintype hAdisj hAm]
    have hinf_le : (K x ⊓ K y).real univ ≤
        ∑ i : Fin n, min ((K x).real (A i)) ((K y).real (A i)) := by
      rw [hinf_sum]
      refine Finset.sum_le_sum fun i _ ↦ le_min ?_ ?_
      · exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.measure_mono_left inf_le_left _)
      · exact ENNReal.toReal_mono (measure_ne_top _ _) (Measure.measure_mono_left inf_le_right _)
    have hcons : 2 * (K x ⊓ K y).real univ + tvDist (K x) (K y) = 2 := by
      simpa only [probReal_univ, one_add_one_eq_two] using
        two_mul_inf_real_univ_add_tvDist (μ := K x) (ν := K y)
    have htv_le := tvDist_le_two_mul_dobrushinCoeff K x y
    linarith

/-- Total-variation contraction of a Markov kernel `K` expressed in terms of
`dobrushinErgodicCoeff K`. -/
theorem tvDist_comp_le_one_sub_dobrushinErgodicCoeff {S₁ S₂ : Type*} [MeasurableSpace S₁]
    [MeasurableSpace S₂] [Nonempty S₁] (K : Kernel S₁ S₂) [IsMarkovKernel K]
    {μ μ' : Measure S₁} [IsFiniteMeasure μ] (h : μ univ = μ' univ) :
    tvDist (K ∘ₘ μ) (K ∘ₘ μ') ≤ (1 - dobrushinErgodicCoeff K) * tvDist μ μ' := by
  have h1 : ProbabilityTheory.dobrushinCoeff K = 1 - dobrushinErgodicCoeff K := by
    linarith [dobrushinErgodicCoeff_eq_one_sub_dobrushinCoeff K]
  simpa only [h1] using tvDist_comp_le_mul_dobrushinCoeff K h

/-- Infimal Dobrushin ergodicity coefficient `δ̃(T) = inf_{u ∈ U} δ(T(· | ·, u))` across all
control actions. -/
def infDobrushinCoeff {U X : Type*} [MeasurableSpace X] (T : U → Kernel X X) : ℝ :=
  ⨅ u : U, dobrushinErgodicCoeff (T u)

/-- Definitional unfolding of `infDobrushinCoeff`. -/
theorem infDobrushinCoeff_def {U X : Type*} [MeasurableSpace X] (T : U → Kernel X X) :
    infDobrushinCoeff T = ⨅ u : U, dobrushinErgodicCoeff (T u) := by rfl

/-- Nonnegativity of `infDobrushinCoeff`. -/
@[simp]
theorem infDobrushinCoeff_nonneg {U X : Type*} [MeasurableSpace X] (T : U → Kernel X X) :
    0 ≤ infDobrushinCoeff T := by
  rw [infDobrushinCoeff_def]
  exact Real.iInf_nonneg fun u ↦ dobrushinErgodicCoeff_nonneg (T u)

/-- Upper bound `infDobrushinCoeff T ≤ 1` for controlled Markov kernels. -/
theorem infDobrushinCoeff_le_one {U X : Type*} [MeasurableSpace X] (T : U → Kernel X X)
    [∀ u, IsMarkovKernel (T u)] : infDobrushinCoeff T ≤ 1 := by
  rcases isEmpty_or_nonempty U with hU | hU
  · have : IsEmpty U := hU
    rw [infDobrushinCoeff_def, Real.iInf_of_isEmpty]
    exact zero_le_one
  · obtain ⟨u₀⟩ := hU
    rw [infDobrushinCoeff_def]
    exact (ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact dobrushinErgodicCoeff_nonneg (T v)⟩ u₀).trans
      (dobrushinErgodicCoeff_le_one (T u₀))

/-- Pointwise bound `infDobrushinCoeff T ≤ dobrushinErgodicCoeff (T u)`. -/
theorem infDobrushinCoeff_le {U X : Type*} [MeasurableSpace X] (T : U → Kernel X X) (u : U) :
    infDobrushinCoeff T ≤ dobrushinErgodicCoeff (T u) := by
  rw [infDobrushinCoeff_def]
  exact ciInf_le ⟨0, by rintro _ ⟨v, rfl⟩; exact dobrushinErgodicCoeff_nonneg (T v)⟩ u

end DobrushinCoeff

end Papers.arxiv_2311_00123
