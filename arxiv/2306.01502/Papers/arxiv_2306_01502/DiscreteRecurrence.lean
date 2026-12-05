module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrius Grigutis, Arvydas Karbonskis, Jonas
   Šiaulys, "Ruin probability for renewal risk models with neutral net profit condition",
   arXiv:2306.01502, https://arxiv.org/abs/2306.01502, DOI:
   https://doi.org/10.15388/namc.2023.28.33507. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.01502/README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2306_01502.Defs

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.StrongLaw
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Recurrence and Generating Functions for the Homogeneous Discrete-Time Risk Model

This module develops the discrete-time probability mass function, generating functions,
product-space splitting infrastructure, finite-step survival recurrences, and generating-function
identities from Section 3 of Grigutis, Karbonskis, and Šiaulys (*arXiv:2306.01502*).

## Main declarations

* `Papers.«arxiv-2306.01502».discretePMF`: point mass function `k ↦ P.real {ω | X ω = k}` for an
  `ℕ`-valued random variable, together with `discretePMF_tsum` and
  `integral_nat_eq_tsum_mul_discretePMF`.
* `Papers.«arxiv-2306.01502».pgfNat`, `Papers.«arxiv-2306.01502».survGenFun`,
  `Papers.«arxiv-2306.01502».hasFPowerSeriesOnBall_pgfNat`: complex probability generating function
  `G(s) = ∑' k, h_k s^k`, survival probability generating function `Φ(s) = ∑' u, φ(u) s^u`, and
  analytic power-series representation on the unit ball.
* `Papers.«arxiv-2306.01502».discreteSurvivalCoeff`: recurrence coefficients `α_u` satisfying
  `φ(u) = α_u φ(0)` in the homogeneous unit-premium model (`c = 1, N = 1`).
* `Papers.«arxiv-2306.01502».splitNat`, `Papers.«arxiv-2306.01502».infinitePi_eq_map_splitNat`,
  `Papers.«arxiv-2306.01502».measurableSet_supDiscreteGain_le`,
  `Papers.«arxiv-2306.01502».discreteSurvivalProb_map_infinitePi`: `N`-prefix/suffix decomposition
  of infinite product probability measures on `ℕ → ℕ`.
* `Papers.«arxiv-2306.01502».discreteSurvivalProb_unit_convolution`,
  `Papers.«arxiv-2306.01502».discreteSurvivalProb_unit_rec`,
  `Papers.«arxiv-2306.01502».survGenFun_eq_div_pgfNat_sub`: discrete survival recurrence
  `\label{eq:recurr}` and generating function identity `\label{gen_phi}`.

## Source correspondence

* `sample.tex` (`arXiv:2306.01502`), Section 3 (`\label{gen_phi}`, `\label{eq:recurr}`, lines
  277–308).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2306_01502

/-! ### 1. Point mass functions, generating functions, and product splitting -/

section Helpers

/-- Point mass function `h k = P.real {ω | X ω = k}` of a natural-number-valued random
variable `X`. -/
def discretePMF {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℕ) (k : ℕ) : ℝ :=
  P.real {ω | X ω = k}

/-- Function-level unfolding of `discretePMF`. -/
theorem discretePMF_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℕ) :
    discretePMF P X = fun k ↦ P.real {ω | X ω = k} := (rfl)

/-- Pointwise evaluation of `discretePMF`. -/
@[simp, grind =]
theorem discretePMF_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℕ) (k : ℕ) :
    discretePMF P X k = P.real {ω | X ω = k} := (rfl)

/-- Probability generating function `G(s) = ∑_{k=0}^∞ h_k s^k` on `ℂ`. -/
def pgfNat (h : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' k : ℕ, (h k : ℂ) * s ^ k

/-- Function-level unfolding of `pgfNat`. -/
theorem pgfNat_def (h : ℕ → ℝ) :
    pgfNat h = fun s : ℂ ↦ ∑' k : ℕ, (h k : ℂ) * s ^ k := (rfl)

/-- Pointwise evaluation of `pgfNat`. -/
@[simp, grind =]
theorem pgfNat_apply (h : ℕ → ℝ) (s : ℂ) :
    pgfNat h s = ∑' k : ℕ, (h k : ℂ) * s ^ k := (rfl)

/-- Generating function `Φ(s) = ∑_{u=0}^∞ φ(u) s^u` of the survival probabilities on `ℂ`. -/
def survGenFun (φ : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' u : ℕ, (φ u : ℂ) * s ^ u

/-- Function-level unfolding of `survGenFun`. -/
theorem survGenFun_def (φ : ℕ → ℝ) :
    survGenFun φ = fun s : ℂ ↦ ∑' u : ℕ, (φ u : ℂ) * s ^ u := (rfl)

/-- Pointwise evaluation of `survGenFun`. -/
@[simp, grind =]
theorem survGenFun_apply (φ : ℕ → ℝ) (s : ℂ) :
    survGenFun φ s = ∑' u : ℕ, (φ u : ℂ) * s ^ u := (rfl)

/-- Recurrence coefficients `α_u` defined by `α_0 = 1` and
`α_u = (1 / h_0) * (α_{u-1} - ∑_{k=1}^u α_{u-k} h_k)` for `u ≥ 1`. -/
def discreteSurvivalCoeff (h : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | u + 1 => (discreteSurvivalCoeff h u -
      ∑ k ∈ Finset.Icc 1 (u + 1),
        if 1 ≤ k then discreteSurvivalCoeff h (u + 1 - k) * h k else 0) / h 0
termination_by u => u
decreasing_by all_goals omega

@[simp, grind =]
theorem discreteSurvivalCoeff_zero (h : ℕ → ℝ) : discreteSurvivalCoeff h 0 = 1 := by
  simp [discreteSurvivalCoeff]

theorem discreteSurvivalCoeff_succ (h : ℕ → ℝ) (u : ℕ) :
    discreteSurvivalCoeff h (u + 1) = (discreteSurvivalCoeff h u -
      ∑ k ∈ Finset.Icc 1 (u + 1), discreteSurvivalCoeff h (u + 1 - k) * h k) / h 0 := by
  rw [discreteSurvivalCoeff]
  congr 2
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  exact ite_eq_left (Finset.mem_Icc.mp hk).1

/-- Power-series representation of `pgfNat h` on the open unit disk `{‖s‖ < 1}` for any summable
nonnegative coefficient sequence `h` with `∑' k, h k ≤ 1` (in fact bounded by `1`). -/
theorem hasFPowerSeriesOnBall_pgfNat {h : ℕ → ℝ} (hh_nn : ∀ k, 0 ≤ h k)
    (hh_sum : Summable h) (hh_le : ∑' k : ℕ, h k ≤ 1) :
    HasFPowerSeriesOnBall (pgfNat h)
      (FormalMultilinearSeries.ofScalars ℂ fun k ↦ (h k : ℂ)) 0 1 := by
  let hp_g : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ fun k ↦ (h k : ℂ)
  have hpg_rad : (1 : ℝ≥0∞) ≤ hp_g.radius := by
    refine hp_g.le_radius_of_bound (r := 1) 1 fun k ↦ ?_
    rw [NNReal.coe_one, one_pow, mul_one]
    exact (FormalMultilinearSeries.ofScalars_norm ℂ _ k).trans_le (by
      rw [Complex.norm_real, Real.norm_of_nonneg (hh_nn k)]
      exact (hh_sum.le_tsum k fun j _ ↦ hh_nn j).trans hh_le)
  exact ((hp_g.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hpg_rad)).mono zero_lt_one
    hpg_rad).congr fun {s} _ ↦ by
      simp only [FormalMultilinearSeries.sum, hp_g, FormalMultilinearSeries.ofScalars_apply_eq,
        smul_eq_mul, pgfNat_apply]

/-- Concatenation of an `N`-prefix `v : Fin N → ℕ` and a tail sequence `w : ℕ → ℕ`. -/
def splitNat (N : ℕ) (v : Fin N → ℕ) (w : ℕ → ℕ) : ℕ → ℕ :=
  fun i ↦ if h : i < N then v ⟨i, h⟩ else w (i - N)

/-- Function-level unfolding of `splitNat`. -/
theorem splitNat_def (N : ℕ) (v : Fin N → ℕ) (w : ℕ → ℕ) :
    splitNat N v w = fun i ↦ if h : i < N then v ⟨i, h⟩ else w (i - N) := (rfl)

/-- Pointwise evaluation of `splitNat`. -/
@[simp, grind =]
theorem splitNat_apply (N : ℕ) (v : Fin N → ℕ) (w : ℕ → ℕ) (i : ℕ) :
    splitNat N v w i = if h : i < N then v ⟨i, h⟩ else w (i - N) := (rfl)

/-- Measurability of `splitNat N` as a map `(Fin N → ℕ) × (ℕ → ℕ) → (ℕ → ℕ)`. -/
theorem measurable_splitNat (N : ℕ) :
    Measurable fun p : (Fin N → ℕ) × (ℕ → ℕ) ↦ splitNat N p.1 p.2 := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  simp only [splitNat_apply]
  split_ifs
  · exact (measurable_pi_apply _).comp measurable_fst
  · exact (measurable_pi_apply _).comp measurable_snd

/-- Decomposition of `Measure.infinitePi μ` as the pushforward along `splitNat N` of the product
of the first `N` marginals with the shifted infinite product measure. -/
theorem infinitePi_eq_map_splitNat (μ : ℕ → Measure ℕ)
    [∀ n, IsProbabilityMeasure (μ n)] (N : ℕ) :
    Measure.infinitePi μ =
      ((Measure.pi fun i : Fin N ↦ μ i.1).prod
        (Measure.infinitePi fun j ↦ μ (j + N))).map (fun p ↦ splitNat N p.1 p.2) := by
  symm
  refine Measure.eq_infinitePi μ fun s t ht ↦ ?_
  rw [Measure.map_apply (measurable_splitNat N) (.pi s.countable_toSet fun i _ ↦ ht i)]
  let sHead : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ (i : ℕ) ∈ s
  let sTail : Finset ℕ := s.preimage (· + N) (add_left_injective N).injOn
  have hpre : (fun p : (Fin N → ℕ) × (ℕ → ℕ) ↦ splitNat N p.1 p.2) ⁻¹' ((s : Set ℕ).pi t) =
      ((sHead : Set (Fin N)).pi (fun i ↦ t i.1)) ×ˢ
        ((sTail : Set ℕ).pi (fun j ↦ t (j + N))) := by
    ext ⟨v, w⟩
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, sHead, sTail,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_preimage, splitNat_apply]
    constructor
    · intro h
      refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
      · simpa [i.isLt] using h i hi
      · have hnot : ¬ j + N < N := by omega
        simpa [hnot] using h (j + N) hj
    · rintro ⟨hv, hw⟩ i hi
      by_cases hiN : i < N
      · simpa [hiN] using hv ⟨i, hiN⟩ hi
      · have heq : i - N + N = i := Nat.sub_add_cancel (Nat.le_of_not_lt hiN)
        have hw' := hw (i - N) (by simpa [heq] using hi)
        rw [heq] at hw'
        simpa [hiN] using hw'
  have hmsHead : MeasurableSet ((sHead : Set (Fin N)).pi fun i ↦ t i.1) :=
    MeasurableSet.pi (sHead.countable_toSet) fun i _ ↦ ht i.1
  have hmsTail : MeasurableSet ((sTail : Set ℕ).pi fun j ↦ t (j + N)) :=
    MeasurableSet.pi (sTail.countable_toSet) fun j _ ↦ ht (j + N)
  rw [hpre, Measure.prod_prod]
  have hpiHead : Measure.pi (fun i : Fin N ↦ μ i.1)
      ((sHead : Set (Fin N)).pi fun i ↦ t i.1) = ∏ i ∈ sHead, μ i.1 (t i.1) := by
    have hset : ((sHead : Set (Fin N)).pi fun i ↦ t i.1) =
        Set.univ.pi (fun i : Fin N ↦ if i ∈ sHead then t i.1 else Set.univ) := by
      ext v
      simp
    rw [hset, Measure.pi_pi]
    have hprod : ∏ i : Fin N, μ i.1 (if i ∈ sHead then t i.1 else Set.univ) =
        ∏ i : Fin N, if i ∈ sHead then μ i.1 (t i.1) else 1 := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      split_ifs <;> simp [measure_univ]
    rw [hprod, ← Finset.prod_filter]
    simp
  have hpiTail : Measure.infinitePi (fun j ↦ μ (j + N))
      ((sTail : Set ℕ).pi fun j ↦ t (j + N)) =
        ∏ j ∈ sTail, μ (j + N) (t (j + N)) := by
    refine Measure.infinitePi_pi _ fun j _ ↦ ht (j + N)
  rw [hpiHead, hpiTail]
  have hhead_eq : ∏ i ∈ sHead, μ i.1 (t i.1) =
      ∏ k ∈ s.filter (· < N), μ k (t k) := by
    refine Finset.prod_bij (fun i _ ↦ (i : ℕ))
      (fun i hi ↦ by
        simp only [sHead, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        exact Finset.mem_filter.mpr ⟨hi, i.isLt⟩)
      (fun i₁ _ i₂ _ h ↦ Fin.ext h)
      (fun k hk ↦ by
        obtain ⟨hks, hkN⟩ := Finset.mem_filter.mp hk
        exact ⟨⟨k, hkN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hks⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have htail_eq : ∏ j ∈ sTail, μ (j + N) (t (j + N)) =
      ∏ k ∈ s.filter (fun k ↦ ¬ k < N), μ k (t k) := by
    refine Finset.prod_bij (fun j _ ↦ j + N)
      (fun j hj ↦ by
        simp only [sTail, Finset.mem_preimage] at hj
        exact Finset.mem_filter.mpr ⟨hj, by omega⟩)
      (fun j₁ _ j₂ _ h ↦ by omega)
      (fun k hk ↦ by
        obtain ⟨hks, hkN⟩ := Finset.mem_filter.mp hk
        refine ⟨k - N, Finset.mem_preimage.mpr ?_, Nat.sub_add_cancel (Nat.le_of_not_lt hkN)⟩
        simpa [Nat.sub_add_cancel (Nat.le_of_not_lt hkN)] using hks)
      (fun _ _ ↦ rfl)
  rw [hhead_eq, htail_eq, Finset.prod_filter_mul_prod_filter_not]

/-- Summability and unit-sum normalization of `discretePMF P X`. -/
theorem discretePMF_tsum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℕ} (hX : AEMeasurable X P) :
    Summable (discretePMF P X) ∧ ∑' k : ℕ, discretePMF P X k = 1 := by
  let μ := P.map X
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have hpmf : ∀ k, discretePMF P X k = μ.real {k} := fun k ↦ by
    rw [discretePMF_apply, measureReal_def, measureReal_def,
      Measure.map_apply_of_aemeasurable hX (measurableSet_singleton k)]
    rfl
  have hmeas_sum : ∑' k : ℕ, μ {k} = 1 := by
    rw [← measure_iUnion (fun i j hij ↦ Set.disjoint_singleton.mpr hij)
      (fun _ ↦ measurableSet_singleton _), Set.iUnion_singleton_eq_range,
      Set.range_id', measure_univ]
  have hsum_μ : Summable (fun k : ℕ ↦ μ.real {k}) := by
    refine ENNReal.summable_toReal ?_
    rw [hmeas_sum]
    exact ENNReal.one_ne_top
  refine ⟨hsum_μ.congr fun k ↦ (hpmf k).symm, ?_⟩
  simp_rw [hpmf]
  have hto := ENNReal.tsum_toReal_eq (f := fun k : ℕ ↦ μ {k}) (fun k ↦ measure_ne_top μ {k})
  change ∑' k : ℕ, (μ {k}).toReal = 1
  rw [← hto, hmeas_sum, ENNReal.toReal_one]

/-- Expectation of an integrable `ℕ`-valued random variable expressed as
`∑' k, k * discretePMF P X k`. -/
theorem integral_nat_eq_tsum_mul_discretePMF {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} (hX : AEMeasurable X P)
    (hint : Integrable (fun ω ↦ (X ω : ℝ)) P) :
    Summable (fun k : ℕ ↦ (k : ℝ) * discretePMF P X k) ∧
      ∫ ω, (X ω : ℝ) ∂P = ∑' k : ℕ, (k : ℝ) * discretePMF P X k := by
  let X' : Ω → ℕ := hX.mk X
  have hX_ae : X =ᵐ[P] X' := hX.ae_eq_mk
  have hX'_meas : Measurable X' := hX.measurable_mk
  have hint' : Integrable (fun ω ↦ (X' ω : ℝ)) P := by
    refine hint.congr ?_
    filter_upwards [hX_ae] with ω hω
    rw [hω]
  have hmset : ∀ k : ℕ, MeasurableSet {ω | X' ω = k} := fun k ↦
    hX'_meas (measurableSet_singleton k)
  have hdisj' : Pairwise fun i j : ℕ ↦ Disjoint {ω | X' ω = i} {ω | X' ω = j} :=
    fun i j hij ↦ Set.disjoint_left.mpr fun ω hi hj ↦
      hij ((Set.mem_ofPred_eq.mp hi).symm.trans (Set.mem_ofPred_eq.mp hj))
  have hunion' : (⋃ k : ℕ, {ω | X' ω = k}) = Set.univ := by
    ext ω
    simp
  have h_eq_term : ∀ k : ℕ, (k : ℝ) * discretePMF P X k =
      ∫ ω in {ω | X' ω = k}, (X' ω : ℝ) ∂P := fun k ↦ by
    have hset : ({ω | X ω = k} : Set Ω) =ᵐ[P] {ω | X' ω = k} := by
      filter_upwards [hX_ae] with ω hω
      simp [hω]
    rw [discretePMF_apply, measureReal_congr hset]
    have hcon : ∫ ω in {ω | X' ω = k}, (X' ω : ℝ) ∂P =
        ∫ _ in {ω | X' ω = k}, (k : ℝ) ∂P :=
      setIntegral_congr_fun (hmset k) fun ω (hω : X' ω = k) ↦ by rw [hω]
    rw [hcon, setIntegral_const, smul_eq_mul, mul_comm]
  have hhas := hasSum_integral_iUnion (μ := P) (f := fun ω ↦ (X' ω : ℝ))
    (fun k ↦ hmset k) hdisj' (by rw [hunion']; exact hint'.integrableOn)
  rw [hunion', setIntegral_univ] at hhas
  simp_rw [← h_eq_term] at hhas
  have hint_eq : ∫ ω, (X ω : ℝ) ∂P = ∫ ω, (X' ω : ℝ) ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hX_ae] with ω hω
    rw [hω]
  refine ⟨hhas.summable, hint_eq.trans hhas.tsum_eq.symm⟩

/-- Measurability of the canonical survival set on `ℕ → ℕ`. -/
theorem measurableSet_supDiscreteGain_le {c : ℕ} {u : ℤ} :
    MeasurableSet {w : ℕ → ℕ |
      supDiscreteGain c (fun i (v : ℕ → ℕ) ↦ v i) w ≤ ((u : ℝ) : EReal)} := by
  have heq : {w : ℕ → ℕ |
      supDiscreteGain c (fun i (v : ℕ → ℕ) ↦ v i) w ≤ ((u : ℝ) : EReal)} =
      ⋂ k : ℕ, {w : ℕ → ℕ |
        ∑ i ∈ Finset.range (k + 1), ((w i : ℤ) - (c : ℤ)) ≤ u} := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, supDiscreteGain_le_int_iff]
    constructor
    · intro h k
      exact h (k + 1) (Nat.succ_pos k)
    · intro h k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
      exact h m
  rw [heq]
  refine MeasurableSet.iInter fun k ↦ measurableSet_le ?_ measurable_const
  refine Finset.measurable_sum _ fun i _ ↦ ?_
  exact ((measurable_of_countable (Nat.cast : ℕ → ℤ)).comp
    (measurable_pi_apply i)).sub measurable_const

/-- Pushforward of `discreteSurvivalProb` for independent `ℕ`-valued claims to the canonical
product measure `Measure.infinitePi (fun i ↦ P.map (X i))`. -/
theorem discreteSurvivalProb_map_infinitePi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (u : ℤ) (c : ℕ) {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hX : ∀ i, Measurable (X i)) :
    discreteSurvivalProb P u c X =
      discreteSurvivalProb (Measure.infinitePi fun i ↦ P.map (X i))
        u c (fun i w ↦ w i) := by
  have hmap := hindep.map_fun_eq_infinitePi_map hX
  let S : Set (ℕ → ℕ) :=
    {w : ℕ → ℕ | supDiscreteGain c (fun i (v : ℕ → ℕ) ↦ v i) w ≤ ((u : ℝ) : EReal)}
  have hS : MeasurableSet S := measurableSet_supDiscreteGain_le
  have hpre : (fun ω i ↦ X i ω) ⁻¹' S =
      {ω | supDiscreteGain c X ω ≤ ((u : ℝ) : EReal)} := by
    ext ω
    simp [S, supDiscreteGain_le_int_iff]
  rw [discreteSurvivalProb_def, discreteSurvivalProb_def, measureReal_def, measureReal_def,
    ← hpre, ← Measure.map_apply (measurable_pi_iff.mpr hX) hS, hmap]

end Helpers

/-! ### 2. Homogeneous discrete survival recurrence and generating functions (`c = 1, N = 1`) -/

section UnitRecurrenceAndPGF

/-- **Discrete survival recurrence (`\label{eq:recurr}`)**: for i.i.d. `ℕ`-valued claims `X` with
unit premium `c = 1` and point mass function `h k = P(X_0 = k)`, the survival probabilities
`φ(u) = discreteSurvivalProb P u 1 X` satisfy `φ(u) = ∑_{k=0}^{u+1} h_k φ(u + 1 - k)` for all
`u : ℕ`. -/
theorem discreteSurvivalProb_unit_convolution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P) (u : ℕ) :
    discreteSurvivalProb P u 1 X =
      ∑ k ∈ Finset.range (u + 2),
        discretePMF P (X 0) k * discreteSurvivalProb P ((u + 1 - k : ℕ) : ℤ) 1 X := by
  let X' : ℕ → Ω → ℕ := fun i ↦ (hident i).aemeasurable_fst.mk (X i)
  have hX_meas : ∀ i, Measurable (X' i) := fun i ↦ (hident i).aemeasurable_fst.measurable_mk
  have hX_ae : ∀ i, X i =ᵐ[P] X' i := fun i ↦ (hident i).aemeasurable_fst.ae_eq_mk
  have hindep' : iIndepFun X' P := hindep.congr hX_ae
  have hident' : ∀ i, IdentDistrib (X' i) (X' 0) P P := fun i ↦
    ((hident i).aemeasurable_fst.identDistrib_mk.symm.trans (hident i)).trans
      (hident 0).aemeasurable_fst.identDistrib_mk
  have hsurv_eq : ∀ v : ℤ, discreteSurvivalProb P v 1 X = discreteSurvivalProb P v 1 X' := by
    intro v
    rw [discreteSurvivalProb_def, discreteSurvivalProb_def]
    refine measureReal_congr ?_
    filter_upwards [ae_all_iff.mpr hX_ae] with ω hω
    simp only [supDiscreteGain_le_int_iff, Nat.cast_one]
    exact forall₂_congr fun k _ ↦ by
      have hs : ∑ i ∈ Finset.range k, ((X i ω : ℤ) - 1) =
          ∑ i ∈ Finset.range k, ((X' i ω : ℤ) - 1) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hω i]
      rw [hs]
  have hpmf_eq : ∀ k : ℕ, discretePMF P (X 0) k = discretePMF P (X' 0) k := by
    intro k
    rw [discretePMF_apply, discretePMF_apply]
    refine measureReal_congr ?_
    filter_upwards [hX_ae 0] with ω hω
    simp [hω]
  simp_rw [hsurv_eq, hpmf_eq]
  let μ : Measure ℕ := P.map (X' 0)
  let _ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff (hX_meas 0).aemeasurable).mpr inferInstance
  have hmap_eq : (fun i ↦ P.map (X' i)) = fun _ ↦ μ := funext fun i ↦ (hident' i).map_eq
  have hQ_eq : ∀ v : ℤ, discreteSurvivalProb P v 1 X' =
      discreteSurvivalProb (Measure.infinitePi fun _ : ℕ ↦ μ) v 1 (fun i w ↦ w i) := fun v ↦ by
    rw [discreteSurvivalProb_map_infinitePi v 1 hindep' hX_meas, hmap_eq]
  have hpmf_μ : ∀ k : ℕ, discretePMF P (X' 0) k = μ.real {k} := fun k ↦ by
    rw [discretePMF_apply, measureReal_def, measureReal_def,
      Measure.map_apply (hX_meas 0) (measurableSet_singleton k)]
    rfl
  rw [hQ_eq u]
  simp_rw [hQ_eq, hpmf_μ]
  let Q := Measure.infinitePi fun _ : ℕ ↦ μ
  let S (v : ℤ) : Set (ℕ → ℕ) :=
    {w | supDiscreteGain 1 (fun i (z : ℕ → ℕ) ↦ z i) w ≤ ((v : ℝ) : EReal)}
  have hS_meas : ∀ v : ℤ, MeasurableSet (S v) := fun _ ↦ measurableSet_supDiscreteGain_le
  have hsplit := infinitePi_eq_map_splitNat (fun _ : ℕ ↦ μ) 1
  have hprod_eq : Q = ((Measure.pi fun _ : Fin 1 ↦ μ).prod Q).map (fun p ↦ splitNat 1 p.1 p.2) :=
    hsplit
  have hdecomp : ∀ (v : Fin 1 → ℕ) (w : ℕ → ℕ),
      splitNat 1 v w ∈ S (u : ℤ) ↔
        v 0 ≤ u + 1 ∧ w ∈ S (((u + 1 - (v 0 : ℤ) : ℤ))) := by
    intro v w
    simp only [S, Set.mem_ofPred_eq, supDiscreteGain_le_int_iff, Nat.cast_one]
    constructor
    · intro h
      have hv0 : ((v 0 : ℤ) - 1) ≤ (u : ℤ) := by
        simpa [splitNat_apply] using h 1 le_rfl
      refine ⟨by omega, fun k hk ↦ ?_⟩
      have hsucc := h (k + 1) (by omega)
      rw [Finset.sum_range_succ'] at hsucc
      have hshift : ∑ i ∈ Finset.range k, ((splitNat 1 v w (i + 1) : ℤ) - 1) =
          ∑ i ∈ Finset.range k, ((w i : ℤ) - 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hnot : ¬ i + 1 < 1 := by omega
        simp [splitNat_apply, hnot]
      have h0 : splitNat 1 v w 0 = v 0 := by simp [splitNat_apply]
      rw [hshift, h0] at hsucc
      linarith
    · rintro ⟨hv0, hw⟩ k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
      rw [Finset.sum_range_succ']
      have h0 : splitNat 1 v w 0 = v 0 := by simp [splitNat_apply]
      have hshift : ∑ i ∈ Finset.range m, ((splitNat 1 v w (i + 1) : ℤ) - 1) =
          ∑ i ∈ Finset.range m, ((w i : ℤ) - 1) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hnot : ¬ i + 1 < 1 := by omega
        simp [splitNat_apply, hnot]
      rw [h0, hshift]
      rcases m with _ | m'
      · simp only [Finset.range_zero, Finset.sum_empty, zero_add]
        omega
      · have hwm := hw (m' + 1) (Nat.succ_pos m')
        linarith
  have hpre_eq : (fun p : (Fin 1 → ℕ) × (ℕ → ℕ) ↦ splitNat 1 p.1 p.2) ⁻¹' S (u : ℤ) =
      ⋃ k ∈ Finset.range (u + 2),
        ({v : Fin 1 → ℕ | v 0 = k} ×ˢ S (((u + 1 - k : ℕ) : ℤ))) := by
    ext ⟨v, w⟩
    simp only [Set.mem_preimage, hdecomp, Set.mem_iUnion, Finset.mem_range, Set.mem_prod,
      Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨hv, hw⟩
      refine ⟨v 0, by omega, rfl, ?_⟩
      simpa [Nat.cast_sub (show v 0 ≤ u + 1 by omega)] using hw
    · rintro ⟨k, hk, rfl, hw⟩
      refine ⟨by omega, ?_⟩
      simpa [Nat.cast_sub (show v 0 ≤ u + 1 by omega)] using hw
  have hdisj : Pairwise fun i j : ℕ ↦ Disjoint
      ({v : Fin 1 → ℕ | v 0 = i} ×ˢ S (((u + 1 - i : ℕ) : ℤ)))
      ({v : Fin 1 → ℕ | v 0 = j} ×ˢ S (((u + 1 - j : ℕ) : ℤ))) := fun i j hij ↦
    Set.disjoint_left.mpr fun p h1 h2 ↦
      hij ((Set.mem_ofPred_eq.mp h1.1).symm.trans (Set.mem_ofPred_eq.mp h2.1))
  have hmset : ∀ k ∈ Finset.range (u + 2),
      MeasurableSet ({v : Fin 1 → ℕ | v 0 = k} ×ˢ S (((u + 1 - k : ℕ) : ℤ))) := fun k _ ↦ by
    rw [show {v : Fin 1 → ℕ | v 0 = k} = (fun v : Fin 1 → ℕ ↦ v 0) ⁻¹' {k} by ext v; simp]
    exact ((measurable_pi_apply (0 : Fin 1)) (measurableSet_singleton k)).prod (hS_meas _)
  rw [discreteSurvivalProb_def, measureReal_def]
  change (Q (S (u : ℤ))).toReal = _
  conv_lhs => rw [hprod_eq, Measure.map_apply (measurable_splitNat 1) (hS_meas (u : ℤ)), hpre_eq]
  rw [measure_biUnion_finset (fun i _ j _ hij ↦ hdisj hij) hmset,
    ENNReal.toReal_sum (fun k _ ↦ measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Measure.prod_prod, ENNReal.toReal_mul, discreteSurvivalProb_def, measureReal_def]
  congr 1
  have hfin1 : Measure.pi (fun _ : Fin 1 ↦ μ) {v : Fin 1 → ℕ | v 0 = k} = μ {k} := by
    have hset : ({v : Fin 1 → ℕ | v 0 = k} : Set (Fin 1 → ℕ)) =
        Set.univ.pi (fun _ : Fin 1 ↦ {k}) := by
      ext v
      simp [Fin.forall_fin_one]
    rw [hset, Measure.pi_pi]
    simp
  rw [hfin1]

/-- Explicit recurrence (`\label{eq:recurr}`) and proportionality `φ(u) = α_u φ(0)` when
`h_0 > 0`. -/
theorem discreteSurvivalProb_unit_rec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hh0 : 0 < discretePMF P (X 0) 0) :
    (∀ u : ℕ, discreteSurvivalProb P (u + 1) 1 X =
      (discreteSurvivalProb P u 1 X - ∑ k ∈ Finset.Icc 1 (u + 1),
        discreteSurvivalProb P ((u + 1 - k : ℕ) : ℤ) 1 X * discretePMF P (X 0) k) /
          discretePMF P (X 0) 0) ∧
      ∀ u : ℕ, discreteSurvivalProb P u 1 X =
        discreteSurvivalCoeff (discretePMF P (X 0)) u * discreteSurvivalProb P 0 1 X := by
  have hrec : ∀ u : ℕ, discreteSurvivalProb P (u + 1) 1 X =
      (discreteSurvivalProb P u 1 X - ∑ k ∈ Finset.Icc 1 (u + 1),
        discreteSurvivalProb P ((u + 1 - k : ℕ) : ℤ) 1 X * discretePMF P (X 0) k) /
          discretePMF P (X 0) 0 := by
    intro u
    have hconv := discreteSurvivalProb_unit_convolution hindep hident u
    have hsplit : Finset.range (u + 2) = insert 0 (Finset.Icc 1 (u + 1)) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have h0_not : (0 : ℕ) ∉ Finset.Icc 1 (u + 1) := by simp
    rw [hsplit, Finset.sum_insert h0_not, Nat.sub_zero, Nat.cast_succ] at hconv
    have hsum_comm : ∑ k ∈ Finset.Icc 1 (u + 1),
          discretePMF P (X 0) k * discreteSurvivalProb P ((u + 1 - k : ℕ) : ℤ) 1 X =
        ∑ k ∈ Finset.Icc 1 (u + 1),
          discreteSurvivalProb P ((u + 1 - k : ℕ) : ℤ) 1 X * discretePMF P (X 0) k :=
      Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsum_comm] at hconv
    exact eq_div_of_mul_eq hh0.ne' (by linarith)
  refine ⟨hrec, fun u ↦ ?_⟩
  induction u using Nat.strong_induction_on with
  | ind u ih =>
      rcases u with _ | u
      · simp [discreteSurvivalCoeff_zero]
      · rw [Nat.cast_succ, hrec u, discreteSurvivalCoeff_succ]
        have hih_u : discreteSurvivalProb P u 1 X =
            discreteSurvivalCoeff (discretePMF P (X 0)) u * discreteSurvivalProb P 0 1 X :=
          ih u (Nat.lt_succ_self u)
        have hsum_eq : ∑ k ∈ Finset.Icc 1 (u + 1),
              discreteSurvivalProb P ((u + 1 - k : ℕ) : ℤ) 1 X * discretePMF P (X 0) k =
            (∑ k ∈ Finset.Icc 1 (u + 1),
              discreteSurvivalCoeff (discretePMF P (X 0)) (u + 1 - k) *
                discretePMF P (X 0) k) * discreteSurvivalProb P 0 1 X := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k hk ↦ ?_
          rw [Finset.mem_Icc] at hk
          have hlt : u + 1 - k < u + 1 := by omega
          rw [ih (u + 1 - k) hlt]
          ring
        rw [hih_u, hsum_eq]
        ring

private lemma discreteSurvivalProb_unit_tendsto_one_of_integral_lt_one
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hlt : ∫ ω, (X 0 ω : ℝ) ∂P < 1) :
    Tendsto (fun u : ℕ ↦ discreteSurvivalProb P u 1 X) atTop (𝓝 1) := by
  let Xr : ℕ → Ω → ℝ := fun i ω ↦ (X i ω : ℝ)
  have hXr_int : Integrable (Xr 0) P := hint
  have hXr_indep : Pairwise fun i j ↦ Xr i ⟂ᵢ[P] Xr j := fun i j hij ↦
    (hindep.indepFun hij).comp (measurable_of_countable (Nat.cast : ℕ → ℝ))
      (measurable_of_countable (Nat.cast : ℕ → ℝ))
  have hXr_ident : ∀ i, IdentDistrib (Xr i) (Xr 0) P P := fun i ↦
    (hident i).comp (measurable_of_countable (Nat.cast : ℕ → ℝ))
  have hslln := ProbabilityTheory.strong_law_ae Xr hXr_int hXr_indep hXr_ident
  have hae_fin : ∀ᵐ ω ∂P, ∃ N : ℕ, ∀ n ≥ N,
      ∑ i ∈ Finset.range n, ((X i ω : ℤ) - 1) ≤ 0 := by
    filter_upwards [hslln] with ω hω
    have hlt_mid : ∫ ω', Xr 0 ω' ∂P < (1 + ∫ ω', Xr 0 ω' ∂P) / 2 := by linarith
    have hev := (tendsto_order.1 hω).2 _ hlt_mid
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have havg := hN n ((le_max_left N 1).trans hn)
    rw [smul_eq_mul] at havg
    have hm_lt1 : (1 + ∫ ω', Xr 0 ω' ∂P) / 2 < 1 := by linarith
    have hsum_lt : (∑ i ∈ Finset.range n, Xr i ω) < n := by
      have h1 := havg.trans hm_lt1
      have hmul := (inv_mul_lt_iff₀ hn_pos).mp h1
      simpa using hmul
    have hsum_int : ((∑ i ∈ Finset.range n, ((X i ω : ℤ) - 1) : ℤ) : ℝ) ≤ 0 := by
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_one]
      push_cast
      linarith [hsum_lt]
    exact_mod_cast hsum_int
  have hae_union : ∀ᵐ ω ∂P, ∃ u : ℕ, supDiscreteGain 1 X ω ≤ ((u : ℝ) : EReal) := by
    filter_upwards [hae_fin] with ω ⟨N, hN⟩
    let M : ℤ := max 0 ((Finset.Icc 1 (N + 1)).sup'
      ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
      fun k ↦ ∑ i ∈ Finset.range k, ((X i ω : ℤ) - 1))
    have hM_nn : 0 ≤ M := le_max_left _ _
    refine ⟨M.toNat, supDiscreteGain_le_int_iff.mpr fun k hk ↦ ?_⟩
    have hM_cast : ((M.toNat : ℕ) : ℤ) = M := Int.toNat_of_nonneg hM_nn
    rw [hM_cast]
    by_cases hkN : k ≤ N + 1
    · exact le_trans (Finset.le_sup' (fun j ↦ ∑ i ∈ Finset.range j, ((X i ω : ℤ) - 1))
        (Finset.mem_Icc.mpr ⟨hk, hkN⟩)) (le_max_right _ _)
    · exact (hN k (by omega)).trans hM_nn
  let A : ℕ → Set Ω := fun u ↦ {ω | supDiscreteGain 1 X ω ≤ ((u : ℝ) : EReal)}
  have hA_mono : Monotone A := fun u v huv ω hω ↦ by
    dsimp only [A, Set.mem_ofPred_eq] at hω ⊢
    exact hω.trans (by exact_mod_cast Int.ofNat_le.mpr huv)
  have hA_meas : ∀ u : ℕ, NullMeasurableSet (A u) P := fun u ↦ by
    have heq : A u = {ω | (((u : ℤ) : ℝ) : EReal) < supDiscreteGain 1 X ω}ᶜ := by
      ext ω
      simp [A, not_lt]
    have hlt_meas : ∀ v : ℤ, NullMeasurableSet
        {ω | ((v : ℝ) : EReal) < supDiscreteGain 1 X ω} P := fun v ↦ by
      have heq' : {ω | ((v : ℝ) : EReal) < supDiscreteGain 1 X ω} =
          ⋃ n : ℕ, {ω | v < ∑ i ∈ Finset.range (n + 1), ((X i ω : ℤ) - 1)} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, int_lt_supDiscreteGain_iff]
        constructor
        · rintro ⟨k, hk1, hlt'⟩
          obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk1)
          exact ⟨m, hlt'⟩
        · rintro ⟨m, hlt'⟩
          exact ⟨m + 1, Nat.succ_pos m, hlt'⟩
      rw [heq']
      refine NullMeasurableSet.iUnion fun n ↦ ?_
      have hae_m : AEMeasurable
          (fun ω ↦ ∑ i ∈ Finset.range (n + 1), ((X i ω : ℤ) - 1)) P := by
        refine Finset.aemeasurable_fun_sum _ fun i _ ↦ ?_
        exact ((measurable_of_countable (Nat.cast : ℕ → ℤ)).comp_aemeasurable
          (hident i).aemeasurable_fst).sub aemeasurable_const
      exact nullMeasurableSet_lt aemeasurable_const hae_m
    rw [heq]
    exact (hlt_meas u).compl
  have hlim_enn := tendsto_measure_iUnion_atTop (μ := P) hA_mono
  have hunion_one : P (⋃ u : ℕ, A u) = 1 := by
    rw [← prob_compl_eq_zero_iff₀ (NullMeasurableSet.iUnion hA_meas),
      show (⋃ u : ℕ, A u)ᶜ = {ω | ¬ ∃ u : ℕ, ω ∈ A u} by ext; simp, ← ae_iff]
    filter_upwards [hae_union] with ω ⟨u, hu⟩
    exact ⟨u, hu⟩
  rw [hunion_one] at hlim_enn
  have hlim_real := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hlim_enn
  simpa [Function.comp_def, discreteSurvivalProb_def, measureReal_def, A] using hlim_real

private lemma continuousAt_iteratedDeriv_of_analyticAt {g : ℂ → ℂ} {z : ℂ} (n : ℕ)
    (hg : AnalyticAt ℂ g z) :
    ContinuousAt (iteratedDeriv n g) z := by
  induction n generalizing g with
  | zero => exact hg.continuousAt
  | succ n ih =>
    simpa only [iteratedDeriv_succ'] using ih hg.deriv

/-- **Generating function identity (`\label{gen_phi}`)** and nonvanishing of `G_X(s) - s` on
the open unit disk `{‖s‖ < 1}` when `𝔼[X] < 1`. -/
theorem survGenFun_eq_div_pgfNat_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → ℕ}
    (hindep : iIndepFun X P) (hident : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hint : Integrable (fun ω ↦ (X 0 ω : ℝ)) P) (hlt : ∫ ω, (X 0 ω : ℝ) ∂P < 1) :
    let h := discretePMF P (X 0)
    let φ := fun u : ℕ ↦ discreteSurvivalProb P u 1 X
    h 0 * φ 0 = 1 - ∫ ω, (X 0 ω : ℝ) ∂P ∧
      (∀ s : ℂ, ‖s‖ < 1 →
        pgfNat h s - s ≠ 0 ∧
        (pgfNat h s - s) * survGenFun φ s = ((1 - ∫ ω, (X 0 ω : ℝ) ∂P : ℝ) : ℂ) ∧
        survGenFun φ s = ((1 - ∫ ω, (X 0 ω : ℝ) ∂P : ℝ) : ℂ) / (pgfNat h s - s)) ∧
      (∀ n : ℕ,
        (φ n : ℂ) = (((1 - ∫ ω, (X 0 ω : ℝ) ∂P : ℝ) : ℂ) / (n.factorial : ℂ)) *
          iteratedDeriv n (fun s : ℂ ↦ (pgfNat h s - s)⁻¹) 0 ∧
        ContinuousAt (iteratedDeriv n (fun s : ℂ ↦ (pgfNat h s - s)⁻¹)) 0) := by
  intro h φ
  obtain ⟨hh_sum, hh_one⟩ := discretePMF_tsum (hident 0).aemeasurable_fst
  obtain ⟨hkh_sum, hkh_eq⟩ := integral_nat_eq_tsum_mul_discretePMF
    (hident 0).aemeasurable_fst hint
  have hφ_nonneg : ∀ u, 0 ≤ φ u := fun _ ↦ by
    dsimp only [φ]
    rw [discreteSurvivalProb_def]
    exact measureReal_nonneg
  have hφ_le_one : ∀ u, φ u ≤ 1 := fun _ ↦ by
    dsimp only [φ]
    rw [discreteSurvivalProb_def]
    exact measureReal_le_one
  have hh_nonneg : ∀ k, 0 ≤ h k := fun _ ↦ by
    dsimp only [h]
    rw [discretePMF_apply]
    exact measureReal_nonneg
  have hfunc_eq : ∀ s : ℂ, ‖s‖ < 1 →
      (pgfNat h s - s) * survGenFun φ s = ((h 0 * φ 0 : ℝ) : ℂ) := fun s hs ↦ by
    have hnorm_h : Summable fun k : ℕ ↦ ‖(h k : ℂ) * s ^ k‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) hh_sum
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hh_nonneg k), norm_pow]
      exact mul_le_of_le_one_right (hh_nonneg k) (pow_le_one₀ (norm_nonneg s) hs.le)
    have hnorm_φ : Summable fun u : ℕ ↦ ‖(φ u : ℂ) * s ^ u‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun u ↦ ?_)
        (summable_geometric_of_lt_one (norm_nonneg s) hs)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ_nonneg u), norm_pow]
      exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg s) u) (hφ_le_one u)
    have hcauchy := hnorm_h.of_norm.tsum_mul_tsum_eq_tsum_sum_range hnorm_φ.of_norm
      (summable_mul_of_summable_norm hnorm_h hnorm_φ)
    have hconv_coeff : ∀ n : ℕ,
        ∑ k ∈ Finset.range (n + 1),
          ((h k : ℂ) * s ^ k) * ((φ (n - k) : ℂ) * s ^ (n - k)) =
        (if n = 0 then ((h 0 * φ 0 : ℝ) : ℂ) else (φ (n - 1) : ℂ)) * s ^ n := fun n ↦ by
      have hpow : ∑ k ∈ Finset.range (n + 1),
            ((h k : ℂ) * s ^ k) * ((φ (n - k) : ℂ) * s ^ (n - k)) =
          ((∑ k ∈ Finset.range (n + 1), h k * φ (n - k) : ℝ) : ℂ) * s ^ n := by
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        calc ((h k : ℂ) * s ^ k) * ((φ (n - k) : ℂ) * s ^ (n - k))
            = (h k : ℂ) * (φ (n - k) : ℂ) * (s ^ k * s ^ (n - k)) := by ring
          _ = (h k : ℂ) * (φ (n - k) : ℂ) * s ^ n := by
              rw [← pow_add, Nat.add_sub_of_le hkn]
      rw [hpow]
      rcases n with _ | m
      · simp
      · have hm_conv := discreteSurvivalProb_unit_convolution hindep hident m
        have hm_eq : φ m = ∑ k ∈ Finset.range (m + 2), h k * φ (m + 1 - k) := hm_conv
        simp [← hm_eq]
    have hprod_sum : pgfNat h s * survGenFun φ s =
        ((h 0 * φ 0 : ℝ) : ℂ) + s * survGenFun φ s := by
      rw [pgfNat_apply, survGenFun_apply, hcauchy]
      simp_rw [hconv_coeff]
      have hsumm_term : Summable fun n : ℕ ↦
          (if n = 0 then ((h 0 * φ 0 : ℝ) : ℂ) else (φ (n - 1) : ℂ)) * s ^ n := by
        refine (summable_geometric_of_lt_one (norm_nonneg s) hs).of_norm_bounded fun n ↦ ?_
        split_ifs with hn
        · rw [norm_mul, Complex.norm_real, norm_pow, hn, pow_zero, mul_one]
          have h0_le1 : h 0 ≤ 1 := by
            have := hh_sum.le_tsum 0 (fun k _ ↦ hh_nonneg k)
            linarith
          rw [Real.norm_of_nonneg (mul_nonneg (hh_nonneg 0) (hφ_nonneg 0))]
          exact (mul_le_of_le_one_right (hh_nonneg 0) (hφ_le_one 0)).trans h0_le1
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ_nonneg _), norm_pow]
          exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg s) n) (hφ_le_one _)
      rw [hsumm_term.tsum_eq_zero_add]
      have hshift_sum : ∑' n : ℕ, (φ n : ℂ) * s ^ (n + 1) = s * survGenFun φ s := by
        rw [survGenFun_apply, ← hnorm_φ.of_norm.tsum_mul_left s]
        refine tsum_congr fun n ↦ ?_
        rw [pow_succ']
        ring
      simp only [↓reduceIte, pow_zero, mul_one, Nat.add_one_ne_zero, Nat.add_sub_cancel,
        hshift_sum, survGenFun_apply]
    calc (pgfNat h s - s) * survGenFun φ s
        = pgfNat h s * survGenFun φ s - s * survGenFun φ s := by ring
      _ = ((h 0 * φ 0 : ℝ) : ℂ) := by rw [hprod_sum]; ring
  have hreal_pgf_lim :
      Tendsto (fun t : ℝ ↦ (pgfNat h (t : ℂ) - (t : ℂ)).re / (1 - t)) (𝓝[<] 1)
        (𝓝 (1 - ∫ ω, (X 0 ω : ℝ) ∂P)) := by
    have hre_eq : ∀ t : ℝ, (pgfNat h (t : ℂ) - (t : ℂ)).re =
        (∑' k : ℕ, h k * t ^ k) - t := fun t ↦ by
      rw [pgfNat_apply, Complex.sub_re, Complex.ofReal_re]
      congr 1
      by_cases ht : Summable fun k : ℕ ↦ (h k : ℂ) * (t : ℂ) ^ k
      · rw [Complex.re_tsum ht]
        refine tsum_congr fun k ↦ ?_
        norm_cast
      · have hnt : ¬ Summable fun k : ℕ ↦ h k * t ^ k := fun hsum ↦ by
          apply ht
          exact (Complex.ofRealCLM.summable hsum).congr fun k ↦ by
            simp [Complex.ofRealCLM_apply]
        rw [tsum_eq_zero_of_not_summable ht, tsum_eq_zero_of_not_summable hnt, Complex.zero_re]
    have h_quot : ∀ t : ℝ, t ∈ Set.Ico 0 1 →
        ((∑' k : ℕ, h k * t ^ k) - t) / (1 - t) =
          1 - ∑' k : ℕ, h k * (∑ j ∈ Finset.range k, t ^ j) := fun t ht ↦ by
      have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
      have hsum_ht : Summable fun k : ℕ ↦ h k * t ^ k :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hh_nonneg k) (pow_nonneg ht.1 k))
          (fun k ↦ mul_le_of_le_one_right (hh_nonneg k) (pow_le_one₀ ht.1 ht.2.le)) hh_sum
      have h1_sub : 1 - ∑' k : ℕ, h k * t ^ k =
          ∑' k : ℕ, h k * (1 - t ^ k) := by
        calc 1 - ∑' k : ℕ, h k * t ^ k
            = (∑' k : ℕ, h k) - ∑' k : ℕ, h k * t ^ k := by rw [hh_one]
          _ = ∑' k : ℕ, (h k - h k * t ^ k) := (hh_sum.tsum_sub hsum_ht).symm
          _ = ∑' k : ℕ, h k * (1 - t ^ k) := tsum_congr fun k ↦ by ring
      have hgeom_sum : ∀ k : ℕ, (1 - t ^ k) / (1 - t) = ∑ j ∈ Finset.range k, t ^ j := fun k ↦ by
        rw [geom_sum_eq ht.2.ne]
        have htm1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht.2.ne
        field_simp [h1t, htm1]
        ring
      rw [show ((∑' k : ℕ, h k * t ^ k) - t) / (1 - t) =
          1 - (1 - ∑' k : ℕ, h k * t ^ k) / (1 - t) by field_simp [h1t]; ring]
      congr 1
      rw [h1_sub, ← tsum_div_const]
      refine tsum_congr fun k ↦ ?_
      rw [mul_div_assoc, hgeom_sum k]
    have h_dom : Tendsto (fun t : ℝ ↦ ∑' k : ℕ, h k * (∑ j ∈ Finset.range k, t ^ j))
        (𝓝[<] 1) (𝓝 (∑' k : ℕ, (k : ℝ) * h k)) := by
      refine tendsto_tsum_of_dominated_convergence (bound := fun k : ℕ ↦ (k : ℝ) * h k)
        hkh_sum (fun k ↦ ?_) ?_
      · have hcont : Continuous fun t : ℝ ↦ ∑ j ∈ Finset.range k, t ^ j := by fun_prop
        have hlim : Tendsto (fun t : ℝ ↦ h k * ∑ j ∈ Finset.range k, t ^ j)
            (𝓝 (1 : ℝ)) (𝓝 (h k * ∑ j ∈ Finset.range k, (1 : ℝ) ^ j)) :=
          tendsto_const_nhds.mul (hcont.tendsto 1)
        simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hlim
        rw [mul_comm]
        exact hlim.mono_left nhdsWithin_le_nhds
      · have hIco : Set.Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ico_mem_nhdsLT zero_lt_one
        filter_upwards [hIco] with t ht k
        rw [Real.norm_of_nonneg (mul_nonneg (hh_nonneg k)
          (Finset.sum_nonneg fun j _ ↦ pow_nonneg ht.1 j))]
        have hle_k : ∑ j ∈ Finset.range k, t ^ j ≤ (k : ℝ) := by
          calc ∑ j ∈ Finset.range k, t ^ j
              ≤ ∑ j ∈ Finset.range k, (1 : ℝ) :=
                Finset.sum_le_sum fun j _ ↦ pow_le_one₀ ht.1 ht.2.le
            _ = (k : ℝ) := by simp
        calc h k * ∑ j ∈ Finset.range k, t ^ j
            ≤ h k * (k : ℝ) := mul_le_mul_of_nonneg_left hle_k (hh_nonneg k)
          _ = (k : ℝ) * h k := mul_comm _ _
    have h_lim_eq : Tendsto (fun t : ℝ ↦ 1 - ∑' k : ℕ, h k * ∑ j ∈ Finset.range k, t ^ j)
        (𝓝[<] 1) (𝓝 (1 - ∫ ω, (X 0 ω : ℝ) ∂P)) := by
      rw [hkh_eq]
      exact tendsto_const_nhds.sub h_dom
    refine h_lim_eq.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
    rw [hre_eq t, h_quot t ht]
  have hreal_surv_lim :
      Tendsto (fun t : ℝ ↦ (1 - t) * (survGenFun φ (t : ℂ)).re) (𝓝[<] 1) (𝓝 1) := by
    have hφ_mono : Monotone φ := fun u v huv ↦ by
      dsimp only [φ]
      rw [discreteSurvivalProb_def, discreteSurvivalProb_def]
      refine measureReal_mono fun ω hω ↦ ?_
      dsimp only [Set.mem_ofPred_eq] at hω ⊢
      exact hω.trans (by exact_mod_cast Int.ofNat_le.mpr huv)
    have hφ_lim := discreteSurvivalProb_unit_tendsto_one_of_integral_lt_one hindep hident hint hlt
    let Δ : ℕ → ℝ := fun u ↦ φ (u + 1) - φ u
    have hΔ_nn : ∀ u, 0 ≤ Δ u := fun u ↦ sub_nonneg.mpr (hφ_mono (Nat.le_succ u))
    have hΔ_part : ∀ M : ℕ, ∑ u ∈ Finset.range M, Δ u = φ M - φ 0 := fun M ↦
      Finset.sum_range_sub φ M
    have hΔ_hasSum : HasSum Δ (1 - φ 0) :=
      (hasSum_iff_tendsto_nat_of_nonneg hΔ_nn (1 - φ 0)).mpr (by
        simpa [hΔ_part] using hφ_lim.sub tendsto_const_nhds)
    have h_tele : ∀ t : ℝ, t ∈ Set.Ico 0 1 →
        (1 - t) * (survGenFun φ (t : ℂ)).re =
          φ 0 + ∑' u : ℕ, Δ u * t ^ (u + 1) := fun t ht ↦ by
      have hsum_φt : Summable fun u : ℕ ↦ φ u * t ^ u :=
        Summable.of_nonneg_of_le (fun u ↦ mul_nonneg (hφ_nonneg u) (pow_nonneg ht.1 u))
          (fun u ↦ mul_le_of_le_one_left (pow_nonneg ht.1 u) (hφ_le_one u))
          (summable_geometric_of_lt_one ht.1 ht.2)
      have hsum_c : Summable fun u : ℕ ↦ (φ u : ℂ) * (t : ℂ) ^ u :=
        (Complex.ofRealCLM.summable hsum_φt).congr fun u ↦ by
          simp [Complex.ofRealCLM_apply]
      have hre_φ : (survGenFun φ (t : ℂ)).re = ∑' u : ℕ, φ u * t ^ u := by
        rw [survGenFun_apply, Complex.re_tsum hsum_c]
        refine tsum_congr fun u ↦ ?_
        norm_cast
      have hsum_shift : Summable fun u : ℕ ↦ φ u * t ^ (u + 1) := by
        refine (hsum_φt.mul_left t).congr fun u ↦ ?_
        rw [pow_succ']
        ring
      have hsum_succ : Summable fun u : ℕ ↦ φ (u + 1) * t ^ (u + 1) :=
        (summable_nat_add_iff 1).mpr hsum_φt
      rw [hre_φ, sub_mul, one_mul, show t * ∑' u : ℕ, φ u * t ^ u =
          ∑' u : ℕ, φ u * t ^ (u + 1) by
        rw [← hsum_φt.tsum_mul_left]
        exact tsum_congr fun u ↦ by rw [pow_succ']; ring]
      rw [hsum_φt.tsum_eq_zero_add, pow_zero, mul_one]
      have hdiff : (φ 0 + ∑' u : ℕ, φ (u + 1) * t ^ (u + 1)) -
            ∑' u : ℕ, φ u * t ^ (u + 1) =
          φ 0 + ∑' u : ℕ, (φ (u + 1) * t ^ (u + 1) - φ u * t ^ (u + 1)) := by
        rw [add_sub_assoc, ← hsum_succ.tsum_sub hsum_shift]
      rw [hdiff]
      congr 1
      refine tsum_congr fun u ↦ ?_
      dsimp only [Δ]
      ring
    have hΔ_lim : Tendsto (fun t : ℝ ↦ ∑' u : ℕ, Δ u * t ^ (u + 1))
        (𝓝[<] 1) (𝓝 (1 - φ 0)) := by
      have hbound := tendsto_tsum_of_dominated_convergence (bound := Δ) hΔ_hasSum.summable
        (fun u ↦ by
          have ht : Tendsto (fun t : ℝ ↦ Δ u * t ^ (u + 1)) (𝓝[<] (1 : ℝ))
              (𝓝 (Δ u * (1 : ℝ) ^ (u + 1))) :=
            (tendsto_const_nhds.mul ((continuous_pow (u + 1)).tendsto 1)).mono_left
              nhdsWithin_le_nhds
          simpa using ht)
        (by
          filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht u
          rw [Real.norm_of_nonneg (mul_nonneg (hΔ_nn u) (pow_nonneg ht.1 _))]
          exact mul_le_of_le_one_right (hΔ_nn u) (pow_le_one₀ ht.1 ht.2.le))
      rwa [hΔ_hasSum.tsum_eq] at hbound
    have hlim_sum : Tendsto (fun t : ℝ ↦ φ 0 + ∑' u : ℕ, Δ u * t ^ (u + 1))
        (𝓝[<] 1) (𝓝 1) := by
      simpa [add_sub_cancel] using (tendsto_const_nhds (x := φ 0)).add hΔ_lim
    refine hlim_sum.congr' ?_
    filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
    exact (h_tele t ht).symm
  have hconst_prod :
      ∀ t : ℝ, t ∈ Set.Ico 0 1 →
        ((pgfNat h (t : ℂ) - (t : ℂ)).re / (1 - t)) *
          ((1 - t) * (survGenFun φ (t : ℂ)).re) = h 0 * φ 0 := fun t ht ↦ by
    have hnorm : ‖(t : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg ht.1] using ht.2
    have hre := congrArg Complex.re (hfunc_eq (t : ℂ) hnorm)
    have hre_sub : ((pgfNat h (t : ℂ) - (t : ℂ)) * survGenFun φ (t : ℂ)).re =
        (pgfNat h (t : ℂ) - (t : ℂ)).re * (survGenFun φ (t : ℂ)).re := by
      have him1 : (pgfNat h (t : ℂ) - (t : ℂ)).im = 0 := by
        rw [pgfNat_apply, Complex.sub_im, Complex.ofReal_im, sub_zero]
        have hsum_ht : Summable fun k : ℕ ↦ (h k : ℂ) * (t : ℂ) ^ k := by
          refine hh_sum.of_norm_bounded fun k ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hh_nonneg k), norm_pow,
            Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_right (hh_nonneg k) (pow_le_one₀ ht.1 ht.2.le)
        rw [Complex.im_tsum hsum_ht]
        simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im, tsum_zero]
      have him2 : (survGenFun φ (t : ℂ)).im = 0 := by
        rw [survGenFun_apply]
        have hsum_φt : Summable fun u : ℕ ↦ (φ u : ℂ) * (t : ℂ) ^ u := by
          refine (summable_geometric_of_lt_one ht.1 ht.2).of_norm_bounded fun u ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφ_nonneg u), norm_pow,
            Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left (pow_nonneg ht.1 u) (hφ_le_one u)
        rw [Complex.im_tsum hsum_φt]
        simp_rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im, tsum_zero]
      rw [Complex.mul_re, him1, him2, mul_zero, sub_zero]
    rw [hre_sub, Complex.ofReal_re] at hre
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
    calc ((pgfNat h (t : ℂ) - (t : ℂ)).re / (1 - t)) * ((1 - t) * (survGenFun φ (t : ℂ)).re)
        = (pgfNat h (t : ℂ) - (t : ℂ)).re * (survGenFun φ (t : ℂ)).re := by
          field_simp [h1t]
      _ = h 0 * φ 0 := hre
  have hconst_eq : h 0 * φ 0 = 1 - ∫ ω, (X 0 ω : ℝ) ∂P := by
    have hlim_prod := hreal_pgf_lim.mul hreal_surv_lim
    rw [mul_one] at hlim_prod
    have hlim_const :
        Tendsto (fun t : ℝ ↦ ((pgfNat h (t : ℂ) - (t : ℂ)).re / (1 - t)) *
          ((1 - t) * (survGenFun φ (t : ℂ)).re)) (𝓝[<] 1) (𝓝 (h 0 * φ 0)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with t ht
      exact (hconst_prod t ht).symm
    exact tendsto_nhds_unique hlim_const hlim_prod
  have hne_zero_c : ((1 - ∫ ω, (X 0 ω : ℝ) ∂P : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr hlt).ne'
  have hmain_disk : ∀ s : ℂ, ‖s‖ < 1 →
      pgfNat h s - s ≠ 0 ∧
      (pgfNat h s - s) * survGenFun φ s = ((1 - ∫ ω, (X 0 ω : ℝ) ∂P : ℝ) : ℂ) ∧
      survGenFun φ s = ((1 - ∫ ω, (X 0 ω : ℝ) ∂P : ℝ) : ℂ) / (pgfNat h s - s) := fun s hs ↦ by
    have hprod := hfunc_eq s hs
    rw [hconst_eq] at hprod
    have hne : pgfNat h s - s ≠ 0 := fun h0 ↦ by
      rw [h0, zero_mul] at hprod
      exact hne_zero_c hprod.symm
    refine ⟨hne, hprod, ?_⟩
    rw [← hprod, mul_div_cancel_left₀ _ hne]
  refine ⟨hconst_eq, hmain_disk, fun n ↦ ?_⟩
  let pφ : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ fun k ↦ (φ k : ℂ)
  have hpφ_rad : (1 : ℝ≥0∞) ≤ pφ.radius := by
    refine pφ.le_radius_of_bound (r := 1) 1 fun k ↦ ?_
    rw [NNReal.coe_one, one_pow, mul_one]
    exact (FormalMultilinearSeries.ofScalars_norm ℂ _ k).trans_le (by
      rw [Complex.norm_real, Real.norm_of_nonneg (hφ_nonneg k)]
      exact hφ_le_one k)
  have hpφ_ball : HasFPowerSeriesOnBall pφ.sum pφ 0 1 :=
    (pφ.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hpφ_rad)).mono zero_lt_one hpφ_rad
  have hsum_eq : ∀ s : ℂ, pφ.sum s = survGenFun φ s := fun s ↦ by
    simp only [FormalMultilinearSeries.sum, pφ, FormalMultilinearSeries.ofScalars_apply_eq,
      smul_eq_mul, survGenFun_apply]
  have hsurv_at : HasFPowerSeriesOnBall (survGenFun φ) pφ 0 1 :=
    hpφ_ball.congr fun {s} _ ↦ hsum_eq s
  have h_ana_surv : AnalyticAt ℂ (survGenFun φ) 0 := hsurv_at.analyticAt
  have hpφ_eq := hsurv_at.hasFPowerSeriesAt.eq_formalMultilinearSeries h_ana_surv.hasFPowerSeriesAt
  have hcoeff_deriv : (φ n : ℂ) = iteratedDeriv n (survGenFun φ) 0 / (n.factorial : ℂ) := by
    have h1 := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p.coeff n) hpφ_eq
    simpa [pφ] using h1
  let invG : ℂ → ℂ := fun s ↦ (pgfNat h s - s)⁻¹
  have h_ev : survGenFun φ =ᶠ[𝓝 (0 : ℂ)]
      fun s ↦ ((1 - ∫ ω, (X 0 ω : ℝ) ∂P : ℝ) : ℂ) * invG s := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with s hs
    have hs1 : ‖s‖ < 1 := by simpa using hs
    rw [(hmain_disk s hs1).2.2, div_eq_mul_inv]
  have hderiv_ev := h_ev.iteratedDeriv_eq n
  rw [iteratedDeriv_const_mul_field] at hderiv_ev
  have h_eq_deriv : (φ n : ℂ) =
      (((1 - ∫ ω, (X 0 ω : ℝ) ∂P : ℝ) : ℂ) / (n.factorial : ℂ)) * iteratedDeriv n invG 0 := by
    rw [hcoeff_deriv, hderiv_ev]
    ring
  have hpg_ball := hasFPowerSeriesOnBall_pgfNat hh_nonneg hh_sum hh_one.le
  have h_ana_invG : AnalyticAt ℂ invG 0 := by
    have h_ana_sub : AnalyticAt ℂ (fun s ↦ pgfNat h s - s) 0 :=
      hpg_ball.analyticAt.sub analyticAt_id
    exact h_ana_sub.inv (hmain_disk 0 (by simp)).1
  exact ⟨h_eq_deriv, continuousAt_iteratedDeriv_of_analyticAt n h_ana_invG⟩

end UnitRecurrenceAndPGF

end Papers.arxiv_2306_01502

end
