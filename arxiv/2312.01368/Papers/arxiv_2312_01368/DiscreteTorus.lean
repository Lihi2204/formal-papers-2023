module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas A. Courtade, Max Fathi, "HWI
   inequalities in discrete spaces via couplings", arXiv:2312.01368,
   https://arxiv.org/abs/2312.01368, DOI: https://doi.org/10.1214/24-ecp595. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01368.SymmetricUnimodalBessel
public import Papers.arxiv_2312_01368.TorusTransport

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Discrete Torus Markov Flow, Fisher Information Monotonicity, and HWI Inequality

Formalization of Section 4.1 Theorem 4.1 and its complete proof on
`ℤ / Nℤ` (`ZMod N`, `[NeZero N]`) from Courtade–Fathi (`arXiv:2312.01368`, lines 255–277), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_01368.torusSrwPointLaw`,
  `Papers.arxiv_2312_01368.isProbabilityMeasure_torusSrwPointLaw`,
  `Papers.arxiv_2312_01368.torusSrwPointLaw_add`,
  `Papers.arxiv_2312_01368.torusSrwPointLaw_symm`,
  `Papers.arxiv_2312_01368.torusSrwPointLaw_real_singleton_pos`,
  `Papers.arxiv_2312_01368.torusSrwFlow`,
  `Papers.arxiv_2312_01368.isProbabilityMeasure_torusSrwFlow`,
  `Papers.arxiv_2312_01368.torusSrwFlow_zero`,
  `Papers.arxiv_2312_01368.torusSrwFlow_uniform`,
  `Papers.arxiv_2312_01368.torusSrwFlow_real_singleton_pos`: transition law and Markov semigroup
  evolution of the continuous-time simple symmetric random walk on `ZMod N`.
* `Papers.arxiv_2312_01368.toReal_klDiv_torusSrwPointLaw_le`,
  `Papers.arxiv_2312_01368.toReal_klDiv_torusSrwFlow_le`: deterministic-start KL divergence bound
  and reverse transport-entropy inequality along `torusSrwFlow`.
* `Papers.arxiv_2312_01368.hasDerivAt_toReal_klDiv_torusSrwFlow`,
  `Papers.arxiv_2312_01368.torusFisherInfo_torusSrwFlow_le`,
  `Papers.arxiv_2312_01368.toReal_klDiv_le_transport_add_fisherInfo`: entropy dissipation,
  discrete Fisher information monotonicity, and integrated transport-Fisher interpolation.
* `Papers.arxiv_2312_01368.discrete_torus_hwi_inequality`,
  `nonvacuity_discrete_torus_hwi`: Theorem 4.1 and an intended-domain non-vacuity witness on
  `ZMod 4`.

## Source correspondence

* `main.tex` (Section 4.1, lines 255–277):
  - Lines 267–270: `torusSrwPointLaw`, `torusSrwFlow`, `toReal_klDiv_torusSrwPointLaw_le`.
  - Lines 272–275: `toReal_klDiv_torusSrwFlow_le`, `hasDerivAt_toReal_klDiv_torusSrwFlow`,
    `torusFisherInfo_torusSrwFlow_le`, `toReal_klDiv_le_transport_add_fisherInfo`.
  - Lines 257–260, 276: `discrete_torus_hwi_inequality`,
    `nonvacuity_discrete_torus_hwi`.
-/

public section

namespace Papers.arxiv_2312_01368

open Filter MeasureTheory Set Topology
open scoped ENNReal Finset Real

private lemma sum_zmod_real_singleton_eq_one (N : ℕ) [NeZero N] (P : Measure (ZMod N))
    [IsProbabilityMeasure P] : ∑ x : ZMod N, P.real {x} = 1 := by
  simp only [Measure.real, ← ENNReal.toReal_sum (fun x _ ↦ measure_ne_top P {x}),
    sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]

private lemma summable_contSrw1D {t : ℝ} (ht : 0 ≤ t) :
    Summable (TauCeti.Probability.contSrw1D t) := by
  have : IsProbabilityMeasure (contSrw1DMeasure t) := isProbabilityMeasure_contSrw1DMeasure ht
  have hint : Integrable (fun _ : ℤ ↦ (1 : ℝ)) (contSrw1DMeasure t) := integrable_const 1
  rw [contSrw1DMeasure_def, integrable_withDensity_iff
    ((Measurable.of_discrete (f := TauCeti.Probability.contSrw1D t)).ennreal_ofReal)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  refine (integrable_count_iff.mp hint).congr fun m ↦ ?_
  rw [one_mul, ENNReal.toReal_ofReal (TauCeti.Probability.contSrw1D_nonneg ht m),
    Real.norm_of_nonneg (TauCeti.Probability.contSrw1D_nonneg ht m)]

/-! ### Part 1: Continuous-Time Simple Random Walk and Flow on `ZMod N` -/

/-- Transition distribution at time `t` of the continuous-time simple symmetric random walk on
`ZMod N` started at `x₀ : ZMod N`, realized as the modulo-`N` pushforward of the 1D random walk
on `ℤ` started at `x₀.val : ℤ`. -/
noncomputable def torusSrwPointLaw (N : ℕ) (t : ℝ) (x₀ : ZMod N) : Measure (ZMod N) :=
  ((contSrw1DMeasure t).map (· + (x₀.val : ℤ))).map (Int.cast : ℤ → ZMod N)

/-- Definitional unfolding of `torusSrwPointLaw`. -/
theorem torusSrwPointLaw_def (N : ℕ) (t : ℝ) (x₀ : ZMod N) :
    torusSrwPointLaw N t x₀ =
      ((contSrw1DMeasure t).map (· + (x₀.val : ℤ))).map (Int.cast : ℤ → ZMod N) := by rfl

/-- For `0 ≤ t`, `torusSrwPointLaw N t x₀` is a probability measure on `ZMod N`. -/
theorem isProbabilityMeasure_torusSrwPointLaw (N : ℕ) {t : ℝ} (ht : 0 ≤ t)
    (x₀ : ZMod N) : IsProbabilityMeasure (torusSrwPointLaw N t x₀) := by
  have : IsProbabilityMeasure (contSrw1DMeasure t) := isProbabilityMeasure_contSrw1DMeasure ht
  rw [torusSrwPointLaw_def]
  exact ⟨by rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
    Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Projecting the 1D walk started at any integer `m : ℤ` modulo `N` gives `torusSrwPointLaw`
started at `(m : ZMod N)`. -/
theorem map_intCast_contSrw1DMeasure_map_add (N : ℕ) [NeZero N] (t : ℝ) (m : ℤ) :
    ((contSrw1DMeasure t).map (· + m)).map (Int.cast : ℤ → ZMod N) =
      torusSrwPointLaw N t (m : ZMod N) := by
  rw [torusSrwPointLaw_def, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1; ext k; simp [Int.cast_add]

/-- Translation equivariance of `torusSrwPointLaw`: starting at `x₀ + a` is the pushforward of
starting at `x₀` by `(· + a)`. -/
theorem torusSrwPointLaw_add (N : ℕ) [NeZero N] (t : ℝ) (x₀ a : ZMod N) :
    torusSrwPointLaw N t (x₀ + a) = (torusSrwPointLaw N t x₀).map (· + a) := by
  have hcast : (((x₀.val : ℤ) + (a.val : ℤ) : ℤ) : ZMod N) = x₀ + a := by simp [Int.cast_add]
  rw [← hcast, ← map_intCast_contSrw1DMeasure_map_add, torusSrwPointLaw_def,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  congr 1; ext k; simp [Int.cast_add, add_assoc]

private noncomputable def torusKernel (N : ℕ) (s : ℝ) (x₀ y : ZMod N) : ℝ :=
  ∑' q : ℤ, TauCeti.Probability.contSrw1D s (((y - x₀).val : ℤ) + q * (N : ℤ))

private lemma preimage_proj_singleton (N : ℕ) [NeZero N] (x₀ y : ZMod N) :
    (((Int.cast : ℤ → ZMod N) ∘ fun k : ℤ ↦ k + (x₀.val : ℤ)) ⁻¹' ({y} : Set (ZMod N))) =
      Set.range (fun q : ℤ ↦ ((y - x₀).val : ℤ) + q * (N : ℤ)) := by
  ext k
  simp only [Function.comp_apply, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range,
    Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  constructor
  · intro hk
    obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (k - ((y - x₀).val : ℤ)) N).mp (by
      simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]; linear_combination hk)
    exact ⟨q, by linarith [mul_comm (N : ℤ) q]⟩
  · rintro ⟨q, rfl⟩; simp [Int.cast_add, Int.cast_mul]

private lemma torusSrwPointLaw_real_singleton_eq_torusKernel (N : ℕ) [NeZero N]
    {t : ℝ} (ht : 0 ≤ t) (x₀ y : ZMod N) :
    (torusSrwPointLaw N t x₀).real {y} = torusKernel N t x₀ y := by
  have : IsProbabilityMeasure (contSrw1DMeasure t) := isProbabilityMeasure_contSrw1DMeasure ht
  rw [torusSrwPointLaw_def, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
    preimage_proj_singleton]
  let f : ℤ → ℤ := fun q ↦ ((y - x₀).val : ℤ) + q * (N : ℤ)
  have hinj : Function.Injective f := fun q₁ q₂ hq ↦
    mul_right_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N)) (by linarith [show f q₁ = f q₂ from hq])
  rw [show Set.range f = ⋃ q : ℤ, ({f q} : Set ℤ) by ext k; simp,
    measure_iUnion (fun q₁ q₂ hq ↦ Set.disjoint_singleton.mpr (hinj.ne hq))
      (fun _ ↦ measurableSet_singleton _)]
  simp_rw [contSrw1DMeasure_singleton]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun q ↦ TauCeti.Probability.contSrw1D_nonneg ht (f q))
      ((summable_contSrw1D ht).comp_injective hinj),
    ENNReal.toReal_ofReal (tsum_nonneg fun q ↦ TauCeti.Probability.contSrw1D_nonneg ht (f q))]
  rfl

/-- Translation invariance of transition probabilities on `ZMod N`. -/
theorem torusSrwPointLaw_real_singleton_add_right (N : ℕ) [NeZero N] (t : ℝ) (x₀ y a : ZMod N) :
    (torusSrwPointLaw N t (x₀ + a)).real {y + a} = (torusSrwPointLaw N t x₀).real {y} := by
  rw [torusSrwPointLaw_add, Measure.real,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton (y + a))]
  congr 2; ext z; simp

/-- Symmetry of the discrete torus random walk transition probabilities: `p_t(x₀, y) = p_t(y, x₀)`.
-/
theorem torusSrwPointLaw_symm (N : ℕ) [NeZero N] (t : ℝ) (x₀ y : ZMod N) :
    (torusSrwPointLaw N t x₀).real {y} = (torusSrwPointLaw N t y).real {x₀} := by
  have h1 := torusSrwPointLaw_real_singleton_add_right N t 0 (y - x₀) x₀
  have h2 := torusSrwPointLaw_real_singleton_add_right N t 0 (x₀ - y) y
  rw [zero_add, sub_add_cancel] at h1 h2
  rw [h1, h2, torusSrwPointLaw_def,
    Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.real, Measure.real,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton (y - x₀)),
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton (x₀ - y))]
  congr 1
  have hneg_map : (contSrw1DMeasure t).map Neg.neg = contSrw1DMeasure t := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton k),
      show (Neg.neg ⁻¹' ({k} : Set ℤ)) = {-k} by ext m; simp]
    exact isSymmetricIntMeasure_iff.mp (isSymmetricIntMeasure_contSrw1DMeasure t) k
  conv_lhs => rw [← hneg_map, Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
  congr 1; ext k; simp [neg_eq_iff_eq_neg]

/-- At `t = 0`, `torusSrwPointLaw N 0 x₀` is the Dirac mass at `x₀`. -/
@[simp]
theorem torusSrwPointLaw_zero (N : ℕ) [NeZero N] (x₀ : ZMod N) :
    torusSrwPointLaw N 0 x₀ = Measure.dirac x₀ := by
  have h0 : contSrw1DMeasure 0 = Measure.dirac 0 := by
    refine Measure.ext_of_singleton fun k ↦ ?_
    rw [contSrw1DMeasure_singleton, TauCeti.Probability.contSrw1D_zero_time,
      Measure.dirac_apply' _ (measurableSet_singleton k)]
    by_cases hk : k = 0 <;> simp [hk]
  simp [torusSrwPointLaw_def, h0, Measure.map_dirac' Measurable.of_discrete]

/-- Strict positivity of every transition probability `(torusSrwPointLaw N t x₀).real {y}` for
`0 < t`. -/
theorem torusSrwPointLaw_real_singleton_pos (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 < t)
    (x₀ y : ZMod N) : 0 < (torusSrwPointLaw N t x₀).real {y} := by
  have : IsProbabilityMeasure (contSrw1DMeasure t) := isProbabilityMeasure_contSrw1DMeasure ht.le
  have : IsProbabilityMeasure (torusSrwPointLaw N t x₀) :=
    isProbabilityMeasure_torusSrwPointLaw N ht.le x₀
  rw [torusSrwPointLaw_def, Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton y),
    ENNReal.toReal_pos_iff]
  refine ⟨lt_of_lt_of_le ?_ (measure_mono (Set.singleton_subset_iff.mpr (by
    change ((y - x₀).val : ℤ) ∈ ((Int.cast : ℤ → ZMod N) ∘ fun k : ℤ ↦ k + (x₀.val : ℤ)) ⁻¹' {y}
    simp [Int.cast_add]))), measure_lt_top _ _⟩
  rw [contSrw1DMeasure_singleton, ENNReal.ofReal_pos]
  exact TauCeti.Probability.contSrw1D_pos ht _

/-- Double stochasticity: the transition probabilities into `y` sum to `1` for `0 ≤ t`. -/
theorem sum_torusSrwPointLaw_real_left (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) (y : ZMod N) :
    ∑ x₀ : ZMod N, (torusSrwPointLaw N t x₀).real {y} = 1 := by
  simp_rw [torusSrwPointLaw_symm N t _ y]
  have : IsProbabilityMeasure (torusSrwPointLaw N t y) :=
    isProbabilityMeasure_torusSrwPointLaw N ht y
  exact sum_zmod_real_singleton_eq_one N (torusSrwPointLaw N t y)

/-- Markov semigroup evolution `ν_t` of a measure `ν` on `ZMod N` along the continuous-time simple
random walk at time `t`. -/
noncomputable def torusSrwFlow (N : ℕ) [NeZero N] (t : ℝ) (ν : Measure (ZMod N)) :
    Measure (ZMod N) :=
  Measure.count.withDensity fun y ↦
    ENNReal.ofReal (∑ x : ZMod N, ν.real {x} * (torusSrwPointLaw N t x).real {y})

/-- Definitional unfolding of `torusSrwFlow`. -/
theorem torusSrwFlow_def (N : ℕ) [NeZero N] (t : ℝ) (ν : Measure (ZMod N)) :
    torusSrwFlow N t ν = Measure.count.withDensity fun y ↦
      ENNReal.ofReal (∑ x : ZMod N, ν.real {x} * (torusSrwPointLaw N t x).real {y}) := by rfl

/-- Singleton `ℝ≥0∞`-mass under `torusSrwFlow N t ν`. -/
@[simp]
theorem torusSrwFlow_apply_singleton (N : ℕ) [NeZero N] (t : ℝ) (ν : Measure (ZMod N))
    (y : ZMod N) :
    torusSrwFlow N t ν {y} =
      ENNReal.ofReal (∑ x : ZMod N, ν.real {x} * (torusSrwPointLaw N t x).real {y}) := by
  rw [torusSrwFlow_def, withDensity_apply _ (measurableSet_singleton y), lintegral_singleton,
    Measure.count_singleton, mul_one]

/-- Singleton real mass under `torusSrwFlow N t ν`. -/
@[simp]
theorem torusSrwFlow_real_singleton (N : ℕ) [NeZero N] (t : ℝ) (ν : Measure (ZMod N))
    (y : ZMod N) :
    (torusSrwFlow N t ν).real {y} =
      ∑ x : ZMod N, ν.real {x} * (torusSrwPointLaw N t x).real {y} := by
  rw [Measure.real, torusSrwFlow_apply_singleton,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg measureReal_nonneg measureReal_nonneg)]

/-- For `0 ≤ t` and any probability measure `ν`, `torusSrwFlow N t ν` is a probability measure. -/
theorem isProbabilityMeasure_torusSrwFlow (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t)
    (ν : Measure (ZMod N)) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (torusSrwFlow N t ν) where
  measure_univ := by
    have hx_sum : ∀ x : ZMod N, ∑ y : ZMod N, (torusSrwPointLaw N t x).real {y} = 1 := fun x ↦ by
      have : IsProbabilityMeasure (torusSrwPointLaw N t x) :=
        isProbabilityMeasure_torusSrwPointLaw N ht x
      exact sum_zmod_real_singleton_eq_one N (torusSrwPointLaw N t x)
    have hsum : ∑ y : ZMod N, ∑ x : ZMod N, ν.real {x} * (torusSrwPointLaw N t x).real {y} = 1 := by
      rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hx_sum, mul_one]
      exact sum_zmod_real_singleton_eq_one N ν
    rw [← Finset.coe_univ, ← sum_measure_singleton (s := Finset.univ)]
    simp_rw [torusSrwFlow_apply_singleton]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg), hsum,
      ENNReal.ofReal_one]

/-- At `t = 0`, `torusSrwFlow N 0 ν` recovers `ν` for any finite measure `ν`. -/
@[simp]
theorem torusSrwFlow_zero (N : ℕ) [NeZero N] (ν : Measure (ZMod N)) [IsFiniteMeasure ν] :
    torusSrwFlow N 0 ν = ν := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [torusSrwFlow_apply_singleton]
  have hterm : ∀ x : ZMod N,
      ν.real {x} * (torusSrwPointLaw N 0 x).real {y} = if x = y then ν.real {y} else 0 := fun x ↦ by
    rw [torusSrwPointLaw_zero]
    simp only [Measure.real, Measure.dirac_apply' _ (measurableSet_singleton y)]
    by_cases hxy : x = y <;> simp [hxy]
  simp_rw [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top ν {y})]

/-- Stationarity of the uniform measure `torusUniformMeasure N` under `torusSrwFlow N t` for
all `0 ≤ t`. -/
theorem torusSrwFlow_uniform (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 ≤ t) :
    torusSrwFlow N t (torusUniformMeasure N) = torusUniformMeasure N := by
  refine Measure.ext_of_singleton fun y ↦ ?_
  rw [torusSrwFlow_apply_singleton, torusUniformMeasure_apply_singleton]
  simp_rw [torusUniformMeasure_real_singleton, ← Finset.mul_sum,
    sum_torusSrwPointLaw_real_left N ht y, mul_one]

/-- Strict positivity of `(torusSrwFlow N t ν).real {y}` for all `0 < t` and any probability
measure `ν`. -/
theorem torusSrwFlow_real_singleton_pos (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 < t)
    (ν : Measure (ZMod N)) [IsProbabilityMeasure ν] (y : ZMod N) :
    0 < (torusSrwFlow N t ν).real {y} := by
  rw [torusSrwFlow_real_singleton]
  have hex : ∃ x₀ ∈ (Finset.univ : Finset (ZMod N)), 0 < ν.real {x₀} := by
    by_contra! hall; linarith [Finset.sum_nonpos hall, sum_zmod_real_singleton_eq_one N ν]
  obtain ⟨x₀, _, hx₀⟩ := hex
  exact Finset.sum_pos' (fun _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
    ⟨x₀, Finset.mem_univ x₀, mul_pos hx₀ (torusSrwPointLaw_real_singleton_pos N ht x₀ y)⟩

/-! ### Part 2: Data Processing + Bessel KL Bound for Deterministic Starts -/

private lemma exists_int_lifts_dist (N : ℕ) [NeZero N] (x₀ y₀ : ZMod N) :
    ∃ m₀ m₁ : ℤ, (m₀ : ZMod N) = x₀ ∧ (m₁ : ZMod N) = y₀ ∧
      |m₀ - m₁| = (torusDist N x₀ y₀ : ℤ) := by
  let u : ℕ := (x₀ - y₀).val
  refine ⟨(x₀.val : ℤ), ?_⟩
  by_cases hle : u ≤ N - u
  · have hmin : torusDist N x₀ y₀ = u := Nat.min_eq_left hle
    refine ⟨(x₀.val : ℤ) - (u : ℤ), by simp, by simp [u, Int.cast_sub], ?_⟩
    rw [hmin, show (x₀.val : ℤ) - ((x₀.val : ℤ) - (u : ℤ)) = (u : ℤ) by ring,
      abs_of_nonneg (Nat.cast_nonneg u)]
  · have hmin : torusDist N x₀ y₀ = N - u := Nat.min_eq_right (by omega)
    refine ⟨(x₀.val : ℤ) + ((N - u : ℕ) : ℤ), by simp, ?_, ?_⟩
    · rw [Int.cast_add, Nat.cast_sub (ZMod.val_lt _).le, Int.cast_sub]; simp
    · rw [hmin, show (x₀.val : ℤ) - ((x₀.val : ℤ) + ((N - u : ℕ) : ℤ)) = -((N - u : ℕ) : ℤ) by
        ring, abs_neg, abs_of_nonneg (Nat.cast_nonneg (N - u))]

/-- Relative entropy bound `H(X_t | Y_t) ≤ (d + d^2) / (2t)` for two continuous-time simple
random walks on `ZMod N` started at deterministic points `x₀, y₀` at graph distance `d`
(`main.tex` lines 267–270). -/
theorem toReal_klDiv_torusSrwPointLaw_le (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 < t)
    (x₀ y₀ : ZMod N) :
    (InformationTheory.klDiv (torusSrwPointLaw N t x₀) (torusSrwPointLaw N t y₀)).toReal ≤
      ((torusDist N x₀ y₀ : ℝ) + (torusDist N x₀ y₀ : ℝ) ^ 2) / (2 * t) := by
  obtain ⟨m₀, m₁, hm₀, hm₁, hdist⟩ := exists_int_lifts_dist N x₀ y₀
  have : IsProbabilityMeasure (contSrw1DMeasure t) := isProbabilityMeasure_contSrw1DMeasure ht.le
  have : IsFiniteMeasure ((contSrw1DMeasure t).map (· + m₀)) := ⟨by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ,
      measure_univ]
    exact ENNReal.one_lt_top⟩
  have hdp : InformationTheory.klDiv (torusSrwPointLaw N t x₀) (torusSrwPointLaw N t y₀) ≤
      InformationTheory.klDiv ((contSrw1DMeasure t).map (· + m₀))
        ((contSrw1DMeasure t).map (· + m₁)) := by
    rw [← hm₀, ← hm₁, ← map_intCast_contSrw1DMeasure_map_add,
      ← map_intCast_contSrw1DMeasure_map_add]
    exact InformationTheory.klDiv_map_le _ _ Measurable.of_discrete
  have hbessel := klDiv_contSrw1DMeasure_map_add_le ht m₀ m₁
  have habs : ((|(m₀ - m₁ : ℤ)| : ℤ) : ℝ) = (torusDist N x₀ y₀ : ℝ) := by exact_mod_cast hdist
  have hsq : ((m₀ - m₁ : ℤ) : ℝ) ^ 2 = (torusDist N x₀ y₀ : ℝ) ^ 2 := by
    rw [← sq_abs ((m₀ - m₁ : ℤ) : ℝ), ← Int.cast_abs, habs]
  rw [habs, hsq] at hbessel
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hdp.trans hbessel)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-! ### Part 3: Joint Convexity of KL Divergence & Reverse Transport-Entropy Bound -/

private lemma finset_log_sum_ineq {ι : Type*} [Fintype ι] (w a b : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hA : 0 < ∑ i, w i * a i) (hB : 0 < ∑ i, w i * b i) :
    (∑ i, w i * a i) * Real.log ((∑ i, w i * a i) / (∑ i, w i * b i)) ≤
      ∑ i, w i * a i * Real.log (a i / b i) := by
  set A := ∑ i, w i * a i; set B := ∑ i, w i * b i; have hB0 : B ≠ 0 := hB.ne'
  have hpt : ∀ i ∈ (Finset.univ : Finset ι),
      (w i * a i) * Real.log ((b i * A) / (B * a i)) ≤ w i * b i * (A / B) - w i * a i := by
    intro i _; have ha0 : a i ≠ 0 := (ha i).ne'
    refine (mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (mul_pos (hb i) hA) (mul_pos hB (ha i))))
      (mul_nonneg (hw i) (ha i).le)).trans_eq ?_
    field_simp [ha0, hB0]
  have hrhs : ∑ i : ι, (w i * b i * (A / B) - w i * a i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul (f := fun i : ι ↦ w i * b i)]
    change B * (A / B) - A = 0; field_simp [hB0]; ring
  have hlhs : ∑ i : ι, (w i * a i) * Real.log ((b i * A) / (B * a i)) =
      A * Real.log (A / B) - ∑ i : ι, w i * a i * Real.log (a i / b i) := by
    have hterm : ∀ i : ι,
        (w i * a i) * Real.log ((b i * A) / (B * a i)) =
          (w i * a i) * Real.log (A / B) - w i * a i * Real.log (a i / b i) := fun i ↦ by
      have ha0 : a i ≠ 0 := (ha i).ne'; have hb0 : b i ≠ 0 := (hb i).ne'
      rw [show (b i * A) / (B * a i) = (A / B) / (a i / b i) by field_simp [ha0, hb0, hB0],
        Real.log_div (div_pos hA hB).ne' (div_pos (ha i) (hb i)).ne', mul_sub]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]; rfl
  linarith [Finset.sum_le_sum hpt]

private lemma toReal_klDiv_zmod_of_pos (N : ℕ) [NeZero N] (P Q : Measure (ZMod N))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (hQ : ∀ y : ZMod N, 0 < Q.real {y}) :
    (InformationTheory.klDiv P Q).toReal =
      ∑ y : ZMod N, P.real {y} * Real.log (P.real {y} / Q.real {y}) := by
  have hQ_ne : ∀ y : ZMod N, Q {y} ≠ 0 := fun y ↦ by
    have hp := hQ y; rw [Measure.real, ENNReal.toReal_pos_iff] at hp; exact hp.1.ne'
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hQ_ne, probReal_univ, probReal_univ,
    add_sub_cancel_right]
  refine ENNReal.toReal_ofReal ?_
  have h1 : ∀ y : ZMod N,
      0 ≤ Q.real {y} * InformationTheory.klFun (P.real {y} / Q.real {y}) := fun y ↦
    mul_nonneg measureReal_nonneg
      (InformationTheory.klFun_nonneg (div_nonneg measureReal_nonneg measureReal_nonneg))
  have h2 : ∀ y : ZMod N,
      Q.real {y} * InformationTheory.klFun (P.real {y} / Q.real {y}) =
        P.real {y} * Real.log (P.real {y} / Q.real {y}) + Q.real {y} - P.real {y} := fun y ↦ by
    rw [InformationTheory.klFun]; field_simp [(hQ y).ne']
  have hsum := Finset.sum_nonneg (s := Finset.univ) fun y _ ↦ h1 y
  simp_rw [h2, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_zmod_real_singleton_eq_one N P, sum_zmod_real_singleton_eq_one N Q] at hsum
  linarith

/-- Reverse transport-entropy inequality along the discrete torus random walk flow (`main.tex`
lines 272–273): `H(ν_t | μ) ≤ W_c(ν, μ)^2 / (2t)` for all `0 < t`. -/
theorem toReal_klDiv_torusSrwFlow_le (N : ℕ) [NeZero N] {t : ℝ} (ht : 0 < t)
    (ν : Measure (ZMod N)) [IsProbabilityMeasure ν] :
    (InformationTheory.klDiv (torusSrwFlow N t ν) (torusUniformMeasure N)).toReal ≤
      torusTransportCostSq N ν (torusUniformMeasure N) / (2 * t) := by
  have : IsProbabilityMeasure (torusSrwFlow N t ν) := isProbabilityMeasure_torusSrwFlow N ht.le ν
  have : Nonempty {γ : Measure (ZMod N × ZMod N) //
      TauCeti.IsCoupling γ ν (torusUniformMeasure N)} :=
    ⟨⟨ν.prod (torusUniformMeasure N), TauCeti.isCoupling_prod ν (torusUniformMeasure N)⟩⟩
  rw [le_div_iff₀ (by positivity), torusTransportCostSq_def]
  refine le_ciInf fun ⟨γ, hγ⟩ ↦ ?_
  have : IsProbabilityMeasure γ := hγ.isProbabilityMeasure
  have hfst_real : ∀ x : ZMod N, ∑ z₂ : ZMod N, γ.real {(x, z₂)} = ν.real {x} := fun x ↦ by
    have hpre : (⋃ z₂ ∈ (Finset.univ : Finset (ZMod N)), ({(x, z₂)} : Set (ZMod N × ZMod N))) =
        Prod.fst ⁻¹' {x} := by ext ⟨a, b⟩; simp [eq_comm]
    have hsum_enn : ∑ z₂ : ZMod N, γ {(x, z₂)} = ν {x} := by
      rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr (by simp [hab]))
        (fun _ _ ↦ measurableSet_singleton _), hpre,
        ← Measure.fst_apply (measurableSet_singleton x)]
      exact congrFun (congrArg DFunLike.coe hγ.fst_eq) {x}
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum (fun z₂ _ ↦ measure_ne_top γ {(x, z₂)}), hsum_enn]
  have hsnd_real : ∀ y : ZMod N,
      ∑ z₁ : ZMod N, γ.real {(z₁, y)} = (torusUniformMeasure N).real {y} := fun y ↦ by
    have hpre : (⋃ z₁ ∈ (Finset.univ : Finset (ZMod N)), ({(z₁, y)} : Set (ZMod N × ZMod N))) =
        Prod.snd ⁻¹' {y} := by ext ⟨a, b⟩; simp [eq_comm]
    have hsum_enn : ∑ z₁ : ZMod N, γ {(z₁, y)} = torusUniformMeasure N {y} := by
      rw [← measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr (by simp [hab]))
        (fun _ _ ↦ measurableSet_singleton _), hpre,
        ← Measure.snd_apply (measurableSet_singleton y)]
      exact congrFun (congrArg DFunLike.coe hγ.snd_eq) {y}
    simp only [Measure.real]
    rw [← ENNReal.toReal_sum (fun z₁ _ ↦ measure_ne_top γ {(z₁, y)}), hsum_enn]
  have hA_eq : ∀ y : ZMod N,
      ∑ z : ZMod N × ZMod N, γ.real {z} * (torusSrwPointLaw N t z.1).real {y} =
        (torusSrwFlow N t ν).real {y} := fun y ↦ by
    rw [Fintype.sum_prod_type, torusSrwFlow_real_singleton]
    refine Finset.sum_congr rfl fun x _ ↦ ?_; dsimp only; rw [← Finset.sum_mul, hfst_real x]
  have hB_eq : ∀ y : ZMod N,
      ∑ z : ZMod N × ZMod N, γ.real {z} * (torusSrwPointLaw N t z.2).real {y} =
        (torusUniformMeasure N).real {y} := fun y ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hstat := congrArg (fun m : Measure (ZMod N) ↦ m.real {y}) (torusSrwFlow_uniform N ht.le)
    rw [torusSrwFlow_real_singleton] at hstat; rw [← hstat]
    refine Finset.sum_congr rfl fun x₂ _ ↦ ?_; dsimp only; rw [← Finset.sum_mul, hsnd_real x₂]
  have hμ_pos : ∀ y : ZMod N, 0 < (torusUniformMeasure N).real {y} := fun y ↦ by
    rw [torusUniformMeasure_real_singleton]; exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  have hconv : (InformationTheory.klDiv (torusSrwFlow N t ν) (torusUniformMeasure N)).toReal ≤
      ∑ z : ZMod N × ZMod N, γ.real {z} *
        (InformationTheory.klDiv (torusSrwPointLaw N t z.1) (torusSrwPointLaw N t z.2)).toReal := by
    rw [toReal_klDiv_zmod_of_pos N (torusSrwFlow N t ν) (torusUniformMeasure N) hμ_pos]
    have hsum_y : (∑ y : ZMod N, (torusSrwFlow N t ν).real {y} *
        Real.log ((torusSrwFlow N t ν).real {y} / (torusUniformMeasure N).real {y})) ≤
        ∑ y : ZMod N, ∑ z : ZMod N × ZMod N,
          γ.real {z} * (torusSrwPointLaw N t z.1).real {y} *
            Real.log ((torusSrwPointLaw N t z.1).real {y} /
              (torusSrwPointLaw N t z.2).real {y}) := by
      refine Finset.sum_le_sum fun y _ ↦ ?_
      have hls := finset_log_sum_ineq (fun z : ZMod N × ZMod N ↦ γ.real {z})
        (fun z ↦ (torusSrwPointLaw N t z.1).real {y}) (fun z ↦ (torusSrwPointLaw N t z.2).real {y})
        (fun _ ↦ measureReal_nonneg) (fun z ↦ torusSrwPointLaw_real_singleton_pos N ht z.1 y)
        (fun z ↦ torusSrwPointLaw_real_singleton_pos N ht z.2 y)
        (by rw [hA_eq y]; exact torusSrwFlow_real_singleton_pos N ht ν y)
        (by rw [hB_eq y]; exact hμ_pos y)
      rwa [hA_eq y, hB_eq y] at hls
    refine hsum_y.trans_eq ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have : IsProbabilityMeasure (torusSrwPointLaw N t z.1) :=
      isProbabilityMeasure_torusSrwPointLaw N ht.le z.1
    have : IsProbabilityMeasure (torusSrwPointLaw N t z.2) :=
      isProbabilityMeasure_torusSrwPointLaw N ht.le z.2
    rw [toReal_klDiv_zmod_of_pos N _ _ (torusSrwPointLaw_real_singleton_pos N ht z.2),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hint_eq : ∫ z : ZMod N × ZMod N,
      ((torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2) ∂γ =
      ∑ z : ZMod N × ZMod N, γ.real {z} *
        ((torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2) := by
    rw [MeasureTheory.integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun z _ ↦ by rw [smul_eq_mul]
  calc
    (InformationTheory.klDiv (torusSrwFlow N t ν) (torusUniformMeasure N)).toReal * (2 * t)
      ≤ (∑ z : ZMod N × ZMod N, γ.real {z} *
          (InformationTheory.klDiv (torusSrwPointLaw N t z.1)
            (torusSrwPointLaw N t z.2)).toReal) * (2 * t) :=
        mul_le_mul_of_nonneg_right hconv (by positivity)
    _ ≤ (∑ z : ZMod N × ZMod N, γ.real {z} *
          (((torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2) / (2 * t))) * (2 * t) :=
        mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun z _ ↦
          mul_le_mul_of_nonneg_left (toReal_klDiv_torusSrwPointLaw_le N ht z.1 z.2)
            measureReal_nonneg) (by positivity)
    _ = ∫ z : ZMod N × ZMod N,
          ((torusDist N z.1 z.2 : ℝ) + (torusDist N z.1 z.2 : ℝ) ^ 2) ∂γ := by
        rw [hint_eq, Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ ↦ ?_
        have ht0 : (2 * t) ≠ 0 := by positivity
        field_simp [ht0]

/-! ### Part 4: Entropy Dissipation and Fisher Information Monotonicity -/

private lemma hasDerivAt_contSrw1D (k : ℤ) (t : ℝ) :
    HasDerivAt (fun s ↦ TauCeti.Probability.contSrw1D s k)
      ((1 / 2 : ℝ) * (TauCeti.Probability.contSrw1D t (k + 1) +
        TauCeti.Probability.contSrw1D t (k - 1) - 2 * TauCeti.Probability.contSrw1D t k)) t := by
  have hbess (m : ℤ) (s : ℝ) : Real.besselI (m : ℝ) s = Real.besselI m.natAbs s := by
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · simp
    · simp only [Int.cast_neg, Int.cast_natCast, Int.natAbs_neg, Int.natAbs_natCast]
      exact Real.besselI_neg_int n s
  rw [show (fun s ↦ TauCeti.Probability.contSrw1D s k) =
      fun s ↦ Real.exp (-s) * Real.besselI (k : ℝ) s by
    ext s; rw [TauCeti.Probability.contSrw1D_eq_exp_mul_besselI, hbess]]
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
  convert hexp.mul (Real.hasDerivAt_besselI_int k t) using 1
  rw [TauCeti.Probability.contSrw1D_eq_exp_mul_besselI t (k + 1),
    TauCeti.Probability.contSrw1D_eq_exp_mul_besselI t (k - 1),
    TauCeti.Probability.contSrw1D_eq_exp_mul_besselI t k, ← hbess k t,
    show Real.besselI ((k : ℝ) + 1) t = Real.besselI (k + 1).natAbs t by
      simpa [Int.cast_add] using hbess (k + 1) t,
    show Real.besselI ((k : ℝ) - 1) t = Real.besselI (k - 1).natAbs t by
      simpa [Int.cast_sub] using hbess (k - 1) t]
  ring

private lemma abs_contSrw1D_le (k : ℤ) {s R : ℝ} (hsR : |s| ≤ R) :
    |TauCeti.Probability.contSrw1D s k| ≤
      Real.exp (2 * R) * TauCeti.Probability.contSrw1D R k := by
  have hbess : |Real.besselI k.natAbs s| ≤ Real.besselI k.natAbs R := by
    have hss := Real.hasSum_besselI_natCast k.natAbs s
    have hsR_sum := Real.hasSum_besselI_natCast k.natAbs R
    rw [← Real.norm_eq_abs, ← hss.tsum_eq, ← hsR_sum.tsum_eq]
    refine (norm_tsum_le_tsum_norm hss.summable.norm).trans
      (hss.summable.norm.tsum_le_tsum (fun j ↦ ?_) hsR_sum.summable)
    have hden : 0 ≤ (j.factorial : ℝ) * ((j + k.natAbs).factorial : ℝ) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_div s 2,
      abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg hden]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (abs_nonneg s) (by norm_num)) (by linarith) _) hden
  rw [TauCeti.Probability.contSrw1D_eq_exp_mul_besselI s k,
    TauCeti.Probability.contSrw1D_eq_exp_mul_besselI R k, abs_mul, abs_of_pos (Real.exp_pos (-s))]
  calc
    Real.exp (-s) * |Real.besselI k.natAbs s| ≤ Real.exp R * Real.besselI k.natAbs R :=
      mul_le_mul (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hsR).1])) hbess
        (abs_nonneg _) (Real.exp_pos R).le
    _ = Real.exp (2 * R) * (Real.exp (-R) * Real.besselI k.natAbs R) := by
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma summable_contSrw1D_subseq (N : ℕ) [NeZero N] {R : ℝ} (hR : 0 ≤ R) (a : ℤ) :
    Summable (fun q : ℤ ↦ TauCeti.Probability.contSrw1D R (a + q * (N : ℤ))) :=
  (summable_contSrw1D hR).comp_injective fun q₁ q₂ hq ↦
    mul_right_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N))
      (by linarith [show a + q₁ * (N : ℤ) = a + q₂ * (N : ℤ) from hq])

private lemma summable_contSrw1D_subseq_at (N : ℕ) [NeZero N] (t : ℝ) (a : ℤ) :
    Summable (fun q : ℤ ↦ TauCeti.Probability.contSrw1D t (a + q * (N : ℤ))) :=
  Summable.of_norm_bounded
    (g := fun q : ℤ ↦ Real.exp (2 * |t|) * TauCeti.Probability.contSrw1D |t| (a + q * (N : ℤ)))
    ((summable_contSrw1D_subseq N (abs_nonneg t) a).mul_left _)
    fun _ ↦ by rw [Real.norm_eq_abs]; exact abs_contSrw1D_le _ le_rfl

private lemma torusKernel_shift_one (N : ℕ) [NeZero N] (s : ℝ) (x₀ y : ZMod N) :
    (∑' q : ℤ, TauCeti.Probability.contSrw1D s (((y - x₀).val : ℤ) + q * (N : ℤ) + 1) =
      torusKernel N s x₀ (y + 1)) ∧
    (∑' q : ℤ, TauCeti.Probability.contSrw1D s (((y - x₀).val : ℤ) + q * (N : ℤ) - 1) =
      torusKernel N s x₀ (y - 1)) := by
  obtain ⟨r₁, hr₁⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (((y + 1 - x₀).val : ℤ) - (((y - x₀).val : ℤ) + 1)) N).mp (by
      simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, Int.cast_one,
        ZMod.natCast_zmod_val]; ring)
  obtain ⟨r₂, hr₂⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd
    (((y - 1 - x₀).val : ℤ) - (((y - x₀).val : ℤ) - 1)) N).mp (by
      simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, ZMod.natCast_zmod_val]; ring)
  refine ⟨?_, ?_⟩
  · dsimp only [torusKernel]; rw [← (Equiv.addRight r₁).tsum_eq]
    refine tsum_congr fun q ↦ ?_
    simp only [Equiv.coe_addRight]; congr 1; linarith [mul_comm (N : ℤ) r₁]
  · dsimp only [torusKernel]; rw [← (Equiv.addRight r₂).tsum_eq]
    refine tsum_congr fun q ↦ ?_
    simp only [Equiv.coe_addRight]; congr 1; linarith [mul_comm (N : ℤ) r₂]

private lemma hasDerivAt_torusKernel (N : ℕ) [NeZero N] (x₀ y : ZMod N) (t : ℝ) :
    HasDerivAt (fun s ↦ torusKernel N s x₀ y)
      ((1 / 2 : ℝ) * (torusKernel N t x₀ (y + 1) + torusKernel N t x₀ (y - 1) -
        2 * torusKernel N t x₀ y)) t := by
  let R : ℝ := |t| + 1; have hR_pos : 0 < R := by positivity
  let d₀ : ℤ := ((y - x₀).val : ℤ)
  let g' : ℤ → ℝ → ℝ := fun q s ↦ (1 / 2 : ℝ) *
    (TauCeti.Probability.contSrw1D s (d₀ + q * (N : ℤ) + 1) +
      TauCeti.Probability.contSrw1D s (d₀ + q * (N : ℤ) - 1) -
      2 * TauCeti.Probability.contSrw1D s (d₀ + q * (N : ℤ)))
  let u : ℤ → ℝ := fun q ↦ (1 / 2 : ℝ) * Real.exp (2 * R) *
    (TauCeti.Probability.contSrw1D R (d₀ + q * (N : ℤ) + 1) +
      TauCeti.Probability.contSrw1D R (d₀ + q * (N : ℤ) - 1) +
      2 * TauCeti.Probability.contSrw1D R (d₀ + q * (N : ℤ)))
  have hu : Summable u := by
    rw [show u = fun q ↦ ((1 / 2 : ℝ) * Real.exp (2 * R)) *
        (TauCeti.Probability.contSrw1D R (d₀ + 1 + q * (N : ℤ)) +
          TauCeti.Probability.contSrw1D R (d₀ - 1 + q * (N : ℤ)) +
          2 * TauCeti.Probability.contSrw1D R (d₀ + q * (N : ℤ))) by
      ext q; dsimp [u]; congr 2; congr 1 <;> congr 1 <;> ring]
    exact (((summable_contSrw1D_subseq N hR_pos.le (d₀ + 1)).add
      (summable_contSrw1D_subseq N hR_pos.le (d₀ - 1))).add
      ((summable_contSrw1D_subseq N hR_pos.le d₀).mul_left 2)).mul_left _
  have hd_raw := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    (fun q s _ ↦ hasDerivAt_contSrw1D (d₀ + q * (N : ℤ)) s)
    (fun q s hs ↦ by
      have hsR : |s| ≤ R := (abs_lt.mpr hs).le
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      dsimp [u]
      have h1 := abs_sub (TauCeti.Probability.contSrw1D s (d₀ + q * (N : ℤ) + 1) +
          TauCeti.Probability.contSrw1D s (d₀ + q * (N : ℤ) - 1))
        (2 * TauCeti.Probability.contSrw1D s (d₀ + q * (N : ℤ)))
      have h2 := abs_add_le (TauCeti.Probability.contSrw1D s (d₀ + q * (N : ℤ) + 1))
        (TauCeti.Probability.contSrw1D s (d₀ + q * (N : ℤ) - 1))
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h1
      have hb1 := abs_contSrw1D_le (d₀ + q * (N : ℤ) + 1) hsR
      have hb2 := abs_contSrw1D_le (d₀ + q * (N : ℤ) - 1) hsR
      have hb0 := abs_contSrw1D_le (d₀ + q * (N : ℤ)) hsR
      nlinarith)
    (y₀ := (0 : ℝ)) (Set.mem_Ioo.mpr ⟨by linarith, hR_pos⟩)
    (summable_contSrw1D_subseq N le_rfl d₀)
    (y := t) (Set.mem_Ioo.mpr ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩)
  have hsum_t : ∑' q : ℤ, g' q t =
      (1 / 2 : ℝ) * (torusKernel N t x₀ (y + 1) + torusKernel N t x₀ (y - 1) -
        2 * torusKernel N t x₀ y) := by
    have hst1 : Summable (fun q : ℤ ↦ TauCeti.Probability.contSrw1D t (d₀ + q * (N : ℤ) + 1)) :=
      (summable_contSrw1D_subseq_at N t (d₀ + 1)).congr fun q ↦ by congr 1; ring
    have hst2 : Summable (fun q : ℤ ↦ TauCeti.Probability.contSrw1D t (d₀ + q * (N : ℤ) - 1)) :=
      (summable_contSrw1D_subseq_at N t (d₀ - 1)).congr fun q ↦ by congr 1; ring
    have hst0 := summable_contSrw1D_subseq_at N t d₀
    dsimp [g']
    rw [tsum_mul_left, Summable.tsum_sub (hst1.add hst2) (hst0.mul_left 2),
      Summable.tsum_add hst1 hst2, tsum_mul_left]
    obtain ⟨hs_plus, hs_minus⟩ := torusKernel_shift_one N t x₀ y
    dsimp [d₀]; rw [hs_plus, hs_minus]; rfl
  rwa [hsum_t] at hd_raw

private noncomputable def torusFlowMass (N : ℕ) [NeZero N] (ν : Measure (ZMod N))
    (s : ℝ) (y : ZMod N) : ℝ :=
  ∑ x : ZMod N, ν.real {x} * torusKernel N s x y

private lemma torusSrwFlow_real_singleton_eq_torusFlowMass (N : ℕ) [NeZero N]
    (ν : Measure (ZMod N)) {s : ℝ} (hs : 0 ≤ s) (y : ZMod N) :
    (torusSrwFlow N s ν).real {y} = torusFlowMass N ν s y := by
  rw [torusSrwFlow_real_singleton, torusFlowMass]
  refine Finset.sum_congr rfl fun x _ ↦ by
    rw [torusSrwPointLaw_real_singleton_eq_torusKernel N hs x y]

private lemma hasDerivAt_torusFlowMass (N : ℕ) [NeZero N] (ν : Measure (ZMod N))
    (t : ℝ) (y : ZMod N) :
    HasDerivAt (fun s ↦ torusFlowMass N ν s y)
      ((1 / 2 : ℝ) * (torusFlowMass N ν t (y + 1) + torusFlowMass N ν t (y - 1) -
        2 * torusFlowMass N ν t y)) t := by
  have hd : HasDerivAt (fun s ↦ ∑ x : ZMod N, ν.real {x} * torusKernel N s x y)
      (∑ x : ZMod N, ν.real {x} * ((1 / 2 : ℝ) *
        (torusKernel N t x (y + 1) + torusKernel N t x (y - 1) - 2 * torusKernel N t x y))) t := by
    convert HasDerivAt.sum
      (fun x _ ↦ (hasDerivAt_torusKernel N x y t).const_mul (ν.real {x})) using 1
    ext s; simp [Finset.sum_apply]
  convert hd using 1
  · rfl
  · unfold torusFlowMass
    rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring

/-- Kolmogorov forward ODE for the discrete torus simple random walk flow at time `t > 0`. -/
theorem hasDerivAt_torusSrwFlow_real_singleton (N : ℕ) [NeZero N] (ν : Measure (ZMod N))
    {t : ℝ} (ht : 0 < t) (y : ZMod N) :
    HasDerivAt (fun s ↦ (torusSrwFlow N s ν).real {y})
      ((1 / 2 : ℝ) * ((torusSrwFlow N t ν).real {y + 1} + (torusSrwFlow N t ν).real {y - 1} -
        2 * (torusSrwFlow N t ν).real {y})) t := by
  have hev : (fun s ↦ (torusSrwFlow N s ν).real {y}) =ᶠ[𝓝 t] fun s ↦ torusFlowMass N ν s y := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact torusSrwFlow_real_singleton_eq_torusFlowMass N ν (le_of_lt hs) y
  rw [Filter.EventuallyEq.hasDerivAt_iff hev,
    torusSrwFlow_real_singleton_eq_torusFlowMass N ν ht.le (y + 1),
    torusSrwFlow_real_singleton_eq_torusFlowMass N ν ht.le (y - 1),
    torusSrwFlow_real_singleton_eq_torusFlowMass N ν ht.le y]
  exact hasDerivAt_torusFlowMass N ν t y

/-- Entropy dissipation identity along the discrete torus random walk flow (`main.tex` line 248):
`d/dt H(ν_t | μ) = -(1 / 2) I(ν_t | μ)` for all `0 < t`. -/
theorem hasDerivAt_toReal_klDiv_torusSrwFlow (N : ℕ) [NeZero N] (ν : Measure (ZMod N))
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 < t) :
    HasDerivAt
      (fun s ↦ (InformationTheory.klDiv (torusSrwFlow N s ν) (torusUniformMeasure N)).toReal)
      (-(1 / 2 : ℝ) * torusFisherInfo N (torusSrwFlow N t ν)) t := by
  have hcongr : (fun s ↦ (InformationTheory.klDiv (torusSrwFlow N s ν)
      (torusUniformMeasure N)).toReal) =ᶠ[𝓝 t]
      fun s ↦ ∑ y : ZMod N, (torusSrwFlow N s ν).real {y} *
        (Real.log ((torusSrwFlow N s ν).real {y}) + Real.log N) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have : IsProbabilityMeasure (torusSrwFlow N s ν) :=
      isProbabilityMeasure_torusSrwFlow N (le_of_lt hs) ν
    exact toReal_klDiv_torusUniformMeasure N (torusSrwFlow N s ν)
  rw [Filter.EventuallyEq.hasDerivAt_iff hcongr]
  have hd_term : ∀ y ∈ (Finset.univ : Finset (ZMod N)),
      HasDerivAt (fun s ↦ (torusSrwFlow N s ν).real {y} *
          (Real.log ((torusSrwFlow N s ν).real {y}) + Real.log N))
        (((1 / 2 : ℝ) * ((torusSrwFlow N t ν).real {y + 1} + (torusSrwFlow N t ν).real {y - 1} -
          2 * (torusSrwFlow N t ν).real {y})) *
          (Real.log ((torusSrwFlow N t ν).real {y}) + Real.log N + 1)) t := fun y _ ↦ by
    have hfy := hasDerivAt_torusSrwFlow_real_singleton N ν ht y
    have hpos := torusSrwFlow_real_singleton_pos N ht ν y
    have hlog : HasDerivAt (fun s ↦ Real.log ((torusSrwFlow N s ν).real {y}) + Real.log N)
        (((torusSrwFlow N t ν).real {y})⁻¹ *
          ((1 / 2 : ℝ) * ((torusSrwFlow N t ν).real {y + 1} + (torusSrwFlow N t ν).real {y - 1} -
            2 * (torusSrwFlow N t ν).real {y}))) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_log hpos.ne').comp t hfy).add_const (Real.log N)
    convert hfy.mul hlog using 1
    have hfy0 : (torusSrwFlow N t ν).real {y} ≠ 0 := hpos.ne'
    field_simp [hfy0]
  have hsum_deriv : HasDerivAt
      (fun s ↦ ∑ y : ZMod N, (torusSrwFlow N s ν).real {y} *
        (Real.log ((torusSrwFlow N s ν).real {y}) + Real.log N))
      (∑ y : ZMod N,
        ((1 / 2 : ℝ) * ((torusSrwFlow N t ν).real {y + 1} + (torusSrwFlow N t ν).real {y - 1} -
          2 * (torusSrwFlow N t ν).real {y})) *
          (Real.log ((torusSrwFlow N t ν).real {y}) + Real.log N + 1)) t := by
    convert HasDerivAt.sum hd_term using 1; ext s; simp [Finset.sum_apply]
  convert hsum_deriv using 1
  set p : ZMod N → ℝ := fun y ↦ (torusSrwFlow N t ν).real {y}
  have hshift_p : ∑ y : ZMod N, p (y - 1) = ∑ y : ZMod N, p y :=
    Equiv.sum_comp (Equiv.subRight (1 : ZMod N)) p
  have hshift_n : ∑ y : ZMod N, p (y + 1) = ∑ y : ZMod N, p y :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod N)) p
  have hlap_zero : ∑ y : ZMod N, (p (y + 1) + p (y - 1) - 2 * p y) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hshift_p, hshift_n]
    ring
  have hshift_term : ∑ y : ZMod N, (p (y - 1) - p y) * Real.log (p y) =
      ∑ y : ZMod N, (p y - p (y + 1)) * Real.log (p (y + 1)) := by
    rw [← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
      (fun y ↦ (p (y - 1) - p y) * Real.log (p y))]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [torusFisherInfo_def]
  change -(1 / 2 : ℝ) * ∑ y : ZMod N, (Real.log (p (y + 1)) - Real.log (p y)) * (p (y + 1) - p y) =
    ∑ y : ZMod N, ((1 / 2 : ℝ) * (p (y + 1) + p (y - 1) - 2 * p y)) *
      (Real.log (p y) + Real.log N + 1)
  have hconst_part : ∑ y : ZMod N,
      ((1 / 2 : ℝ) * (p (y + 1) + p (y - 1) - 2 * p y)) * (Real.log N + 1) = 0 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hlap_zero, mul_zero, zero_mul]
  have hsplit : ∑ y : ZMod N,
      ((1 / 2 : ℝ) * (p (y + 1) + p (y - 1) - 2 * p y)) *
        (Real.log (p y) + Real.log N + 1) =
      (1 / 2 : ℝ) * (∑ y : ZMod N, (p (y + 1) - p y) * Real.log (p y) +
        ∑ y : ZMod N, (p (y - 1) - p y) * Real.log (p y)) := by
    have hlin : ∀ y : ZMod N,
        ((1 / 2 : ℝ) * (p (y + 1) + p (y - 1) - 2 * p y)) *
            (Real.log (p y) + Real.log N + 1) =
          (1 / 2 : ℝ) * ((p (y + 1) - p y) * Real.log (p y) +
            (p (y - 1) - p y) * Real.log (p y)) +
          ((1 / 2 : ℝ) * (p (y + 1) + p (y - 1) - 2 * p y)) * (Real.log N + 1) := fun y ↦ by ring
    simp_rw [hlin]
    rw [Finset.sum_add_distrib, hconst_part, add_zero, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hsplit, hshift_term, ← Finset.sum_add_distrib,
    show -(1 / 2 : ℝ) = (1 / 2 : ℝ) * (-1) by ring, mul_assoc, Finset.mul_sum]
  refine congrArg ((1 / 2 : ℝ) * ·) (Finset.sum_congr rfl fun y _ ↦ by ring)

private noncomputable def symmLogGrad (a b : ℝ) : ℝ :=
  (a - b) * (Real.log a - Real.log b)

private lemma log_ge_one_sub_inv {r : ℝ} (hr : 0 < r) : 1 - 1 / r ≤ Real.log r := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [Real.log_inv] at h; rw [one_div]; linarith

private lemma joint_convex_symmLogGrad {u v u₀ v₀ : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hu₀ : 0 < u₀) (hv₀ : 0 < v₀) :
    symmLogGrad u₀ v₀ +
        (Real.log u₀ - Real.log v₀ + 1 - v₀ / u₀) * (u - u₀) +
        (Real.log v₀ - Real.log u₀ + 1 - u₀ / v₀) * (v - v₀) ≤
      symmLogGrad u v := by
  have h1 := mul_le_mul_of_nonneg_left
    (log_ge_one_sub_inv (show 0 < (u * v₀) / (u₀ * v) by positivity)) hu.le
  have h2 := mul_le_mul_of_nonneg_left
    (log_ge_one_sub_inv (show 0 < (v * u₀) / (v₀ * u) by positivity)) hv.le
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hu.ne' hv₀.ne',
    Real.log_mul hu₀.ne' hv.ne',
    show u * (1 - 1 / ((u * v₀) / (u₀ * v))) = u - v * (u₀ / v₀) by
      field_simp [hu.ne', hv.ne', hu₀.ne', hv₀.ne']] at h1
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul hv.ne' hu₀.ne',
    Real.log_mul hv₀.ne' hu.ne',
    show v * (1 - 1 / ((v * u₀) / (v₀ * u))) = v - u * (v₀ / u₀) by
      field_simp [hu.ne', hv.ne', hu₀.ne', hv₀.ne']] at h2
  have hlog : (u - v) * (Real.log u - Real.log v) -
      ((u₀ - v₀) * (Real.log u₀ - Real.log v₀) + (Real.log u₀ - Real.log v₀) * (u - u₀) +
        (Real.log v₀ - Real.log u₀) * (v - v₀)) =
      u * (Real.log u + Real.log v₀ - (Real.log u₀ + Real.log v)) +
      v * (Real.log v + Real.log u₀ - (Real.log v₀ + Real.log u)) := by ring
  have hrat : (1 - v₀ / u₀) * (u - u₀) + (1 - u₀ / v₀) * (v - v₀) =
      (u - v * (u₀ / v₀)) + (v - u * (v₀ / u₀)) := by
    field_simp [hu.ne', hv.ne', hu₀.ne', hv₀.ne']; ring
  simp only [symmLogGrad]; linarith

private lemma jensen_symmLogGrad {ι : Type*} [Fintype ι] (p u v : ι → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hsum : ∑ z, p z = 1)
    (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z) :
    symmLogGrad (∑ z, p z * u z) (∑ z, p z * v z) ≤
      ∑ z, p z * symmLogGrad (u z) (v z) := by
  have hex : ∃ z₀ ∈ (Finset.univ : Finset ι), 0 < p z₀ := by
    by_contra! hall; linarith [Finset.sum_nonpos hall]
  obtain ⟨z₀, _, hz₀⟩ := hex
  set u₀ := ∑ z, p z * u z; set v₀ := ∑ z, p z * v z
  have hu₀ : 0 < u₀ := Finset.sum_pos' (fun z _ ↦ mul_nonneg (hp z) (hu z).le)
    ⟨z₀, Finset.mem_univ z₀, mul_pos hz₀ (hu z₀)⟩
  have hv₀ : 0 < v₀ := Finset.sum_pos' (fun z _ ↦ mul_nonneg (hp z) (hv z).le)
    ⟨z₀, Finset.mem_univ z₀, mul_pos hz₀ (hv z₀)⟩
  have hsum_le := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (joint_convex_symmLogGrad (hu z) (hv z) hu₀ hv₀) (hp z)
  have hlin_u : ∑ z, p z * (u z - u₀) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, u₀, sub_self]
  have hlin_v : ∑ z, p z * (v z - v₀) = 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, v₀, sub_self]
  have hlhs : ∑ z, p z * (symmLogGrad u₀ v₀ +
      (Real.log u₀ - Real.log v₀ + 1 - v₀ / u₀) * (u z - u₀) +
      (Real.log v₀ - Real.log u₀ + 1 - u₀ / v₀) * (v z - v₀)) = symmLogGrad u₀ v₀ := by
    have hterm : ∀ z, p z * (symmLogGrad u₀ v₀ +
        (Real.log u₀ - Real.log v₀ + 1 - v₀ / u₀) * (u z - u₀) +
        (Real.log v₀ - Real.log u₀ + 1 - u₀ / v₀) * (v z - v₀)) =
        p z * symmLogGrad u₀ v₀ +
        (Real.log u₀ - Real.log v₀ + 1 - v₀ / u₀) * (p z * (u z - u₀)) +
        (Real.log v₀ - Real.log u₀ + 1 - u₀ / v₀) * (p z * (v z - v₀)) := fun z ↦ by ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hsum, one_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, hlin_u, hlin_v]
    ring
  linarith

/-- Monotonicity of discrete Fisher information along the discrete torus random walk flow
(`main.tex` line 274): `I(ν_t | μ) ≤ I(ν | μ)` for all `0 ≤ t`. -/
theorem torusFisherInfo_torusSrwFlow_le (N : ℕ) [NeZero N] (ν : Measure (ZMod N))
    (hν : ∀ x : ZMod N, 0 < ν.real {x}) {t : ℝ} (ht : 0 ≤ t) :
    torusFisherInfo N (torusSrwFlow N t ν) ≤ torusFisherInfo N ν := by
  let K : ZMod N → ZMod N → ℝ := fun x y ↦ (torusSrwPointLaw N t x).real {y}
  have hshift_y : ∀ y : ZMod N,
      (torusSrwFlow N t ν).real {y + 1} = ∑ x : ZMod N, K x y * ν.real {x + 1} := fun y ↦ by
    rw [torusSrwFlow_real_singleton, ← Equiv.sum_comp (Equiv.addRight (1 : ZMod N))
      (fun x ↦ ν.real {x} * (torusSrwPointLaw N t x).real {y + 1})]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    simp only [Equiv.coe_addRight, torusSrwPointLaw_real_singleton_add_right]; dsimp [K]; ring
  have hbase_y : ∀ y : ZMod N,
      (torusSrwFlow N t ν).real {y} = ∑ x : ZMod N, K x y * ν.real {x} := fun y ↦ by
    rw [torusSrwFlow_real_singleton]; refine Finset.sum_congr rfl fun x _ ↦ by dsimp [K]; ring
  have hsum_K_right : ∀ x : ZMod N, ∑ y : ZMod N, K x y = 1 := fun x ↦ by
    have : IsProbabilityMeasure (torusSrwPointLaw N t x) :=
      isProbabilityMeasure_torusSrwPointLaw N ht x
    exact sum_zmod_real_singleton_eq_one N (torusSrwPointLaw N t x)
  rw [torusFisherInfo_def, torusFisherInfo_def]
  have hsum_y : ∑ y : ZMod N,
      (Real.log ((torusSrwFlow N t ν).real {y + 1}) - Real.log ((torusSrwFlow N t ν).real {y})) *
        ((torusSrwFlow N t ν).real {y + 1} - (torusSrwFlow N t ν).real {y}) ≤
      ∑ y : ZMod N, ∑ x : ZMod N, K x y * symmLogGrad (ν.real {x + 1}) (ν.real {x}) := by
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hj := jensen_symmLogGrad (fun x ↦ K x y) (fun x ↦ ν.real {x + 1}) (fun x ↦ ν.real {x})
      (fun _ ↦ measureReal_nonneg) (sum_torusSrwPointLaw_real_left N ht y)
      (fun x ↦ hν (x + 1)) (fun x ↦ hν x)
    rw [← hshift_y y, ← hbase_y y] at hj
    refine le_trans ?_ hj; simp only [symmLogGrad]; ring_nf; rfl
  refine hsum_y.trans_eq ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.sum_mul, hsum_K_right x, one_mul]; simp only [symmLogGrad]; ring

private lemma continuousOn_sum_torus {ι : Type*} (u : Finset ι) {f : ι → ℝ → ℝ} {s : Set ℝ}
    (hf : ∀ i ∈ u, ContinuousOn (f i) s) : ContinuousOn (fun x ↦ ∑ i ∈ u, f i x) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using continuousOn_const
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i u)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Integrated transport-fisher interpolation bound along the discrete torus random walk flow
(`main.tex` line 275): `H(ν | μ) ≤ W_c(ν, μ)^2 / (2t) + t I(ν | μ)` for all `0 < t`. -/
theorem toReal_klDiv_le_transport_add_fisherInfo (N : ℕ) [NeZero N] (ν : Measure (ZMod N))
    [IsProbabilityMeasure ν] (hν : ∀ x : ZMod N, 0 < ν.real {x}) {t : ℝ} (ht : 0 < t) :
    (InformationTheory.klDiv ν (torusUniformMeasure N)).toReal ≤
      torusTransportCostSq N ν (torusUniformMeasure N) / (2 * t) +
        t * torusFisherInfo N ν := by
  have hcont_mass : ∀ y : ZMod N, Continuous (fun s ↦ torusFlowMass N ν s y) :=
    fun y ↦ continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_torusFlowMass N ν s y).continuousAt
  have hpos_mass : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ y : ZMod N, 0 < torusFlowMass N ν s y := by
    intro s hs y; rw [← torusSrwFlow_real_singleton_eq_torusFlowMass N ν hs.1 y]
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [torusSrwFlow_zero]; exact hν y
    · exact torusSrwFlow_real_singleton_pos N hs_pos ν y
  have hcont_log : ∀ y : ZMod N, ContinuousOn (fun s ↦ Real.log (torusFlowMass N ν s y))
      (Set.Icc 0 t) := fun y s hs ↦
    ContinuousWithinAt.comp (g := Real.log)
      (Real.continuousAt_log (hpos_mass s hs y).ne').continuousWithinAt
      (hcont_mass y).continuousWithinAt (Set.mapsTo_univ _ _)
  have hcont_H : ContinuousOn
      (fun s ↦ (InformationTheory.klDiv (torusSrwFlow N s ν) (torusUniformMeasure N)).toReal)
      (Set.Icc 0 t) := by
    refine ContinuousOn.congr (f := fun s ↦ ∑ y : ZMod N, torusFlowMass N ν s y *
        (Real.log (torusFlowMass N ν s y) + Real.log N))
      (continuousOn_sum_torus Finset.univ fun y _ ↦
        (hcont_mass y).continuousOn.mul ((hcont_log y).add continuousOn_const))
      fun s hs ↦ ?_
    have : IsProbabilityMeasure (torusSrwFlow N s ν) :=
      isProbabilityMeasure_torusSrwFlow N hs.1 ν
    rw [toReal_klDiv_torusUniformMeasure]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [torusSrwFlow_real_singleton_eq_torusFlowMass N ν hs.1 y]
  have hcont_I : ContinuousOn
      (fun s ↦ -(1 / 2 : ℝ) * torusFisherInfo N (torusSrwFlow N s ν)) (Set.Icc 0 t) := by
    refine ContinuousOn.congr (f := fun s ↦ -(1 / 2 : ℝ) * ∑ x : ZMod N,
        (Real.log (torusFlowMass N ν s (x + 1)) - Real.log (torusFlowMass N ν s x)) *
          (torusFlowMass N ν s (x + 1) - torusFlowMass N ν s x))
      (continuousOn_const.mul (continuousOn_sum_torus Finset.univ fun x _ ↦
        ((hcont_log (x + 1)).sub (hcont_log x)).mul
          ((hcont_mass (x + 1)).continuousOn.sub (hcont_mass x).continuousOn)))
      fun s hs ↦ ?_
    rw [torusFisherInfo_def]; congr 1; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [torusSrwFlow_real_singleton_eq_torusFlowMass N ν hs.1 (x + 1),
      torusSrwFlow_real_singleton_eq_torusFlowMass N ν hs.1 x]
  have hint : IntervalIntegrable
      (fun s ↦ -(1 / 2 : ℝ) * torusFisherInfo N (torusSrwFlow N s ν)) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le]
    exact (hcont_I.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le hcont_H
    (fun s hs ↦ hasDerivAt_toReal_klDiv_torusSrwFlow N ν hs.1) hint
  rw [torusSrwFlow_zero] at hftc
  have hconst_int : ∫ _s in (0 : ℝ)..t, (-(1 / 2 : ℝ) * torusFisherInfo N ν) =
      -(t / 2) * torusFisherInfo N ν := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  have hmono : ∫ _s in (0 : ℝ)..t, (-(1 / 2 : ℝ) * torusFisherInfo N ν) ≤
      ∫ s in (0 : ℝ)..t, -(1 / 2 : ℝ) * torusFisherInfo N (torusSrwFlow N s ν) :=
    intervalIntegral.integral_mono_on ht.le intervalIntegrable_const hint fun s hs ↦ by
      linarith [torusFisherInfo_torusSrwFlow_le N ν hν hs.1]
  have hI_nn : 0 ≤ torusFisherInfo N ν := torusFisherInfo_nonneg N ν hν
  have hint_le : ∫ s in (0 : ℝ)..t, -(1 / 2 : ℝ) * torusFisherInfo N (torusSrwFlow N s ν) ≥
      -(t * torusFisherInfo N ν) := by nlinarith
  linarith [toReal_klDiv_torusSrwFlow_le N ht ν]

/-! ### Part 5: Discrete Torus HWI Inequality & Witness -/

/-- Theorem 4.1 (`main.tex` lines 257–260): for the uniform probability
measure `μ` on `ℤ / Nℤ` (`ZMod N`, `[NeZero N]`) and any strictly positive probability measure `ν`
on `ZMod N`,
`H(ν | μ) ≤ √2 W_c(ν, μ) √I(ν | μ)`. -/
theorem discrete_torus_hwi_inequality (N : ℕ) [NeZero N] (ν : Measure (ZMod N))
    [IsProbabilityMeasure ν] (hν : ∀ x : ZMod N, 0 < ν.real {x}) :
    (InformationTheory.klDiv ν (torusUniformMeasure N)).toReal ≤
      Real.sqrt 2 * torusWc N ν (torusUniformMeasure N) * Real.sqrt (torusFisherInfo N ν) := by
  set W := torusWc N ν (torusUniformMeasure N); set I := torusFisherInfo N ν
  have hW_nn : 0 ≤ W := torusWc_nonneg N ν (torusUniformMeasure N)
  have hI_nn : 0 ≤ I := torusFisherInfo_nonneg N ν hν
  rcases eq_or_lt_of_le hI_nn with hI0 | hI_pos
  · have hEq : ν = torusUniformMeasure N := (torusFisherInfo_eq_zero_iff N ν hν).mp hI0.symm
    subst hEq; rw [InformationTheory.klDiv_self, ENNReal.toReal_zero]; positivity
  · rcases eq_or_lt_of_le hW_nn with hW0 | hW_pos
    · have hWsq0 : torusTransportCostSq N ν (torusUniformMeasure N) = 0 := by
        rw [← torusWc_sq]; change W ^ 2 = 0; rw [← hW0]; ring
      have hEq : ν = torusUniformMeasure N :=
        (torusTransportCostSq_eq_zero_iff N ν (torusUniformMeasure N)).mp hWsq0
      subst hEq; rw [InformationTheory.klDiv_self, ENNReal.toReal_zero]; positivity
    · let t : ℝ := W / (Real.sqrt 2 * Real.sqrt I)
      have ht_pos : 0 < t := div_pos hW_pos
        (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_pos.mpr hI_pos))
      have hbound := toReal_klDiv_le_transport_add_fisherInfo N ν hν ht_pos
      rw [← torusWc_sq] at hbound
      change (InformationTheory.klDiv ν (torusUniformMeasure N)).toReal ≤
        W ^ 2 / (2 * t) + t * I at hbound
      have hopt : W ^ 2 / (2 * t) + t * I = Real.sqrt 2 * W * Real.sqrt I := by
        dsimp [t]
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        have hsI : Real.sqrt I ^ 2 = I := Real.sq_sqrt hI_pos.le
        have hs2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hsI_ne : Real.sqrt I ≠ 0 := (Real.sqrt_pos.mpr hI_pos).ne'
        have hW_ne : W ≠ 0 := hW_pos.ne'
        calc
          W ^ 2 / (2 * (W / (Real.sqrt 2 * Real.sqrt I))) + W / (Real.sqrt 2 * Real.sqrt I) * I
            = (W * Real.sqrt 2 * Real.sqrt I) / 2 +
                (W * Real.sqrt I ^ 2) / (Real.sqrt 2 * Real.sqrt I) := by
              rw [hsI]; field_simp [hs2_ne, hsI_ne, hW_ne]
          _ = (W * Real.sqrt 2 * Real.sqrt I) / 2 +
                (W * Real.sqrt 2 ^ 2 * Real.sqrt I) / (2 * Real.sqrt 2) := by
              rw [hs2]; field_simp [hs2_ne, hsI_ne]
          _ = Real.sqrt 2 * W * Real.sqrt I := by field_simp [hs2_ne]; ring
      linarith

private lemma klDiv_torusUniformMeasure_ne_top (N : ℕ) [NeZero N] (ν : Measure (ZMod N))
    [IsProbabilityMeasure ν] :
    InformationTheory.klDiv ν (torusUniformMeasure N) ≠ ⊤ := by
  refine InformationTheory.klDiv_ne_top_iff.mpr ⟨?_, Integrable.of_finite⟩
  refine Measure.AbsolutelyContinuous.mk fun s _ hμs ↦ ?_
  have hsub : ∀ x ∈ s, False := fun x hx ↦ by
    have hpos_x : 0 < (torusUniformMeasure N).real {x} := by
      rw [torusUniformMeasure_real_singleton]
      exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
    have h0 : (torusUniformMeasure N) {x} = 0 :=
      nonpos_iff_eq_zero.mp (hμs ▸ measure_mono (Set.singleton_subset_iff.mpr hx))
    simp [Measure.real, h0] at hpos_x
  simp [Set.eq_empty_iff_forall_notMem.mpr hsub]

/-- Monotonicity of extended-nonnegative discrete Fisher information along the discrete torus
random walk flow for all `0 ≤ t` without a full-support assumption. -/
theorem torusFisherInfoENNReal_torusSrwFlow_le (N : ℕ) [NeZero N] (ν : Measure (ZMod N))
    [IsProbabilityMeasure ν] {t : ℝ} (ht : 0 ≤ t) :
    torusFisherInfoENNReal N (torusSrwFlow N t ν) ≤ torusFisherInfoENNReal N ν := by
  by_cases hν : ∀ x : ZMod N, 0 < ν.real {x}
  · have hνt : ∀ x : ZMod N, 0 < (torusSrwFlow N t ν).real {x} := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simpa [torusSrwFlow_zero] using hν
      · exact fun x ↦ torusSrwFlow_real_singleton_pos N ht_pos ν x
    rw [torusFisherInfoENNReal_of_pos N _ hνt, torusFisherInfoENNReal_of_pos N _ hν]
    exact ENNReal.ofReal_le_ofReal (torusFisherInfo_torusSrwFlow_le N ν hν ht)
  · rw [(torusFisherInfoENNReal_eq_top_iff N ν).mpr (not_forall.mp hν)]
    exact le_top

/-- **Theorem 4.1 (`ℝ≥0∞` form, `main.tex` lines 257–260)**:
for the uniform probability measure `μ` on `ℤ / Nℤ` (`ZMod N`, `[NeZero N]`) and every
probability measure `ν` on `ZMod N` (without any full-support positivity hypothesis),
`H(ν | μ) ≤ √2 W_c(ν, μ) I(ν | μ)^(1/2)`. -/
theorem discrete_torus_hwi_inequality_ennreal (N : ℕ) [NeZero N] (ν : Measure (ZMod N))
    [IsProbabilityMeasure ν] :
    InformationTheory.klDiv ν (torusUniformMeasure N) ≤
      ENNReal.ofReal (Real.sqrt 2 * torusWc N ν (torusUniformMeasure N)) *
        (torusFisherInfoENNReal N ν) ^ (1 / 2 : ℝ) := by
  by_cases hν : ∀ x : ZMod N, 0 < ν.real {x}
  · have hI0 : 0 ≤ torusFisherInfo N ν := torusFisherInfo_nonneg N ν hν
    have hrhs_eq : ENNReal.ofReal (Real.sqrt 2 * torusWc N ν (torusUniformMeasure N)) *
          (torusFisherInfoENNReal N ν) ^ (1 / 2 : ℝ) =
        ENNReal.ofReal (Real.sqrt 2 * torusWc N ν (torusUniformMeasure N) *
          Real.sqrt (torusFisherInfo N ν)) := by
      rw [torusFisherInfoENNReal_of_pos N _ hν,
        ENNReal.ofReal_rpow_of_nonneg hI0 (by norm_num), ← Real.sqrt_eq_rpow,
        ← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (torusWc_nonneg N ν _))]
    rw [← ENNReal.ofReal_toReal (klDiv_torusUniformMeasure_ne_top N ν), hrhs_eq]
    exact ENNReal.ofReal_le_ofReal (discrete_torus_hwi_inequality N ν hν)
  · have htop : torusFisherInfoENNReal N ν = ⊤ :=
      (torusFisherInfoENNReal_eq_top_iff N ν).mpr (not_forall.mp hν)
    obtain ⟨x₀, hx₀⟩ := not_forall.mp hν
    have hν_ne : ν ≠ torusUniformMeasure N := by
      intro heq
      have hpos_x : 0 < (torusUniformMeasure N).real {x₀} := by
        rw [torusUniformMeasure_real_singleton]
        exact inv_pos.mpr (Nat.cast_pos.mpr (NeZero.pos N))
      exact hx₀ (heq ▸ hpos_x)
    have hWsq_pos : 0 < torusTransportCostSq N ν (torusUniformMeasure N) :=
      lt_of_le_of_ne (torusTransportCostSq_nonneg N ν (torusUniformMeasure N)) fun h0 ↦
        hν_ne ((torusTransportCostSq_eq_zero_iff N ν (torusUniformMeasure N)).mp h0.symm)
    have hW_pos : 0 < torusWc N ν (torusUniformMeasure N) := by
      rw [torusWc_def]
      exact Real.sqrt_pos.mpr hWsq_pos
    have hcoeff_pos : ENNReal.ofReal (Real.sqrt 2 * torusWc N ν (torusUniformMeasure N)) ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.2 (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hW_pos)
    rw [htop, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top hcoeff_pos]
    exact le_top

/-- Intended-domain non-vacuity witness on `ZMod 4`: the non-uniform strictly positive
probability measure `ν` with `ν {0} = 1/2` and `ν {1} = ν {2} = ν {3} = 1/6` satisfies all
hypotheses of `discrete_torus_hwi_inequality`, has strictly positive transport cost and Fisher
information, and satisfies the discrete torus HWI inequality. -/
theorem nonvacuity_discrete_torus_hwi :
    let w : ZMod 4 → ℝ := fun x ↦ if x = 0 then 1 / 2 else 1 / 6
    let ν : Measure (ZMod 4) := Measure.count.withDensity fun x ↦ ENNReal.ofReal (w x)
    IsProbabilityMeasure ν ∧
      (∀ x : ZMod 4, 0 < ν.real {x}) ∧
      ν ≠ torusUniformMeasure 4 ∧
      0 < torusWc 4 ν (torusUniformMeasure 4) ∧
      0 < torusFisherInfo 4 ν ∧
      (InformationTheory.klDiv ν (torusUniformMeasure 4)).toReal ≤
        Real.sqrt 2 * torusWc 4 ν (torusUniformMeasure 4) * Real.sqrt (torusFisherInfo 4 ν) := by
  dsimp only
  let w : ZMod 4 → ℝ := fun x ↦ if x = 0 then 1 / 2 else 1 / 6
  let ν : Measure (ZMod 4) := Measure.count.withDensity fun x ↦ ENNReal.ofReal (w x)
  have hw_pos : ∀ x : ZMod 4, 0 < w x := by intro x; dsimp [w]; split_ifs <;> norm_num
  have hν_sing : ∀ x : ZMod 4, ν {x} = ENNReal.ofReal (w x) := fun x ↦ by
    dsimp [ν]; rw [withDensity_apply _ (measurableSet_singleton x), lintegral_singleton,
      Measure.count_singleton, mul_one]
  have hν_real : ∀ x : ZMod 4, ν.real {x} = w x := fun x ↦ by
    rw [Measure.real, hν_sing x, ENNReal.toReal_ofReal (hw_pos x).le]
  have hsum : ∑ x : ZMod 4, w x = 1 := by
    rw [← Equiv.sum_comp (ZMod.finEquiv 4).toEquiv, Fin.sum_univ_four]
    have h1 : (ZMod.finEquiv 4) 1 ≠ 0 := by decide
    dsimp [w]; simp only [h1, ↓reduceIte]; norm_num
  have hprob : IsProbabilityMeasure ν := ⟨by
    rw [← Finset.coe_univ, ← sum_measure_singleton (s := Finset.univ)]
    simp_rw [hν_sing]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ (hw_pos x).le), hsum, ENNReal.ofReal_one]⟩
  have hpos : ∀ x : ZMod 4, 0 < ν.real {x} := fun x ↦ by rw [hν_real]; exact hw_pos x
  have hne : ν ≠ torusUniformMeasure 4 := fun hEq ↦ by
    have h0 := congrArg (fun m : Measure (ZMod 4) ↦ m.real {0}) hEq
    rw [hν_real 0, torusUniformMeasure_real_singleton] at h0; dsimp [w] at h0; norm_num at h0
  have hW_pos : 0 < torusWc 4 ν (torusUniformMeasure 4) := by
    rw [torusWc_def, Real.sqrt_pos]
    refine lt_of_le_of_ne (torusTransportCostSq_nonneg 4 ν (torusUniformMeasure 4)) fun h0 ↦
      hne ((torusTransportCostSq_eq_zero_iff 4 ν (torusUniformMeasure 4)).mp h0.symm)
  have hI_pos : 0 < torusFisherInfo 4 ν :=
    lt_of_le_of_ne (torusFisherInfo_nonneg 4 ν hpos) fun h0 ↦
      hne ((torusFisherInfo_eq_zero_iff 4 ν hpos).mp h0.symm)
  exact ⟨hprob, hpos, hne, hW_pos, hI_pos, discrete_torus_hwi_inequality 4 ν hpos⟩

end Papers.arxiv_2312_01368
