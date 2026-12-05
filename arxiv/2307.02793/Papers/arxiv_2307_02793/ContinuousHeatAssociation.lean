module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioia Carinci, Chiara Franceschini, Davide
   Gabrielli, Cristian Giardinà, Dimitrios Tsagkarogiannis, "Solvable stationary non equilibrium
   states", arXiv:2307.02793 (v2), https://arxiv.org/abs/2307.02793. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_02793.ContinuousHeatMain
public import PaperLib.Statistics.Dependence.OrderStatisticsAssociation

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Density

/-!
# Positive Association for the Continuous Integrable Heat Conduction Model

Proves the continuous case of Theorem 6.1 (`\label{ref}`, Section 6) of `arXiv:2307.02793v2`:
the stationary mixture measure `heatInvariantMeasure N TA TB` on `(0, ∞)^N` is positively
associated in the sense of Esary–Proschan–Walkup (1967), via product-measure association,
stochastic monotonicity, mixture representation, and order-simplex association.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_02793

open MeasureTheory ProbabilityTheory Set Real Filter
open scoped ENNReal Topology

/-! ### Section 1: Product Exponential Measure and Density Representation -/

/-- Product exponential probability measure `∏ x, Exp((m x)⁻¹)` on `Fin N → ℝ`. -/
def prodExponentialMeasure {N : ℕ} (m : Fin N → ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi fun x : Fin N ↦ ProbabilityTheory.expMeasure (m x)⁻¹

/-- Definitional formula for `prodExponentialMeasure`. -/
theorem prodExponentialMeasure_def {N : ℕ} (m : Fin N → ℝ) :
    prodExponentialMeasure m =
      Measure.pi fun x : Fin N ↦ ProbabilityTheory.expMeasure (m x)⁻¹ := by
  rw [prodExponentialMeasure]

/-- `prodExponentialMeasure m` is a probability measure whenever all mean parameters are
positive. -/
theorem isProbabilityMeasure_prodExponentialMeasure {N : ℕ} {m : Fin N → ℝ}
    (hm : ∀ x : Fin N, 0 < m x) : IsProbabilityMeasure (prodExponentialMeasure m) := by
  rw [prodExponentialMeasure_def]
  have : ∀ x : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure (m x)⁻¹) :=
    fun x ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr (hm x))
  infer_instance

/-- `prodExponentialMeasure m` equals Lebesgue measure weighted by `prodExponentialDensity m`. -/
theorem prodExponentialMeasure_eq_withDensity {N : ℕ} {m : Fin N → ℝ}
    (hm : ∀ x : Fin N, 0 < m x) :
    prodExponentialMeasure m =
      volume.withDensity fun z ↦ ENNReal.ofReal (prodExponentialDensity m z) := by
  rw [prodExponentialMeasure_def,
    show (fun x : Fin N ↦ ProbabilityTheory.expMeasure (m x)⁻¹) = fun x ↦
      (volume : Measure ℝ).withDensity (ProbabilityTheory.exponentialPDF (m x)⁻¹) from
      funext fun x ↦ TauCeti.Probability.expMeasure_eq_withDensity _]
  have : ∀ x : Fin N, SigmaFinite
      ((volume : Measure ℝ).withDensity (ProbabilityTheory.exponentialPDF (m x)⁻¹)) := fun x ↦ by
    rw [← TauCeti.Probability.expMeasure_eq_withDensity (m x)⁻¹]
    have : IsProbabilityMeasure (ProbabilityTheory.expMeasure (m x)⁻¹) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr (hm x))
    infer_instance
  have hmeas_pdf (x : Fin N) : Measurable (ProbabilityTheory.exponentialPDF (m x)⁻¹) :=
    (ProbabilityTheory.measurable_exponentialPDFReal (m x)⁻¹).ennreal_ofReal
  rw [TauCeti.pi_withDensity (fun _ : Fin N ↦ (volume : Measure ℝ)) hmeas_pdf]
  change (volume : Measure (Fin N → ℝ)).withDensity _ = _
  congr 1; funext z
  rw [prodExponentialDensity_def,
    ENNReal.ofReal_prod_of_nonneg fun x _ ↦ exponentialDensity_nonneg (hm x) (z x)]
  exact Finset.prod_congr rfl fun x _ ↦ by
    rw [ProbabilityTheory.exponentialPDF, exponentialDensity_def]

private lemma integrable_prodExponentialDensity {N : ℕ} {m : Fin N → ℝ}
    (hm : ∀ x : Fin N, 0 < m x) : Integrable (prodExponentialDensity m) volume := by
  have : IsProbabilityMeasure (prodExponentialMeasure m) :=
    isProbabilityMeasure_prodExponentialMeasure hm
  exact TauCeti.Probability.integrable_of_eq_withDensity (prodExponentialMeasure_eq_withDensity hm)
    ((measurable_prodExponentialDensity_uncurry N).comp
      (measurable_const.prodMk measurable_id)).aemeasurable
    (Filter.Eventually.of_forall (prodExponentialDensity_nonneg hm))

/-- Expectation under `prodExponentialMeasure m` equals the Lebesgue integral weighted by
`prodExponentialDensity m`. -/
theorem integral_prodExponentialMeasure {N : ℕ} {m : Fin N → ℝ}
    (hm : ∀ x : Fin N, 0 < m x) (g : (Fin N → ℝ) → ℝ) :
    ∫ z, g z ∂prodExponentialMeasure m = ∫ z, g z * prodExponentialDensity m z := by
  have hmeas : Measurable (prodExponentialDensity m) :=
    (measurable_prodExponentialDensity_uncurry N).comp (measurable_const.prodMk measurable_id)
  rw [prodExponentialMeasure_eq_withDensity hm, TauCeti.Probability.integral_withDensity_ofReal
    hmeas.aemeasurable (Filter.Eventually.of_forall (prodExponentialDensity_nonneg hm)) g]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
    dsimp only; rw [smul_eq_mul, mul_comm])

/-! ### Section 2: Association of Product Exponential Measures -/

/-- Any inhomogeneous product exponential measure `prodExponentialMeasure m` with positive mean
parameters is positively associated. -/
theorem prodExponentialMeasure_isAssociated {N : ℕ} {m : Fin N → ℝ}
    (hm : ∀ x : Fin N, 0 < m x) :
    ProbabilityTheory.IsAssociated (id : (Fin N → ℝ) → (Fin N → ℝ))
      (prodExponentialMeasure m) := by
  rw [prodExponentialMeasure_def]
  have : ∀ x : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure (m x)⁻¹) :=
    fun x ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr (hm x))
  exact ProbabilityTheory.isAssociated_id_pi fun x ↦ ProbabilityTheory.expMeasure (m x)⁻¹

/-! ### Section 3: Stochastic Monotonicity and Parameter Continuity -/

private lemma memLp_two_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {C : ℝ} (hf : Measurable f) (hbdd : ∀ x, |f x| ≤ C) :
    MemLp f 2 μ :=
  MemLp.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hbdd x)
private lemma integrable_of_abs_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} {C : ℝ} (hf : Measurable f) (hbdd : ∀ x, |f x| ≤ C) :
    Integrable f μ :=
  (memLp_two_of_abs_le hf hbdd).integrable one_le_two
private lemma ae_pi_coord_of_null {N : ℕ} {ν : Measure ℝ} [SigmaFinite ν] {p : ℝ → Prop}
    (hp : ν {t : ℝ | ¬ p t} = 0) :
    ∀ᵐ z ∂(Measure.pi fun _ : Fin N ↦ ν), ∀ x : Fin N, p (z x) := by
  rw [ae_all_iff]; intro x; rw [ae_iff]
  have hset : {z : Fin N → ℝ | ¬ p (z x)} =
      Set.univ.pi (Function.update (fun _ : Fin N ↦ (Set.univ : Set ℝ)) x {t : ℝ | ¬ p t}) := by
    ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
    refine ⟨fun hz i ↦ ?_, fun h ↦ by have hx := h x; rwa [Function.update_self] at hx⟩
    by_cases hix : i = x
    · subst hix; simp only [Function.update_self, Set.mem_ofPred_eq]; exact hz
    · simp only [Function.update_of_ne hix, Set.mem_univ]
  rw [hset, Measure.pi_pi]
  exact Finset.prod_eq_zero (Finset.mem_univ x) (by rw [Function.update_self]; exact hp)
private def expUnitPi (N : ℕ) : Measure (Fin N → ℝ) :=
  Measure.pi fun _ : Fin N ↦ ProbabilityTheory.expMeasure 1
private lemma map_mul_expUnitPi {N : ℕ} {m : Fin N → ℝ} (hm : ∀ x : Fin N, 0 < m x) :
    (expUnitPi N).map (fun z x ↦ m x * z x) = prodExponentialMeasure m := by
  rw [prodExponentialMeasure_def]
  have : ∀ x : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure (m x)⁻¹) :=
    fun x ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure (inv_pos.mpr (hm x))
  have : ∀ _ : Fin N, IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    fun _ ↦ ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have hscale : Measurable (fun (z : Fin N → ℝ) (x : Fin N) ↦ m x * z x) :=
    measurable_pi_iff.mpr fun x ↦ measurable_const.mul (measurable_pi_apply x)
  symm; refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hscale (MeasurableSet.univ_pi hs),
    show (fun (z : Fin N → ℝ) (x : Fin N) ↦ m x * z x) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi fun x : Fin N ↦ (m x * ·) ⁻¹' (s x) by
      ext z; simp only [Set.mem_preimage, Set.mem_univ_pi], expUnitPi, Measure.pi_pi]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  rw [show ProbabilityTheory.expMeasure (m x)⁻¹ (s x) =
      ((ProbabilityTheory.expMeasure 1).map (m x * ·)) (s x) by
      rw [TauCeti.Probability.expMeasure_map_const_mul (hm x), one_div],
    Measure.map_apply (measurable_const_mul (m x)) (hs x)]

/-- Monotone coupling / stochastic domination: for any bounded measurable nondecreasing
observable `g`, the expectation `∫ z, g z ∂prodExponentialMeasure m` is nondecreasing in the
positive mean parameter vector `m`. -/
theorem integral_prodExponentialMeasure_mono {N : ℕ} {m m' : Fin N → ℝ}
    (hm : ∀ x : Fin N, 0 < m x) (hle : m ≤ m')
    {g : (Fin N → ℝ) → ℝ} (hg_mono : Monotone g) (hg_meas : Measurable g)
    {C : ℝ} (hg_bdd : ∀ z, |g z| ≤ C) :
    ∫ z, g z ∂prodExponentialMeasure m ≤ ∫ z, g z ∂prodExponentialMeasure m' := by
  have hm' : ∀ x : Fin N, 0 < m' x := fun x ↦ lt_of_lt_of_le (hm x) (hle x)
  have : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  have : IsProbabilityMeasure (expUnitPi N) := by rw [expUnitPi]; infer_instance
  have hscale (v : Fin N → ℝ) : Measurable (fun (z : Fin N → ℝ) (x : Fin N) ↦ v x * z x) :=
    measurable_pi_iff.mpr fun x ↦ measurable_const.mul (measurable_pi_apply x)
  rw [← map_mul_expUnitPi hm, ← map_mul_expUnitPi hm',
    integral_map (hscale m).aemeasurable hg_meas.aestronglyMeasurable,
    integral_map (hscale m').aemeasurable hg_meas.aestronglyMeasurable]
  refine integral_mono_ae
    (integrable_of_abs_le (hg_meas.comp (hscale m)) fun _ ↦ hg_bdd _)
    (integrable_of_abs_le (hg_meas.comp (hscale m')) fun _ ↦ hg_bdd _) ?_
  have hae : ∀ᵐ z ∂expUnitPi N, ∀ x : Fin N, 0 < z x :=
    ae_pi_coord_of_null (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1))
  filter_upwards [hae] with z hz
  exact hg_mono fun x ↦ mul_le_mul_of_nonneg_right (hle x) (hz x).le

private lemma prodExponentialDensity_le_scale_mul {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA)
    {m : Fin N → ℝ} (hm : ∀ x : Fin N, TA ≤ m x ∧ m x ≤ TB) (z : Fin N → ℝ) :
    prodExponentialDensity m z ≤
      (TB / TA) ^ N * prodExponentialDensity (fun _ : Fin N ↦ TB) z := by
  have hpow : (TB / TA) ^ N * prodExponentialDensity (fun _ : Fin N ↦ TB) z =
      ∏ x : Fin N, (TB / TA) * exponentialDensity TB (z x) := by
    rw [prodExponentialDensity_def, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  rw [hpow, prodExponentialDensity_def]
  refine finset_prod_le_prod_nonneg Finset.univ _ _
    (fun x _ ↦ exponentialDensity_nonneg (lt_of_lt_of_le hTA (hm x).1) (z x)) fun x _ ↦ ?_
  have hmx : 0 < m x := lt_of_lt_of_le hTA (hm x).1
  have hTB : 0 < TB := lt_of_lt_of_le hmx (hm x).2
  by_cases hz : 0 ≤ z x
  · rw [exponentialDensity_of_nonneg (m x) hz, exponentialDensity_of_nonneg TB hz, ← mul_assoc,
      show (TB / TA) * TB⁻¹ = TA⁻¹ by
        rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hTB.ne', one_mul]]
    exact mul_le_mul (inv_anti₀ hTA (hm x).1)
      (Real.exp_le_exp.mpr (neg_le_neg_iff.mpr
        (mul_le_mul_of_nonneg_right (inv_anti₀ hmx (hm x).2) hz)))
      (Real.exp_pos _).le (inv_nonneg.mpr hTA.le)
  · rw [exponentialDensity_of_neg (m x) (not_le.mp hz),
      exponentialDensity_of_neg TB (not_le.mp hz), mul_zero]

private lemma norm_mul_prodExponentialDensity_le {N : ℕ} {TA TB C : ℝ} (hTA : 0 < TA)
    {g : (Fin N → ℝ) → ℝ} (hg_bdd : ∀ z, |g z| ≤ C) {m : Fin N → ℝ}
    (hm : ∀ x : Fin N, TA ≤ m x ∧ m x ≤ TB) (z : Fin N → ℝ) :
    ‖g z * prodExponentialDensity m z‖ ≤
      C * ((TB / TA) ^ N * prodExponentialDensity (fun _ : Fin N ↦ TB) z) := by
  have hnn : 0 ≤ prodExponentialDensity m z :=
    prodExponentialDensity_nonneg (fun x ↦ lt_of_lt_of_le hTA (hm x).1) z
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]
  exact mul_le_mul (hg_bdd z) (prodExponentialDensity_le_scale_mul hTA hm z) hnn
    ((abs_nonneg (g z)).trans (hg_bdd z))

private lemma integrable_expDomBound (N : ℕ) (TA : ℝ) {TB : ℝ} (hTB : 0 < TB) (C : ℝ) :
    Integrable (fun z : Fin N → ℝ ↦
      C * ((TB / TA) ^ N * prodExponentialDensity (fun _ : Fin N ↦ TB) z)) volume :=
  ((integrable_prodExponentialDensity (m := fun _ : Fin N ↦ TB) (fun _ ↦ hTB)).const_mul
    ((TB / TA) ^ N)).const_mul C

/-- Continuity of `m ↦ ∫ z, g z ∂prodExponentialMeasure m` on `[TA, TB]^N` for bounded measurable
`g` and `0 < TA ≤ TB`. -/
theorem continuousOn_integral_prodExponentialMeasure {N : ℕ} {TA TB : ℝ}
    (hTA : 0 < TA) (hAB : TA ≤ TB) {g : (Fin N → ℝ) → ℝ} (hg_meas : Measurable g)
    {C : ℝ} (hg_bdd : ∀ z, |g z| ≤ C) :
    ContinuousOn (fun m : Fin N → ℝ ↦ ∫ z, g z ∂prodExponentialMeasure m)
      (Set.univ.pi fun _ : Fin N ↦ Set.Icc TA TB) :=
  ContinuousOn.congr (MeasureTheory.continuousOn_of_dominated
    (fun _ _ ↦ (hg_meas.mul ((measurable_prodExponentialDensity_uncurry N).comp
      (measurable_const.prodMk measurable_id))).aestronglyMeasurable)
    (fun _ hm ↦ Filter.Eventually.of_forall fun z ↦
      norm_mul_prodExponentialDensity_le hTA hg_bdd (fun x ↦ hm x trivial) z)
    (integrable_expDomBound N TA (lt_of_lt_of_le hTA hAB) C)
    (Filter.Eventually.of_forall fun z ↦ continuousOn_const.mul
      ((continuousOn_prodExponentialDensity_fst hTA z).mono fun _ hm x ↦ (hm x trivial).1)))
    (fun _ hm ↦ integral_prodExponentialMeasure (fun x ↦ lt_of_lt_of_le hTA (hm x trivial).1) g)

/-! ### Section 4: Mixture Representation of Expectations -/

/-- Expectation of a bounded measurable observable under `heatInvariantMeasure N TA TB` equals
the expectation under `orderSimplexUniform N TA TB` of the product exponential expectations. -/
theorem integral_heatInvariantMeasure_eq_orderSimplexUniform {N : ℕ} {TA TB : ℝ}
    (hTA : 0 < TA) (hAB : TA < TB) {g : (Fin N → ℝ) → ℝ} (hg_meas : Measurable g)
    {C : ℝ} (hg_bdd : ∀ z, |g z| ≤ C) :
    ∫ z, g z ∂heatInvariantMeasure N TA TB =
      ∫ m, (∫ z, g z ∂prodExponentialMeasure m) ∂MeasureTheory.orderSimplexUniform N TA TB := by
  rw [heatInvariantMeasure_def, TauCeti.Probability.integral_withDensity_ofReal
    (measurable_heatInvariantDensity N TA TB).aemeasurable
    (Filter.Eventually.of_forall (heatInvariantDensity_nonneg hTA)) g,
    MeasureTheory.integral_orderSimplexUniform]
  have hlhs : (∫ z : Fin N → ℝ, heatInvariantDensity N TA TB z • g z) =
      (volume.real (orderSimplex N TA TB))⁻¹ *
        ∫ z : Fin N → ℝ, ∫ m in orderSimplex N TA TB, g z * prodExponentialDensity m z := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    dsimp only
    rw [smul_eq_mul, heatInvariantDensity_def, mul_assoc, ← integral_mul_const]
    exact congrArg _ (setIntegral_congr_fun (measurableSet_orderSimplex N TA TB) fun _ _ ↦
      mul_comm _ _)
  rw [hlhs]; congr 1
  rw [setIntegral_congr_fun (measurableSet_orderSimplex N TA TB) fun _ hm ↦
    integral_prodExponentialMeasure (fun x ↦ lt_of_lt_of_le hTA ((mem_orderSimplex.mp hm).2 x).1) g]
  have : IsFiniteMeasure ((volume : Measure (Fin N → ℝ)).restrict (orderSimplex N TA TB)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (isCompact_orderSimplex N TA TB).measure_lt_top⟩
  refine MeasureTheory.integral_integral_swap
    (((integrable_expDomBound N TA (hTA.trans hAB) C).mul_prod (integrable_const (1 : ℝ))).mono'
      (((hg_meas.comp measurable_fst).mul
        ((measurable_prodExponentialDensity_uncurry N).comp measurable_swap)).aestronglyMeasurable)
      ?_)
  rw [show (volume : Measure (Fin N → ℝ)).prod (volume.restrict (orderSimplex N TA TB)) =
      ((volume : Measure (Fin N → ℝ)).prod volume).restrict (Set.univ ×ˢ orderSimplex N TA TB) by
    rw [← Measure.prod_restrict, Measure.restrict_univ]]
  refine ae_restrict_of_forall_mem
    (MeasurableSet.univ.prod (measurableSet_orderSimplex N TA TB)) fun p hp ↦ ?_
  change ‖g p.1 * prodExponentialDensity p.2 p.1‖ ≤
    C * ((TB / TA) ^ N * prodExponentialDensity (fun _ : Fin N ↦ TB) p.1) * 1
  rw [mul_one]
  exact norm_mul_prodExponentialDensity_le hTA hg_bdd (fun x ↦ (mem_orderSimplex.mp hp.2).2 x) p.1

/-! ### Section 5: Positive Association and FKG Correlation Inequalities -/

private def clampBox {N : ℕ} (TA TB : ℝ) (m : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ max TA (min TB (m i))
private lemma clampBox_mem {N : ℕ} {TA TB : ℝ} (hAB : TA ≤ TB) (m : Fin N → ℝ) (i : Fin N) :
    TA ≤ clampBox TA TB m i ∧ clampBox TA TB m i ≤ TB :=
  ⟨le_max_left _ _, max_le hAB (min_le_left _ _)⟩
private lemma clampBox_eq_self {N : ℕ} {TA TB : ℝ} {m : Fin N → ℝ}
    (hm : m ∈ orderSimplex N TA TB) : clampBox TA TB m = m := by
  ext i; have hi := (mem_orderSimplex.mp hm).2 i
  simp only [clampBox, min_eq_right hi.2, max_eq_right hi.1]
private def condExpClamped {N : ℕ} (TA TB : ℝ) (g : (Fin N → ℝ) → ℝ) (m : Fin N → ℝ) : ℝ :=
  ∫ z, g z ∂prodExponentialMeasure (clampBox TA TB m)
private lemma continuous_condExpClamped {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA ≤ TB)
    {g : (Fin N → ℝ) → ℝ} (hg_meas : Measurable g) {C : ℝ} (hg_bdd : ∀ z, |g z| ≤ C) :
    Continuous (condExpClamped TA TB g) :=
  (continuousOn_integral_prodExponentialMeasure hTA hAB hg_meas hg_bdd).comp_continuous
    (continuous_pi fun i ↦ continuous_const.max (continuous_const.min (continuous_apply i)))
    fun m i _ ↦ clampBox_mem hAB m i
private lemma abs_condExpClamped_le {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA ≤ TB)
    {g : (Fin N → ℝ) → ℝ} {C : ℝ} (hg_bdd : ∀ z, |g z| ≤ C) (m : Fin N → ℝ) :
    |condExpClamped TA TB g m| ≤ C := by
  have : IsProbabilityMeasure (prodExponentialMeasure (clampBox TA TB m)) :=
    isProbabilityMeasure_prodExponentialMeasure fun i ↦ lt_of_lt_of_le hTA (clampBox_mem hAB m i).1
  have hnorm := norm_integral_le_of_norm_le_const (μ := prodExponentialMeasure (clampBox TA TB m))
    (f := g) (C := C)
    (Filter.Eventually.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact hg_bdd z)
  rwa [Real.norm_eq_abs, probReal_univ, mul_one] at hnorm
private lemma integral_condExpClamped_eq {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB)
    {g : (Fin N → ℝ) → ℝ} (hg_meas : Measurable g) {C : ℝ} (hg_bdd : ∀ z, |g z| ≤ C) :
    ∫ m, condExpClamped TA TB g m ∂MeasureTheory.orderSimplexUniform N TA TB =
      ∫ z, g z ∂heatInvariantMeasure N TA TB := by
  rw [integral_heatInvariantMeasure_eq_orderSimplexUniform hTA hAB hg_meas hg_bdd,
    MeasureTheory.integral_orderSimplexUniform, MeasureTheory.integral_orderSimplexUniform]
  exact congrArg _ (setIntegral_congr_fun (measurableSet_orderSimplex N TA TB) fun m hm ↦ by
    rw [condExpClamped, clampBox_eq_self hm])
private lemma monotone_condExpClamped {N : ℕ} {TA TB C : ℝ} (hTA : 0 < TA) (hAB : TA ≤ TB)
    {g : (Fin N → ℝ) → ℝ} (hg_mono : Monotone g) (hg_meas : Measurable g)
    (hg_bdd : ∀ z, |g z| ≤ C) : Monotone (condExpClamped TA TB g) := fun m₁ _ hle ↦
  integral_prodExponentialMeasure_mono (fun i ↦ lt_of_lt_of_le hTA (clampBox_mem hAB m₁ i).1)
    (fun i ↦ max_le_max_left TA (min_le_min_left TB (hle i))) hg_mono hg_meas hg_bdd

/-- Nonnegative covariance of bounded measurable nondecreasing observables under
`heatInvariantMeasure N TA TB` for `0 < TA < TB`. -/
theorem heatInvariantMeasure_cov_nonneg_of_bdd {N : ℕ} {TA TB : ℝ}
    (hTA : 0 < TA) (hAB : TA < TB) {g h : (Fin N → ℝ) → ℝ}
    (hg_mono : Monotone g) (hh_mono : Monotone h)
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    {Cg Ch : ℝ} (hg_bdd : ∀ z, |g z| ≤ Cg) (hh_bdd : ∀ z, |h z| ≤ Ch) :
    0 ≤ cov[g, h; heatInvariantMeasure N TA TB] := by
  have : IsProbabilityMeasure (heatInvariantMeasure N TA TB) :=
    isProbabilityMeasure_heatInvariantMeasure hTA hAB
  have : IsProbabilityMeasure (MeasureTheory.orderSimplexUniform N TA TB) :=
    MeasureTheory.isProbabilityMeasure_orderSimplexUniform hAB
  have hCg : 0 ≤ Cg := (abs_nonneg (g 0)).trans (hg_bdd 0)
  have hgh_bdd : ∀ z, |g z * h z| ≤ Cg * Ch := fun z ↦ by
    rw [abs_mul]; exact mul_le_mul (hg_bdd z) (hh_bdd z) (abs_nonneg _) hCg
  rw [ProbabilityTheory.covariance_eq_sub
    (memLp_two_of_abs_le hg_meas hg_bdd) (memLp_two_of_abs_le hh_meas hh_bdd), sub_nonneg]
  let tg := condExpClamped TA TB g
  let th := condExpClamped TA TB h
  let tgh := condExpClamped TA TB (fun z ↦ g z * h z)
  have htg_m : Measurable tg := (continuous_condExpClamped hTA hAB.le hg_meas hg_bdd).measurable
  have hth_m : Measurable th := (continuous_condExpClamped hTA hAB.le hh_meas hh_bdd).measurable
  have htgh_m : Measurable tgh :=
    (continuous_condExpClamped hTA hAB.le (hg_meas.mul hh_meas) hgh_bdd).measurable
  have htgth_i : Integrable (fun m ↦ tg m * th m) (MeasureTheory.orderSimplexUniform N TA TB) :=
    integrable_of_abs_le (htg_m.mul hth_m) fun m ↦ by
      rw [abs_mul]
      exact mul_le_mul (abs_condExpClamped_le hTA hAB.le hg_bdd m)
        (abs_condExpClamped_le hTA hAB.le hh_bdd m) (abs_nonneg _) hCg
  have hstep1 (m : Fin N → ℝ) : tg m * th m ≤ tgh m := by
    have hm : ∀ i : Fin N, 0 < clampBox TA TB m i :=
      fun i ↦ lt_of_lt_of_le hTA (clampBox_mem hAB.le m i).1
    have : IsProbabilityMeasure (prodExponentialMeasure (clampBox TA TB m)) :=
      isProbabilityMeasure_prodExponentialMeasure hm
    exact (prodExponentialMeasure_isAssociated hm).integral_mul_ge_mul_integral
      hg_mono hh_mono hg_meas hh_meas (integrable_of_abs_le hg_meas hg_bdd)
      (integrable_of_abs_le hh_meas hh_bdd) (integrable_of_abs_le (hg_meas.mul hh_meas) hgh_bdd)
  calc
    (∫ z, g z ∂heatInvariantMeasure N TA TB) * (∫ z, h z ∂heatInvariantMeasure N TA TB)
        = (∫ m, tg m ∂MeasureTheory.orderSimplexUniform N TA TB) *
            (∫ m, th m ∂MeasureTheory.orderSimplexUniform N TA TB) := by
          rw [integral_condExpClamped_eq hTA hAB hg_meas hg_bdd,
            integral_condExpClamped_eq hTA hAB hh_meas hh_bdd]
    _ ≤ ∫ m, tg m * th m ∂MeasureTheory.orderSimplexUniform N TA TB :=
          (ProbabilityTheory.isAssociated_orderSimplexUniform hAB).integral_mul_ge_mul_integral
            (monotone_condExpClamped hTA hAB.le hg_mono hg_meas hg_bdd)
            (monotone_condExpClamped hTA hAB.le hh_mono hh_meas hh_bdd) htg_m hth_m
            (integrable_of_abs_le htg_m (abs_condExpClamped_le hTA hAB.le hg_bdd))
            (integrable_of_abs_le hth_m (abs_condExpClamped_le hTA hAB.le hh_bdd)) htgth_i
    _ ≤ ∫ m, tgh m ∂MeasureTheory.orderSimplexUniform N TA TB :=
          integral_mono htgth_i
            (integrable_of_abs_le htgh_m (abs_condExpClamped_le hTA hAB.le hgh_bdd)) hstep1
    _ = ∫ z, (g * h) z ∂heatInvariantMeasure N TA TB :=
          integral_condExpClamped_eq hTA hAB (hg_meas.mul hh_meas) hgh_bdd

private def clampReal (n : ℕ) (x : ℝ) : ℝ := max (-(n : ℝ)) (min (n : ℝ) x)
private lemma monotone_clampReal (n : ℕ) : Monotone (clampReal n) := fun _ _ hxy ↦
  max_le_max_left _ (min_le_min_left _ hxy)
private lemma continuous_clampReal (n : ℕ) : Continuous (clampReal n) :=
  continuous_const.max (continuous_const.min continuous_id)
private lemma abs_clampReal_le_nat (n : ℕ) (x : ℝ) : |clampReal n x| ≤ (n : ℝ) :=
  abs_le.mpr ⟨le_max_left _ _,
    max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
private lemma abs_clampReal_le_abs (n : ℕ) (x : ℝ) : |clampReal n x| ≤ |x| :=
  abs_le.mpr ⟨le_max_iff.mpr (Or.inr (le_min
    (by linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg x]) (neg_abs_le x))),
    max_le (by linarith [Nat.cast_nonneg (α := ℝ) n, abs_nonneg x])
      ((min_le_right _ _).trans (le_abs_self x))⟩
private lemma tendsto_clampReal (x : ℝ) : Tendsto (fun n : ℕ ↦ clampReal n x) atTop (𝓝 x) := by
  refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |x|) fun n hn ↦ ?_
  have hb := abs_le.mp ((Nat.le_ceil |x|).trans (Nat.cast_le.mpr hn))
  simp only [clampReal, min_eq_right hb.2, max_eq_right hb.1]
private lemma tendsto_integral_clampReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f μ) :
    Tendsto (fun n : ℕ ↦ ∫ x, clampReal n (f x) ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x‖)
    (fun n ↦ ((continuous_clampReal n).measurable.comp hf_meas).aestronglyMeasurable) hf_int.norm
    (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact abs_clampReal_le_abs n (f x))
    (Filter.Eventually.of_forall fun x ↦ tendsto_clampReal (f x))
private lemma tendsto_integral_clampReal_mul {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hfg_int : Integrable (fun x ↦ f x * g x) μ) :
    Tendsto (fun n : ℕ ↦ ∫ x, clampReal n (f x) * clampReal n (g x) ∂μ) atTop
      (𝓝 (∫ x, f x * g x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun x ↦ ‖f x * g x‖)
    (fun n ↦ (((continuous_clampReal n).measurable.comp hf_meas).mul
      ((continuous_clampReal n).measurable.comp hg_meas)).aestronglyMeasurable) hfg_int.norm
    (fun n ↦ Filter.Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul]
      exact mul_le_mul (abs_clampReal_le_abs n (f x)) (abs_clampReal_le_abs n (g x))
        (abs_nonneg _) (abs_nonneg _))
    (Filter.Eventually.of_forall fun x ↦ (tendsto_clampReal (f x)).mul (tendsto_clampReal (g x)))
private lemma tendsto_integral_of_eventually_eq_bdd {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {F : ℕ → α → ℝ} {f : α → ℝ} {C : ℝ}
    (hF_meas : ∀ k, Measurable (F k)) (hF_bdd : ∀ k x, |F k x| ≤ C)
    (hF_ev : ∀ᵐ x ∂μ, ∀ᶠ k in atTop, F k x = f x) :
    Tendsto (fun k ↦ ∫ x, F k x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ ↦ C)
    (fun k ↦ (hF_meas k).aestronglyMeasurable) (integrable_const C)
    (fun k ↦ Filter.Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hF_bdd k x)
    (hF_ev.mono fun _ hx ↦ Filter.Tendsto.congr' (hx.mono fun _ hk ↦ hk.symm) tendsto_const_nhds)

/-- The stationary mixture measure `heatInvariantMeasure N TA TB` is positively associated in the
sense of Esary–Proschan–Walkup whenever `0 < TA < TB`. -/
theorem heatInvariantMeasure_isAssociated {N : ℕ} {TA TB : ℝ} (hTA : 0 < TA) (hAB : TA < TB) :
    ProbabilityTheory.IsAssociated (id : (Fin N → ℝ) → (Fin N → ℝ))
      (heatInvariantMeasure N TA TB) := by
  have : IsProbabilityMeasure (heatInvariantMeasure N TA TB) :=
    isProbabilityMeasure_heatInvariantMeasure hTA hAB
  rw [ProbabilityTheory.isAssociated_iff]
  intro g h hg_mono hh_mono hg_meas hh_meas hg_mem hh_mem
  have hle_n (n : ℕ) : (∫ z, clampReal n (g z) ∂heatInvariantMeasure N TA TB) *
        (∫ z, clampReal n (h z) ∂heatInvariantMeasure N TA TB) ≤
      ∫ z, clampReal n (g z) * clampReal n (h z) ∂heatInvariantMeasure N TA TB := by
    have hgn := (continuous_clampReal n).measurable.comp hg_meas
    have hhn := (continuous_clampReal n).measurable.comp hh_meas
    have hcov := heatInvariantMeasure_cov_nonneg_of_bdd hTA hAB
      ((monotone_clampReal n).comp hg_mono) ((monotone_clampReal n).comp hh_mono) hgn hhn
      (fun z ↦ abs_clampReal_le_nat n (g z)) (fun z ↦ abs_clampReal_le_nat n (h z))
    rw [ProbabilityTheory.covariance_eq_sub
      (memLp_two_of_abs_le hgn fun z ↦ abs_clampReal_le_nat n (g z))
      (memLp_two_of_abs_le hhn fun z ↦ abs_clampReal_le_nat n (h z))] at hcov
    exact sub_nonneg.mp hcov
  rw [ProbabilityTheory.covariance_eq_sub hg_mem hh_mem, sub_nonneg]
  exact le_of_tendsto_of_tendsto
    ((tendsto_integral_clampReal hg_meas (hg_mem.integrable one_le_two)).mul
      (tendsto_integral_clampReal hh_meas (hh_mem.integrable one_le_two)))
    (tendsto_integral_clampReal_mul hg_meas hh_meas (hg_mem.integrable_mul hh_mem))
    (Filter.Eventually.of_forall hle_n)

/-- Integrable FKG correlation inequality for globally nondecreasing measurable observables under
`heatInvariantMeasure N TA TB` when `0 < TA < TB`. -/
theorem heatInvariantMeasure_integral_mul_ge_mul_integral {N : ℕ} {TA TB : ℝ}
    (hTA : 0 < TA) (hAB : TA < TB) {g h : (Fin N → ℝ) → ℝ}
    (hg_mono : Monotone g) (hh_mono : Monotone h)
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_int : Integrable g (heatInvariantMeasure N TA TB))
    (hh_int : Integrable h (heatInvariantMeasure N TA TB))
    (hgh_int : Integrable (fun z ↦ g z * h z) (heatInvariantMeasure N TA TB)) :
    (∫ z, g z ∂heatInvariantMeasure N TA TB) * (∫ z, h z ∂heatInvariantMeasure N TA TB) ≤
      ∫ z, g z * h z ∂heatInvariantMeasure N TA TB := by
  have : IsProbabilityMeasure (heatInvariantMeasure N TA TB) :=
    isProbabilityMeasure_heatInvariantMeasure hTA hAB
  exact (heatInvariantMeasure_isAssociated hTA hAB).integral_mul_ge_mul_integral
    hg_mono hh_mono hg_meas hh_meas hg_int hh_int hgh_int

/-- `heatInvariantMeasure N TA TB` assigns zero measure to the complement of the open positive
orthant `posDomain N`. -/
theorem heatInvariantMeasure_compl_posDomain {N : ℕ} (TA TB : ℝ) :
    heatInvariantMeasure N TA TB (posDomain N)ᶜ = 0 := by
  refine ae_iff.mp ?_
  rw [heatInvariantMeasure_def,
    ae_withDensity_iff (measurable_heatInvariantDensity N TA TB).ennreal_ofReal]
  have hne : ∀ᵐ z ∂(volume : Measure (Fin N → ℝ)), ∀ x : Fin N, z x ≠ 0 :=
    ae_pi_coord_of_null (by
      rw [show {t : ℝ | ¬ t ≠ 0} = ({0} : Set ℝ) by ext t; simp]; exact Real.volume_singleton)
  filter_upwards [hne] with z hzne hdens
  refine mem_posDomain.mpr fun x ↦ (lt_or_gt_of_ne (hzne x)).elim (fun hx ↦
    (hdens (by
      rw [heatInvariantDensity_eq_zero_of_not_nonneg ⟨x, hx⟩, ENNReal.ofReal_zero])).elim) id

/-- Positive association correlation inequality on the open positive orthant `posDomain N`: for
`0 < TA < TB` and measurable observables `g, h` that are nondecreasing on `posDomain N` with
`g`, `h`, and `g * h` integrable under `heatInvariantMeasure N TA TB`, the expectation of `g * h`
is at least the product of the expectations. -/
theorem heatInvariantMeasure_integral_mul_ge_mul_integral_on_posDomain {N : ℕ} {TA TB : ℝ}
    (hTA : 0 < TA) (hAB : TA < TB) {g h : (Fin N → ℝ) → ℝ}
    (hg_mono : MonotoneOn g (posDomain N)) (hh_mono : MonotoneOn h (posDomain N))
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_int : Integrable g (heatInvariantMeasure N TA TB))
    (hh_int : Integrable h (heatInvariantMeasure N TA TB))
    (hgh_int : Integrable (fun z ↦ g z * h z) (heatInvariantMeasure N TA TB)) :
    (∫ z, g z ∂heatInvariantMeasure N TA TB) * (∫ z, h z ∂heatInvariantMeasure N TA TB) ≤
      ∫ z, g z * h z ∂heatInvariantMeasure N TA TB := by
  have : IsProbabilityMeasure (heatInvariantMeasure N TA TB) :=
    isProbabilityMeasure_heatInvariantMeasure hTA hAB
  have hae_pos : ∀ᵐ z ∂heatInvariantMeasure N TA TB, z ∈ posDomain N :=
    ae_iff.mpr (heatInvariantMeasure_compl_posDomain TA TB)
  let floorPos : ℕ → (Fin N → ℝ) → (Fin N → ℝ) := fun k z i ↦ max (z i) (1 / ((k : ℝ) + 1))
  have hfm (k : ℕ) (z : Fin N → ℝ) : floorPos k z ∈ posDomain N :=
    mem_posDomain.mpr fun i ↦ lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hfev (z : Fin N → ℝ) (hz : z ∈ posDomain N) : ∀ᶠ k in atTop, floorPos k z = z := by
    let K : ℕ := Finset.univ.sup fun i : Fin N ↦ Nat.ceil (z i)⁻¹
    refine Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ funext fun i ↦ ?_⟩
    have hzi : 0 < z i := mem_posDomain.mp hz i
    have hinv : (z i)⁻¹ ≤ (k : ℝ) + 1 := by
      have h1 : (z i)⁻¹ ≤ (K : ℝ) := (Nat.le_ceil (z i)⁻¹).trans
        (Nat.cast_le.mpr (Finset.le_sup (f := fun j : Fin N ↦ Nat.ceil (z j)⁻¹)
          (Finset.mem_univ i)))
      have h2 : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith
    exact max_eq_left ((div_le_iff₀ (by positivity)).mpr <|
      (mul_inv_cancel₀ hzi.ne').symm.trans_le (mul_le_mul_of_nonneg_left hinv hzi.le))
  have hle_M (M : ℕ) : (∫ z, clampReal M (g z) ∂heatInvariantMeasure N TA TB) *
        (∫ z, clampReal M (h z) ∂heatInvariantMeasure N TA TB) ≤
      ∫ z, clampReal M (g z) * clampReal M (h z) ∂heatInvariantMeasure N TA TB := by
    let gMk : ℕ → (Fin N → ℝ) → ℝ := fun k z ↦ clampReal M (g (floorPos k z))
    let hMk : ℕ → (Fin N → ℝ) → ℝ := fun k z ↦ clampReal M (h (floorPos k z))
    have hfmeas (k : ℕ) : Measurable (floorPos k) :=
      (continuous_pi fun i ↦ (continuous_apply i).max continuous_const).measurable
    have hgM (k : ℕ) : Measurable (gMk k) :=
      (continuous_clampReal M).measurable.comp (hg_meas.comp (hfmeas k))
    have hhM (k : ℕ) : Measurable (hMk k) :=
      (continuous_clampReal M).measurable.comp (hh_meas.comp (hfmeas k))
    have hghB (k : ℕ) (z : Fin N → ℝ) : |gMk k z * hMk k z| ≤ (M : ℝ) * (M : ℝ) := by
      rw [abs_mul]; exact mul_le_mul (abs_clampReal_le_nat M _) (abs_clampReal_le_nat M _)
        (abs_nonneg _) (Nat.cast_nonneg M)
    have hle_k (k : ℕ) : (∫ z, gMk k z ∂heatInvariantMeasure N TA TB) *
          (∫ z, hMk k z ∂heatInvariantMeasure N TA TB) ≤
        ∫ z, gMk k z * hMk k z ∂heatInvariantMeasure N TA TB :=
      heatInvariantMeasure_integral_mul_ge_mul_integral hTA hAB
        (fun z₁ z₂ hle ↦ monotone_clampReal M
          (hg_mono (hfm k z₁) (hfm k z₂) fun i ↦ max_le_max_right _ (hle i)))
        (fun z₁ z₂ hle ↦ monotone_clampReal M
          (hh_mono (hfm k z₁) (hfm k z₂) fun i ↦ max_le_max_right _ (hle i)))
        (hgM k) (hhM k) (integrable_of_abs_le (hgM k) fun _ ↦ abs_clampReal_le_nat M _)
        (integrable_of_abs_le (hhM k) fun _ ↦ abs_clampReal_le_nat M _)
        (integrable_of_abs_le ((hgM k).mul (hhM k)) (hghB k))
    exact le_of_tendsto_of_tendsto
      ((tendsto_integral_of_eventually_eq_bdd hgM (fun _ _ ↦ abs_clampReal_le_nat M _)
        (hae_pos.mono fun z hz ↦ (hfev z hz).mono fun k hk ↦ by simp only [gMk, hk])).mul
        (tendsto_integral_of_eventually_eq_bdd hhM (fun _ _ ↦ abs_clampReal_le_nat M _)
          (hae_pos.mono fun z hz ↦ (hfev z hz).mono fun k hk ↦ by simp only [hMk, hk])))
      (tendsto_integral_of_eventually_eq_bdd (fun k ↦ (hgM k).mul (hhM k)) hghB
        (hae_pos.mono fun z hz ↦ (hfev z hz).mono fun k hk ↦ by
          change clampReal M (g (floorPos k z)) * clampReal M (h (floorPos k z)) = _; rw [hk]))
      (Filter.Eventually.of_forall hle_k)
  exact le_of_tendsto_of_tendsto
    ((tendsto_integral_clampReal hg_meas hg_int).mul (tendsto_integral_clampReal hh_meas hh_int))
    (tendsto_integral_clampReal_mul hg_meas hh_meas hgh_int) (Filter.Eventually.of_forall hle_M)

/-- Concrete non-vacuity witness at `N = 2`, `TA = 1`, `TB = 2`: `heatInvariantMeasure 2 1 2` is
a positively associated probability measure supporting non-constant monotone observables on
`posDomain 2`. -/
theorem continuousAssociation_witness :
    ∃ (g h : (Fin 2 → ℝ) → ℝ),
      IsProbabilityMeasure (heatInvariantMeasure 2 1 2) ∧
      ProbabilityTheory.IsAssociated (id : (Fin 2 → ℝ) → (Fin 2 → ℝ))
        (heatInvariantMeasure 2 1 2) ∧
      MonotoneOn g (posDomain 2) ∧ MonotoneOn h (posDomain 2) ∧
      g (fun _ ↦ 0) ≠ g (fun _ ↦ 1) ∧ h (fun _ ↦ 0) ≠ h (fun _ ↦ 1) ∧
      (∫ z, g z ∂heatInvariantMeasure 2 1 2) * (∫ z, h z ∂heatInvariantMeasure 2 1 2) ≤
        ∫ z, g z * h z ∂heatInvariantMeasure 2 1 2 := by
  let f : Fin 2 → (Fin 2 → ℝ) → ℝ := fun i z ↦ max 0 (min 1 (z i))
  have hprob := isProbabilityMeasure_heatInvariantMeasure (N := 2) zero_lt_one one_lt_two
  have hf_mono (i : Fin 2) : Monotone (f i) := fun _ _ hle ↦
    max_le_max_left 0 (min_le_min_left 1 (hle i))
  have hf_meas (i : Fin 2) : Measurable (f i) :=
    (continuous_const.max (continuous_const.min (continuous_apply i))).measurable
  have hf_bdd (i : Fin 2) (z : Fin 2 → ℝ) : |f i z| ≤ 1 :=
    abs_le.mpr ⟨(by linarith : (-1 : ℝ) ≤ 0).trans (le_max_left 0 _),
      max_le zero_le_one (min_le_left 1 _)⟩
  have hne (i : Fin 2) : f i (fun _ ↦ 0) ≠ f i (fun _ ↦ 1) := by
    change max (0 : ℝ) (min 1 0) ≠ max 0 (min 1 1)
    rw [min_eq_right zero_le_one, max_self, min_self, max_eq_right zero_le_one]; exact zero_ne_one
  refine ⟨f 0, f 1, hprob, heatInvariantMeasure_isAssociated zero_lt_one one_lt_two,
    (hf_mono 0).monotoneOn _, (hf_mono 1).monotoneOn _, hne 0, hne 1,
    heatInvariantMeasure_integral_mul_ge_mul_integral_on_posDomain zero_lt_one one_lt_two
      ((hf_mono 0).monotoneOn _) ((hf_mono 1).monotoneOn _) (hf_meas 0) (hf_meas 1)
      (integrable_of_abs_le (hf_meas 0) (hf_bdd 0)) (integrable_of_abs_le (hf_meas 1) (hf_bdd 1))
      (integrable_of_abs_le ((hf_meas 0).mul (hf_meas 1)) fun z ↦ by
        rw [abs_mul]; have h1 := mul_le_mul (hf_bdd 0 z) (hf_bdd 1 z) (abs_nonneg _) zero_le_one
        rwa [mul_one] at h1)⟩

end Papers.arxiv_2307_02793
