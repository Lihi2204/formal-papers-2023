module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinpeng Li, Yue Liu, Jiaquan Lu, "Maximum
   Likelihood Estimation for Maximal Distribution under Sublinear Expectation",
   arXiv:2301.05354v1, https://arxiv.org/abs/2301.05354. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05354.Defs

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Compact

/-!
# Maximum Likelihood Estimation for Independent Maximal Samples

This module formalizes Section 3 of Xinpeng Li, Yue Liu, and Jiaquan Lu, *Maximum Likelihood
Estimation for Maximal Distribution under Sublinear Expectation* (`arXiv:2301.05354v1`), proved
entirely under standard Lean axioms.

## Main results

* `Papers.arxiv_2301_05354.setIntegral_dirac_Icc_eq`,
  `Papers.arxiv_2301_05354.maximal_dirac_rep`: Dirac measure representation of one-dimensional
  maximal distributions (Theorem 3.1).
* `Papers.arxiv_2301_05354.diracProbMeasure`,
  `Papers.arxiv_2301_05354.continuous_diracProbMeasure`,
  `Papers.arxiv_2301_05354.isCompact_diracProbMeasure_Icc`,
  `Papers.arxiv_2301_05354.exists_subseq_tendsto_diracProbMeasure`: weak continuity and weak
  compactness of Dirac probability measures over `[μ_lo, μ_hi]` (Remark 3.2).
* `Papers.arxiv_2301_05354.pointApprox`,
  `Papers.arxiv_2301_05354.dhp_theorem_31`: Lipschitz point-indicator approximations and the
  monotone continuity theorem for upper expectations over weakly compact credal sets
  (Denis–Hu–Peng Theorem 31).
* `Papers.arxiv_2301_05354.tendsto_singleCapacity`,
  `Papers.arxiv_2301_05354.tendsto_sampleCapacity`,
  `Papers.arxiv_2301_05354.sampleCapacity_eq_prod_of_indep`,
  `Papers.arxiv_2301_05354.singleCapacity_maximal`,
  `Papers.arxiv_2301_05354.singleCapacity_eq_dirac_max`: factorization of the joint sample
  capacity under independence and its Dirac representation for maximal variables (Theorem 3.3).
* `Papers.arxiv_2301_05354.sampleMin`, `Papers.arxiv_2301_05354.sampleMax`,
  `Papers.arxiv_2301_05354.sampleCapacity_eq_maximalLikelihood`,
  `Papers.arxiv_2301_05354.isMinimaxMLE_maximalLikelihood`,
  `Papers.arxiv_2301_05354.eq_sampleMin_sampleMax_of_isMinimaxMLE`,
  `Papers.arxiv_2301_05354.thmle_parametric`: minimax MLE for i.i.d. maximal samples
  (Theorem 3.4).
* `Papers.arxiv_2301_05354.maximal_iid_sampleMax_unbiased`,
  `Papers.arxiv_2301_05354.maximal_iid_sampleMin_unbiased`,
  `Papers.arxiv_2301_05354.sampleMax_isLargest_unbiased`,
  `Papers.arxiv_2301_05354.sampleMin_isSmallest_unbiased`: coincidence with the Jin–Peng
  optimal unbiased estimators (Remark 3.5).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction NNReal

namespace Papers.arxiv_2301_05354

/-! ### 1. Dirac measure representation of 1D maximal distributions (Theorem 3.1) -/

section DiracRepresentation

/-- For `μ ∈ [μ_lo, μ_hi]`, integrating `φ` over `[μ_lo, μ_hi]` against the Dirac measure at `μ`
recovers `φ μ`. -/
theorem setIntegral_dirac_Icc_eq (φ : ℝ → ℝ) {μ_lo μ_hi μ : ℝ} (hμ : μ ∈ Set.Icc μ_lo μ_hi) :
    ∫ y in Set.Icc μ_lo μ_hi, φ y ∂(Measure.dirac μ) = φ μ := by
  classical
  rw [MeasureTheory.setIntegral_dirac, ite_eq_left_iff.mpr (fun h ↦ (h hμ).elim)]

/-- **Dirac measure representation of maximal distributions**: for a 1D maximal random variable
`X` on `[μ_lo, μ_hi]` and any globally Lipschitz function `φ`, the sublinear expectation
`E[φ(X)]` equals both `sup_{x ∈ [μ_lo, μ_hi]} φ(x)` and the supremum of integrals over
`[μ_lo, μ_hi]` against Dirac measures `δ_μ` (`μ ∈ [μ_lo, μ_hi]`). -/
theorem maximal_dirac_rep {Ω : Type*} {E : (Ω → ℝ) → ℝ} {μ_lo μ_hi : ℝ} {X : Ω → ℝ}
    (hX : IsMaximal1D E μ_lo μ_hi X) {φ : ℝ → ℝ} (hφ : IsLipFun φ) :
    E (fun ω ↦ φ (X ω)) = sSup (φ '' Set.Icc μ_lo μ_hi) ∧
      E (fun ω ↦ φ (X ω)) =
        sSup ((fun μ ↦ ∫ y in Set.Icc μ_lo μ_hi, φ y ∂(Measure.dirac μ)) '' Set.Icc μ_lo μ_hi) := by
  obtain ⟨hμ_le, hX_eq⟩ := isMaximal1D_iff.mp hX
  have h1 : E (fun ω ↦ φ (X ω)) = sSup (φ '' Set.Icc μ_lo μ_hi) := hX_eq φ hφ
  refine ⟨h1, ?_⟩
  rw [h1]
  have hne : (Set.Icc μ_lo μ_hi).Nonempty := Set.nonempty_Icc.mpr hμ_le
  have hbdd_φ : BddAbove (φ '' Set.Icc μ_lo μ_hi) :=
    (isCompact_Icc.image hφ.continuous).bddAbove
  have hbdd_int :
      BddAbove ((fun μ ↦ ∫ y in Set.Icc μ_lo μ_hi, φ y ∂(Measure.dirac μ)) ''
        Set.Icc μ_lo μ_hi) := by
    obtain ⟨M, hM⟩ := hbdd_φ
    refine ⟨M, ?_⟩
    rintro _ ⟨μ, hμ, rfl⟩
    dsimp only
    rw [setIntegral_dirac_Icc_eq φ hμ]
    exact hM ⟨μ, hμ, rfl⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨μ_star, hμ_star, hmax⟩ := exists_mem_Icc_eq_sSup hμ_le hφ.continuous
    rw [← hmax, ← setIntegral_dirac_Icc_eq φ hμ_star]
    exact le_csSup hbdd_int ⟨μ_star, hμ_star, rfl⟩
  · refine csSup_le (hne.image _) ?_
    rintro _ ⟨μ, hμ, rfl⟩
    dsimp only
    rw [setIntegral_dirac_Icc_eq φ hμ]
    exact le_csSup hbdd_φ ⟨μ, hμ, rfl⟩

end DiracRepresentation

/-! ### 2. Weak compactness of Dirac measures (Remark 3.2) -/

section WeakCompactnessDirac

/-- The Dirac probability measure `δ_x` as an element of `ProbabilityMeasure E`. -/
noncomputable def diracProbMeasure {E : Type*} [MeasurableSpace E] (x : E) :
    ProbabilityMeasure E :=
  ⟨Measure.dirac x, inferInstance⟩

/-- Definitional unfolding of `diracProbMeasure`. -/
theorem diracProbMeasure_def {E : Type*} [MeasurableSpace E] :
    (diracProbMeasure : E → ProbabilityMeasure E) = fun x ↦ ⟨Measure.dirac x, inferInstance⟩ := by
  rfl

/-- The underlying measure of `diracProbMeasure x` is `Measure.dirac x`. -/
@[simp] theorem toMeasure_diracProbMeasure {E : Type*} [MeasurableSpace E] (x : E) :
    ((diracProbMeasure x : ProbabilityMeasure E) : Measure E) = Measure.dirac x := by rfl

/-- The map `x ↦ δ_x` into `ProbabilityMeasure E` is continuous for the topology of weak
convergence. -/
theorem continuous_diracProbMeasure {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] : Continuous (diracProbMeasure (E := E)) := by
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have heval : ∀ y : E,
      ∫ z, f z ∂((diracProbMeasure y : ProbabilityMeasure E) : Measure E) = f y := fun y ↦ by
    rw [toMeasure_diracProbMeasure,
      MeasureTheory.integral_dirac' f y f.continuous.stronglyMeasurable]
  simp_rw [heval]
  exact f.continuous.continuousAt

/-- The family `{δ_μ | μ ∈ [μ_lo, μ_hi]}` of Dirac probability measures is weakly compact in
`ProbabilityMeasure ℝ`. -/
theorem isCompact_diracProbMeasure_Icc (μ_lo μ_hi : ℝ) :
    IsCompact (diracProbMeasure '' Set.Icc μ_lo μ_hi) :=
  isCompact_Icc.image continuous_diracProbMeasure

/-- Sequential weak compactness of `{δ_μ | μ ∈ [μ_lo, μ_hi]}`: every sequence of Dirac measures
supported in `[μ_lo, μ_hi]` has a weakly convergent subsequence converging to `δ_{μ*}` for some
`μ* ∈ [μ_lo, μ_hi]`. -/
theorem exists_subseq_tendsto_diracProbMeasure {μ_lo μ_hi : ℝ} {μ : ℕ → ℝ}
    (hμ : ∀ n, μ n ∈ Set.Icc μ_lo μ_hi) :
    ∃ μ_star ∈ Set.Icc μ_lo μ_hi, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i ↦ diracProbMeasure (μ (φ i))) atTop (𝓝 (diracProbMeasure μ_star)) := by
  obtain ⟨μ_star, hμ_star, φ, hφ, hlim⟩ := isCompact_Icc.tendsto_subseq hμ
  exact ⟨μ_star, hμ_star, φ, hφ, (continuous_diracProbMeasure.tendsto μ_star).comp hlim⟩

end WeakCompactnessDirac

/-! ### 3. Point-indicator approximations and Denis–Hu–Peng Theorem 31 -/

section PointApproxAndDHP

/-- Lipschitz point-indicator approximation `φ_k^{x*}(x) = 1 / (1 + k |x - x*|)` decreasing
pointwise to the indicator of `{x*}`. -/
noncomputable def pointApprox (x_star : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  1 / (1 + (k : ℝ) * |x - x_star|)

/-- Definitional unfolding of `pointApprox`. -/
theorem pointApprox_def (x_star : ℝ) (k : ℕ) :
    pointApprox x_star k = fun x ↦ 1 / (1 + (k : ℝ) * |x - x_star|) := by rfl

/-- Evaluation of `pointApprox`. -/
@[simp] theorem pointApprox_apply (x_star : ℝ) (k : ℕ) (x : ℝ) :
    pointApprox x_star k x = 1 / (1 + (k : ℝ) * |x - x_star|) := by rfl

/-- `pointApprox` is everywhere nonnegative. -/
theorem pointApprox_nonneg (x_star : ℝ) (k : ℕ) (x : ℝ) : 0 ≤ pointApprox x_star k x := by
  rw [pointApprox_apply]
  positivity

/-- `pointApprox` is everywhere bounded above by `1`. -/
theorem pointApprox_le_one (x_star : ℝ) (k : ℕ) (x : ℝ) : pointApprox x_star k x ≤ 1 := by
  rw [pointApprox_apply, div_le_one (by positivity)]
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (abs_nonneg (x - x_star))]

/-- `pointApprox x_star k` equals `1` at `x_star`. -/
theorem pointApprox_self (x_star : ℝ) (k : ℕ) : pointApprox x_star k x_star = 1 := by
  simp [pointApprox_apply]

/-- `pointApprox x_star k x` is antitone in `k`. -/
theorem pointApprox_antitone (x_star x : ℝ) : Antitone (fun k ↦ pointApprox x_star k x) := by
  intro k₁ k₂ hk
  simp only [pointApprox_apply]
  have h1 : (0 : ℝ) < 1 + (k₁ : ℝ) * |x - x_star| := by positivity
  have hle : 1 + (k₁ : ℝ) * |x - x_star| ≤ 1 + (k₂ : ℝ) * |x - x_star| := by
    gcongr
  exact one_div_le_one_div_of_le h1 hle

/-- `pointApprox x_star k` is `k`-Lipschitz on `ℝ`. -/
theorem lipschitzWith_pointApprox (x_star : ℝ) (k : ℕ) :
    LipschitzWith k (pointApprox x_star k) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, pointApprox_apply, pointApprox_apply]
  set d₁ : ℝ := 1 + (k : ℝ) * |x₁ - x_star|
  set d₂ : ℝ := 1 + (k : ℝ) * |x₂ - x_star|
  have hd₁ : 1 ≤ d₁ := by
    dsimp only [d₁]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (abs_nonneg (x₁ - x_star))]
  have hd₂ : 1 ≤ d₂ := by
    dsimp only [d₂]; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (abs_nonneg (x₂ - x_star))]
  have hd₁_pos : 0 < d₁ := by linarith
  have hd₂_pos : 0 < d₂ := by linarith
  have hsub : 1 / d₁ - 1 / d₂ = ((k : ℝ) * (|x₂ - x_star| - |x₁ - x_star|)) / (d₁ * d₂) := by
    dsimp only [d₁, d₂]
    field_simp [hd₁_pos.ne', hd₂_pos.ne']
    ring
  rw [hsub, abs_div, abs_of_pos (mul_pos hd₁_pos hd₂_pos), abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)]
  have hprod : 1 ≤ d₁ * d₂ := one_le_mul_of_one_le_of_one_le hd₁ hd₂
  have htri : |(|x₂ - x_star| - |x₁ - x_star|)| ≤ |x₁ - x₂| := by
    calc |(|x₂ - x_star| - |x₁ - x_star|)|
        ≤ |(x₂ - x_star) - (x₁ - x_star)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |x₂ - x₁| := by ring_nf
      _ = |x₁ - x₂| := abs_sub_comm x₂ x₁
  calc (k : ℝ) * |(|x₂ - x_star| - |x₁ - x_star|)| / (d₁ * d₂)
      ≤ (k : ℝ) * |(|x₂ - x_star| - |x₁ - x_star|)| / 1 :=
        div_le_div_of_nonneg_left (by positivity) zero_lt_one hprod
    _ = (k : ℝ) * |(|x₂ - x_star| - |x₁ - x_star|)| := div_one _
    _ ≤ (k : ℝ) * |x₁ - x₂| := mul_le_mul_of_nonneg_left htri (Nat.cast_nonneg k)
    _ = ((k : ℝ≥0) : ℝ) * |x₁ - x₂| := by simp

/-- `pointApprox x_star k` is bounded and globally Lipschitz. -/
theorem isBoundedLipFun_pointApprox (x_star : ℝ) (k : ℕ) :
    IsBoundedLipFun (pointApprox x_star k) :=
  isBoundedLipFun_iff.mpr
    ⟨isLipFun_iff.mpr ⟨k, lipschitzWith_pointApprox x_star k⟩, 1, fun x ↦ by
      rw [abs_of_nonneg (pointApprox_nonneg x_star k x)]
      exact pointApprox_le_one x_star k x⟩

/-- Pointwise convergence `pointApprox x_star k x → I_{x_star}(x)` as `k → ∞`. -/
theorem tendsto_pointApprox_indicator (x_star x : ℝ) :
    Tendsto (fun k ↦ pointApprox x_star k x) atTop (𝓝 (({x_star} : Set ℝ).indicator 1 x)) := by
  by_cases hx : x = x_star
  · subst hx
    simp only [pointApprox_self, Set.indicator_of_mem (Set.mem_singleton x), Pi.one_apply]
    exact tendsto_const_nhds
  · have hmem : x ∉ ({x_star} : Set ℝ) := hx
    rw [Set.indicator_of_notMem hmem]
    have hpos : 0 < |x - x_star| := abs_pos.mpr (sub_ne_zero.mpr hx)
    have hden : Tendsto (fun k : ℕ ↦ 1 + (k : ℝ) * |x - x_star|) atTop atTop :=
      tendsto_atTop_add_const_left atTop 1
        (Tendsto.atTop_mul_const hpos tendsto_natCast_atTop_atTop)
    simpa only [pointApprox_apply] using tendsto_const_nhds.div_atTop hden

/-- **Denis–Hu–Peng monotone continuity theorem** (Dini's theorem on a weakly compact credal set):
if `ℳ ⊆ ProbabilityMeasure Ω` is nonempty and weakly compact, and `Y : ℕ → (Ω →ᵇ ℝ)` decreases
pointwise to `Z : Ω → ℝ` while staying uniformly bounded below, then the upper expectations
`sup_{P ∈ ℳ} ∫ Y_k dP` converge to `sup_{P ∈ ℳ} ∫ Z dP`. -/
theorem dhp_theorem_31 {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {ℳ : Set (ProbabilityMeasure Ω)}
    (hℳ_ne : ℳ.Nonempty) (hℳ_comp : IsCompact ℳ)
    {Y : ℕ → (Ω →ᵇ ℝ)} (hY_anti : ∀ k ω, Y (k + 1) ω ≤ Y k ω)
    {m : ℝ} (hY_bdd : ∀ k ω, m ≤ Y k ω)
    {Z : Ω → ℝ} (hY_lim : ∀ ω, Tendsto (fun k ↦ Y k ω) atTop (𝓝 (Z ω))) :
    Tendsto (fun k ↦ upperExpectation (ProbabilityMeasure.toMeasure '' ℳ) (Y k)) atTop
      (𝓝 (upperExpectation (ProbabilityMeasure.toMeasure '' ℳ) Z)) := by
  set Pset : Set (Measure Ω) := ProbabilityMeasure.toMeasure '' ℳ
  have hPset_ne : Pset.Nonempty := hℳ_ne.image _
  have hPset_prob : ∀ P ∈ Pset, IsProbabilityMeasure P := by
    rintro _ ⟨P, _, rfl⟩
    exact P.prop
  have hY_anti' : ∀ ω, Antitone (fun k ↦ Y k ω) := fun ω ↦
    antitone_nat_of_succ_le (fun k ↦ hY_anti k ω)
  have hZ_le : ∀ k ω, Z ω ≤ Y k ω := fun k ω ↦
    le_of_tendsto (hY_lim ω)
      (Filter.eventually_atTop.mpr ⟨k, fun j hj ↦ hY_anti' ω hj⟩)
  set C : ℝ := Max.max ‖Y 0‖ |m|
  have hY_bound : ∀ k ω, |Y k ω| ≤ C := fun k ω ↦ by
    rw [abs_le]
    constructor
    · have h1 : -C ≤ -|m| := neg_le_neg (le_max_right _ _)
      have h2 : -|m| ≤ m := neg_abs_le m
      exact h1.trans (h2.trans (hY_bdd k ω))
    · have h1 : Y k ω ≤ Y 0 ω := hY_anti' ω (Nat.zero_le k)
      have h2 : Y 0 ω ≤ ‖Y 0‖ := (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using (Y 0).norm_coe_le_norm ω)
      exact h1.trans (h2.trans (le_max_left _ _))
  have hZ_bound : ∀ ω, |Z ω| ≤ C := fun ω ↦
    le_of_tendsto (hY_lim ω).abs (Filter.Eventually.of_forall fun k ↦ hY_bound k ω)
  have hZ_meas : Measurable Z :=
    measurable_of_tendsto_metrizable (fun k ↦ (Y k).continuous.measurable)
      (tendsto_pi_nhds.mpr hY_lim)
  have hZ_int : ∀ P ∈ Pset, Integrable Z P := fun P hP ↦ by
    have : IsProbabilityMeasure P := hPset_prob P hP
    exact Integrable.of_bound hZ_meas.aestronglyMeasurable C
      (Filter.Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hZ_bound ω)
  have hF_lim : ∀ P : ProbabilityMeasure Ω,
      Tendsto (fun k ↦ ∫ ω, Y k ω ∂(P : Measure Ω)) atTop
        (𝓝 (∫ ω, Z ω ∂(P : Measure Ω))) := fun P ↦ by
    refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun k ↦ (Y k).continuous.aestronglyMeasurable) (integrable_const C)
      (fun k ↦ Filter.Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using hY_bound k ω)
      (Filter.Eventually.of_forall hY_lim)
  have hbdd_Y : ∀ k, BddAbove ((fun P : Measure Ω ↦ ∫ ω, Y k ω ∂P) '' Pset) := fun k ↦
    bddAbove_image_integral_bcf hPset_prob (Y k)
  have hbdd_Z : BddAbove ((fun P : Measure Ω ↦ ∫ ω, Z ω ∂P) '' Pset) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨P, hP, rfl⟩
    have : IsProbabilityMeasure P := hPset_prob P hP
    have hnorm := norm_integral_le_of_norm_le_const (μ := P) (f := Z) (C := C)
      (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hZ_bound ω)
    rw [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] at hnorm
    exact (le_abs_self _).trans hnorm
  set S : ℕ → ℝ := fun k ↦ upperExpectation Pset (Y k)
  have hS_anti : Antitone S := antitone_nat_of_succ_le fun k ↦
    upperExpectation_mono hPset_ne (fun ω ↦ hY_anti k ω)
      (fun P hP ↦ integrable_bcf_of_mem hPset_prob hP (Y (k + 1)))
      (fun P hP ↦ integrable_bcf_of_mem hPset_prob hP (Y k)) (hbdd_Y k)
  have hS_ge : ∀ k, upperExpectation Pset Z ≤ S k := fun k ↦
    upperExpectation_mono hPset_ne (fun ω ↦ hZ_le k ω) hZ_int
      (fun P hP ↦ integrable_bcf_of_mem hPset_prob hP (Y k)) (hbdd_Y k)
  have hS_bddBelow : BddBelow (Set.range S) := ⟨upperExpectation Pset Z, by
    rintro _ ⟨k, rfl⟩; exact hS_ge k⟩
  have hS_lim : Tendsto S atTop (𝓝 (⨅ k, S k)) := tendsto_atTop_ciInf hS_anti hS_bddBelow
  suffices hEq : ⨅ k, S k = upperExpectation Pset Z by
    rwa [← hEq]
  refine le_antisymm ?_ (le_ciInf hS_ge)
  by_contra hlt
  push Not at hlt
  set L : ℝ := ⨅ k, S k
  set α : ℝ := (upperExpectation Pset Z + L) / 2
  have hα_gt : upperExpectation Pset Z < α := by dsimp only [α]; linarith
  have hα_lt : α < L := by dsimp only [α]; linarith
  have : CompactSpace ↥ℳ := isCompact_iff_compactSpace.mp hℳ_comp
  let K : ℕ → Set ↥ℳ := fun k ↦ {P : ↥ℳ | α ≤ ∫ ω, Y k ω ∂(P.1 : Measure Ω)}
  have hK_closed : ∀ k, IsClosed (K k) := fun k ↦
    isClosed_Ici.preimage
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction (Y k)).comp
        continuous_subtype_val)
  have hK_anti : ∀ k, K (k + 1) ⊆ K k := fun k P hP ↦ by
    change α ≤ ∫ ω, Y k ω ∂(P.1 : Measure Ω)
    have hint1 : Integrable (Y (k + 1)) (P.1 : Measure Ω) :=
      integrable_bcf_of_mem hPset_prob ⟨P.1, P.2, rfl⟩ (Y (k + 1))
    have hint2 : Integrable (Y k) (P.1 : Measure Ω) :=
      integrable_bcf_of_mem hPset_prob ⟨P.1, P.2, rfl⟩ (Y k)
    exact le_trans hP (integral_mono hint1 hint2 fun ω ↦ hY_anti k ω)
  have hK_ne : ∀ k, (K k).Nonempty := fun k ↦ by
    have hα_lt_Sk : α < S k := lt_of_lt_of_le hα_lt (ciInf_le hS_bddBelow k)
    dsimp only [S] at hα_lt_Sk
    rw [upperExpectation_apply] at hα_lt_Sk
    obtain ⟨_, ⟨_, ⟨P, hP, rfl⟩, rfl⟩, hgt⟩ :=
      (lt_csSup_iff (hbdd_Y k) (hPset_ne.image _)).mp hα_lt_Sk
    exact ⟨⟨P, hP⟩, hgt.le⟩
  obtain ⟨P_star, hP_star⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K hK_anti hK_ne
      (hK_closed 0).isCompact hK_closed
  have hP_ge : ∀ k, α ≤ ∫ ω, Y k ω ∂(P_star.1 : Measure Ω) := fun k ↦
    Set.mem_iInter.mp hP_star k
  have hP_lim_ge : α ≤ ∫ ω, Z ω ∂(P_star.1 : Measure Ω) :=
    ge_of_tendsto (hF_lim P_star.1) (Filter.Eventually.of_forall hP_ge)
  have hP_le : ∫ ω, Z ω ∂(P_star.1 : Measure Ω) ≤ upperExpectation Pset Z :=
    le_upperExpectation_of_mem hbdd_Z ⟨P_star.1, P_star.2, rfl⟩
  linarith

end PointApproxAndDHP

/-! ### 4. Factorization of sample capacity under independence (Theorem 3.3) -/

section SampleCapacityFactorization

/-- Continuity of a finite product of continuous real-valued functions. -/
private theorem continuous_finset_prod_real {ι X : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∏ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i t hi ih =>
    have hprod : (fun x ↦ ∏ j ∈ insert i t, f j x) = fun x ↦ f i x * ∏ j ∈ t, f j x := by
      ext x; exact Finset.prod_insert hi
    rw [hprod]
    exact (hf i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Limit of a finite product of convergent real-valued sequences. -/
private theorem tendsto_finset_prod_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i t hi ih =>
    have hprod : (fun x ↦ ∏ j ∈ insert i t, f j x) = fun x ↦ f i x * ∏ j ∈ t, f j x := by
      ext x; exact Finset.prod_insert hi
    rw [hprod, Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Construct the bounded continuous function `ω ↦ pointApprox x_star k (X ω)`. -/
private noncomputable def pointApproxBCF {Ω : Type*} [TopologicalSpace Ω]
    (X : Ω → ℝ) (hX_cont : Continuous X) (x_star : ℝ) (k : ℕ) : Ω →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω ↦ pointApprox x_star k (X ω))
    ((isBoundedLipFun_pointApprox x_star k).isLipFun.continuous.comp hX_cont) 1
    fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (pointApprox_nonneg x_star k (X ω))]
      exact pointApprox_le_one x_star k (X ω)

/-- Construct the bounded continuous function `ω ↦ ∏ i, pointApprox (x i) k (X i ω)`. -/
private noncomputable def prodPointApproxBCF {Ω : Type*} [TopologicalSpace Ω] {n : ℕ}
    (X : Fin n → Ω → ℝ) (hX_cont : ∀ i, Continuous (X i)) (x : Fin n → ℝ) (k : ℕ) : Ω →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun ω ↦ ∏ i : Fin n, pointApprox (x i) k (X i ω))
    (continuous_finset_prod_real Finset.univ fun i _ ↦
      (isBoundedLipFun_pointApprox (x i) k).isLipFun.continuous.comp (hX_cont i)) 1
    fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ ↦
        pointApprox_nonneg (x i) k (X i ω))]
      simpa using Finset.prod_le_prod₀ (s := Finset.univ)
        (fun i _ ↦ pointApprox_nonneg (x i) k (X i ω))
        (fun i _ ↦ pointApprox_le_one (x i) k (X i ω))

/-- Approximating the marginal point capacity `singleCapacity ℳ X x_star` by Lipschitz
expectations `E[φ_k^{x*}(X)]`. -/
theorem tendsto_singleCapacity {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ}
    {ℳ : Set (ProbabilityMeasure Ω)} (hE : SublinearExpSpace 𝓗 E)
    (hrep : CredalRepresented 𝓗 E ℳ) {X : Ω → ℝ} (hX : X ∈ 𝓗) (hX_cont : Continuous X)
    (x_star : ℝ) :
    Tendsto (fun k ↦ E (fun ω ↦ pointApprox x_star k (X ω))) atTop
      (𝓝 (singleCapacity ℳ X x_star)) := by
  rw [credalRepresented_def] at hrep
  obtain ⟨hℳ_ne, hℳ_comp, hrep_eq⟩ := hrep
  let Y : ℕ → (Ω →ᵇ ℝ) := fun k ↦ pointApproxBCF X hX_cont x_star k
  have hY_eq : ∀ k, E (fun ω ↦ pointApprox x_star k (X ω)) =
      upperExpectation (ProbabilityMeasure.toMeasure '' ℳ) (Y k) := fun k ↦ by
    have hmem : (fun ω ↦ pointApprox x_star k (X ω)) ∈ 𝓗 :=
      hE.isLipClosed.comp_one hX (isBoundedLipFun_pointApprox x_star k).isLipFun
    exact (hrep_eq _ hmem).2.2
  have hZ_eq : (fun ω ↦ ({x_star} : Set ℝ).indicator (1 : ℝ → ℝ) (X ω)) =
      ({ω | X ω = x_star} : Set Ω).indicator (1 : Ω → ℝ) := by
    ext ω
    by_cases h : X ω = x_star
    · simp [Set.indicator, h]
    · simp [Set.indicator, h]
  have hdhp := dhp_theorem_31 hℳ_ne hℳ_comp (Y := Y)
    (fun k ω ↦ pointApprox_antitone x_star (X ω) (Nat.le_succ k))
    (m := 0) (fun k ω ↦ pointApprox_nonneg x_star k (X ω))
    (Z := ({ω | X ω = x_star} : Set Ω).indicator 1)
    (fun ω ↦ by
      change Tendsto (fun k ↦ pointApprox x_star k (X ω)) atTop
        (𝓝 (({ω | X ω = x_star} : Set Ω).indicator 1 ω))
      have h := tendsto_pointApprox_indicator x_star (X ω)
      simpa only [← congrFun hZ_eq ω] using h)
  have hmeas : MeasurableSet ({ω | X ω = x_star} : Set Ω) :=
    (isClosed_singleton.preimage hX_cont).measurableSet
  rw [upperExpectation_indicator_one _ hmeas, ← singleCapacity_apply] at hdhp
  simpa only [hY_eq] using hdhp

/-- Approximating the joint sample capacity `sampleCapacity ℳ X x` by Lipschitz expectations
`E[∏_i φ_k^{x_i}(X_i)]`. -/
theorem tendsto_sampleCapacity {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ}
    {ℳ : Set (ProbabilityMeasure Ω)} {n : ℕ} (hE : SublinearExpSpace 𝓗 E)
    (hrep : CredalRepresented 𝓗 E ℳ) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, X i ∈ 𝓗) (hX_cont : ∀ i, Continuous (X i)) (x : Fin n → ℝ) :
    Tendsto (fun k ↦ E (fun ω ↦ ∏ i : Fin n, pointApprox (x i) k (X i ω))) atTop
      (𝓝 (sampleCapacity ℳ X x)) := by
  rw [credalRepresented_def] at hrep
  obtain ⟨hℳ_ne, hℳ_comp, hrep_eq⟩ := hrep
  let Y : ℕ → (Ω →ᵇ ℝ) := fun k ↦ prodPointApproxBCF X hX_cont x k
  have hY_eq : ∀ k, E (fun ω ↦ ∏ i : Fin n, pointApprox (x i) k (X i ω)) =
      upperExpectation (ProbabilityMeasure.toMeasure '' ℳ) (Y k) := fun k ↦ by
    have hmem : (fun ω ↦ ∏ i : Fin n, pointApprox (x i) k (X i ω)) ∈ 𝓗 :=
      hE.isLipClosed.prod_comp_mem_of_bdd hX (fun i ↦ isBoundedLipFun_pointApprox (x i) k)
    exact (hrep_eq _ hmem).2.2
  have hZ_eq : ∀ ω, (∏ i : Fin n, ({x i} : Set ℝ).indicator (1 : ℝ → ℝ) (X i ω)) =
      ({ω' | ∀ i, X i ω' = x i} : Set Ω).indicator (1 : Ω → ℝ) ω := fun ω ↦ by
    by_cases h : ∀ i, X i ω = x i
    · rw [Set.indicator_of_mem h, Pi.one_apply]
      exact Finset.prod_eq_one fun i _ ↦ by
        rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr (h i)), Pi.one_apply]
    · rw [Set.indicator_of_notMem h]
      push Not at h
      obtain ⟨i₀, hi₀⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i₀)
        (Set.indicator_of_notMem (show X i₀ ω ∉ ({x i₀} : Set ℝ) from hi₀) _)
  have hdhp := dhp_theorem_31 hℳ_ne hℳ_comp (Y := Y)
    (fun k ω ↦ by
      change (∏ i : Fin n, pointApprox (x i) (k + 1) (X i ω)) ≤
        ∏ i : Fin n, pointApprox (x i) k (X i ω)
      exact Finset.prod_le_prod₀
        (fun i _ ↦ pointApprox_nonneg (x i) (k + 1) (X i ω))
        (fun i _ ↦ pointApprox_antitone (x i) (X i ω) (Nat.le_succ k)))
    (m := 0)
    (fun k ω ↦ by
      change 0 ≤ ∏ i : Fin n, pointApprox (x i) k (X i ω)
      exact Finset.prod_nonneg fun i _ ↦ pointApprox_nonneg (x i) k (X i ω))
    (Z := ({ω' | ∀ i, X i ω' = x i} : Set Ω).indicator 1)
    (fun ω ↦ by
      change Tendsto (fun k ↦ ∏ i : Fin n, pointApprox (x i) k (X i ω)) atTop
        (𝓝 (({ω' | ∀ i, X i ω' = x i} : Set Ω).indicator 1 ω))
      rw [← hZ_eq ω]
      exact tendsto_finset_prod_real Finset.univ fun i _ ↦
        tendsto_pointApprox_indicator (x i) (X i ω))
  have hset : ({ω | ∀ i : Fin n, X i ω = x i} : Set Ω) =
      ⋂ i : Fin n, X i ⁻¹' {x i} := by
    ext ω; simp
  have hmeas : MeasurableSet ({ω | ∀ i : Fin n, X i ω = x i} : Set Ω) := by
    rw [hset]
    exact (isClosed_iInter fun i ↦ isClosed_singleton.preimage (hX_cont i)).measurableSet
  rw [upperExpectation_indicator_one _ hmeas, ← sampleCapacity_apply] at hdhp
  simpa only [hY_eq] using hdhp

/-- Factoring the expectation of a product of nonnegative bounded Lipschitz functions of an
independent finite sequence. -/
private theorem expectation_prod_eq_prod_of_indep {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} (hE : SublinearExpSpace 𝓗 E) :
    ∀ {n : ℕ} {X : Fin n → Ω → ℝ}, (∀ i, X i ∈ 𝓗) → IsIndependentFinSeq E X →
      ∀ {φ : Fin n → ℝ → ℝ}, (∀ i, IsBoundedLipFun (φ i)) → (∀ i t, 0 ≤ φ i t) →
        E (fun ω ↦ ∏ i : Fin n, φ i (X i ω)) = ∏ i : Fin n, E (fun ω ↦ φ i (X i ω))
  | 0, _, _, _, _, _, _ => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact hE.map_one
  | 1, X, _, _, φ, _, _ => by
    simp only [Fin.prod_univ_one]
  | m' + 2, X, hX, hind, φ, hφ, hφ_nn => by
    let m : ℕ := m' + 1
    have hm : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le m')
    have hsplit_fun : (fun ω ↦ ∏ i : Fin (m + 1), φ i (X i ω)) =
        fun ω ↦ (∏ i : Fin m, φ i.castSucc (X i.castSucc ω)) *
          φ (Fin.last m) (X (Fin.last m) ω) := by
      ext ω; exact Fin.prod_univ_castSucc _
    change E (fun ω ↦ ∏ i : Fin (m + 1), φ i (X i ω)) =
      ∏ i : Fin (m + 1), E (fun ω ↦ φ i (X i ω))
    rw [hsplit_fun, Fin.prod_univ_castSucc]
    let Ψ : (Fin m → ℝ) × (Fin 1 → ℝ) → ℝ := fun p ↦
      (∏ i : Fin m, φ i.castSucc (p.1 i)) * φ (Fin.last m) (p.2 0)
    have hfst : LipschitzWith 1 (Prod.fst : (Fin m → ℝ) × (Fin 1 → ℝ) → Fin m → ℝ) :=
      LipschitzWith.of_dist_le_mul fun p q ↦ by
        simp [Prod.dist_eq]
    have hsnd : LipschitzWith 1 (Prod.snd : (Fin m → ℝ) × (Fin 1 → ℝ) → Fin 1 → ℝ) :=
      LipschitzWith.of_dist_le_mul fun p q ↦ by
        simp [Prod.dist_eq]
    have hΨ_left : IsBoundedLipFun (fun p : (Fin m → ℝ) × (Fin 1 → ℝ) ↦
        ∏ i : Fin m, φ i.castSucc (p.1 i)) :=
      isBoundedLipFun_prod Finset.univ fun i _ ↦ by
        obtain ⟨hlip, M, hM⟩ := isBoundedLipFun_iff.mp (hφ i.castSucc)
        exact isBoundedLipFun_iff.mpr
          ⟨hlip.comp ((LipschitzWith.eval i).comp hfst), M, fun p ↦ hM (p.1 i)⟩
    have hΨ_right : IsBoundedLipFun (fun p : (Fin m → ℝ) × (Fin 1 → ℝ) ↦
        φ (Fin.last m) (p.2 0)) := by
      obtain ⟨hlip, M, hM⟩ := isBoundedLipFun_iff.mp (hφ (Fin.last m))
      exact isBoundedLipFun_iff.mpr
        ⟨hlip.comp ((LipschitzWith.eval 0).comp hsnd), M, fun p ↦ hM (p.2 0)⟩
    have hΨ_lip : IsLipFun Ψ := (hΨ_left.mul hΨ_right).isLipFun
    have hind_step :=
      isIndependentVec_iff.mp (isIndependentFinSeq_iff.mp hind m (Nat.lt_succ_self m) hm) Ψ hΨ_lip
    change E (fun ω ↦ (∏ i : Fin m, φ i.castSucc (X i.castSucc ω)) *
        φ (Fin.last m) (X (Fin.last m) ω)) =
      E (fun ω ↦ E (fun ω' ↦ (∏ i : Fin m, φ i.castSucc (X i.castSucc ω)) *
        φ (Fin.last m) (X (Fin.last m) ω'))) at hind_step
    rw [hind_step]
    have hlast_mem : (fun ω' ↦ φ (Fin.last m) (X (Fin.last m) ω')) ∈ 𝓗 :=
      hE.isLipClosed.comp_one (hX (Fin.last m)) (hφ (Fin.last m)).isLipFun
    have hinner : (fun ω ↦ E (fun ω' ↦ (∏ i : Fin m, φ i.castSucc (X i.castSucc ω)) *
          φ (Fin.last m) (X (Fin.last m) ω'))) =
        fun ω ↦ E (fun ω' ↦ φ (Fin.last m) (X (Fin.last m) ω')) *
          (∏ i : Fin m, φ i.castSucc (X i.castSucc ω)) := by
      ext ω
      have hc : 0 ≤ ∏ i : Fin m, φ i.castSucc (X i.castSucc ω) :=
        Finset.prod_nonneg fun i _ ↦ hφ_nn i.castSucc _
      rw [hE.map_smul_of_nonneg hc hlast_mem, mul_comm]
    rw [hinner]
    have hd : 0 ≤ E (fun ω' ↦ φ (Fin.last m) (X (Fin.last m) ω')) :=
      hE.nonneg_of_nonneg hlast_mem fun ω' ↦ hφ_nn (Fin.last m) _
    have hprefix_mem : (fun ω ↦ ∏ i : Fin m, φ i.castSucc (X i.castSucc ω)) ∈ 𝓗 :=
      hE.isLipClosed.prod_comp_mem_of_bdd (fun i ↦ hX i.castSucc) (fun i ↦ hφ i.castSucc)
    rw [hE.map_smul_of_nonneg hd hprefix_mem, mul_comm]
    have hind_prefix : IsIndependentFinSeq E (fun i : Fin m ↦ X i.castSucc) :=
      isIndependentFinSeq_iff.mpr fun k hk hk1 ↦
        isIndependentFinSeq_iff.mp hind k (hk.trans (Nat.lt_succ_self m)) hk1
    rw [expectation_prod_eq_prod_of_indep hE (fun i ↦ hX i.castSucc) hind_prefix
      (fun i ↦ hφ i.castSucc) (fun i ↦ hφ_nn i.castSucc)]

/-- **Factorization of sample capacity under independence**: for an independent sequence
`X₀, ..., X_{n-1}` of continuous variables in a credally represented sublinear expectation space,
the joint point-sample capacity factors as the product of the marginal point capacities. -/
theorem sampleCapacity_eq_prod_of_indep {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ}
    {ℳ : Set (ProbabilityMeasure Ω)} {n : ℕ} (hE : SublinearExpSpace 𝓗 E)
    (hrep : CredalRepresented 𝓗 E ℳ) {X : Fin n → Ω → ℝ}
    (hX : ∀ i, X i ∈ 𝓗) (hX_cont : ∀ i, Continuous (X i))
    (hind : IsIndependentFinSeq E X) (x : Fin n → ℝ) :
    sampleCapacity ℳ X x = ∏ i : Fin n, singleCapacity ℳ (X i) (x i) := by
  have hlim_joint := tendsto_sampleCapacity hE hrep hX hX_cont x
  have hlim_prod :
      Tendsto (fun k ↦ ∏ i : Fin n, E (fun ω ↦ pointApprox (x i) k (X i ω))) atTop
        (𝓝 (∏ i : Fin n, singleCapacity ℳ (X i) (x i))) :=
    tendsto_finset_prod_real Finset.univ fun i _ ↦
      tendsto_singleCapacity hE hrep (hX i) (hX_cont i) (x i)
  have hfactor : ∀ k, E (fun ω ↦ ∏ i : Fin n, pointApprox (x i) k (X i ω)) =
      ∏ i : Fin n, E (fun ω ↦ pointApprox (x i) k (X i ω)) := fun k ↦
    expectation_prod_eq_prod_of_indep hE hX hind
      (fun i ↦ isBoundedLipFun_pointApprox (x i) k)
      (fun i t ↦ pointApprox_nonneg (x i) k t)
  simp_rw [hfactor] at hlim_joint
  exact tendsto_nhds_unique hlim_joint hlim_prod

/-- Explicit marginal point capacity of a 1D maximal random variable: `1` on `[μ_lo, μ_hi]` and
`0` outside. -/
theorem singleCapacity_maximal {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ}
    {ℳ : Set (ProbabilityMeasure Ω)} {μ_lo μ_hi : ℝ}
    (hE : SublinearExpSpace 𝓗 E) (hrep : CredalRepresented 𝓗 E ℳ)
    {X : Ω → ℝ} (hX : X ∈ 𝓗) (hmax : IsMaximal1D E μ_lo μ_hi X) (x_star : ℝ) :
    singleCapacity ℳ X x_star = if x_star ∈ Set.Icc μ_lo μ_hi then 1 else 0 := by
  rw [credalRepresented_def] at hrep
  obtain ⟨hℳ_ne, _, hrep_eq⟩ := hrep
  obtain ⟨hμ_le, hmax_eq⟩ := isMaximal1D_iff.mp hmax
  have hne : (Set.Icc μ_lo μ_hi).Nonempty := Set.nonempty_Icc.mpr hμ_le
  by_cases hx : x_star ∈ Set.Icc μ_lo μ_hi
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)]
    let φ : ℝ → ℝ := fun t ↦ -|t - x_star|
    have hφ_lip : IsLipFun φ := ((isLipFun_id.sub (isLipFun_const x_star)).abs).neg
    have hf_mem : (fun ω ↦ φ (X ω)) ∈ 𝓗 := hE.isLipClosed.comp_one hX hφ_lip
    have hE_zero : E (fun ω ↦ φ (X ω)) = 0 := by
      rw [hmax_eq φ hφ_lip]
      refine le_antisymm ?_ ?_
      · refine csSup_le (hne.image φ) ?_
        rintro _ ⟨t, _, rfl⟩
        exact neg_nonpos.mpr (abs_nonneg _)
      · have hbdd : BddAbove (φ '' Set.Icc μ_lo μ_hi) := ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [φ]⟩
        have h0 : φ x_star = 0 := by simp [φ]
        rw [← h0]
        exact le_csSup hbdd ⟨x_star, hx, rfl⟩
    obtain ⟨P, hP, hP_eq⟩ := (hrep_eq _ hf_mem).2.1
    have hP_int : Integrable (fun ω ↦ |X ω - x_star|) (P : Measure Ω) := by
      have heq : (fun ω ↦ |X ω - x_star|) = fun ω ↦ -φ (X ω) := by ext ω; simp [φ]
      rw [heq]; exact ((hrep_eq _ hf_mem).1 P hP).neg
    have hP_abs_zero : ∫ ω, |X ω - x_star| ∂(P : Measure Ω) = 0 := by
      have heq : (fun ω ↦ |X ω - x_star|) = fun ω ↦ -φ (X ω) := by ext ω; simp [φ]
      rw [heq, integral_neg, ← hP_eq, hE_zero, neg_zero]
    have hae : ∀ᵐ ω ∂(P : Measure Ω), X ω = x_star := by
      have h := (integral_eq_zero_iff_of_nonneg (fun _ ↦ abs_nonneg _) hP_int).mp hP_abs_zero
      filter_upwards [h] with ω hω
      exact sub_eq_zero.mp (abs_eq_zero.mp hω)
    have hcompl_zero : (P : Measure Ω) {ω | X ω = x_star}ᶜ = 0 := ae_iff.mp hae
    have hP_real_one : (P : Measure Ω).real {ω | X ω = x_star} = 1 := by
      have h_eq_one : (P : Measure Ω) {ω | X ω = x_star} = 1 := by
        refine le_antisymm (measure_mono (Set.subset_univ _) |>.trans_eq measure_univ) ?_
        have h1 : (1 : ENNReal) = (P : Measure Ω) ({ω | X ω = x_star} ∪ {ω | X ω = x_star}ᶜ) := by
          rw [Set.union_compl_self, measure_univ]
        exact h1.le.trans ((measure_union_le _ _).trans_eq (by rw [hcompl_zero, add_zero]))
      simp [Measure.real, h_eq_one]
    rw [singleCapacity_apply, upperProb_apply]
    have hbdd : BddAbove ((fun μ : Measure Ω ↦ μ.real {ω | X ω = x_star}) ''
        (ProbabilityMeasure.toMeasure '' ℳ)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨μ, ⟨Q, _, rfl⟩, rfl⟩
      exact measureReal_le_one
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, ⟨(P : Measure Ω), ⟨P, hP, rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨μ, ⟨Q, _, rfl⟩, rfl⟩
      exact measureReal_le_one
    · rw [← hP_real_one]
      exact le_csSup hbdd ⟨(P : Measure Ω), ⟨P, hP, rfl⟩, rfl⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]
    have hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Set.Icc μ_lo μ_hi, δ ≤ |y - x_star| := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hx
      rcases hx with hlt | hgt
      · refine ⟨μ_lo - x_star, sub_pos.mpr hlt, fun y hy ↦ ?_⟩
        rw [abs_of_nonneg (by linarith [hy.1])]
        linarith [hy.1]
      · refine ⟨x_star - μ_hi, sub_pos.mpr hgt, fun y hy ↦ ?_⟩
        rw [abs_of_nonpos (by linarith [hy.2])]
        linarith [hy.2]
    obtain ⟨δ, hδ_pos, hδ⟩ := hsep
    have hupper : Tendsto (fun k : ℕ ↦ 1 / (1 + (k : ℝ) * δ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_left atTop 1
          (Tendsto.atTop_mul_const hδ_pos tendsto_natCast_atTop_atTop))
    have hzero : Tendsto (fun k ↦ sSup (pointApprox x_star k '' Set.Icc μ_lo μ_hi)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun k ↦ by
          have hbdd : BddAbove (pointApprox x_star k '' Set.Icc μ_lo μ_hi) :=
            ⟨1, by rintro _ ⟨y, _, rfl⟩; exact pointApprox_le_one x_star k y⟩
          exact (pointApprox_nonneg x_star k μ_lo).trans
            (le_csSup hbdd ⟨μ_lo, ⟨le_rfl, hμ_le⟩, rfl⟩))
        (fun k ↦ csSup_le (hne.image _) fun _ ⟨y, hy, hyEq⟩ ↦ by
          rw [← hyEq, pointApprox_apply]
          have hpos : (0 : ℝ) < 1 + (k : ℝ) * δ := by positivity
          have hle : 1 + (k : ℝ) * δ ≤ 1 + (k : ℝ) * |y - x_star| := by
            gcongr; exact hδ y hy
          exact one_div_le_one_div_of_le hpos hle)
    have hle_k : ∀ k : ℕ, singleCapacity ℳ X x_star ≤
        sSup (pointApprox x_star k '' Set.Icc μ_lo μ_hi) := fun k ↦ by
      let g : Ω → ℝ := fun ω ↦ pointApprox x_star k (X ω)
      have hg_mem : g ∈ 𝓗 :=
        hE.isLipClosed.comp_one hX (isBoundedLipFun_pointApprox x_star k).isLipFun
      have hbdd_g : BddAbove ((fun μ : Measure Ω ↦ ∫ ω, g ω ∂μ) ''
          (ProbabilityMeasure.toMeasure '' ℳ)) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨μ, ⟨Q, hQ, rfl⟩, rfl⟩
        have h1 : ∫ ω, g ω ∂(Q : Measure Ω) ≤ ∫ _ω, (1 : ℝ) ∂(Q : Measure Ω) :=
          integral_mono ((hrep_eq g hg_mem).1 Q hQ) (integrable_const _) fun ω ↦
            pointApprox_le_one x_star k (X ω)
        simpa using h1
      rw [singleCapacity_apply, upperProb_apply]
      obtain ⟨P₀, hP₀⟩ := hℳ_ne
      refine csSup_le ⟨_, ⟨(P₀ : Measure Ω), ⟨P₀, hP₀, rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨μ, ⟨P, hP, rfl⟩, rfl⟩
      have hg_int : Integrable g (P : Measure Ω) := (hrep_eq g hg_mem).1 P hP
      have hmeas_le : (P : Measure Ω) {ω | X ω = x_star} ≤
          ∫⁻ ω, ENNReal.ofReal (g ω) ∂(P : Measure Ω) := by
        have hsub : {ω | X ω = x_star} ⊆ {ω | (1 : ENNReal) ≤ ENNReal.ofReal (g ω)} := fun ω hω ↦ by
          change X ω = x_star at hω
          change (1 : ENNReal) ≤ ENNReal.ofReal (g ω)
          simp [g, hω]
        have h1 := (measure_mono hsub).trans (by
          simpa using mul_meas_ge_le_lintegral₀
            (hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal) 1)
        exact h1
      have hreal_le : (P : Measure Ω).real {ω | X ω = x_star} ≤ ∫ ω, g ω ∂(P : Measure Ω) := by
        have hint_eq : ∫⁻ ω, ENNReal.ofReal (g ω) ∂(P : Measure Ω) =
            ENNReal.ofReal (∫ ω, g ω ∂(P : Measure Ω)) :=
          (ofReal_integral_eq_lintegral_ofReal hg_int
            (ae_of_all _ fun ω ↦ pointApprox_nonneg x_star k (X ω))).symm
        rw [hint_eq] at hmeas_le
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne hmeas_le
        rwa [ENNReal.toReal_ofReal
          (integral_nonneg fun ω ↦ pointApprox_nonneg x_star k (X ω))] at h2
      have hP_le_E : ∫ ω, g ω ∂(P : Measure Ω) ≤ E g := by
        rw [(hrep_eq g hg_mem).2.2, upperExpectation_apply]
        exact le_csSup hbdd_g ⟨(P : Measure Ω), ⟨P, hP, rfl⟩, rfl⟩
      rw [hmax_eq _ (isBoundedLipFun_pointApprox x_star k).isLipFun] at hP_le_E
      exact hreal_le.trans hP_le_E
    have hnonneg : 0 ≤ singleCapacity ℳ X x_star := by
      rw [singleCapacity_apply, upperProb_apply]
      obtain ⟨P₀, hP₀⟩ := hℳ_ne
      have hbdd : BddAbove ((fun μ : Measure Ω ↦ μ.real {ω | X ω = x_star}) ''
          (ProbabilityMeasure.toMeasure '' ℳ)) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨μ, ⟨Q, _, rfl⟩, rfl⟩
        exact measureReal_le_one
      exact ENNReal.toReal_nonneg.trans
        (le_csSup hbdd ⟨(P₀ : Measure Ω), ⟨P₀, hP₀, rfl⟩, rfl⟩)
    exact le_antisymm
      (le_of_tendsto_of_tendsto tendsto_const_nhds hzero (Eventually.of_forall hle_k)) hnonneg

/-- Dirac-measure supremum representation of the marginal point capacity for a 1D maximal random
variable. -/
theorem singleCapacity_eq_dirac_max {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ}
    {ℳ : Set (ProbabilityMeasure Ω)} {μ_lo μ_hi : ℝ}
    (hE : SublinearExpSpace 𝓗 E) (hrep : CredalRepresented 𝓗 E ℳ)
    {X : Ω → ℝ} (hX : X ∈ 𝓗)
    (hmax : IsMaximal1D E μ_lo μ_hi X) (x_star : ℝ) :
    singleCapacity ℳ X x_star =
      sSup ((fun μ ↦ (Measure.dirac μ).real {x_star}) '' Set.Icc μ_lo μ_hi) := by
  have hμ_le : μ_lo ≤ μ_hi := (isMaximal1D_iff.mp hmax).1
  rw [singleCapacity_maximal hE hrep hX hmax x_star]
  have hdirac_real : ∀ μ : ℝ,
      (Measure.dirac μ).real {x_star} = if μ = x_star then 1 else 0 := fun μ ↦ by
    rw [Measure.real, Measure.dirac_apply' μ (measurableSet_singleton x_star)]
    by_cases h : μ = x_star
    · subst h; simp
    · simp [h]
  simp_rw [hdirac_real]
  have hne : (Set.Icc μ_lo μ_hi).Nonempty := Set.nonempty_Icc.mpr hμ_le
  have hbdd : BddAbove ((fun μ : ℝ ↦ if μ = x_star then (1 : ℝ) else 0) '' Set.Icc μ_lo μ_hi) :=
    ⟨1, by rintro _ ⟨μ, _, rfl⟩; dsimp only; split_ifs <;> norm_num⟩
  by_cases hx : x_star ∈ Set.Icc μ_lo μ_hi
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)]
    refine le_antisymm ?_ ?_
    · exact le_csSup hbdd ⟨x_star, hx, by simp⟩
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨μ, _, rfl⟩
      dsimp only
      split_ifs <;> norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]
    refine le_antisymm ?_ ?_
    · refine le_csSup hbdd ⟨μ_lo, ⟨le_rfl, hμ_le⟩, ?_⟩
      dsimp only
      exact ite_eq_right_iff.mpr fun heq ↦ (hx (heq ▸ ⟨le_rfl, hμ_le⟩)).elim
    · refine csSup_le (hne.image _) ?_
      rintro _ ⟨μ, hμ, rfl⟩
      dsimp only
      have hne_x : μ ≠ x_star := fun heq ↦ hx (heq ▸ hμ)
      simp [hne_x]

end SampleCapacityFactorization

/-! ### 5. Minimax MLE for i.i.d. maximal samples (Theorem 3.4) -/

section MinimaxMLE

/-- Sample minimum `min {x₀, ..., x_{n-1}}` of a nonempty finite sample. -/
def sampleMin {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x

/-- Definitional unfolding of `sampleMin`. -/
theorem sampleMin_def {n : ℕ} (hn : 0 < n) :
    sampleMin hn = fun x ↦ Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by rfl

/-- Sample maximum `max {x₀, ..., x_{n-1}}` of a nonempty finite sample. -/
def sampleMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x

/-- Definitional unfolding of `sampleMax`. -/
theorem sampleMax_def {n : ℕ} (hn : 0 < n) :
    sampleMax hn = fun x ↦ Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by rfl

/-- Every sample entry is bounded below by `sampleMin`. -/
theorem sampleMin_le {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) :
    sampleMin hn x ≤ x i :=
  Finset.inf'_le x (Finset.mem_univ i)

/-- Every sample entry is bounded above by `sampleMax`. -/
theorem le_sampleMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (i : Fin n) :
    x i ≤ sampleMax hn x :=
  Finset.le_sup' x (Finset.mem_univ i)

/-- `sampleMin` is attained at some coordinate. -/
theorem exists_eq_sampleMin {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ i : Fin n, x i = sampleMin hn x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
  exact ⟨i, hi.symm⟩

/-- `sampleMax` is attained at some coordinate. -/
theorem exists_eq_sampleMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ i : Fin n, x i = sampleMax hn x := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x
  exact ⟨i, hi.symm⟩

/-- For any nonempty sample, `sampleMin hn x ≤ sampleMax hn x`. -/
theorem sampleMin_le_sampleMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    sampleMin hn x ≤ sampleMax hn x :=
  (sampleMin_le hn x ⟨0, hn⟩).trans (le_sampleMax hn x ⟨0, hn⟩)

/-- All coordinates lie in `[μ_lo, μ_hi]` (with `μ_lo ≤ μ_hi`) if and only if
`μ_lo ≤ sampleMin hn x` and `sampleMax hn x ≤ μ_hi`. -/
theorem mem_Icc_iff_sampleMin_sampleMax {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (μ_lo μ_hi : ℝ) :
    (μ_lo ≤ μ_hi ∧ ∀ i, x i ∈ Set.Icc μ_lo μ_hi) ↔
      μ_lo ≤ sampleMin hn x ∧ sampleMax hn x ≤ μ_hi := by
  constructor
  · rintro ⟨_, hall⟩
    refine ⟨Finset.le_inf' _ _ fun i _ ↦ (hall i).1, Finset.sup'_le _ _ fun i _ ↦ (hall i).2⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨hlo.trans ((sampleMin_le_sampleMax hn x).trans hhi), fun i ↦
      ⟨hlo.trans (sampleMin_le hn x i), (le_sampleMax hn x i).trans hhi⟩⟩

/-- Explicit likelihood evaluation for i.i.d. maximal samples: the joint sample capacity equals
`maximalLikelihood x μ_lo μ_hi`. -/
theorem sampleCapacity_eq_maximalLikelihood {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {𝓗 : Submodule ℝ (Ω → ℝ)} {E : (Ω → ℝ) → ℝ}
    {ℳ : Set (ProbabilityMeasure Ω)} {n : ℕ} (hn : 0 < n) {μ_lo μ_hi : ℝ}
    (hE : SublinearExpSpace 𝓗 E) (hrep : CredalRepresented 𝓗 E ℳ)
    {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ 𝓗)
    (hiid : IsIIDFinSeq E X) (hmax : IsMaximal1D E μ_lo μ_hi (X ⟨0, hn⟩))
    (x : Fin n → ℝ) :
    sampleCapacity ℳ X x = maximalLikelihood x μ_lo μ_hi := by
  have hrep' := hrep
  rw [credalRepresented_def] at hrep'
  obtain ⟨hℳ_ne, _, hrep_eq⟩ := hrep'
  obtain ⟨hind, hid⟩ := isIIDFinSeq_iff.mp hiid
  obtain ⟨hμ_le, hmax_eq⟩ := isMaximal1D_iff.mp hmax
  have hmax_all : ∀ i : Fin n, IsMaximal1D E μ_lo μ_hi (X i) := fun i ↦
    isMaximal1D_iff.mpr
      ⟨hμ_le, fun φ hφ ↦ (identicallyDistributed_iff.mp (hid i ⟨0, hn⟩) φ hφ).trans (hmax_eq φ hφ)⟩
  rw [maximalLikelihood_apply]
  by_cases hall : ∀ i, x i ∈ Set.Icc μ_lo μ_hi
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hμ_le, hall⟩).elim)]
    have hE_prefix : ∀ (m : ℕ) (hm : m ≤ n),
        E (fun ω ↦ -∑ i : Fin m, |X ⟨i.1, i.2.trans_le hm⟩ ω - x ⟨i.1, i.2.trans_le hm⟩|) = 0 := by
      intro m
      induction m with
      | zero =>
        intro hm
        have heq : (fun ω ↦ -∑ i : Fin 0,
              |X ⟨i.1, i.2.trans_le hm⟩ ω - x ⟨i.1, i.2.trans_le hm⟩|) = 0 := by
          ext ω; simp
        rw [heq]; exact hE.map_zero
      | succ m ih =>
        intro hm
        have hm_le : m ≤ n := Nat.le_of_succ_le hm
        have hm_lt : m < n := hm
        have hsingle_m :
            E (fun ω' ↦ -|X ⟨m, hm_lt⟩ ω' - x ⟨m, hm_lt⟩|) = 0 := by
          let φ : ℝ → ℝ := fun t ↦ -|t - x ⟨m, hm_lt⟩|
          have hφ_lip : IsLipFun φ := ((isLipFun_id.sub (isLipFun_const _)).abs).neg
          rw [(isMaximal1D_iff.mp (hmax_all ⟨m, hm_lt⟩)).2 φ hφ_lip]
          refine le_antisymm ?_ ?_
          · refine csSup_le ((Set.nonempty_Icc.mpr hμ_le).image φ) ?_
            rintro _ ⟨t, _, rfl⟩
            exact neg_nonpos.mpr (abs_nonneg _)
          · have hbdd : BddAbove (φ '' Set.Icc μ_lo μ_hi) :=
              ⟨0, by rintro _ ⟨_, _, rfl⟩; simp [φ]⟩
            have h0 : φ (x ⟨m, hm_lt⟩) = 0 := by simp [φ]
            rw [← h0]
            exact le_csSup hbdd ⟨x ⟨m, hm_lt⟩, hall ⟨m, hm_lt⟩, rfl⟩
        by_cases hm0 : m = 0
        · subst hm0
          have heq : (fun ω ↦ -∑ i : Fin 1, |X ⟨i.1, i.2.trans_le hm⟩ ω -
                x ⟨i.1, i.2.trans_le hm⟩|) =
              fun ω ↦ -|X ⟨0, hm_lt⟩ ω - x ⟨0, hm_lt⟩| := by
            ext ω; simp
          rw [heq]; exact hsingle_m
        · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
          let ψ : (Fin m → ℝ) × (Fin 1 → ℝ) → ℝ := fun p ↦
            (-∑ i : Fin m, |p.1 i - x ⟨i.1, i.2.trans_le hm_le⟩|) +
              (-|p.2 0 - x ⟨m, hm_lt⟩|)
          have hfst : LipschitzWith 1 (Prod.fst : (Fin m → ℝ) × (Fin 1 → ℝ) → Fin m → ℝ) :=
            LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Prod.dist_eq]
          have hsnd : LipschitzWith 1 (Prod.snd : (Fin m → ℝ) × (Fin 1 → ℝ) → Fin 1 → ℝ) :=
            LipschitzWith.of_dist_le_mul fun p q ↦ by simp [Prod.dist_eq]
          have hψ_lip : IsLipFun ψ := by
            have h1 : IsLipFun (fun p : (Fin m → ℝ) × (Fin 1 → ℝ) ↦
                -∑ i : Fin m, |p.1 i - x ⟨i.1, i.2.trans_le hm_le⟩|) :=
              (isLipFun_sum Finset.univ fun i _ ↦
                ((isLipFun_iff.mpr ⟨_, (LipschitzWith.eval i).comp hfst⟩).sub
                  (isLipFun_const _)).abs).neg
            have h2 : IsLipFun (fun p : (Fin m → ℝ) × (Fin 1 → ℝ) ↦
                -|p.2 0 - x ⟨m, hm_lt⟩|) :=
              ((isLipFun_iff.mpr ⟨_, (LipschitzWith.eval 0).comp hsnd⟩).sub
                (isLipFun_const _)).abs.neg
            exact h1.add h2
          have heq_sum : (fun ω ↦ -∑ i : Fin (m + 1),
                |X ⟨i.1, i.2.trans_le hm⟩ ω - x ⟨i.1, i.2.trans_le hm⟩|) =
              fun ω ↦ ψ (fun i : Fin m ↦ X ⟨i.1, i.2.trans hm_lt⟩ ω,
                fun _ ↦ X ⟨m, hm_lt⟩ ω) := by
            ext ω
            dsimp only [ψ]
            rw [Fin.sum_univ_castSucc, neg_add_rev, add_comm]
            rfl
          rw [heq_sum,
            isIndependentVec_iff.mp (isIndependentFinSeq_iff.mp hind m hm_lt hm1) ψ hψ_lip]
          have hinner_eq : (fun ω ↦ E (fun ω' ↦ ψ (fun i : Fin m ↦ X ⟨i.1, i.2.trans hm_lt⟩ ω,
                fun _ ↦ X ⟨m, hm_lt⟩ ω'))) =
              fun ω ↦ -∑ i : Fin m,
                |X ⟨i.1, i.2.trans_le hm_le⟩ ω - x ⟨i.1, i.2.trans_le hm_le⟩| := by
            ext ω
            let f_m : Ω → ℝ := fun ω' ↦ -|X ⟨m, hm_lt⟩ ω' - x ⟨m, hm_lt⟩|
            have hf_m_mem : f_m ∈ 𝓗 :=
              hE.isLipClosed.comp_one (hX ⟨m, hm_lt⟩)
                (((isLipFun_id.sub (isLipFun_const _)).abs).neg)
            have hrew : (fun ω' ↦ ψ (fun i : Fin m ↦ X ⟨i.1, i.2.trans hm_lt⟩ ω,
                  fun _ ↦ X ⟨m, hm_lt⟩ ω')) =
                fun ω' ↦ f_m ω' + (-∑ i : Fin m,
                  |X ⟨i.1, i.2.trans_le hm_le⟩ ω - x ⟨i.1, i.2.trans_le hm_le⟩|) := by
              ext ω'; dsimp only [ψ, f_m]; rw [add_comm]
            rw [hrew, hE.map_add_const hf_m_mem, hsingle_m, zero_add]
          rw [hinner_eq]
          exact ih hm_le
    let f : Ω → ℝ := fun ω ↦ -∑ i : Fin n, |X i ω - x i|
    have hf_lip : IsLipFun (fun v : Fin n → ℝ ↦ -∑ i : Fin n, |v i - x i|) :=
      (isLipFun_sum Finset.univ fun i _ ↦ ((isLipFun_coord i).sub (isLipFun_const _)).abs).neg
    have hf_mem : f ∈ 𝓗 := isLipClosed_iff.mp hE.isLipClosed n X _ hX hf_lip
    have hf_zero : E f = 0 := by
      simpa [f] using hE_prefix n le_rfl
    obtain ⟨P, hP, hP_eq⟩ := (hrep_eq f hf_mem).2.1
    have hP_int : Integrable (fun ω ↦ ∑ i : Fin n, |X i ω - x i|) (P : Measure Ω) := by
      have heq : (fun ω ↦ ∑ i : Fin n, |X i ω - x i|) = fun ω ↦ -f ω := by ext ω; simp [f]
      rw [heq]; exact ((hrep_eq f hf_mem).1 P hP).neg
    have hP_sum_zero : ∫ ω, (∑ i : Fin n, |X i ω - x i|) ∂(P : Measure Ω) = 0 := by
      have heq : (fun ω ↦ ∑ i : Fin n, |X i ω - x i|) = fun ω ↦ -f ω := by ext ω; simp [f]
      rw [heq, integral_neg, ← hP_eq, hf_zero, neg_zero]
    have hae : ∀ᵐ ω ∂(P : Measure Ω), ∀ i : Fin n, X i ω = x i := by
      have h := (integral_eq_zero_iff_of_nonneg
        (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hP_int).mp hP_sum_zero
      filter_upwards [h] with ω hω i
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ abs_nonneg (X j ω - x j)).mp hω i
        (Finset.mem_univ i)
      exact sub_eq_zero.mp (abs_eq_zero.mp hterm)
    have hcompl_zero : (P : Measure Ω) {ω | ∀ i, X i ω = x i}ᶜ = 0 := ae_iff.mp hae
    have hP_real_one : (P : Measure Ω).real {ω | ∀ i, X i ω = x i} = 1 := by
      have h_eq_one : (P : Measure Ω) {ω | ∀ i, X i ω = x i} = 1 := by
        refine le_antisymm (measure_mono (Set.subset_univ _) |>.trans_eq measure_univ) ?_
        have h1 : (1 : ENNReal) =
            (P : Measure Ω) ({ω | ∀ i, X i ω = x i} ∪ {ω | ∀ i, X i ω = x i}ᶜ) := by
          rw [Set.union_compl_self, measure_univ]
        exact h1.le.trans ((measure_union_le _ _).trans_eq (by rw [hcompl_zero, add_zero]))
      simp [Measure.real, h_eq_one]
    rw [sampleCapacity_apply, upperProb_apply]
    have hbdd : BddAbove ((fun μ : Measure Ω ↦ μ.real {ω | ∀ i, X i ω = x i}) ''
        (ProbabilityMeasure.toMeasure '' ℳ)) := by
      refine ⟨1, ?_⟩
      rintro _ ⟨μ, ⟨Q, _, rfl⟩, rfl⟩
      exact measureReal_le_one
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨_, ⟨(P : Measure Ω), ⟨P, hP, rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨μ, ⟨Q, _, rfl⟩, rfl⟩
      exact measureReal_le_one
    · rw [← hP_real_one]
      exact le_csSup hbdd ⟨(P : Measure Ω), ⟨P, hP, rfl⟩, rfl⟩
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hall h.2).elim)]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hle_single : sampleCapacity ℳ X x ≤ singleCapacity ℳ (X i₀) (x i₀) := by
      rw [sampleCapacity_apply, singleCapacity_apply, upperProb_apply, upperProb_apply]
      obtain ⟨P₀, hP₀⟩ := hℳ_ne
      have hbdd : BddAbove ((fun μ : Measure Ω ↦ μ.real {ω | X i₀ ω = x i₀}) ''
          (ProbabilityMeasure.toMeasure '' ℳ)) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨μ, ⟨Q, _, rfl⟩, rfl⟩
        exact measureReal_le_one
      refine csSup_le ⟨_, ⟨(P₀ : Measure Ω), ⟨P₀, hP₀, rfl⟩, rfl⟩⟩ ?_
      rintro _ ⟨μ, ⟨Q, hQ, rfl⟩, rfl⟩
      have hmono : (Q : Measure Ω).real {ω | ∀ i, X i ω = x i} ≤
          (Q : Measure Ω).real {ω | X i₀ ω = x i₀} :=
        measureReal_mono (fun _ hω ↦ hω i₀)
      exact hmono.trans (le_csSup hbdd ⟨(Q : Measure Ω), ⟨Q, hQ, rfl⟩, rfl⟩)
    have hsingle0 : singleCapacity ℳ (X i₀) (x i₀) = 0 := by
      rw [singleCapacity_maximal hE hrep (hX i₀) (hmax_all i₀) (x i₀)]
      exact ite_eq_right_iff.mpr fun h ↦ (hi₀ h).elim
    have hnonneg : 0 ≤ sampleCapacity ℳ X x := by
      rw [sampleCapacity_apply, upperProb_apply]
      obtain ⟨P₀, hP₀⟩ := hℳ_ne
      have hbdd : BddAbove ((fun μ : Measure Ω ↦ μ.real {ω | ∀ i, X i ω = x i}) ''
          (ProbabilityMeasure.toMeasure '' ℳ)) := by
        refine ⟨1, ?_⟩
        rintro _ ⟨μ, ⟨Q, _, rfl⟩, rfl⟩
        exact measureReal_le_one
      exact ENNReal.toReal_nonneg.trans
        (le_csSup hbdd ⟨(P₀ : Measure Ω), ⟨P₀, hP₀, rfl⟩, rfl⟩)
    exact le_antisymm (hle_single.trans hsingle0.le) hnonneg

/-- `(sampleMin hn x, sampleMax hn x)` is a minimax MLE for `maximalLikelihood x`. -/
theorem isMinimaxMLE_maximalLikelihood {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    IsMinimaxMLE (maximalLikelihood x) (sampleMin hn x) (sampleMax hn x) := by
  have hat_cond : sampleMin hn x ≤ sampleMax hn x ∧
      ∀ i, x i ∈ Set.Icc (sampleMin hn x) (sampleMax hn x) :=
    (mem_Icc_iff_sampleMin_sampleMax hn x (sampleMin hn x) (sampleMax hn x)).mpr ⟨le_rfl, le_rfl⟩
  have hat_val : maximalLikelihood x (sampleMin hn x) (sampleMax hn x) = 1 := by
    rw [maximalLikelihood_apply]
    exact ite_eq_left_iff.mpr fun h ↦ (h hat_cond).elim
  rw [isMinimaxMLE_iff]
  refine ⟨sampleMin_le_sampleMax hn x, fun μ_lo μ_hi _ ↦ ?_, fun μ_lo μ_hi _ heq ↦ ?_⟩
  · rw [hat_val, maximalLikelihood_apply]
    split_ifs <;> norm_num
  · rw [hat_val, maximalLikelihood_apply] at heq
    have hcond_raw : μ_lo ≤ μ_hi ∧ ∀ i, x i ∈ Set.Icc μ_lo μ_hi := by
      by_contra hnot
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim] at heq
      norm_num at heq
    have hcond := (mem_Icc_iff_sampleMin_sampleMax hn x μ_lo μ_hi).mp hcond_raw
    linarith [hcond.1, hcond.2]

/-- Uniqueness of the minimax MLE for `maximalLikelihood x`: any minimax MLE equals
`(sampleMin hn x, sampleMax hn x)`. -/
theorem eq_sampleMin_sampleMax_of_isMinimaxMLE {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    {μ_lo μ_hi : ℝ} (h : IsMinimaxMLE (maximalLikelihood x) μ_lo μ_hi) :
    μ_lo = sampleMin hn x ∧ μ_hi = sampleMax hn x := by
  obtain ⟨_, hmax_like, hmin_width⟩ := isMinimaxMLE_iff.mp h
  have hat_cond : sampleMin hn x ≤ sampleMax hn x ∧
      ∀ i, x i ∈ Set.Icc (sampleMin hn x) (sampleMax hn x) :=
    (mem_Icc_iff_sampleMin_sampleMax hn x (sampleMin hn x) (sampleMax hn x)).mpr ⟨le_rfl, le_rfl⟩
  have hat_val : maximalLikelihood x (sampleMin hn x) (sampleMax hn x) = 1 := by
    rw [maximalLikelihood_apply]
    exact ite_eq_left_iff.mpr fun hnot ↦ (hnot hat_cond).elim
  have hge : 1 ≤ maximalLikelihood x μ_lo μ_hi :=
    hat_val ▸ hmax_like (sampleMin hn x) (sampleMax hn x) (sampleMin_le_sampleMax hn x)
  have hle : maximalLikelihood x μ_lo μ_hi ≤ 1 := by
    rw [maximalLikelihood_apply]
    split_ifs <;> norm_num
  have heq : maximalLikelihood x μ_lo μ_hi = 1 := le_antisymm hle hge
  have hcond_raw : μ_lo ≤ μ_hi ∧ ∀ i, x i ∈ Set.Icc μ_lo μ_hi := by
    rw [maximalLikelihood_apply] at heq
    by_contra hnot
    rw [ite_eq_right_iff.mpr fun hc ↦ (hnot hc).elim] at heq
    norm_num at heq
  have hcond := (mem_Icc_iff_sampleMin_sampleMax hn x μ_lo μ_hi).mp hcond_raw
  have hwidth : μ_hi - μ_lo ≤ sampleMax hn x - sampleMin hn x :=
    hmin_width (sampleMin hn x) (sampleMax hn x) (sampleMin_le_sampleMax hn x)
      (hat_val.trans heq.symm)
  exact ⟨by linarith [hcond.1, hcond.2], by linarith [hcond.1, hcond.2]⟩

/-- **Parametric-family minimax MLE theorem** for i.i.d. maximal samples: if a parametric family
of credally represented sublinear expectation spaces satisfies the i.i.d. maximal model for every
`μ_lo ≤ μ_hi`, then `(sampleMin hn x, sampleMax hn x)` is the unique minimax MLE of the sample
capacity likelihood. -/
theorem thmle_parametric {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {n : ℕ} (hn : 0 < n)
    {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : ℝ → ℝ → (Ω → ℝ) → ℝ}
    {ℳ : ℝ → ℝ → Set (ProbabilityMeasure Ω)}
    {X : Fin n → Ω → ℝ}
    (hX : ∀ i, X i ∈ 𝓗)
    (hfam : ∀ μ_lo μ_hi, μ_lo ≤ μ_hi →
      SublinearExpSpace 𝓗 (E μ_lo μ_hi) ∧
      CredalRepresented 𝓗 (E μ_lo μ_hi) (ℳ μ_lo μ_hi) ∧
      IsIIDFinSeq (E μ_lo μ_hi) X ∧
      IsMaximal1D (E μ_lo μ_hi) μ_lo μ_hi (X ⟨0, hn⟩))
    (x : Fin n → ℝ) :
    IsMinimaxMLE (fun μ_lo μ_hi ↦ sampleCapacity (ℳ μ_lo μ_hi) X x)
      (sampleMin hn x) (sampleMax hn x) ∧
    ∀ μ_lo μ_hi,
      IsMinimaxMLE (fun μ_lo μ_hi ↦ sampleCapacity (ℳ μ_lo μ_hi) X x) μ_lo μ_hi →
      μ_lo = sampleMin hn x ∧ μ_hi = sampleMax hn x := by
  have heq : ∀ μ_lo μ_hi, μ_lo ≤ μ_hi →
      sampleCapacity (ℳ μ_lo μ_hi) X x = maximalLikelihood x μ_lo μ_hi := fun μ_lo μ_hi hle ↦ by
    obtain ⟨hE, hrep, hiid, hmax⟩ := hfam μ_lo μ_hi hle
    exact sampleCapacity_eq_maximalLikelihood hn hE hrep hX hiid hmax x
  have hiff : ∀ a b,
      IsMinimaxMLE (fun μ_lo μ_hi ↦ sampleCapacity (ℳ μ_lo μ_hi) X x) a b ↔
        IsMinimaxMLE (maximalLikelihood x) a b := fun a b ↦ by
    simp only [isMinimaxMLE_iff]
    refine and_congr_right fun hab ↦ and_congr ?_ ?_
    · refine forall₂_congr fun μ_lo μ_hi ↦ imp_congr_right fun hle ↦ ?_
      rw [heq μ_lo μ_hi hle, heq a b hab]
    · refine forall₂_congr fun μ_lo μ_hi ↦ imp_congr_right fun hle ↦ ?_
      rw [heq μ_lo μ_hi hle, heq a b hab]
  exact ⟨(hiff _ _).mpr (isMinimaxMLE_maximalLikelihood hn x),
    fun μ_lo μ_hi h ↦ eq_sampleMin_sampleMax_of_isMinimaxMLE hn x ((hiff _ _).mp h)⟩

end MinimaxMLE

/-! ### 6. Equivalence with Jin–Peng optimal unbiased estimators (Remark 3.5) -/

section JinPengOptimality

/-- Upper unbiasedness of the sample maximum for `μ_hi` under i.i.d. maximal sampling. -/
theorem maximal_iid_sampleMax_unbiased {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} {n : ℕ} (hn : 0 < n) {μ_lo μ_hi : ℝ}
    (hE : SublinearExpSpace 𝓗 E) {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ 𝓗)
    (hiid : IsIIDFinSeq E X) (hmax : IsMaximal1D E μ_lo μ_hi (X ⟨0, hn⟩)) :
    E (fun ω ↦ sampleMax hn (fun i ↦ X i ω)) = μ_hi := by
  obtain ⟨_, hid⟩ := isIIDFinSeq_iff.mp hiid
  obtain ⟨hμ_le, hmax_eq⟩ := isMaximal1D_iff.mp hmax
  have hmax_mem : (fun ω ↦ sampleMax hn (fun i ↦ X i ω)) ∈ 𝓗 :=
    hE.isLipClosed.sup'_mem hn hX
  refine le_antisymm ?_ ?_
  · have hpos_mem : ∀ i : Fin n, (fun ω ↦ Max.max (X i ω - μ_hi) 0) ∈ 𝓗 := fun i ↦
      hE.isLipClosed.comp_one (hX i) ((isLipFun_id.sub (isLipFun_const μ_hi)).posPart)
    have hsum_mem : (fun ω ↦ ∑ i : Fin n, Max.max (X i ω - μ_hi) 0) ∈ 𝓗 :=
      IsLipClosed.sum_mem Finset.univ fun i _ ↦ hpos_mem i
    have hpt : ∀ ω, sampleMax hn (fun i ↦ X i ω) - μ_hi ≤
        ∑ i : Fin n, Max.max (X i ω - μ_hi) 0 := fun ω ↦ by
      obtain ⟨i₀, hi₀⟩ := exists_eq_sampleMax hn (fun i ↦ X i ω)
      calc sampleMax hn (fun i ↦ X i ω) - μ_hi
          = X i₀ ω - μ_hi := by rw [← hi₀]
        _ ≤ Max.max (X i₀ ω - μ_hi) 0 := le_max_left _ _
        _ ≤ ∑ i : Fin n, Max.max (X i ω - μ_hi) 0 :=
          Finset.single_le_sum (f := fun i ↦ Max.max (X i ω - μ_hi) 0)
            (fun i _ ↦ le_max_right _ _) (Finset.mem_univ i₀)
    have hzero : ∀ i : Fin n, E (fun ω ↦ Max.max (X i ω - μ_hi) 0) = 0 := fun i ↦ by
      have hlip : IsLipFun (fun t : ℝ ↦ Max.max (t - μ_hi) 0) :=
        (isLipFun_id.sub (isLipFun_const μ_hi)).posPart
      rw [identicallyDistributed_iff.mp (hid i ⟨0, hn⟩) _ hlip, hmax_eq _ hlip]
      refine le_antisymm ?_ ?_
      · refine csSup_le ((Set.nonempty_Icc.mpr hμ_le).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        exact max_le (by linarith [ht.2]) le_rfl
      · have hbdd : BddAbove ((fun t : ℝ ↦ Max.max (t - μ_hi) 0) '' Set.Icc μ_lo μ_hi) :=
          (isCompact_Icc.image hlip.continuous).bddAbove
        exact le_csSup hbdd ⟨μ_hi, ⟨hμ_le, le_rfl⟩, by simp⟩
    have hle : E (fun ω ↦ sampleMax hn (fun i ↦ X i ω)) - μ_hi ≤ 0 := by
      rw [← hE.map_sub_const hmax_mem μ_hi]
      calc E (fun ω ↦ sampleMax hn (fun i ↦ X i ω) - μ_hi)
          ≤ E (fun ω ↦ ∑ i : Fin n, Max.max (X i ω - μ_hi) 0) :=
            hE.mono (𝓗.sub_mem hmax_mem (hE.isLipClosed.const_mem μ_hi)) hsum_mem hpt
        _ ≤ ∑ i : Fin n, E (fun ω ↦ Max.max (X i ω - μ_hi) 0) :=
            hE.map_sum_le Finset.univ fun i _ ↦ hpos_mem i
        _ = 0 := by simp [hzero]
    linarith
  · rw [← hmax.apply_eq]
    exact hE.mono (hX ⟨0, hn⟩) hmax_mem fun ω ↦ le_sampleMax hn (fun i ↦ X i ω) ⟨0, hn⟩

/-- Lower unbiasedness of the sample minimum for `μ_lo` under i.i.d. maximal sampling. -/
theorem maximal_iid_sampleMin_unbiased {Ω : Type*} {𝓗 : Submodule ℝ (Ω → ℝ)}
    {E : (Ω → ℝ) → ℝ} {n : ℕ} (hn : 0 < n) {μ_lo μ_hi : ℝ}
    (hE : SublinearExpSpace 𝓗 E) {X : Fin n → Ω → ℝ} (hX : ∀ i, X i ∈ 𝓗)
    (hiid : IsIIDFinSeq E X) (hmax : IsMaximal1D E μ_lo μ_hi (X ⟨0, hn⟩)) :
    lowerExpectation E (fun ω ↦ sampleMin hn (fun i ↦ X i ω)) = μ_lo := by
  obtain ⟨_, hid⟩ := isIIDFinSeq_iff.mp hiid
  obtain ⟨hμ_le, hmax_eq⟩ := isMaximal1D_iff.mp hmax
  have hmin_mem : (fun ω ↦ sampleMin hn (fun i ↦ X i ω)) ∈ 𝓗 :=
    hE.isLipClosed.inf'_mem hn hX
  have hneg_min_mem : (fun ω ↦ -sampleMin hn (fun i ↦ X i ω)) ∈ 𝓗 := 𝓗.neg_mem hmin_mem
  rw [lowerExpectation_apply]
  suffices hneg : E (fun ω ↦ -sampleMin hn (fun i ↦ X i ω)) = -μ_lo by
    change -E (fun ω ↦ -sampleMin hn (fun i ↦ X i ω)) = μ_lo
    rw [hneg, neg_neg]
  refine le_antisymm ?_ ?_
  · have hpos_mem : ∀ i : Fin n, (fun ω ↦ Max.max (μ_lo - X i ω) 0) ∈ 𝓗 := fun i ↦
      hE.isLipClosed.comp_one (hX i) (((isLipFun_const μ_lo).sub isLipFun_id).posPart)
    have hsum_mem : (fun ω ↦ ∑ i : Fin n, Max.max (μ_lo - X i ω) 0) ∈ 𝓗 :=
      IsLipClosed.sum_mem Finset.univ fun i _ ↦ hpos_mem i
    have hpt : ∀ ω, -sampleMin hn (fun i ↦ X i ω) + μ_lo ≤
        ∑ i : Fin n, Max.max (μ_lo - X i ω) 0 := fun ω ↦ by
      obtain ⟨i₀, hi₀⟩ := exists_eq_sampleMin hn (fun i ↦ X i ω)
      calc -sampleMin hn (fun i ↦ X i ω) + μ_lo
          = μ_lo - X i₀ ω := by rw [← hi₀]; ring
        _ ≤ Max.max (μ_lo - X i₀ ω) 0 := le_max_left _ _
        _ ≤ ∑ i : Fin n, Max.max (μ_lo - X i ω) 0 :=
          Finset.single_le_sum (f := fun i ↦ Max.max (μ_lo - X i ω) 0)
            (fun i _ ↦ le_max_right _ _) (Finset.mem_univ i₀)
    have hzero : ∀ i : Fin n, E (fun ω ↦ Max.max (μ_lo - X i ω) 0) = 0 := fun i ↦ by
      have hlip : IsLipFun (fun t : ℝ ↦ Max.max (μ_lo - t) 0) :=
        ((isLipFun_const μ_lo).sub isLipFun_id).posPart
      rw [identicallyDistributed_iff.mp (hid i ⟨0, hn⟩) _ hlip, hmax_eq _ hlip]
      refine le_antisymm ?_ ?_
      · refine csSup_le ((Set.nonempty_Icc.mpr hμ_le).image _) ?_
        rintro _ ⟨t, ht, rfl⟩
        exact max_le (by linarith [ht.1]) le_rfl
      · have hbdd : BddAbove ((fun t : ℝ ↦ Max.max (μ_lo - t) 0) '' Set.Icc μ_lo μ_hi) :=
          (isCompact_Icc.image hlip.continuous).bddAbove
        exact le_csSup hbdd ⟨μ_lo, ⟨le_rfl, hμ_le⟩, by simp⟩
    have hle : E (fun ω ↦ -sampleMin hn (fun i ↦ X i ω)) + μ_lo ≤ 0 := by
      rw [← hE.map_add_const hneg_min_mem μ_lo]
      calc E (fun ω ↦ -sampleMin hn (fun i ↦ X i ω) + μ_lo)
          ≤ E (fun ω ↦ ∑ i : Fin n, Max.max (μ_lo - X i ω) 0) :=
            hE.mono (𝓗.add_mem hneg_min_mem (hE.isLipClosed.const_mem μ_lo)) hsum_mem hpt
        _ ≤ ∑ i : Fin n, E (fun ω ↦ Max.max (μ_lo - X i ω) 0) :=
            hE.map_sum_le Finset.univ fun i _ ↦ hpos_mem i
        _ = 0 := by simp [hzero]
    linarith
  · have hlow : -E (fun ω ↦ -X ⟨0, hn⟩ ω) = μ_lo := by
      have h := hmax.lowerExpectation_eq
      rw [lowerExpectation_apply] at h
      exact h
    have hle : E (fun ω ↦ -X ⟨0, hn⟩ ω) ≤ E (fun ω ↦ -sampleMin hn (fun i ↦ X i ω)) :=
      hE.mono (𝓗.neg_mem (hX ⟨0, hn⟩)) hneg_min_mem fun ω ↦
        neg_le_neg (sampleMin_le hn (fun i ↦ X i ω) ⟨0, hn⟩)
    linarith

/-- Jin–Peng optimality for `μ_hi`: `sampleMax` is pointwise the largest upper-unbiased
estimator of `μ_hi`. -/
theorem sampleMax_isLargest_unbiased {n : ℕ} (hn : 0 < n) {f : (Fin n → ℝ) → ℝ}
    (hf : ∀ μ_lo μ_hi, μ_lo ≤ μ_hi →
      sSup (f '' Set.pi Set.univ (fun _ ↦ Set.Icc μ_lo μ_hi)) = μ_hi) (x : Fin n → ℝ) :
    f x ≤ sampleMax hn x := by
  set a : ℝ := sampleMin hn x
  set b : ℝ := sampleMax hn x
  have hab : a ≤ b := sampleMin_le_sampleMax hn x
  have hx_mem : x ∈ Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc a b) := fun i _ ↦
    ⟨sampleMin_le hn x i, le_sampleMax hn x i⟩
  have hbdd : BddAbove (f '' Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc a b)) := by
    by_contra hnot
    set c : ℝ := Max.max b 1
    have hac : a ≤ c := hab.trans (le_max_left b 1)
    have hsub : f '' Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc a b) ⊆
        f '' Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc a c) :=
      Set.image_mono (Set.pi_mono fun _ _ ↦ Set.Icc_subset_Icc_right (le_max_left b 1))
    have hnot_c : ¬ BddAbove (f '' Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc a c)) :=
      fun hc ↦ hnot (hc.mono hsub)
    have hzero : sSup (f '' Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc a c)) = 0 :=
      Real.sSup_of_not_bddAbove hnot_c
    have hval := hf a c hac
    linarith [le_max_right b 1]
  calc f x ≤ sSup (f '' Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc a b)) :=
        le_csSup hbdd ⟨x, hx_mem, rfl⟩
    _ = b := hf a b hab

/-- Jin–Peng optimality for `μ_lo`: `sampleMin` is pointwise the smallest lower-unbiased
estimator of `μ_lo`. -/
theorem sampleMin_isSmallest_unbiased {n : ℕ} (hn : 0 < n) {f : (Fin n → ℝ) → ℝ}
    (hf : ∀ μ_lo μ_hi, μ_lo ≤ μ_hi →
      sInf (f '' Set.pi Set.univ (fun _ ↦ Set.Icc μ_lo μ_hi)) = μ_lo) (x : Fin n → ℝ) :
    sampleMin hn x ≤ f x := by
  set a : ℝ := sampleMin hn x
  set b : ℝ := sampleMax hn x
  have hab : a ≤ b := sampleMin_le_sampleMax hn x
  have hx_mem : x ∈ Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc a b) := fun i _ ↦
    ⟨sampleMin_le hn x i, le_sampleMax hn x i⟩
  have hbdd : BddBelow (f '' Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc a b)) := by
    by_contra hnot
    set c : ℝ := Min.min a (-1)
    have hcb : c ≤ b := (min_le_left a (-1)).trans hab
    have hsub : f '' Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc a b) ⊆
        f '' Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc c b) :=
      Set.image_mono (Set.pi_mono fun _ _ ↦ Set.Icc_subset_Icc_left (min_le_left a (-1)))
    have hnot_c : ¬ BddBelow (f '' Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc c b)) :=
      fun hc ↦ hnot (hc.mono hsub)
    have hzero : sInf (f '' Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc c b)) = 0 :=
      Real.sInf_of_not_bddBelow hnot_c
    have hval := hf c b hcb
    linarith [min_le_right a (-1)]
  calc a = sInf (f '' Set.pi Set.univ (fun _ : Fin n ↦ Set.Icc a b)) := (hf a b hab).symm
    _ ≤ f x := csInf_le hbdd ⟨x, hx_mem, rfl⟩

end JinPengOptimality

end Papers.arxiv_2301_05354
