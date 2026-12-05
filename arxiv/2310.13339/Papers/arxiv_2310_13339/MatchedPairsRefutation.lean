module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Lando, Sirio Legramanti,
   "Bootstrap-based tests for the total time on test and the excess wealth orders",
   arXiv:2310.13339, https://arxiv.org/abs/2310.13339, DOI:
   https://doi.org/10.1016/j.jspi.2025.106315. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.BridgeSupremum
public import Papers.arxiv_2310_13339.Defs

import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Independence.InfinitePi

/-!
# Matched-Pairs Refutations of Lemma 1(1), Proposition 1(1), and Proposition 3(1)

Establishes standing-hypothesis non-vacuity on the half-line using `expMeasure 1` and the
comonotone Brownian bridge field on `stdBrownianBridgeMeasure`, and refutes Lemma 1(1),
Proposition 1(1), and Proposition 3(1) under the paper's matched-pairs sampling scheme when
$X_i = Y_i$ (so $F = G$, $C(x, y) = \min(x, y)$, and $n = m$).

Under matched pairs with $X_i = Y_i$, the limiting difference process vanishes identically, so
$\Phi_r(\widetilde{\mathcal{T}}) = 0$ almost surely and its $(1 - \alpha)$-quantile is $0$ rather
than strictly positive (refuting Lemma 1(1)), while the matched-pairs bootstrap $p$-value is
identically $0 < \alpha$, causing rejection with probability $1$ for every sample size and
significance level $\alpha \in (0, 1)$ (refuting Proposition 1(1) and Proposition 3(1)).
-/

public section

namespace Papers.arxiv_2310_13339

open Filter MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal Topology

/-! ### Standing-hypothesis non-vacuity witnesses -/

/-- The unit exponential distribution `expMeasure 1` with density `x ↦ Real.exp (-x)` satisfies
Assumption 1 on the half-line `[0, ∞)`. -/
theorem satisfiesAss1HalfLine_expMeasure_one :
    SatisfiesAss1HalfLine (expMeasure 1) (fun x ↦ Real.exp (-x)) where
  isProb := isProbabilityMeasure_expMeasure one_pos
  support_nonneg := by
    have hpos : ∀ᵐ x ∂expMeasure 1, 0 < x := TauCeti.Probability.ae_pos_expMeasure 1
    exact measure_mono_null (fun x hx ↦ not_lt.mpr (Set.mem_Iio.mp hx).le) (ae_iff.mp hpos)
  cdf_zero := by
    rw [cdf_expMeasure_eq one_pos]
    simp
  eq_withDensity := by
    rw [TauCeti.Probability.expMeasure_eq_withDensity 1]
    congr 1
    ext x
    simp [exponentialPDF_eq]
  contDiffOn_cdf := by
    have hsmooth : ContDiff ℝ 1 (fun x : ℝ ↦ 1 - Real.exp (-x)) := by fun_prop
    refine hsmooth.contDiffOn.congr fun x hx ↦ ?_
    rw [cdf_expMeasure_eq one_pos, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ici.mp hx) h,
      one_mul]
  hasDerivWithinAt_cdf := fun x hx ↦ by
    have hderiv' : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) (Real.exp (-x)) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ -t) (-1) x := (hasDerivAt_id x).neg
      simpa using (h1.exp).const_sub (1 : ℝ)
    refine hderiv'.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with y hy
      rw [cdf_expMeasure_eq one_pos, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Ici.mp hy) h,
        one_mul]
    · rw [cdf_expMeasure_eq one_pos, ite_eq_left_iff.mpr fun h ↦ absurd hx h, one_mul]
  continuousOn_density := by fun_prop
  pos_density := fun x _ ↦ Real.exp_pos (-x)
  finite_moment_two_add := by
    refine ⟨1, one_pos, ?_⟩
    have hint : Integrable (fun x : ℝ ↦ x ^ 3) (expMeasure 1) :=
      TauCeti.Probability.integrable_pow_expMeasure one_pos 3
    refine hint.congr ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with x hx
    rw [abs_of_pos hx]
    norm_num

/-- The comonotone bivariate bridge field `(x, y) ↦ γ (projIcc (min x y))` on
`stdBrownianBridgeMeasure` is a Gaussian process on `[0, 1]^2`. -/
theorem isGaussianProcess_comonotone :
    IsGaussianProcess
      (fun p : I × I ↦ fun γ : C(I, ℝ) ↦
        γ (Set.projIcc 0 1 zero_le_one (min (p.1 : ℝ) (p.2 : ℝ))))
      (stdBrownianBridgeMeasure : Measure C(I, ℝ)) :=
  isGaussianProcess_eval_stdBrownianBridgeMeasure.comp_right
    (fun p : I × I ↦ Set.projIcc 0 1 zero_le_one (min (p.1 : ℝ) (p.2 : ℝ)))

/-- The comonotone bivariate bridge field `(x, y) ↦ γ (projIcc (min x y))` under
`stdBrownianBridgeMeasure` satisfies the Section 3.1 covariance condition for the upper
Fréchet–Hoeffding copula `C(x, y) = min x y`. -/
theorem hasCopulaBridgeCovariance_comonotone :
    HasCopulaBridgeCovariance (stdBrownianBridgeMeasure : Measure C(I, ℝ))
      (fun x y γ ↦ γ (Set.projIcc 0 1 zero_le_one (min x y))) (fun x y ↦ min x y) := by
  let P' : Measure C(I, ℝ) := stdBrownianBridgeMeasure
  have hmem : ∀ t : I, MemLp (fun γ : C(I, ℝ) ↦ γ t) 2 P' := fun t ↦
    (memLp_map_measure_iff aestronglyMeasurable_id
      (hasLaw_eval_stdBrownianBridgeMeasure t).aemeasurable).mp
      ((hasLaw_eval_stdBrownianBridgeMeasure t).map_eq ▸ memLp_id_gaussianReal 2)
  have hint : ∀ x y : ℝ,
      Integrable (fun γ : C(I, ℝ) ↦ γ (Set.projIcc 0 1 zero_le_one (min x y))) P' :=
    fun x y ↦ (hmem (Set.projIcc 0 1 zero_le_one (min x y))).integrable one_le_two
  rw [hasCopulaBridgeCovariance_iff]
  refine ⟨hint, ?_, ?_⟩
  · intro x y
    exact integral_eval_stdBrownianBridgeMeasure (Set.projIcc 0 1 zero_le_one (min x y))
  · intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂
    let t₁ : I := Set.projIcc 0 1 zero_le_one (min x₁ y₁)
    let t₂ : I := Set.projIcc 0 1 zero_le_one (min x₂ y₂)
    refine ⟨(hmem t₁).integrable_mul (hmem t₂), ?_⟩
    rw [covariance_eval_stdBrownianBridgeMeasure t₁ t₂]
    have ht₁ : (t₁ : ℝ) = min x₁ y₁ := congrArg Subtype.val
      (Set.projIcc_of_mem zero_le_one ⟨le_min hx₁.1 hy₁.1, min_le_of_left_le hx₁.2⟩)
    have ht₂ : (t₂ : ℝ) = min x₂ y₂ := congrArg Subtype.val
      (Set.projIcc_of_mem zero_le_one ⟨le_min hx₂.1 hy₂.1, min_le_of_left_le hx₂.2⟩)
    rw [ht₁, ht₂]
    congr 1
    simp only [min_comm, min_left_comm]

/-- Reflexivity of the TTT stochastic order. -/
theorem tttOrderDom_self (μ : Measure ℝ) : TttOrderDom μ μ :=
  (tttOrderDom_iff μ μ).mpr fun _ _ ↦ le_rfl

/-- Reflexivity of the excess wealth stochastic order. -/
theorem excessWealthDom_self (μ : Measure ℝ) : ExcessWealthDom μ μ :=
  (excessWealthDom_iff μ μ).mpr fun _ _ ↦ le_rfl

/-- Joint non-vacuity of the standing hypotheses on the half-line: `expMeasure 1` satisfies
Assumption 1 (`SatisfiesAss1HalfLine`) and both null hypotheses (`TttOrderDom`, `ExcessWealthDom`)
against itself, while `stdBrownianBridgeMeasure` supports the comonotone Gaussian bridge process
satisfying `HasCopulaBridgeCovariance` for `C(x, y) = min x y`. -/
theorem standing_hypotheses_nonvacuous_halfLine :
    SatisfiesAss1HalfLine (expMeasure 1) (fun x ↦ Real.exp (-x)) ∧
    TttOrderDom (expMeasure 1) (expMeasure 1) ∧
    ExcessWealthDom (expMeasure 1) (expMeasure 1) ∧
    IsGaussianProcess
      (fun p : I × I ↦ fun γ : C(I, ℝ) ↦
        γ (Set.projIcc 0 1 zero_le_one (min (p.1 : ℝ) (p.2 : ℝ))))
      (stdBrownianBridgeMeasure : Measure C(I, ℝ)) ∧
    HasCopulaBridgeCovariance (stdBrownianBridgeMeasure : Measure C(I, ℝ))
      (fun x y γ ↦ γ (Set.projIcc 0 1 zero_le_one (min x y))) (fun x y ↦ min x y) :=
  ⟨satisfiesAss1HalfLine_expMeasure_one, tttOrderDom_self _, excessWealthDom_self _,
    isGaussianProcess_comonotone, hasCopulaBridgeCovariance_comonotone⟩

/-! ### Algebraic cancellation & Lemma 1(1) refutation -/

/-- The Section 2 functional `Φ_r` vanishes at the zero function `0 ∈ C([0,1], ℝ)`. -/
@[simp]
theorem phiFunctional_zero (r : ℝ≥0∞) : phiFunctional r (0 : C(I, ℝ)) = 0 := by
  rw [phiFunctional_def]
  have hfn : (fun x : ℝ ↦ max 0 ((0 : C(I, ℝ)) (Set.projIcc 0 1 zero_le_one x))) = 0 := by
    ext x; simp
  rw [hfn, eLpNorm_zero, ENNReal.toReal_zero]

private lemma eq_zero_of_Ioo_eq_zero (δ : C(I, ℝ))
    (h : ∀ p : I, (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 → δ p = 0) : δ = 0 := by
  let g : ℝ → ℝ := fun x ↦ δ (Set.projIcc 0 1 zero_le_one x)
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ {x : ℝ | g x = 0} := by
    rw [← closure_Ioo (zero_ne_one' ℝ)]
    refine (isClosed_eq (δ.continuous.comp continuous_projIcc)
      continuous_const).closure_subset_iff.mpr fun x hx ↦ ?_
    simpa [g, Set.projIcc_of_mem zero_le_one ⟨hx.1.le, hx.2.le⟩] using
      h ⟨x, hx.1.le, hx.2.le⟩ hx
  ext p
  simpa [g, Set.projIcc_val] using hsub p.2

/-- Under matched pairs (`λ = 1/2`), identical marginals `F = G = μ`, and the comonotone bridge
`B x y γ = γ (projIcc (min x y))`, the limiting TTT difference integrand vanishes identically. -/
theorem limitTtt_matchedPairs_eq_zero (μ : Measure ℝ) (f : ℝ → ℝ) (γ : C(I, ℝ)) (p : ℝ) :
    Real.sqrt (1 / 2 : ℝ) *
        limitTttIntegrand μ f (fun y ↦ γ (Set.projIcc 0 1 zero_le_one (min 1 y))) p -
      Real.sqrt (1 - 1 / 2 : ℝ) *
        limitTttIntegrand μ f (fun y ↦ γ (Set.projIcc 0 1 zero_le_one (min y 1))) p = 0 := by
  have hfun : (fun y : ℝ ↦ γ (Set.projIcc 0 1 zero_le_one (min 1 y))) =
      fun y : ℝ ↦ γ (Set.projIcc 0 1 zero_le_one (min y 1)) := by ext y; rw [min_comm]
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hfun, hhalf, sub_self]

private lemma quantile_phi_limitTtt_eq_zero (μ : Measure ℝ) (f : ℝ → ℝ)
    (T_tilde : C(I, ℝ) → C(I, ℝ))
    (hT : ∀ γ (p : I), (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 →
      T_tilde γ p = Real.sqrt (1 / 2 : ℝ) *
          limitTttIntegrand μ f (fun y ↦ γ (Set.projIcc 0 1 zero_le_one (min 1 y))) p -
        Real.sqrt (1 - 1 / 2 : ℝ) *
          limitTttIntegrand μ f (fun y ↦ γ (Set.projIcc 0 1 zero_le_one (min y 1))) p)
    (r : ℝ≥0∞) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    let P' : Measure C(I, ℝ) := stdBrownianBridgeMeasure
    (P'.map fun γ ↦ phiFunctional r (T_tilde γ)).quantile (1 - α) = 0 ∧
    ¬ 0 < (P'.map fun γ ↦ phiFunctional r (T_tilde γ)).quantile (1 - α) ∧
    ∀ c : ℝ, P'.real {γ | c < phiFunctional r (T_tilde γ)} ≠ α := by
  intro P'
  have hT_zero : ∀ γ : C(I, ℝ), T_tilde γ = 0 := fun γ ↦
    eq_zero_of_Ioo_eq_zero (T_tilde γ) fun p hp ↦ by
      rw [hT γ p hp, limitTtt_matchedPairs_eq_zero]
  have hphi_zero : (fun γ : C(I, ℝ) ↦ phiFunctional r (T_tilde γ)) = fun _ ↦ 0 := by
    ext γ; rw [hT_zero γ, phiFunctional_zero]
  have hmap : P'.map (fun γ ↦ phiFunctional r (T_tilde γ)) = Measure.dirac 0 := by
    rw [hphi_zero, Measure.map_const, measure_univ, one_smul]
  have hq : (P'.map fun γ ↦ phiFunctional r (T_tilde γ)).quantile (1 - α) = 0 := by
    rw [hmap]; exact Measure.quantile_dirac 0 (by linarith [hα.2]) (by linarith [hα.1])
  refine ⟨hq, by rw [hq]; exact lt_irrefl 0, fun c hc ↦ ?_⟩
  simp_rw [hT_zero, phiFunctional_zero] at hc
  by_cases hc0 : c < 0
  · have hset : {γ : C(I, ℝ) | c < (0 : ℝ)} = Set.univ := Set.eq_univ_of_forall fun _ ↦ hc0
    rw [hset, measureReal_def, measure_univ, ENNReal.toReal_one] at hc
    linarith [hα.2]
  · have hset : {γ : C(I, ℝ) | c < (0 : ℝ)} = ∅ := Set.eq_empty_of_forall_notMem fun _ ↦ hc0
    rw [hset, measureReal_empty] at hc
    linarith [hα.1]

/-- Universal refutation of Lemma 1(1) under `SatisfiesAss1HalfLine`: for any distribution `μ`
with density `f` satisfying Assumption 1 on `[0, ∞)`, taking matched pairs `X = Y ~ μ` (`F = G`,
`λ = 1/2`, comonotone copula `min x y`), `TttOrderDom μ μ` holds, yet the `(1 - α)`-quantile of
`Φ_r(T̃)` is `0` (not strictly positive) and no threshold `c` satisfies `P'(Φ_r(T̃) > c) = α`. -/
theorem lemma_1_part1_refuted_halfLine {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : SatisfiesAss1HalfLine μ f) :
    let P' : Measure C(I, ℝ) := stdBrownianBridgeMeasure
    let B : ℝ → ℝ → C(I, ℝ) → ℝ := fun x y γ ↦ γ (Set.projIcc 0 1 zero_le_one (min x y))
    IsProbabilityMeasure μ ∧ TttOrderDom μ μ ∧
    HasCopulaBridgeCovariance P' B (fun x y ↦ min x y) ∧
    IsGaussianProcess (fun p : I × I ↦ fun γ ↦ B p.1 p.2 γ) P' ∧
    (∃ T_tilde : C(I, ℝ) → C(I, ℝ), ∀ γ (p : I), (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 →
      T_tilde γ p = Real.sqrt (1 / 2 : ℝ) * limitTttIntegrand μ f (fun y ↦ B 1 y γ) p -
        Real.sqrt (1 - 1 / 2 : ℝ) * limitTttIntegrand μ f (fun y ↦ B y 1 γ) p) ∧
    (∀ T_tilde : C(I, ℝ) → C(I, ℝ),
      (∀ γ (p : I), (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 →
        T_tilde γ p = Real.sqrt (1 / 2 : ℝ) * limitTttIntegrand μ f (fun y ↦ B 1 y γ) p -
          Real.sqrt (1 - 1 / 2 : ℝ) * limitTttIntegrand μ f (fun y ↦ B y 1 γ) p) →
      ∀ (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        (P'.map fun γ ↦ phiFunctional r (T_tilde γ)).quantile (1 - α) = 0 ∧
        ¬ 0 < (P'.map fun γ ↦ phiFunctional r (T_tilde γ)).quantile (1 - α) ∧
        ∀ c : ℝ, P'.real {γ | c < phiFunctional r (T_tilde γ)} ≠ α) :=
  ⟨hμ.isProb, tttOrderDom_self μ, hasCopulaBridgeCovariance_comonotone,
    isGaussianProcess_comonotone,
    ⟨fun _ ↦ 0, fun γ p _ ↦ by simpa using (limitTtt_matchedPairs_eq_zero μ f γ p).symm⟩,
    fun T_tilde hT r _ hα ↦ quantile_phi_limitTtt_eq_zero μ f T_tilde hT r hα⟩

/-- Explicit `expMeasure 1` refutation of Lemma 1(1). -/
theorem lemma_1_part1_refuted_exp :
    let P' : Measure C(I, ℝ) := stdBrownianBridgeMeasure
    let B : ℝ → ℝ → C(I, ℝ) → ℝ := fun x y γ ↦ γ (Set.projIcc 0 1 zero_le_one (min x y))
    SatisfiesAss1HalfLine (expMeasure 1) (fun x ↦ Real.exp (-x)) ∧
    TttOrderDom (expMeasure 1) (expMeasure 1) ∧
    HasCopulaBridgeCovariance P' B (fun x y ↦ min x y) ∧
    IsGaussianProcess (fun p : I × I ↦ fun γ ↦ B p.1 p.2 γ) P' ∧
    (∀ T_tilde : C(I, ℝ) → C(I, ℝ),
      (∀ γ (p : I), (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 →
        T_tilde γ p = Real.sqrt (1 / 2 : ℝ) *
            limitTttIntegrand (expMeasure 1) (fun x ↦ Real.exp (-x)) (fun y ↦ B 1 y γ) p -
          Real.sqrt (1 - 1 / 2 : ℝ) *
            limitTttIntegrand (expMeasure 1) (fun x ↦ Real.exp (-x)) (fun y ↦ B y 1 γ) p) →
      ∀ (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        (P'.map fun γ ↦ phiFunctional r (T_tilde γ)).quantile (1 - α) = 0 ∧
        ¬ 0 < (P'.map fun γ ↦ phiFunctional r (T_tilde γ)).quantile (1 - α) ∧
        ∀ c : ℝ, P'.real {γ | c < phiFunctional r (T_tilde γ)} ≠ α) :=
  ⟨satisfiesAss1HalfLine_expMeasure_one, tttOrderDom_self _, hasCopulaBridgeCovariance_comonotone,
    isGaussianProcess_comonotone, fun T_tilde hT r _ hα ↦
      quantile_phi_limitTtt_eq_zero (expMeasure 1) (fun x ↦ Real.exp (-x)) T_tilde hT r hα⟩

/-- Universal refutation of Lemma 1(1) under `SatisfiesAss1Real` (the global `C^1` reading of
Assumption 1 on `ℝ`). -/
theorem lemma_1_part1_refuted_real {μ : Measure ℝ} {f : ℝ → ℝ} (hμ : SatisfiesAss1Real μ f) :
    let P' : Measure C(I, ℝ) := stdBrownianBridgeMeasure
    let B : ℝ → ℝ → C(I, ℝ) → ℝ := fun x y γ ↦ γ (Set.projIcc 0 1 zero_le_one (min x y))
    IsProbabilityMeasure μ ∧ TttOrderDom μ μ ∧
    HasCopulaBridgeCovariance P' B (fun x y ↦ min x y) ∧
    IsGaussianProcess (fun p : I × I ↦ fun γ ↦ B p.1 p.2 γ) P' ∧
    (∃ T_tilde : C(I, ℝ) → C(I, ℝ), ∀ γ (p : I), (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 →
      T_tilde γ p = Real.sqrt (1 / 2 : ℝ) * limitTttIntegrand μ f (fun y ↦ B 1 y γ) p -
        Real.sqrt (1 - 1 / 2 : ℝ) * limitTttIntegrand μ f (fun y ↦ B y 1 γ) p) ∧
    (∀ T_tilde : C(I, ℝ) → C(I, ℝ),
      (∀ γ (p : I), (p : ℝ) ∈ Set.Ioo (0 : ℝ) 1 →
        T_tilde γ p = Real.sqrt (1 / 2 : ℝ) * limitTttIntegrand μ f (fun y ↦ B 1 y γ) p -
          Real.sqrt (1 - 1 / 2 : ℝ) * limitTttIntegrand μ f (fun y ↦ B y 1 γ) p) →
      ∀ (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        (P'.map fun γ ↦ phiFunctional r (T_tilde γ)).quantile (1 - α) = 0 ∧
        ¬ 0 < (P'.map fun γ ↦ phiFunctional r (T_tilde γ)).quantile (1 - α) ∧
        ∀ c : ℝ, P'.real {γ | c < phiFunctional r (T_tilde γ)} ≠ α) :=
  ⟨hμ.isProb, tttOrderDom_self μ, hasCopulaBridgeCovariance_comonotone,
    isGaussianProcess_comonotone,
    ⟨fun _ ↦ 0, fun γ p _ ↦ by simpa using (limitTtt_matchedPairs_eq_zero μ f γ p).symm⟩,
    fun T_tilde hT r _ hα ↦ quantile_phi_limitTtt_eq_zero μ f T_tilde hT r hα⟩

/-! ### Bootstrap self-cancellation & Proposition 1(1) / Proposition 3(1) refutations -/

private lemma matchedPairsBootLaw_real_eq_zero {n : ℕ}
    (S : Set ((Fin n → Fin n) × (Fin n → Fin n)))
    (hsub : S ⊆ {ω : (Fin n → Fin n) × (Fin n → Fin n) | ω.1 ≠ ω.2}) :
    (matchedPairsBootLaw n).real S = 0 := by
  have hm_off : MeasurableSet {ω : (Fin n → Fin n) × (Fin n → Fin n) | ω.1 ≠ ω.2} := by
    have hdiag : MeasurableSet {ω : (Fin n → Fin n) × (Fin n → Fin n) | ω.1 = ω.2} := by
      have heq : {ω : (Fin n → Fin n) × (Fin n → Fin n) | ω.1 = ω.2} =
          ⋂ i : Fin n, {ω | ω.1 i = ω.2 i} := by ext ω; simp [funext_iff]
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ ?_
      have hf : Measurable (fun ω : (Fin n → Fin n) × (Fin n → Fin n) ↦ (ω.1 i, ω.2 i)) :=
        ((measurable_pi_apply i).comp measurable_fst).prodMk
          ((measurable_pi_apply i).comp measurable_snd)
      exact hf measurableSet_diagonal
    exact hdiag.compl
  have hmap : Measurable (fun idx : Fin n → Fin n ↦ (idx, idx)) := by fun_prop
  have hnull : (matchedPairsBootLaw n) S = 0 := by
    rw [matchedPairsBootLaw_def]
    refine measure_mono_null hsub ?_
    rw [Measure.map_apply hmap hm_off]
    have hempty : (fun idx : Fin n → Fin n ↦ (idx, idx)) ⁻¹'
        {ω : (Fin n → Fin n) × (Fin n → Fin n) | ω.1 ≠ ω.2} = ∅ := by ext idx; simp
    rw [hempty, measure_empty]
  simp [measureReal_def, hnull]

private lemma iIndepFun_diag_infinitePi (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun (fun i (ω : ℕ → ℝ) ↦ (ω i, ω i)) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μ)).comp
    (fun _ (x : ℝ) ↦ (x, x)) (fun _ ↦ measurable_id.prodMk measurable_id)

private lemma hasLaw_diag_infinitePi (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ (ω i, ω i)) (μ.map fun x : ℝ ↦ (x, x))
      (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  have hm : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  refine ⟨(hm.comp (measurable_pi_apply i)).aemeasurable, ?_⟩
  rw [show (fun ω : ℕ → ℝ ↦ (ω i, ω i)) = (fun x : ℝ ↦ (x, x)) ∘ (fun ω : ℕ → ℝ ↦ ω i) from rfl,
    ← Measure.map_map hm (measurable_pi_apply i),
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i]

private lemma hasLaw_eval_infinitePi (μ : Measure ℝ) [IsProbabilityMeasure μ] (i : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω i) μ (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  ⟨(measurable_pi_apply i).aemeasurable, Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) i⟩

private lemma map_diag_marginals (μ : Measure ℝ) :
    (μ.map fun x : ℝ ↦ (x, x)).map Prod.fst = μ ∧
    (μ.map fun x : ℝ ↦ (x, x)).map Prod.snd = μ := by
  have hm : Measurable (fun x : ℝ ↦ (x, x)) := measurable_id.prodMk measurable_id
  exact ⟨by rw [Measure.map_map measurable_fst hm]; exact Measure.map_id,
    by rw [Measure.map_map measurable_snd hm]; exact Measure.map_id⟩

private lemma measureReal_eq_one_of_ae_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} (hXY : ∀ i : ℕ, X i =ᵐ[P] Y i)
    (pval : (n : ℕ) → ℝ≥0∞ → (Fin n → ℝ) → (Fin n → ℝ) → ℝ)
    (hpval : ∀ n r x, pval n r x x = 0) :
    (∀ (n : ℕ) (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      P.real {ω | pval n r (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Y i.1 ω) < α} = 1) ∧
    (∀ (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      Tendsto (fun n ↦ P.real {ω | pval n r
        (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Y i.1 ω) < α}) atTop (𝓝 1) ∧
      ∀ L : ℝ, Tendsto (fun n ↦ P.real {ω | pval n r
        (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Y i.1 ω) < α}) atTop (𝓝 L) → ¬ L ≤ α) := by
  have hae : ∀ᵐ ω ∂P, ∀ i : ℕ, X i ω = Y i ω := ae_all_iff.mpr hXY
  have hreal : ∀ (n : ℕ) (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      P.real {ω | pval n r (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Y i.1 ω) < α} = 1 := by
    intro n r α hα
    let S : Set Ω := {ω | pval n r (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Y i.1 ω) < α}
    have hset : ∀ᵐ ω ∂P, ω ∈ S := by
      filter_upwards [hae] with ω hω
      have hvec : (fun i : Fin n ↦ Y i.1 ω) = fun i : Fin n ↦ X i.1 ω :=
        funext fun i ↦ (hω i.1).symm
      change pval n r (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Y i.1 ω) < α
      rw [hvec, hpval]; exact hα.1
    have hSc : P Sᶜ = 0 := ae_iff.mp hset
    have hle : (1 : ℝ≥0∞) ≤ P S := by
      calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
        _ ≤ P (S ∪ Sᶜ) := measure_mono (fun ω _ ↦ em (ω ∈ S))
        _ ≤ P S + P Sᶜ := measure_union_le S Sᶜ
        _ = P S := by rw [hSc, add_zero]
    have hP : P S = 1 := le_antisymm ((measure_mono (Set.subset_univ S)).trans measure_univ.le) hle
    rw [measureReal_def, hP, ENNReal.toReal_one]
  refine ⟨hreal, fun r α hα ↦ ?_⟩
  have htend : Tendsto (fun n ↦ P.real {ω | pval n r
      (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Y i.1 ω) < α}) atTop (𝓝 1) :=
    tendsto_const_nhds.congr (fun n ↦ (hreal n r hα).symm)
  refine ⟨htend, fun L hL ↦ ?_⟩
  rw [tendsto_nhds_unique hL htend]
  exact not_le_of_gt hα.2

/-- The empirical TTT difference process vanishes identically when both samples agree. -/
@[simp]
theorem empDelta_self {n : ℕ} (x : Fin n → ℝ) : empDelta x x = 0 := by
  ext p; simp [empDelta_apply]

/-- Under matched-pairs bootstrap resampling `matchedPairsBootLaw n`, the bootstrap $p$-value
for identical paired samples `(x, x)` is identically `0`. -/
@[simp]
theorem bootstrapTttPValue_matchedPairs_self (n : ℕ) (r : ℝ≥0∞) (x : Fin n → ℝ) :
    bootstrapTttPValue r (matchedPairsBootLaw n) x x = 0 := by
  rw [bootstrapTttPValue_def, empDelta_self, phiFunctional_zero, mul_zero]
  refine matchedPairsBootLaw_real_eq_zero _ fun ω hω hEq ↦ ?_
  change 0 < Real.sqrt (resampleRate n n) *
    phiFunctional r (empDelta (x ∘ ω.1) (x ∘ ω.2) - 0) at hω
  rw [hEq, empDelta_self, sub_self, phiFunctional_zero, mul_zero] at hω
  exact lt_irrefl 0 hω

/-- On ANY probability space `(Ω, P)` with paired processes `X, Y : ℕ → Ω → ℝ` satisfying
`X i =ᵐ[P] Y i` for all `i`, the matched-pairs bootstrap TTT test rejects with probability `1`
for every sample size `n`, every `r`, and every `α ∈ (0, 1)`. -/
theorem prop_1_part1_refuted_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} (hXY : ∀ i : ℕ, X i =ᵐ[P] Y i) :
    (∀ (n : ℕ) (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      P.real {ω | bootstrapTttPValue r (matchedPairsBootLaw n)
        (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Y i.1 ω) < α} = 1) ∧
    (∀ (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      Tendsto (fun n ↦ P.real {ω | bootstrapTttPValue r (matchedPairsBootLaw n)
        (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Y i.1 ω) < α}) atTop (𝓝 1) ∧
      ∀ L : ℝ, Tendsto (fun n ↦ P.real {ω | bootstrapTttPValue r (matchedPairsBootLaw n)
        (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Y i.1 ω) < α}) atTop (𝓝 L) → ¬ L ≤ α) :=
  measureReal_eq_one_of_ae_zero hXY (fun n r ↦ bootstrapTttPValue r (matchedPairsBootLaw n))
    fun n r x ↦ bootstrapTttPValue_matchedPairs_self n r x

/-- Universal refutation of Proposition 1(1) under `SatisfiesAss1HalfLine` on
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ μ))`. -/
theorem prop_1_part1_refuted_halfLine {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : SatisfiesAss1HalfLine μ f) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    IsProbabilityMeasure P ∧ TttOrderDom μ μ ∧ iIndepFun (fun i (ω : ℕ → ℝ) ↦ (ω i, ω i)) P ∧
    (∀ i, HasLaw (fun ω : ℕ → ℝ ↦ (ω i, ω i)) (μ.map fun x : ℝ ↦ (x, x)) P) ∧
    (∀ i, HasLaw (fun ω : ℕ → ℝ ↦ ω i) μ P) ∧
    ((μ.map fun x : ℝ ↦ (x, x)).map Prod.fst = μ ∧
      (μ.map fun x : ℝ ↦ (x, x)).map Prod.snd = μ) ∧
    (∀ (n : ℕ) (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 → P.real {ω | bootstrapTttPValue r
      (matchedPairsBootLaw n) (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α} = 1) ∧
    (∀ (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      Tendsto (fun n ↦ P.real {ω | bootstrapTttPValue r (matchedPairsBootLaw n)
        (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α}) atTop (𝓝 1) ∧
      ∀ L, Tendsto (fun n ↦ P.real {ω | bootstrapTttPValue r (matchedPairsBootLaw n)
        (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α}) atTop (𝓝 L) → ¬ L ≤ α) := by
  have := hμ.isProb
  have hmain := prop_1_part1_refuted_of_ae_eq (P := Measure.infinitePi fun _ : ℕ ↦ μ)
    (X := fun i (ω : ℕ → ℝ) ↦ ω i) (Y := fun i (ω : ℕ → ℝ) ↦ ω i) fun _ ↦ EventuallyEq.rfl
  exact ⟨inferInstance, tttOrderDom_self μ, iIndepFun_diag_infinitePi μ,
    hasLaw_diag_infinitePi μ, hasLaw_eval_infinitePi μ, map_diag_marginals μ, hmain.1, hmain.2⟩

/-- Explicit `expMeasure 1` refutation of Proposition 1(1) on
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ expMeasure 1))`. -/
theorem prop_1_part1_refuted_exp :
    SatisfiesAss1HalfLine (expMeasure 1) (fun x ↦ Real.exp (-x)) ∧
    IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) ∧
    TttOrderDom (expMeasure 1) (expMeasure 1) ∧
    iIndepFun (fun i (ω : ℕ → ℝ) ↦ (ω i, ω i)) (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) ∧
    (∀ i, HasLaw (fun ω : ℕ → ℝ ↦ (ω i, ω i)) ((expMeasure 1).map fun x : ℝ ↦ (x, x))
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)) ∧
    (∀ i, HasLaw (fun ω : ℕ → ℝ ↦ ω i) (expMeasure 1)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)) ∧
    (((expMeasure 1).map fun x : ℝ ↦ (x, x)).map Prod.fst = expMeasure 1 ∧
      ((expMeasure 1).map fun x : ℝ ↦ (x, x)).map Prod.snd = expMeasure 1) ∧
    (∀ (n : ℕ) (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).real {ω | bootstrapTttPValue r
        (matchedPairsBootLaw n) (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α} = 1) ∧
    (∀ (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      Tendsto (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).real {ω |
        bootstrapTttPValue r (matchedPairsBootLaw n)
          (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α}) atTop (𝓝 1) ∧
      ∀ L, Tendsto (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).real {ω |
        bootstrapTttPValue r (matchedPairsBootLaw n)
          (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α}) atTop (𝓝 L) → ¬ L ≤ α) :=
  ⟨satisfiesAss1HalfLine_expMeasure_one,
    prop_1_part1_refuted_halfLine satisfiesAss1HalfLine_expMeasure_one⟩

/-- Universal refutation of Proposition 1(1) under `SatisfiesAss1Real` on
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ μ))`. -/
theorem prop_1_part1_refuted_real {μ : Measure ℝ} {f : ℝ → ℝ} (hμ : SatisfiesAss1Real μ f) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    IsProbabilityMeasure P ∧ TttOrderDom μ μ ∧ iIndepFun (fun i (ω : ℕ → ℝ) ↦ (ω i, ω i)) P ∧
    (∀ i, HasLaw (fun ω : ℕ → ℝ ↦ (ω i, ω i)) (μ.map fun x : ℝ ↦ (x, x)) P) ∧
    (∀ i, HasLaw (fun ω : ℕ → ℝ ↦ ω i) μ P) ∧
    ((μ.map fun x : ℝ ↦ (x, x)).map Prod.fst = μ ∧
      (μ.map fun x : ℝ ↦ (x, x)).map Prod.snd = μ) ∧
    (∀ (n : ℕ) (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 → P.real {ω | bootstrapTttPValue r
      (matchedPairsBootLaw n) (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α} = 1) ∧
    (∀ (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      Tendsto (fun n ↦ P.real {ω | bootstrapTttPValue r (matchedPairsBootLaw n)
        (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α}) atTop (𝓝 1) ∧
      ∀ L, Tendsto (fun n ↦ P.real {ω | bootstrapTttPValue r (matchedPairsBootLaw n)
        (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α}) atTop (𝓝 L) → ¬ L ≤ α) := by
  have := hμ.isProb
  have hmain := prop_1_part1_refuted_of_ae_eq (P := Measure.infinitePi fun _ : ℕ ↦ μ)
    (X := fun i (ω : ℕ → ℝ) ↦ ω i) (Y := fun i (ω : ℕ → ℝ) ↦ ω i) fun _ ↦ EventuallyEq.rfl
  exact ⟨inferInstance, tttOrderDom_self μ, iIndepFun_diag_infinitePi μ,
    hasLaw_diag_infinitePi μ, hasLaw_eval_infinitePi μ, map_diag_marginals μ, hmain.1, hmain.2⟩

/-- The empirical excess wealth difference process vanishes identically when both samples agree. -/
@[simp]
theorem empEwDelta_self {n : ℕ} (x : Fin n → ℝ) : empEwDelta x x = 0 := by
  ext p; simp [empEwDelta_apply]

/-- Under matched-pairs bootstrap resampling `matchedPairsBootLaw n`, the excess wealth bootstrap
$p$-value for identical paired samples `(x, x)` is identically `0`. -/
@[simp]
theorem bootstrapEwPValue_matchedPairs_self (n : ℕ) (r : ℝ≥0∞) (x : Fin n → ℝ) :
    bootstrapEwPValue r (matchedPairsBootLaw n) x x = 0 := by
  rw [bootstrapEwPValue_def, empEwDelta_self, phiFunctional_zero, mul_zero]
  refine matchedPairsBootLaw_real_eq_zero _ fun ω hω hEq ↦ ?_
  change 0 < Real.sqrt (resampleRate n n) *
    phiFunctional r (empEwDelta (x ∘ ω.1) (x ∘ ω.2) - 0) at hω
  rw [hEq, empEwDelta_self, sub_self, phiFunctional_zero, mul_zero] at hω
  exact lt_irrefl 0 hω

/-- On ANY probability space `(Ω, P)` with paired processes `X, Y : ℕ → Ω → ℝ` satisfying
`X i =ᵐ[P] Y i` for all `i`, the matched-pairs bootstrap excess wealth test rejects with
probability `1` for every sample size `n`, every `r`, and every `α ∈ (0, 1)`. -/
theorem prop_3_part1_refuted_of_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : ℕ → Ω → ℝ} (hXY : ∀ i : ℕ, X i =ᵐ[P] Y i) :
    (∀ (n : ℕ) (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      P.real {ω | bootstrapEwPValue r (matchedPairsBootLaw n)
        (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Y i.1 ω) < α} = 1) ∧
    (∀ (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      Tendsto (fun n ↦ P.real {ω | bootstrapEwPValue r (matchedPairsBootLaw n)
        (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Y i.1 ω) < α}) atTop (𝓝 1) ∧
      ∀ L : ℝ, Tendsto (fun n ↦ P.real {ω | bootstrapEwPValue r (matchedPairsBootLaw n)
        (fun i : Fin n ↦ X i.1 ω) (fun i : Fin n ↦ Y i.1 ω) < α}) atTop (𝓝 L) → ¬ L ≤ α) :=
  measureReal_eq_one_of_ae_zero hXY (fun n r ↦ bootstrapEwPValue r (matchedPairsBootLaw n))
    fun n r x ↦ bootstrapEwPValue_matchedPairs_self n r x

/-- Universal refutation of Proposition 3(1) under `SatisfiesAss1HalfLine` on
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ μ))`. -/
theorem prop_3_part1_refuted_halfLine {μ : Measure ℝ} {f : ℝ → ℝ}
    (hμ : SatisfiesAss1HalfLine μ f) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    IsProbabilityMeasure P ∧ ExcessWealthDom μ μ ∧
    iIndepFun (fun i (ω : ℕ → ℝ) ↦ (ω i, ω i)) P ∧
    (∀ i, HasLaw (fun ω : ℕ → ℝ ↦ (ω i, ω i)) (μ.map fun x : ℝ ↦ (x, x)) P) ∧
    (∀ i, HasLaw (fun ω : ℕ → ℝ ↦ ω i) μ P) ∧
    ((μ.map fun x : ℝ ↦ (x, x)).map Prod.fst = μ ∧
      (μ.map fun x : ℝ ↦ (x, x)).map Prod.snd = μ) ∧
    (∀ (n : ℕ) (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 → P.real {ω | bootstrapEwPValue r
      (matchedPairsBootLaw n) (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α} = 1) ∧
    (∀ (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      Tendsto (fun n ↦ P.real {ω | bootstrapEwPValue r (matchedPairsBootLaw n)
        (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α}) atTop (𝓝 1) ∧
      ∀ L, Tendsto (fun n ↦ P.real {ω | bootstrapEwPValue r (matchedPairsBootLaw n)
        (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α}) atTop (𝓝 L) → ¬ L ≤ α) := by
  have := hμ.isProb
  have hmain := prop_3_part1_refuted_of_ae_eq (P := Measure.infinitePi fun _ : ℕ ↦ μ)
    (X := fun i (ω : ℕ → ℝ) ↦ ω i) (Y := fun i (ω : ℕ → ℝ) ↦ ω i) fun _ ↦ EventuallyEq.rfl
  exact ⟨inferInstance, excessWealthDom_self μ, iIndepFun_diag_infinitePi μ,
    hasLaw_diag_infinitePi μ, hasLaw_eval_infinitePi μ, map_diag_marginals μ, hmain.1, hmain.2⟩

/-- Explicit `expMeasure 1` refutation of Proposition 3(1) on
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ expMeasure 1))`. -/
theorem prop_3_part1_refuted_exp :
    SatisfiesAss1HalfLine (expMeasure 1) (fun x ↦ Real.exp (-x)) ∧
    IsProbabilityMeasure (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) ∧
    ExcessWealthDom (expMeasure 1) (expMeasure 1) ∧
    iIndepFun (fun i (ω : ℕ → ℝ) ↦ (ω i, ω i)) (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1) ∧
    (∀ i, HasLaw (fun ω : ℕ → ℝ ↦ (ω i, ω i)) ((expMeasure 1).map fun x : ℝ ↦ (x, x))
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)) ∧
    (∀ i, HasLaw (fun ω : ℕ → ℝ ↦ ω i) (expMeasure 1)
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1)) ∧
    (((expMeasure 1).map fun x : ℝ ↦ (x, x)).map Prod.fst = expMeasure 1 ∧
      ((expMeasure 1).map fun x : ℝ ↦ (x, x)).map Prod.snd = expMeasure 1) ∧
    (∀ (n : ℕ) (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).real {ω | bootstrapEwPValue r
        (matchedPairsBootLaw n) (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α} = 1) ∧
    (∀ (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      Tendsto (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).real {ω |
        bootstrapEwPValue r (matchedPairsBootLaw n)
          (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α}) atTop (𝓝 1) ∧
      ∀ L, Tendsto (fun n ↦ (Measure.infinitePi fun _ : ℕ ↦ expMeasure 1).real {ω |
        bootstrapEwPValue r (matchedPairsBootLaw n)
          (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α}) atTop (𝓝 L) → ¬ L ≤ α) :=
  ⟨satisfiesAss1HalfLine_expMeasure_one,
    prop_3_part1_refuted_halfLine satisfiesAss1HalfLine_expMeasure_one⟩

/-- Universal refutation of Proposition 3(1) under `SatisfiesAss1Real` on
`(ℕ → ℝ, Measure.infinitePi (fun _ ↦ μ))`. -/
theorem prop_3_part1_refuted_real {μ : Measure ℝ} {f : ℝ → ℝ} (hμ : SatisfiesAss1Real μ f) :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ μ
    IsProbabilityMeasure P ∧ ExcessWealthDom μ μ ∧
    iIndepFun (fun i (ω : ℕ → ℝ) ↦ (ω i, ω i)) P ∧
    (∀ i, HasLaw (fun ω : ℕ → ℝ ↦ (ω i, ω i)) (μ.map fun x : ℝ ↦ (x, x)) P) ∧
    (∀ i, HasLaw (fun ω : ℕ → ℝ ↦ ω i) μ P) ∧
    ((μ.map fun x : ℝ ↦ (x, x)).map Prod.fst = μ ∧
      (μ.map fun x : ℝ ↦ (x, x)).map Prod.snd = μ) ∧
    (∀ (n : ℕ) (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 → P.real {ω | bootstrapEwPValue r
      (matchedPairsBootLaw n) (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α} = 1) ∧
    (∀ (r : ℝ≥0∞) {α : ℝ}, α ∈ Set.Ioo (0 : ℝ) 1 →
      Tendsto (fun n ↦ P.real {ω | bootstrapEwPValue r (matchedPairsBootLaw n)
        (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α}) atTop (𝓝 1) ∧
      ∀ L, Tendsto (fun n ↦ P.real {ω | bootstrapEwPValue r (matchedPairsBootLaw n)
        (fun i : Fin n ↦ ω i.1) (fun i : Fin n ↦ ω i.1) < α}) atTop (𝓝 L) → ¬ L ≤ α) := by
  have := hμ.isProb
  have hmain := prop_3_part1_refuted_of_ae_eq (P := Measure.infinitePi fun _ : ℕ ↦ μ)
    (X := fun i (ω : ℕ → ℝ) ↦ ω i) (Y := fun i (ω : ℕ → ℝ) ↦ ω i) fun _ ↦ EventuallyEq.rfl
  exact ⟨inferInstance, excessWealthDom_self μ, iIndepFun_diag_infinitePi μ,
    hasLaw_diag_infinitePi μ, hasLaw_eval_infinitePi μ, map_diag_marginals μ, hmain.1, hmain.2⟩

end Papers.arxiv_2310_13339
