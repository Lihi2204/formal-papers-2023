module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex E. Kossovsky, Wayne M. Lawton, "A
   Mathematical Analysis of Benford's Law and its Generalization", arXiv:2308.07773 (v1),
   https://arxiv.org/abs/2308.07773. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.Benford.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Papers.arxiv_2308_07773.FourierTransforms
public import Papers.arxiv_2308_07773.RandomVariables
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Fourier

/-!
# Periodized Fourier Coefficients, $F$-Perfection, and Existence/Nonexistence Theorems

This module formalizes the Fourier-series characterization of periodized logarithmic densities,
the definition and generalized Smith compliance criterion for $F$-perfect random variables and
log-densities, the equivalence between $F$-perfection and the canonical Benford predicate
`ProbabilityTheory.IsBenfordRV`, and the main existence and nonexistence results (universal
non-$F_j$-perfection as $F_j \to \infty$ for arbitrary positive random variables, existence of
$F$-perfect positive random variables for $\ln F \le 1/K$ via the Fejér squared-sinc log-density,
and non-$F$-perfection of lognormal and log reflected Gumbel distributions) from Section 6 of
Kossovsky and Lawton, *A Mathematical Analysis of Benford's Law and its Generalization*
(`arXiv:2308.07773v1`), proved under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2308_07773.IsFPerfect`: a random variable $X$ is $F$-perfect under $P$ if
  `rvGlorqSSD F D X P = 0` for every integer $D \ge 2$.
* `Papers.arxiv_2308_07773.IsFPerfectDensity`: a logarithmic density $p : \mathbb{R} \to
  \mathbb{R}$ is $F$-perfect if `densityGlorqSSD F D p = 0` for every integer $D \ge 2$.
* `Papers.arxiv_2308_07773.fejerLogMeasure`: the probability distribution on $(0, \infty)$ whose
  logarithm has density `fejerSincDensity K`.

## Main results

* `Papers.arxiv_2308_07773.integral_periodizedLogDensity_exp_eq_fourierTransformDensity`:
  $\int_0^{\ln F} \widetilde{p}(x) e^{-2\pi i k x / \ln F}\,dx = \widehat{p}(k / \ln F)$ for
  $k \in \mathbb{Z}$.
* `Papers.arxiv_2308_07773.periodizedLogDensity_ae_eq_inv_log_iff_fourierTransformDensity_eq_zero`
  and
  `Papers.arxiv_2308_07773.periodizedLogDensity_eq_inv_log_iff_fourierTransformDensity_eq_zero`:
  $\widetilde{p} = (\ln F)^{-1}$ (almost everywhere on $[0, \ln F)$, or everywhere when
  $\widetilde{p}$ is continuous) if and only if $\widehat{p}(j / \ln F) = 0$ for all
  $j \in \mathbb{Z} \setminus \{0\}$.
* `Papers.arxiv_2308_07773.isFPerfect_iff_isBenfordRV`: for $F > 1$ and an a.e.-positive,
  a.e.-measurable random variable $X$, `IsFPerfect F X P ↔ ProbabilityTheory.IsBenfordRV F X P`.
* `Papers.arxiv_2308_07773.isFPerfectDensity_iff_fourierTransformDensity_eq_zero` and
  `Papers.arxiv_2308_07773.isFPerfect_iff_fourierTransformDensity_eq_zero`: generalized Smith
  compliance theorem characterizing $F$-perfection by $\widehat{p}(j / \ln F) = 0$ for all
  $j \in \mathbb{Z} \setminus \{0\}$.
* `Papers.arxiv_2308_07773.not_forall_isFPerfect_of_tendsto_atTop_general`,
  `Papers.arxiv_2308_07773.not_forall_isFPerfectDensity_of_tendsto_atTop`, and
  `Papers.arxiv_2308_07773.not_forall_isFPerfect_of_tendsto_atTop`: no positive random variable
  (with or without a log-density) is $F_j$-perfect for every $F_j$ along a sequence
  $F_j \to \infty$.
* `Papers.arxiv_2308_07773.isFPerfectDensity_fejerSincDensity`,
  `Papers.arxiv_2308_07773.ae_pos_fejerLogMeasure`,
  `Papers.arxiv_2308_07773.map_log_fejerLogMeasure`,
  `Papers.arxiv_2308_07773.isFPerfect_fejerLogMeasure`, and
  `Papers.arxiv_2308_07773.exists_rv_isFPerfect_of_log_le`: for every $K > 0$, the positive
  random variable with log-density `fejerSincDensity K` is $F$-perfect whenever $1 < F$ and
  $\ln F \le 1 / K$.
* `Papers.arxiv_2308_07773.not_isFPerfectDensity_normalDensity`,
  `Papers.arxiv_2308_07773.not_isFPerfect_logNormal`,
  `Papers.arxiv_2308_07773.not_isFPerfectDensity_reflectedGumbelDensity`, and
  `Papers.arxiv_2308_07773.not_isFPerfect_logReflectedGumbel`: lognormal and log reflected Gumbel
  random variables are never $F$-perfect for any $F > 1$.

## Source correspondence

* Section 6, Lemma 7 (`\label{FTp1}`, Equation (34) `\label{FTp2}`,
  lines 732--745): `integral_periodizedLogDensity_exp_eq_fourierTransformDensity`,
  `periodizedLogDensity_ae_eq_inv_log_iff_fourierTransformDensity_eq_zero`,
  `periodizedLogDensity_eq_inv_log_iff_fourierTransformDensity_eq_zero`.
* Section 6, Definition 3 ($F$-perfect random variables, lines 747--749):
  `IsFPerfect`, `isFPerfect_def`, `isFPerfect_iff`, `isFPerfect_iff_rvRankProb_eq_glorqProb`,
  `isFPerfect_iff_isBenfordRV`, `IsFPerfectDensity`, `isFPerfectDensity_def`,
  `isFPerfectDensity_iff`, `isFPerfectDensity_iff_densityRankProb_eq_glorqProb`,
  `isFPerfect_iff_isFPerfectDensity`.
* Section 6, Lemma 8 (`\label{perf}`, lines 753--756):
  `isFPerfectDensity_iff_fourierTransformDensity_eq_zero`,
  `isFPerfect_iff_fourierTransformDensity_eq_zero`,
  `integral_exp_neg_mul_sq_sub_eq_zero_of_isFPerfectDensity`.
* Section 6, Theorem 2 (`\label{nonexistence1}`, lines 758--792):
  `not_forall_isFPerfect_of_tendsto_atTop_general`,
  `not_forall_isFPerfectDensity_of_tendsto_atTop`, `not_forall_isFPerfect_of_tendsto_atTop`,
  `isFPerfectDensity_fejerSincDensity`, `fejerLogMeasure`, `isProbabilityMeasure_fejerLogMeasure`,
  `ae_pos_fejerLogMeasure`, `map_log_fejerLogMeasure`, `isFPerfect_fejerLogMeasure`,
  `exists_rv_isFPerfect_of_log_le`, `not_isFPerfectDensity_normalDensity`,
  `not_isFPerfect_logNormal`, `not_isFPerfectDensity_reflectedGumbelDensity`,
  `not_isFPerfect_logReflectedGumbel`.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2308_07773

open Complex Filter Finset Function MeasureTheory ProbabilityTheory Real
open PaperLib PaperLib.Real PaperLib.ProbabilityTheory
open TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

/-! ### Periodized Log-Density Fourier Coefficients and Constant Characterization -/
private noncomputable def shiftIco (F : ℝ) (j : ℤ) : Set ℝ :=
  (fun y : ℝ ↦ y - (j : ℝ) * Real.log F) ⁻¹' Set.Ico 0 (Real.log F)
private lemma measurableSet_shiftIco (F : ℝ) (j : ℤ) : MeasurableSet (shiftIco F j) :=
  measurableSet_Ico.preimage (measurable_id.sub_const _)
private lemma preimage_add_shiftIco (F : ℝ) (j : ℤ) :
    (fun x : ℝ ↦ x + (j : ℝ) * Real.log F) ⁻¹' shiftIco F j = Set.Ico 0 (Real.log F) := by
  ext x; simp [shiftIco]
private lemma pairwise_disjoint_shiftIco {F : ℝ} (hF : 1 < F) :
    Pairwise (Disjoint on shiftIco F) := by
  have hL : 0 < Real.log F := Real.log_pos hF
  intro i j hij; rw [Function.onFun, Set.disjoint_left]; intro y hyi hyj
  have hi := Set.mem_Ico.mp hyi; have hj := Set.mem_Ico.mp hyj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith
  · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    nlinarith
private lemma iUnion_shiftIco {F : ℝ} (hF : 1 < F) : (⋃ j : ℤ, shiftIco F j) = Set.univ := by
  have hL : 0 < Real.log F := Real.log_pos hF
  ext y; simp only [Set.mem_iUnion, shiftIco, Set.mem_preimage, Set.mem_Ico, Set.mem_univ, iff_true]
  exact ⟨⌊y / Real.log F⌋, by linarith [(le_div_iff₀ hL).mp (Int.floor_le (y / Real.log F))],
    by linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (y / Real.log F))]⟩
private lemma exp_neg_two_pi_I_div_log_eq_stdExp (F : ℝ) (k : ℤ) (x : ℝ) :
    Complex.exp (-2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑(Real.log F)) =
      CircleMethod.stdExp (-((k : ℝ) * x / Real.log F)) := by
  rw [CircleMethod.stdExp_def]; congr 1; push_cast; ring
private lemma exp_neg_two_pi_I_div_log_shift {F : ℝ} (hF : 1 < F) (k j : ℤ) (x : ℝ) :
    Complex.exp (-2 * ↑Real.pi * Complex.I * ↑k * ↑(x + (j : ℝ) * Real.log F) / ↑(Real.log F)) =
      Complex.exp (-2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑(Real.log F)) := by
  have hL : Real.log F ≠ 0 := (Real.log_pos hF).ne'
  rw [exp_neg_two_pi_I_div_log_eq_stdExp, exp_neg_two_pi_I_div_log_eq_stdExp]
  have harg : -((k : ℝ) * (x + (j : ℝ) * Real.log F) / Real.log F) =
      -((k : ℝ) * x / Real.log F) + ((-k * j : ℤ) : ℝ) := by
    push_cast; field_simp [hL]; ring
  rw [harg, CircleMethod.stdExp_add_intCast]
private lemma norm_exp_neg_two_pi_I_div_log (F : ℝ) (k : ℤ) (x : ℝ) :
    ‖Complex.exp (-2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑(Real.log F))‖ = 1 := by
  rw [exp_neg_two_pi_I_div_log_eq_stdExp, CircleMethod.norm_stdExp]
/-- Periodized Fourier-coefficient folding identity: for $F > 1$, a nonnegative integrable density
$p : \mathbb{R} \to \mathbb{R}$, and $k \in \mathbb{Z}$, the $k$-th Fourier integral of the
periodized log-density $\widetilde{p}$ over $[0, \ln F)$ equals $\widehat{p}(k / \ln F)$. -/
theorem integral_periodizedLogDensity_exp_eq_fourierTransformDensity {F : ℝ} {p : ℝ → ℝ}
    (hF : 1 < F) (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : Integrable p) (k : ℤ) :
    ∫ x in Set.Ico 0 (Real.log F),
      (periodizedLogDensity F p x : ℂ) *
        Complex.exp (-2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑(Real.log F)) =
    fourierTransformDensity p ((k : ℝ) / Real.log F) := by
  let e : ℝ → ℂ := fun x ↦ Complex.exp (-2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑(Real.log F))
  let g : ℝ → ℂ := fun y ↦ (p y : ℂ) * e y
  have he_cont : Continuous e := by
    rw [show e = fun x ↦ CircleMethod.stdExp (-((k : ℝ) * x / Real.log F)) from
      funext (exp_neg_two_pi_I_div_log_eq_stdExp F k)]
    exact CircleMethod.continuous_stdExp.comp (by fun_prop)
  have hnorm_g : ∀ y, ‖g y‖ = p y := fun y ↦ by
    dsimp [g, e]
    rw [norm_mul, norm_exp_neg_two_pi_I_div_log, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hp_nonneg y)]
  have hg_int : Integrable g volume :=
    hp_int.mono' (hp_int.ofReal.1.mul he_cont.aestronglyMeasurable)
      (.of_forall fun y ↦ (hnorm_g y).le)
  have hshift_eq : ∀ (j : ℤ) (x : ℝ),
      g (x + (j : ℝ) * Real.log F) = (p (x + (j : ℝ) * Real.log F) : ℂ) * e x := fun j x ↦ by
    dsimp [g, e]; rw [exp_neg_two_pi_I_div_log_shift hF k j x]
  have hshift_int : ∀ j : ℤ,
      IntegrableOn (fun x ↦ g (x + (j : ℝ) * Real.log F))
        (Set.Ico 0 (Real.log F)) volume := fun j ↦ by
    rw [← preimage_add_shiftIco F j]
    exact (measurePreserving_add_right volume ((j : ℝ) * Real.log F)).integrableOn_comp_preimage
      (measurableEmbedding_addRight _) |>.mpr hg_int.integrableOn
  have hshift_setIntegral : ∀ j : ℤ,
      (∫ x in Set.Ico 0 (Real.log F), g (x + (j : ℝ) * Real.log F)) =
        ∫ y in shiftIco F j, g y := fun j ↦ by
    simpa [preimage_add_shiftIco] using
      (measurePreserving_add_right volume ((j : ℝ) * Real.log F)).setIntegral_preimage_emb
        (measurableEmbedding_addRight _) g (shiftIco F j)
  have hshift_norm_setIntegral : ∀ j : ℤ,
      (∫ x in Set.Ico 0 (Real.log F), ‖g (x + (j : ℝ) * Real.log F)‖) =
        ∫ y in shiftIco F j, ‖g y‖ := fun j ↦ by
    simpa [preimage_add_shiftIco] using
      (measurePreserving_add_right volume ((j : ℝ) * Real.log F)).setIntegral_preimage_emb
        (measurableEmbedding_addRight _) (fun y ↦ ‖g y‖) (shiftIco F j)
  have hhasSum_union : HasSum
      (fun j : ℤ ↦ ∫ x in Set.Ico 0 (Real.log F), g (x + (j : ℝ) * Real.log F))
      (∫ y in ⋃ j : ℤ, shiftIco F j, g y) := by
    simp_rw [hshift_setIntegral]
    exact hasSum_integral_iUnion (measurableSet_shiftIco F) (pairwise_disjoint_shiftIco hF)
      hg_int.integrableOn
  have hsummable_norm : Summable
      (fun j : ℤ ↦ ∫ x in Set.Ico 0 (Real.log F), ‖g (x + (j : ℝ) * Real.log F)‖) := by
    simp_rw [hshift_norm_setIntegral]
    exact (hasSum_integral_iUnion (measurableSet_shiftIco F) (pairwise_disjoint_shiftIco hF)
      hg_int.norm.integrableOn).summable
  have hhasSum_tsum := hasSum_integral_of_summable_integral_norm
    (fun j ↦ (hshift_int j).integrable) hsummable_norm
  have htsum_eq :
      (∫ x in Set.Ico 0 (Real.log F), ∑' j : ℤ, g (x + (j : ℝ) * Real.log F)) = ∫ y, g y := by
    have hunion := hhasSum_tsum.unique hhasSum_union
    rwa [iUnion_shiftIco hF, Measure.restrict_univ] at hunion
  have hpt : ∀ x : ℝ, (periodizedLogDensity F p x : ℂ) * e x =
      ∑' j : ℤ, g (x + (j : ℝ) * Real.log F) := fun x ↦ by
    rw [periodizedLogDensity_def, Complex.ofReal_tsum, ← tsum_mul_right]
    exact tsum_congr fun j ↦ (hshift_eq j x).symm
  have hfour : ∫ y, g y = fourierTransformDensity p ((k : ℝ) / Real.log F) := by
    rw [fourierTransformDensity_def]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp [g, e]; congr 2; push_cast; ring
  simp_rw [← hfour, ← htsum_eq, ← hpt]; rfl
private lemma fourier_neg_eq_exp_div_log {F : ℝ} (hF : 1 < F) (k : ℤ) (x : ℝ) :
    have : Fact (0 < Real.log F) := ⟨Real.log_pos hF⟩
    (fourier (T := Real.log F) (-k) (x : AddCircle (Real.log F)) : ℂ) =
      Complex.exp (-2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑(Real.log F)) := by
  have : Fact (0 < Real.log F) := ⟨Real.log_pos hF⟩
  rw [fourier_coe_apply]; congr 1; push_cast; ring
private lemma hasDerivAt_cexp_mul_div (c : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (c * ↑t)) (c * Complex.exp (c * ↑x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
    simpa using (hasDerivAt_id x).ofReal_comp.const_mul c
  exact h1.cexp.congr_deriv (mul_comm _ _)
private lemma integral_exp_Ico_log_eq_zero {F : ℝ} (hF : 1 < F) {k : ℤ} (hk : k ≠ 0) :
    ∫ x in Set.Ico 0 (Real.log F),
      Complex.exp (-2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑(Real.log F)) = 0 := by
  have hL : 0 < Real.log F := Real.log_pos hF
  have hLC : (Real.log F : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  set c : ℂ := -2 * ↑Real.pi * Complex.I * ↑k / ↑(Real.log F)
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    (Int.cast_ne_zero.mpr hk)) hLC
  have hfun : (fun x : ℝ ↦ Complex.exp (-2 * ↑Real.pi * Complex.I * ↑k * ↑x / ↑(Real.log F))) =
      fun x : ℝ ↦ Complex.exp (c * ↑x) := by ext x; dsimp [c]; ring_nf
  rw [hfun, MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ Complex.exp (c * ↑x) / c)
      (fun x _ ↦ ((hasDerivAt_cexp_mul_div c x).div_const c).congr_deriv
        (mul_div_cancel_left₀ _ hc))
      ((by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (c * ↑x)).intervalIntegrable _ _)]
  have hexpL : Complex.exp (c * ↑(Real.log F)) = 1 := by
    have h1 : c * ↑(Real.log F) = ↑(-k : ℤ) * (2 * ↑Real.pi * Complex.I) := by
      dsimp [c]; push_cast; field_simp [hLC]
    rw [h1, Complex.exp_int_mul_two_pi_mul_I]
  simp [hexpL]

/-- The periodized log-density $\widetilde{p}$ equals $(\ln F)^{-1}$ almost everywhere on
$[0, \ln F)$ if and only if $\widehat{p}(j / \ln F) = 0$ for every nonzero integer $j$. -/
theorem periodizedLogDensity_ae_eq_inv_log_iff_fourierTransformDensity_eq_zero
    {F : ℝ} {p : ℝ → ℝ} (hF : 1 < F) (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : Integrable p)
    (hp_norm : ∫ x, p x = 1) :
    (∀ᵐ x ∂volume.restrict (Set.Ico 0 (Real.log F)),
      periodizedLogDensity F p x = (Real.log F)⁻¹) ↔
    ∀ j : ℤ, j ≠ 0 → fourierTransformDensity p ((j : ℝ) / Real.log F) = 0 := by
  have hL : 0 < Real.log F := Real.log_pos hF
  constructor
  · intro hae j hj
    rw [← integral_periodizedLogDensity_exp_eq_fourierTransformDensity hF hp_nonneg hp_int j]
    have hcongr : (∫ x in Set.Ico 0 (Real.log F),
        (periodizedLogDensity F p x : ℂ) *
          Complex.exp (-2 * ↑Real.pi * Complex.I * ↑j * ↑x / ↑(Real.log F))) =
        ∫ x in Set.Ico 0 (Real.log F),
          (((Real.log F)⁻¹ : ℝ) : ℂ) *
            Complex.exp (-2 * ↑Real.pi * Complex.I * ↑j * ↑x / ↑(Real.log F)) :=
      integral_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])
    rw [hcongr, integral_const_mul, integral_exp_Ico_log_eq_zero hF hj, mul_zero]
  · intro hfour
    have : Fact (0 < Real.log F) := ⟨hL⟩
    let μ₀ : Measure ℝ := volume.restrict (Set.Ico 0 (Real.log F))
    let f₁ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (periodizedLogDensity F p x)
    let f₂ : ℝ → ℝ≥0∞ := fun _ ↦ ENNReal.ofReal (Real.log F)⁻¹
    let ν₁ : Measure ℝ := μ₀.withDensity f₁
    let ν₂ : Measure ℝ := μ₀.withDensity f₂
    have hp_Ico : IntegrableOn (periodizedLogDensity F p) (Set.Ico 0 (Real.log F)) volume :=
      integrableOn_periodizedLogDensity_Ico hF hp_int
    have hf₁_meas : AEMeasurable f₁ μ₀ := hp_Ico.1.aemeasurable.ennreal_ofReal
    have hf₂_meas : AEMeasurable f₂ μ₀ := aemeasurable_const
    have hprob₁ : IsProbabilityMeasure ν₁ := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hp_Ico
          (ae_of_all _ (periodizedLogDensity_nonneg hp_nonneg)),
        integral_periodizedLogDensity_Ico_eq_one hF hp_int hp_norm, ENNReal.ofReal_one]⟩
    have hprob₂ : IsProbabilityMeasure ν₂ := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
        Real.volume_Ico, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.mpr hL.le),
        inv_mul_cancel₀ hL.ne', ENNReal.ofReal_one]⟩
    let q : ℝ → AddCircle (Real.log F) := ((↑) : ℝ → AddCircle (Real.log F))
    have hq : Measurable q := AddCircle.measurable_mk'
    have hmap_eq : ν₁.map q = ν₂.map q := by
      refine (Measure.toProbabilityMeasure_inj _ _).mp
        (ProbabilityMeasure.ext_of_forall_integral_fourier_eq fun n ↦ ?_)
      simp only [Measure.coe_toProbabilityMeasure]
      rw [integral_map hq.aemeasurable
        (fourier (T := Real.log F) n).continuous.aestronglyMeasurable,
        integral_map hq.aemeasurable
        (fourier (T := Real.log F) n).continuous.aestronglyMeasurable]
      by_cases hn : n = 0
      · subst hn; simp
      · have hneg : -n ≠ 0 := neg_ne_zero.mpr hn
        have hLHS : ∫ x, fourier (T := Real.log F) n (q x) ∂ν₁ = 0 := by
          rw [TauCeti.Probability.integral_withDensity_ofReal hp_Ico.1.aemeasurable
            (ae_of_all _ (periodizedLogDensity_nonneg hp_nonneg))]
          have heq : (∫ x, periodizedLogDensity F p x •
              fourier (T := Real.log F) n (q x) ∂μ₀) =
              ∫ x in Set.Ico 0 (Real.log F), (periodizedLogDensity F p x : ℂ) *
                Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(-n) * ↑x / ↑(Real.log F)) := by
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only [q]
            rw [Complex.real_smul, ← fourier_neg_eq_exp_div_log hF (-n) x, neg_neg]
          rw [heq,
            integral_periodizedLogDensity_exp_eq_fourierTransformDensity hF hp_nonneg hp_int (-n)]
          exact hfour (-n) hneg
        have hRHS : ∫ x, fourier (T := Real.log F) n (q x) ∂ν₂ = 0 := by
          rw [TauCeti.Probability.integral_withDensity_ofReal aemeasurable_const
            (ae_of_all _ fun _ ↦ inv_nonneg.mpr hL.le)]
          have heq : (∫ x, (Real.log F)⁻¹ • fourier (T := Real.log F) n (q x) ∂μ₀) =
              (((Real.log F)⁻¹ : ℝ) : ℂ) * ∫ x in Set.Ico 0 (Real.log F),
                Complex.exp (-2 * ↑Real.pi * Complex.I * ↑(-n) * ↑x / ↑(Real.log F)) := by
            rw [← integral_const_mul]
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only [q]
            rw [Complex.real_smul, ← fourier_neg_eq_exp_div_log hF (-n) x, neg_neg]
          rw [heq, integral_exp_Ico_log_eq_zero hF hneg, mul_zero]
        rw [hLHS, hRHS]
    let ψ : AddCircle (Real.log F) → ℝ := fun z ↦ (AddCircle.equivIco (Real.log F) 0 z : ℝ)
    have hψ : Measurable ψ :=
      measurable_subtype_coe.comp (AddCircle.measurableEquivIco (Real.log F) 0).measurable
    have hleft : ∀ x ∈ Set.Ico 0 (Real.log F), ψ (q x) = x := fun x hx ↦ by
      have hx' : x ∈ Set.Ico (0 : ℝ) (0 + Real.log F) := by simpa only [zero_add] using hx
      exact congrArg Subtype.val (AddCircle.equivIco_coe_eq hx')
    have hμ₀_compl : μ₀ (Set.Ico 0 (Real.log F))ᶜ = 0 := by
      rw [Measure.restrict_apply measurableSet_Ico.compl, Set.compl_inter_self, measure_empty]
    have hae_ν₁ : ∀ᵐ x ∂ν₁, ψ (q x) = x := by
      have hnull : ν₁ (Set.Ico 0 (Real.log F))ᶜ = 0 := by
        rw [withDensity_apply _ measurableSet_Ico.compl, Measure.restrict_eq_zero.mpr hμ₀_compl,
          lintegral_zero_measure]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx; exact hleft x (not_not.mp hx)
    have hae_ν₂ : ∀ᵐ x ∂ν₂, ψ (q x) = x := by
      have hnull : ν₂ (Set.Ico 0 (Real.log F))ᶜ = 0 := by
        rw [withDensity_apply _ measurableSet_Ico.compl, Measure.restrict_eq_zero.mpr hμ₀_compl,
          lintegral_zero_measure]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx; exact hleft x (not_not.mp hx)
    have hν_eq : ν₁ = ν₂ := by
      calc ν₁
        _ = ν₁.map id := Measure.map_id.symm
        _ = ν₁.map (ψ ∘ q) := Measure.map_congr (hae_ν₁.mono fun _ h ↦ h.symm)
        _ = (ν₁.map q).map ψ := (Measure.map_map hψ hq).symm
        _ = (ν₂.map q).map ψ := by rw [hmap_eq]
        _ = ν₂.map (ψ ∘ q) := Measure.map_map hψ hq
        _ = ν₂.map id := Measure.map_congr hae_ν₂
        _ = ν₂ := Measure.map_id
    have hfeq : f₁ =ᵐ[μ₀] f₂ := (withDensity_eq_iff_of_sigmaFinite hf₁_meas hf₂_meas).mp hν_eq
    filter_upwards [hfeq] with x hx
    have hto := congrArg ENNReal.toReal hx
    rwa [ENNReal.toReal_ofReal (periodizedLogDensity_nonneg hp_nonneg x),
      ENNReal.toReal_ofReal (inv_nonneg.mpr hL.le)] at hto

/-- When the periodized log-density $\widetilde{p}$ is continuous on $\mathbb{R}$,
$\widetilde{p}(x) = (\ln F)^{-1}$ for all $x \in \mathbb{R}$ if and only if
$\widehat{p}(j / \ln F) = 0$ for every nonzero integer $j$. -/
theorem periodizedLogDensity_eq_inv_log_iff_fourierTransformDensity_eq_zero
    {F : ℝ} {p : ℝ → ℝ} (hF : 1 < F) (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : Integrable p)
    (hp_norm : ∫ x, p x = 1) (hcont : Continuous (periodizedLogDensity F p)) :
    (∀ x, periodizedLogDensity F p x = (Real.log F)⁻¹) ↔
    ∀ j : ℤ, j ≠ 0 → fourierTransformDensity p ((j : ℝ) / Real.log F) = 0 := by
  rw [← periodizedLogDensity_ae_eq_inv_log_iff_fourierTransformDensity_eq_zero
    hF hp_nonneg hp_int hp_norm]
  refine ⟨fun h ↦ ae_of_all _ h, fun hae x ↦ ?_⟩
  have hL : 0 < Real.log F := Real.log_pos hF
  have heqOn : Set.EqOn (periodizedLogDensity F p) (fun _ ↦ (Real.log F)⁻¹)
      (Set.Ico 0 (Real.log F)) :=
    Measure.eqOn_Ico_of_ae_eq volume hae hcont.continuousOn continuousOn_const
  let j : ℤ := ⌊x / Real.log F⌋
  have hmem : x - (j : ℝ) * Real.log F ∈ Set.Ico 0 (Real.log F) :=
    ⟨by linarith [(le_div_iff₀ hL).mp (Int.floor_le (x / Real.log F))],
      by linarith [(div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x / Real.log F))]⟩
  have hper := (periodizedLogDensity_periodic F p).int_mul j (x - (j : ℝ) * Real.log F)
  rw [sub_add_cancel] at hper
  exact hper.trans (heqOn hmem)

/-! ### $F$-Perfect Random Variables and Log-Densities -/

/-- A random variable $X$ is $F$-perfect under measure $P$ if its sum-of-squares deviation
`rvGlorqSSD F D X P` vanishes for every integer $D \ge 2$. -/
def IsFPerfect {Ω : Type*} [MeasurableSpace Ω] (F : ℝ) (X : Ω → ℝ) (P : Measure Ω) : Prop :=
  ∀ D : ℕ, 2 ≤ D → rvGlorqSSD F D X P = 0
theorem isFPerfect_def {Ω : Type*} [MeasurableSpace Ω] (F : ℝ) (X : Ω → ℝ) (P : Measure Ω) :
    IsFPerfect F X P = (∀ D : ℕ, 2 ≤ D → rvGlorqSSD F D X P = 0) := rfl
@[simp, grind =]
theorem isFPerfect_iff {Ω : Type*} [MeasurableSpace Ω] (F : ℝ) (X : Ω → ℝ) (P : Measure Ω) :
    IsFPerfect F X P ↔ ∀ D : ℕ, 2 ≤ D → rvGlorqSSD F D X P = 0 := Iff.rfl
/-- A random variable $X$ is $F$-perfect if and only if its rank probabilities agree with the GLORQ
probabilities $L_{F,D}(d)$ for every $D \ge 2$ and $d \in \{1, \dots, D\}$. -/
theorem isFPerfect_iff_rvRankProb_eq_glorqProb {Ω : Type*} [MeasurableSpace Ω]
    (F : ℝ) (X : Ω → ℝ) (P : Measure Ω) :
    IsFPerfect F X P ↔
      ∀ D : ℕ, 2 ≤ D → ∀ d ∈ Icc 1 D, rvRankProb F D X P d = glorqProb F D d := by
  simp_rw [isFPerfect_iff, rvGlorqSSD_eq_zero_iff]

private lemma biUnion_mantissaBin_eq_Ico {F : ℝ} (hF : 1 < F) (D k : ℕ) :
    (⋃ d ∈ Icc 1 k, mantissaBin F D d) = Set.Ico 1 (1 + (k : ℝ) * (F - 1) / (D : ℝ)) := by
  have hstep : 0 ≤ (F - 1) / (D : ℝ) := div_nonneg (sub_nonneg.mpr hF.le) (Nat.cast_nonneg D)
  induction k with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by ext d; simp; omega
    rw [hIcc, Finset.set_biUnion_insert, ih, mantissaBin_def, Set.union_comm]
    have hcast : ((k + 1 : ℕ) : ℝ) - 1 = (k : ℝ) := by push_cast; ring
    rw [hcast]
    refine Set.Ico_union_Ico_eq_Ico ?_ ?_
    · have : 0 ≤ (k : ℝ) * ((F - 1) / (D : ℝ)) := mul_nonneg (Nat.cast_nonneg k) hstep
      linarith [mul_div_assoc (k : ℝ) (F - 1) (D : ℝ)]
    · rw [mul_div_assoc, mul_div_assoc]
      have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      gcongr

private lemma pairwiseDisjoint_mantissaBin {F : ℝ} (hF : 1 < F) (D k : ℕ) :
    Set.PairwiseDisjoint (↑(Icc 1 k) : Set ℕ) (mantissaBin F D) := by
  intro d₁ _ d₂ _ hne
  rw [Function.onFun, mantissaBin_def, mantissaBin_def, Set.disjoint_left]
  intro x hx₁ hx₂
  have hstep : 0 ≤ (F - 1) / (D : ℝ) := div_nonneg (sub_nonneg.mpr hF.le) (Nat.cast_nonneg D)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : (d₁ : ℝ) ≤ (d₂ : ℝ) - 1 := by
      have : ((d₁ + 1 : ℕ) : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hlt
      push_cast at this; linarith
    have : 1 + (d₁ : ℝ) * (F - 1) / (D : ℝ) ≤ 1 + ((d₂ : ℝ) - 1) * (F - 1) / (D : ℝ) := by
      rw [mul_div_assoc, mul_div_assoc]; gcongr
    linarith [hx₁.2, hx₂.1]
  · have hle : (d₂ : ℝ) ≤ (d₁ : ℝ) - 1 := by
      have : ((d₂ + 1 : ℕ) : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hgt
      push_cast at this; linarith
    have : 1 + (d₂ : ℝ) * (F - 1) / (D : ℝ) ≤ 1 + ((d₁ : ℝ) - 1) * (F - 1) / (D : ℝ) := by
      rw [mul_div_assoc, mul_div_assoc]; gcongr
    linarith [hx₂.2, hx₁.1]

private lemma measure_eq_measure_inter_of_compl_zero {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {s t : Set α} (ht : μ tᶜ = 0) : μ s = μ (s ∩ t) := by
  refine le_antisymm ?_ (measure_mono Set.inter_subset_left)
  have hsub : s ⊆ s ∩ t ∪ tᶜ := fun x hx ↦
    (Classical.em (x ∈ t)).elim (fun hxt ↦ Or.inl ⟨hx, hxt⟩) Or.inr
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [ht, add_zero]))

/-- For $F > 1$ and an almost everywhere positive, a.e.-measurable random variable $X$ under a
probability measure $P$, $X$ is $F$-perfect if and only if $X$ satisfies Benford's law in base $F$
(`ProbabilityTheory.IsBenfordRV F X P`). -/
theorem isFPerfect_iff_isBenfordRV {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {F : ℝ}
    (hF : 1 < F) (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω) :
    IsFPerfect F X P ↔ ProbabilityTheory.IsBenfordRV F X P := by
  let ν : Measure ℝ := P.map (fun ω ↦ Real.mantissa F (X ω))
  have hM : AEMeasurable (fun ω ↦ Real.mantissa F (X ω)) P :=
    (Real.measurable_mantissa F).comp_aemeasurable hX
  have : IsProbabilityMeasure ν :=
    ⟨by
      rw [Measure.map_apply_of_aemeasurable hM MeasurableSet.univ, Set.preimage_univ,
        measure_univ]⟩
  have : IsProbabilityMeasure (benfordMeasure F) := isProbabilityMeasure_benfordMeasure F
  have hν_compl : ν (Set.Ico 1 F)ᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable hM measurableSet_Ico.compl]
    have hempty : (fun ω ↦ Real.mantissa F (X ω)) ⁻¹' (Set.Ico 1 F)ᶜ = ∅ := by
      ext ω; simp [Real.mantissa_mem_Ico hF]
    rw [hempty, measure_empty]
  have hB_compl : benfordMeasure F (Set.Ico 1 F)ᶜ = 0 := benfordMeasure_compl_Ico hF
  have hrank : ∀ D : ℕ, 1 ≤ D → ∀ d ∈ Icc 1 D,
      rvRankProb F D X P d = ν.real (mantissaBin F D d) := by
    intro D hD d hd
    rw [rvRankProb_def, Measure.real_def, Measure.real_def]
    congr 1
    rw [Measure.map_apply_of_aemeasurable hM (by rw [mantissaBin_def]; exact measurableSet_Ico)]
    refine measure_congr ?_
    filter_upwards [hX_pos] with ω hω
    simp only [Set.mem_preimage]
    rw [rankFD_eq_iff_mem_sigmaFD hF hD hω, mem_sigmaFD_iff_mantissa hF hω hd]
  constructor
  · intro hperf
    rw [isBenfordRV_iff]
    have hbin : ∀ D : ℕ, 2 ≤ D → ∀ d ∈ Icc 1 D,
        ν (mantissaBin F D d) = benfordMeasure F (mantissaBin F D d) := by
      intro D hD d hd
      have hreal : ν.real (mantissaBin F D d) = (benfordMeasure F).real (mantissaBin F D d) := by
        rw [← hrank D (by omega) d hd,
          (isFPerfect_iff_rvRankProb_eq_glorqProb F X P).mp hperf D hD d hd,
          benfordMeasure_real_mantissaBin_eq_glorqProb hF hd]
      rw [Measure.real_def, Measure.real_def] at hreal
      exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _)
        (measure_ne_top (benfordMeasure F) _)).mp hreal
    have hIco_one : ∀ a : ℝ, ν (Set.Ico 1 a) = benfordMeasure F (Set.Ico 1 a) := by
      intro a
      by_cases ha1 : a ≤ 1
      · simp [Set.Ico_eq_empty_of_le ha1]
      push Not at ha1
      by_cases haF : F ≤ a
      · have hsub : Set.Ico 1 F ⊆ Set.Ico 1 a := Set.Ico_subset_Ico_right haF
        have h1 : ν (Set.Ico 1 a) = 1 := by
          have huniv : ν (Set.Ico 1 F) = 1 := by
            have := measure_eq_measure_inter_of_compl_zero ν hν_compl (s := Set.univ)
            simpa [Set.univ_inter] using this.symm
          exact le_antisymm ((measure_mono (Set.subset_univ _)).trans (by simp))
            (huniv ▸ measure_mono hsub)
        have h2 : benfordMeasure F (Set.Ico 1 a) = 1 := by
          have huniv : benfordMeasure F (Set.Ico 1 F) = 1 := by
            have := measure_eq_measure_inter_of_compl_zero (benfordMeasure F) hB_compl
              (s := Set.univ)
            simpa [Set.univ_inter] using this.symm
          exact le_antisymm ((measure_mono (Set.subset_univ _)).trans (by simp))
            (huniv ▸ measure_mono hsub)
        rw [h1, h2]
      push Not at haF
      have hF1 : 0 < F - 1 := sub_pos.mpr hF
      let D : ℕ → ℕ := fun n ↦ 2 ^ (n + 1)
      let k : ℕ → ℕ := fun n ↦ ⌊(D n : ℝ) * (a - 1) / (F - 1)⌋₊
      let x : ℕ → ℝ := fun n ↦ 1 + (k n : ℝ) * (F - 1) / (D n : ℝ)
      have hD2 : ∀ n, 2 ≤ D n := fun n ↦ by
        dsimp [D]
        exact le_trans (by norm_num : 2 ≤ 2 ^ 1)
          (Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos n))
      have hD_pos : ∀ n, (0 : ℝ) < (D n : ℝ) := fun n ↦ by
        exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) (hD2 n)
      have hk_le : ∀ n, k n ≤ D n := fun n ↦ by
        refine Nat.floor_le_of_le ?_
        have hrat : (a - 1) / (F - 1) ≤ 1 := (div_le_one hF1).mpr (by linarith)
        rw [mul_div_assoc]
        exact (mul_le_of_le_one_right (hD_pos n).le hrat)
      have hIco_x : ∀ n, ν (Set.Ico 1 (x n)) = benfordMeasure F (Set.Ico 1 (x n)) := fun n ↦ by
        dsimp only [x]
        rw [← biUnion_mantissaBin_eq_Ico hF (D n) (k n),
          measure_biUnion_finset (pairwiseDisjoint_mantissaBin hF (D n) (k n))
            (fun d _ ↦ by rw [mantissaBin_def]; exact measurableSet_Ico),
          measure_biUnion_finset (pairwiseDisjoint_mantissaBin hF (D n) (k n))
            (fun d _ ↦ by rw [mantissaBin_def]; exact measurableSet_Ico)]
        refine Finset.sum_congr rfl fun d hd ↦ hbin (D n) (hD2 n) d ?_
        exact mem_Icc.mpr ⟨(mem_Icc.mp hd).1, (mem_Icc.mp hd).2.trans (hk_le n)⟩
      have hx_mono : Monotone x := by
        refine monotone_nat_of_le_succ fun n ↦ ?_
        have h2k : 2 * k n ≤ k (n + 1) := by
          refine Nat.le_floor ?_
          have hfl : (k n : ℝ) ≤ (D n : ℝ) * (a - 1) / (F - 1) :=
            Nat.floor_le (div_nonneg (mul_nonneg (hD_pos n).le (sub_nonneg.mpr ha1.le)) hF1.le)
          have hDsucc : (D (n + 1) : ℝ) = 2 * (D n : ℝ) := by
            dsimp [D]; rw [pow_succ']; push_cast; ring
          have hmul2 : 2 * (D n : ℝ) * (a - 1) / (F - 1) =
              2 * ((D n : ℝ) * (a - 1) / (F - 1)) := by ring
          rw [hDsucc, hmul2]; push_cast; linarith
        dsimp only [x]
        have hDsucc : (D (n + 1) : ℝ) = 2 * (D n : ℝ) := by
          dsimp [D]; rw [pow_succ']; push_cast; ring
        have hrewrite : (k n : ℝ) * (F - 1) / (D n : ℝ) =
            ((2 * k n : ℕ) : ℝ) * (F - 1) / (D (n + 1) : ℝ) := by
          rw [hDsucc]; push_cast; field_simp [(hD_pos n).ne']
        rw [hrewrite]
        have h2kR : ((2 * k n : ℕ) : ℝ) ≤ (k (n + 1) : ℝ) := by exact_mod_cast h2k
        gcongr
      have hUnion : (⋃ n : ℕ, Set.Ico 1 (x n)) = Set.Ico 1 a := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_Ico]
        constructor
        · rintro ⟨n, hy1, hyx⟩
          refine ⟨hy1, lt_of_lt_of_le hyx ?_⟩
          have hfl : (k n : ℝ) ≤ (D n : ℝ) * (a - 1) / (F - 1) :=
            Nat.floor_le (div_nonneg (mul_nonneg (hD_pos n).le (sub_nonneg.mpr ha1.le)) hF1.le)
          have hmul : (k n : ℝ) * (F - 1) / (D n : ℝ) ≤ a - 1 := by
            rw [div_le_iff₀ (hD_pos n)]
            have := (le_div_iff₀ hF1).mp hfl
            linarith
          dsimp [x]; linarith
        · rintro ⟨hy1, hya⟩
          obtain ⟨N, hN⟩ := exists_nat_gt ((F - 1) / (a - y))
          have hND : (N : ℝ) < (D N : ℝ) := by
            have hlt : N < 2 ^ (N + 1) := lt_of_lt_of_le Nat.lt_two_pow_self
              (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ N))
            exact_mod_cast hlt
          have hstep_lt : (F - 1) / (D N : ℝ) < a - y := by
            have h1 : (F - 1) / (a - y) < (D N : ℝ) := hN.trans hND
            rw [div_lt_iff₀ (sub_pos.mpr hya)] at h1
            rw [div_lt_iff₀ (hD_pos N)]
            linarith
          have hfl_lt : (D N : ℝ) * (a - 1) / (F - 1) < (k N : ℝ) + 1 := Nat.lt_floor_add_one _
          have hmul_lt : a - 1 < ((k N : ℝ) + 1) * (F - 1) / (D N : ℝ) := by
            rw [lt_div_iff₀ (hD_pos N)]
            have := (div_lt_iff₀ hF1).mp hfl_lt
            linarith
          refine ⟨N, hy1, ?_⟩
          dsimp [x]
          have hsplit : ((k N : ℝ) + 1) * (F - 1) / (D N : ℝ) =
              (k N : ℝ) * (F - 1) / (D N : ℝ) + (F - 1) / (D N : ℝ) := by ring
          linarith
      have hmono_set : Monotone (fun n ↦ Set.Ico 1 (x n)) :=
        fun _ _ hmn ↦ Set.Ico_subset_Ico_right (hx_mono hmn)
      have ht₁ := tendsto_measure_iUnion_atTop (μ := ν) hmono_set
      have ht₂ := tendsto_measure_iUnion_atTop (μ := benfordMeasure F) hmono_set
      have heq_fn : (⇑ν ∘ fun n ↦ Set.Ico 1 (x n)) =
          (⇑(benfordMeasure F) ∘ fun n ↦ Set.Ico 1 (x n)) := funext hIco_x
      rw [heq_fn] at ht₁
      rw [← hUnion]
      exact tendsto_nhds_unique ht₁ ht₂
    refine Measure.ext_of_Ico ν (benfordMeasure F) fun a b _ ↦ ?_
    rw [measure_eq_measure_inter_of_compl_zero ν hν_compl,
      measure_eq_measure_inter_of_compl_zero (benfordMeasure F) hB_compl,
      Set.Ico_inter_Ico]
    set u := max a 1
    set v := min b F
    by_cases huv : v ≤ u
    · simp [Set.Ico_eq_empty_of_le huv]
    push Not at huv
    have hu1 : 1 ≤ u := le_max_right a 1
    have hdisj : Disjoint (Set.Ico 1 u) (Set.Ico u v) := by
      rw [Set.disjoint_left]; intro z hz1 hz2; linarith [hz1.2, hz2.1]
    have hadd₁ : ν (Set.Ico 1 u) + ν (Set.Ico u v) = ν (Set.Ico 1 v) := by
      rw [← measure_union hdisj measurableSet_Ico, Set.Ico_union_Ico_eq_Ico hu1 huv.le]
    have hadd₂ : benfordMeasure F (Set.Ico 1 u) + benfordMeasure F (Set.Ico u v) =
        benfordMeasure F (Set.Ico 1 v) := by
      rw [← measure_union hdisj measurableSet_Ico, Set.Ico_union_Ico_eq_Ico hu1 huv.le]
    rw [hIco_one u, hIco_one v] at hadd₁
    exact (ENNReal.add_right_inj (measure_ne_top (benfordMeasure F) _)).mp (hadd₁.trans hadd₂.symm)
  · intro hB
    rw [isBenfordRV_iff] at hB
    change ν = benfordMeasure F at hB
    rw [isFPerfect_iff_rvRankProb_eq_glorqProb]
    intro D hD d hd
    rw [hrank D (by omega) d hd, hB, benfordMeasure_real_mantissaBin_eq_glorqProb hF hd]

/-- A logarithmic density $p : \mathbb{R} \to \mathbb{R}$ is $F$-perfect if
`densityGlorqSSD F D p = 0` for every integer $D \ge 2$. -/
def IsFPerfectDensity (F : ℝ) (p : ℝ → ℝ) : Prop :=
  ∀ D : ℕ, 2 ≤ D → densityGlorqSSD F D p = 0
theorem isFPerfectDensity_def (F : ℝ) (p : ℝ → ℝ) :
    IsFPerfectDensity F p = (∀ D : ℕ, 2 ≤ D → densityGlorqSSD F D p = 0) := rfl
@[simp, grind =]
theorem isFPerfectDensity_iff (F : ℝ) (p : ℝ → ℝ) :
    IsFPerfectDensity F p ↔ ∀ D : ℕ, 2 ≤ D → densityGlorqSSD F D p = 0 := Iff.rfl
/-- A log-density $p$ is $F$-perfect if and only if `densityRankProb F D p d = glorqProb F D d` for
every $D \ge 2$ and $d \in \{1, \dots, D\}$. -/
theorem isFPerfectDensity_iff_densityRankProb_eq_glorqProb (F : ℝ) (p : ℝ → ℝ) :
    IsFPerfectDensity F p ↔
      ∀ D : ℕ, 2 ≤ D → ∀ d ∈ Icc 1 D, densityRankProb F D p d = glorqProb F D d := by
  simp_rw [isFPerfectDensity_iff, densityGlorqSSD_eq_zero_iff]
private lemma isProbabilityMeasure_map_exp_withDensity {p : ℝ → ℝ}
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : Integrable p) (hp_norm : ∫ x, p x = 1) :
    IsProbabilityMeasure
      ((volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).map Real.exp) := by
  have : IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ hp_nonneg), hp_norm,
      ENNReal.ofReal_one]⟩
  infer_instance
private lemma aemeasurable_of_map_eq_map_exp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {f : ℝ → ℝ≥0∞} (hX : P.map X = (volume.withDensity f).map Real.exp) :
    AEMeasurable X P := by
  by_contra hnot
  have hP : P ≠ 0 := fun h0 ↦ hnot (h0 ▸ aemeasurable_zero_measure)
  let c : ℝ := Classical.ofNonempty
  have hdirac : P.map X = Measure.dirac c :=
    Measure.map_of_not_aemeasurable_of_ne_zero hnot hP
  have h1 : (P.map X) {c} = 1 := by
    rw [hdirac, Measure.dirac_apply' c (measurableSet_singleton c)]; simp
  have hsub : (Real.exp ⁻¹' {c}).Subsingleton := fun x hx y hy ↦
    Real.exp_injective (hx.trans hy.symm)
  have hvol0 : volume (Real.exp ⁻¹' {c}) = 0 := hsub.measure_zero volume
  have h0 : (P.map X) {c} = 0 := by
    rw [hX, Measure.map_apply Real.measurable_exp (measurableSet_singleton c),
      withDensity_apply _ (Real.measurable_exp (measurableSet_singleton c)),
      Measure.restrict_eq_zero.mpr hvol0, lintegral_zero_measure]
  exact one_ne_zero (h1.symm.trans h0)
/-- For a positive random variable $X$ whose logarithm has nonnegative integrable density $p$,
$X$ is $F$-perfect under $P$ if and only if $p$ is an $F$-perfect log-density. -/
theorem isFPerfect_iff_isFPerfectDensity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {F : ℝ} {p : ℝ → ℝ} (hF : 1 < F)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : Integrable p)
    (hmap : P.map X = (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).map Real.exp) :
    IsFPerfect F X P ↔ IsFPerfectDensity F p := by
  have hX : AEMeasurable X P := aemeasurable_of_map_eq_map_exp hmap
  simp_rw [isFPerfect_iff, isFPerfectDensity_iff,
    rvGlorqSSD_eq_densityGlorqSSD hF hX hp_nonneg hp_int hmap]
/-! ### Generalized Smith Compliance Criterion for $F$-Perfection -/

private lemma norm_exp_sub_exp_le_of_mem_logBin {F x : ℝ} {D d : ℕ} (hF : 1 < F)
    (hd : d ∈ Icc 1 D) (hx : x ∈ logBin F D d) (j : ℤ) :
    let a := Real.log (1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ))
    ‖Complex.exp (-2 * ↑Real.pi * Complex.I * ↑j * ↑x / ↑(Real.log F)) -
      Complex.exp (-2 * ↑Real.pi * Complex.I * ↑j * ↑a / ↑(Real.log F))‖ ≤
      (2 * Real.pi * |(j : ℝ)| / Real.log F) * ((F - 1) / (D : ℝ)) := by
  intro a
  have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
  have hL : 0 < Real.log F := Real.log_pos hF
  have hF1 : 0 ≤ F - 1 := (sub_pos.mpr hF).le
  have ha1 : 1 ≤ 1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ) := by
    have hd0 : 0 ≤ (d : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hd1)
    linarith [div_nonneg (mul_nonneg hd0 hF1) (Nat.cast_nonneg D)]
  have ha0 : 0 < 1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ) := zero_lt_one.trans_le ha1
  have hb0 : 0 < 1 + (d : ℝ) * (F - 1) / (D : ℝ) := by
    linarith [div_nonneg (mul_nonneg (Nat.cast_nonneg d) hF1) (Nat.cast_nonneg D)]
  rw [logBin_def, Set.mem_Ico] at hx
  have hlen : Real.log (1 + (d : ℝ) * (F - 1) / (D : ℝ)) - a ≤ (F - 1) / (D : ℝ) := by
    dsimp [a]; rw [← Real.log_div hb0.ne' ha0.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
    have hsub : (1 + (d : ℝ) * (F - 1) / (D : ℝ)) /
        (1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ)) - 1 =
        ((F - 1) / (D : ℝ)) / (1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ)) := by
      rw [div_sub_one ha0.ne']; congr 1; ring
    rw [hsub] at hlog
    exact hlog.trans (div_le_self (div_nonneg hF1 (Nat.cast_nonneg D)) ha1)
  have hxa : |x - a| ≤ (F - 1) / (D : ℝ) := by
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)]; linarith [hx.2]
  let θ : ℝ → ℝ := fun t ↦ -2 * Real.pi * (j : ℝ) * t / Real.log F
  have hfac : Complex.exp (-2 * ↑Real.pi * Complex.I * ↑j * ↑x / ↑(Real.log F)) -
      Complex.exp (-2 * ↑Real.pi * Complex.I * ↑j * ↑a / ↑(Real.log F)) =
      Complex.exp (-2 * ↑Real.pi * Complex.I * ↑j * ↑a / ↑(Real.log F)) *
        (Complex.exp (Complex.I * ↑(θ x - θ a)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; dsimp [θ]; push_cast; ring
  rw [hfac, norm_mul, norm_exp_neg_two_pi_I_div_log, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  have hθ : θ x - θ a = (-2 * Real.pi * (j : ℝ) / Real.log F) * (x - a) := by dsimp [θ]; ring
  rw [hθ, Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_mul,
    abs_of_neg (by linarith [Real.pi_pos] : (-2 : ℝ) < 0), neg_neg,
    abs_of_pos Real.pi_pos, abs_of_pos hL]
  gcongr

/-- If $p$ is an $F$-perfect log-density and $\widetilde{p}$ is continuous on $[0, \ln F]$, then
the weighted $L^2$ deviation integral vanishes:
$(F - 1) \int_0^{\ln F} e^{-x} (\widetilde{p}(x) - (\ln F)^{-1})^2\,dx = 0$. -/
theorem integral_exp_neg_mul_sq_sub_eq_zero_of_isFPerfectDensity {F : ℝ} {p : ℝ → ℝ}
    (hF : 1 < F) (hcont : ContinuousOn (periodizedLogDensity F p) (Set.Icc 0 (Real.log F)))
    (hperf : IsFPerfectDensity F p) :
    (F - 1) * (∫ x in Set.Ico 0 (Real.log F),
      Real.exp (-x) * (periodizedLogDensity F p x - (Real.log F)⁻¹) ^ 2) = 0 := by
  have hlim := tendsto_mul_densityGlorqSSD_atTop hF hcont
  have hzero : Filter.Tendsto (fun D : ℕ ↦ (D : ℝ) * densityGlorqSSD F D p) atTop (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with D hD
    rw [hperf D hD, mul_zero]
  exact tendsto_nhds_unique hlim hzero

/-- Generalized Smith compliance theorem for log-densities: a probability density
$p : \mathbb{R} \to \mathbb{R}$ is $F$-perfect ($F > 1$) if and only if
$\widehat{p}(j / \ln F) = 0$ for every nonzero integer $j$. -/
theorem isFPerfectDensity_iff_fourierTransformDensity_eq_zero {F : ℝ} {p : ℝ → ℝ}
    (hF : 1 < F) (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : Integrable p)
    (hp_norm : ∫ x, p x = 1) :
    IsFPerfectDensity F p ↔
      ∀ j : ℤ, j ≠ 0 → fourierTransformDensity p ((j : ℝ) / Real.log F) = 0 := by
  constructor
  · intro hperf j hj
    have hL : 0 < Real.log F := Real.log_pos hF
    let g : ℝ → ℝ := fun x ↦ periodizedLogDensity F p x - (Real.log F)⁻¹
    let e : ℝ → ℂ := fun x ↦ Complex.exp (-2 * ↑Real.pi * Complex.I * ↑j * ↑x / ↑(Real.log F))
    have he_cont : Continuous e := by
      rw [show e = fun x ↦ CircleMethod.stdExp (-((j : ℝ) * x / Real.log F)) from
        funext (exp_neg_two_pi_I_div_log_eq_stdExp F j)]
      exact CircleMethod.continuous_stdExp.comp (by fun_prop)
    have hp_Ico : IntegrableOn (periodizedLogDensity F p) (Set.Ico 0 (Real.log F)) volume :=
      integrableOn_periodizedLogDensity_Ico hF hp_int
    have hconst_Ico : IntegrableOn (fun _ : ℝ ↦ (Real.log F)⁻¹) (Set.Ico 0 (Real.log F)) volume :=
      integrableOn_const measure_Ico_lt_top.ne
    have hg_Ico : IntegrableOn g (Set.Ico 0 (Real.log F)) volume := hp_Ico.sub hconst_Ico
    have hge_Ico : IntegrableOn (fun x ↦ (g x : ℂ) * e x) (Set.Ico 0 (Real.log F)) volume := by
      refine hg_Ico.norm.mono' (hg_Ico.ofReal.1.mul he_cont.aestronglyMeasurable.restrict)
        (.of_forall fun x ↦ ?_)
      dsimp [e]
      rw [norm_mul, norm_exp_neg_two_pi_I_div_log, mul_one, Complex.norm_real, Real.norm_eq_abs]
    have hfour_eq : fourierTransformDensity p ((j : ℝ) / Real.log F) =
        ∫ x in Set.Ico 0 (Real.log F), (g x : ℂ) * e x := by
      rw [← integral_periodizedLogDensity_exp_eq_fourierTransformDensity hF hp_nonneg hp_int j]
      have hsub : (fun x : ℝ ↦ (g x : ℂ) * e x) =
          fun x ↦ (periodizedLogDensity F p x : ℂ) * e x -
            (((Real.log F)⁻¹ : ℝ) : ℂ) * e x := by ext x; dsimp [g]; push_cast; ring
      have hint1 : IntegrableOn (fun x ↦ (periodizedLogDensity F p x : ℂ) * e x)
          (Set.Ico 0 (Real.log F)) volume := by
        refine hp_Ico.norm.mono' (hp_Ico.ofReal.1.mul he_cont.aestronglyMeasurable.restrict)
          (.of_forall fun x ↦ ?_)
        dsimp [e]
        rw [norm_mul, norm_exp_neg_two_pi_I_div_log, mul_one, Complex.norm_real, Real.norm_eq_abs]
      have hint2 : IntegrableOn (fun x ↦ (((Real.log F)⁻¹ : ℝ) : ℂ) * e x)
          (Set.Ico 0 (Real.log F)) volume :=
        (he_cont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).const_mul _
      rw [hsub, integral_sub hint1 hint2, integral_const_mul,
        integral_exp_Ico_log_eq_zero hF hj, mul_zero, sub_zero]
    let C : ℝ := (2 * Real.pi * |(j : ℝ)| / Real.log F) * (F - 1) *
      ∫ x in Set.Ico 0 (Real.log F), ‖g x‖
    have hbound : ∀ D : ℕ, 2 ≤ D →
        ‖fourierTransformDensity p ((j : ℝ) / Real.log F)‖ ≤ C * (D : ℝ)⁻¹ := by
      intro D hD
      have hD1 : 1 ≤ D := by omega
      rw [hfour_eq, ← biUnion_logBin_eq_Ico hF hD1,
        integral_biUnion_finset (Icc 1 D) (fun d _ ↦ measurableSet_logBin F D d)
          (pairwiseDisjoint_logBin hF.le D)
          (fun d hd ↦ hge_Ico.mono_set (logBin_subset_Ico hF hd))]
      have hsum_norm : ∑ d ∈ Icc 1 D, ∫ x in logBin F D d, ‖g x‖ =
          ∫ x in Set.Ico 0 (Real.log F), ‖g x‖ := by
        rw [← biUnion_logBin_eq_Ico hF hD1,
          integral_biUnion_finset (Icc 1 D) (fun d _ ↦ measurableSet_logBin F D d)
            (pairwiseDisjoint_logBin hF.le D)
            (fun d hd ↦ (hg_Ico.mono_set (logBin_subset_Ico hF hd)).norm)]
      refine (norm_sum_le _ _).trans ?_
      have hterm : ∀ d ∈ Icc 1 D,
          ‖∫ x in logBin F D d, (g x : ℂ) * e x‖ ≤
            ((2 * Real.pi * |(j : ℝ)| / Real.log F) * ((F - 1) / (D : ℝ))) *
              ∫ x in logBin F D d, ‖g x‖ := by
        intro d hd
        let a := Real.log (1 + ((d : ℝ) - 1) * (F - 1) / (D : ℝ))
        have hg_bin : IntegrableOn g (logBin F D d) volume :=
          hg_Ico.mono_set (logBin_subset_Ico hF hd)
        have hge_bin : IntegrableOn (fun x ↦ (g x : ℂ) * e x) (logBin F D d) volume :=
          hge_Ico.mono_set (logBin_subset_Ico hF hd)
        have hga_bin : IntegrableOn (fun x ↦ (g x : ℂ) * e a) (logBin F D d) volume :=
          hg_bin.ofReal.mul_const (e a)
        have hsub_bin : IntegrableOn (fun x ↦ (g x : ℂ) * (e x - e a)) (logBin F D d) volume :=
          (hge_bin.sub hga_bin).congr_fun (fun x _ ↦ (mul_sub _ _ _).symm)
            (measurableSet_logBin F D d)
        have hprob_eq :=
          (isFPerfectDensity_iff_densityRankProb_eq_glorqProb F p).mp hperf D hD d hd
        have hint_g_zero : ∫ x in logBin F D d, g x = 0 := by
          dsimp [g]
          rw [integral_sub (hp_Ico.mono_set (logBin_subset_Ico hF hd))
            (hconst_Ico.mono_set (logBin_subset_Ico hF hd)),
            setIntegral_const, smul_eq_mul, volume_real_logBin_eq hF hd,
            mul_comm (Real.log F), mul_inv_cancel_right₀ hL.ne', ← densityRankProb_def,
            hprob_eq, sub_self]
        have hint_const : ∫ x in logBin F D d, (g x : ℂ) * e a = 0 := by
          have hcast : (∫ x in logBin F D d, (g x : ℂ)) =
              ((∫ x in logBin F D d, g x : ℝ) : ℂ) := integral_ofReal
          rw [integral_mul_const, hcast, hint_g_zero, Complex.ofReal_zero, zero_mul]
        have hdiff : (∫ x in logBin F D d, (g x : ℂ) * e x) =
            ∫ x in logBin F D d, (g x : ℂ) * (e x - e a) := by
          simp_rw [mul_sub]; rw [integral_sub hge_bin hga_bin, hint_const, sub_zero]
        rw [hdiff]
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← integral_const_mul]
        refine setIntegral_mono_on hsub_bin.norm (hg_bin.norm.const_mul _)
          (measurableSet_logBin F D d) fun x hx ↦ ?_
        rw [norm_mul, Complex.norm_real,
          mul_comm ((2 * Real.pi * |(j : ℝ)| / Real.log F) * ((F - 1) / (D : ℝ))) ‖g x‖]
        exact mul_le_mul_of_nonneg_left (norm_exp_sub_exp_le_of_mem_logBin hF hd hx j)
          (norm_nonneg _)
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.mul_sum, hsum_norm]; dsimp [C]; ring_nf; exact le_rfl
    have htend : Filter.Tendsto (fun D : ℕ ↦ C * (D : ℝ)⁻¹) atTop (nhds 0) := by
      simpa only [mul_zero, one_div] using
        (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul C
    exact norm_le_zero_iff.mp (ge_of_tendsto htend ((Filter.eventually_ge_atTop 2).mono hbound))
  · intro hfour D _
    have hae := (periodizedLogDensity_ae_eq_inv_log_iff_fourierTransformDensity_eq_zero
      hF hp_nonneg hp_int hp_norm).mpr hfour
    exact (periodizedLogDensity_ae_const_glorq hF hp_int hp_norm hae).2.2

/-- Generalized Smith compliance theorem for positive random variables: if $X$ has logarithmic
density $p$, then $X$ is $F$-perfect ($F > 1$) if and only if $\widehat{p}(j / \ln F) = 0$ for
every nonzero integer $j$. -/
theorem isFPerfect_iff_fourierTransformDensity_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {F : ℝ} {p : ℝ → ℝ} (hF : 1 < F)
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : Integrable p) (hp_norm : ∫ x, p x = 1)
    (hX : P.map X = (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).map Real.exp) :
    IsFPerfect F X P ↔
      ∀ j : ℤ, j ≠ 0 → fourierTransformDensity p ((j : ℝ) / Real.log F) = 0 := by
  rw [isFPerfect_iff_isFPerfectDensity hF hp_nonneg hp_int hX,
    isFPerfectDensity_iff_fourierTransformDensity_eq_zero hF hp_nonneg hp_int hp_norm]

/-! ### Nonexistence for $F_j \to \infty$, Fejér Existence, and Lognormal / Gumbel -/

/-- No probability density $p : \mathbb{R} \to \mathbb{R}$ is $F_j$-perfect for every
$j \in \mathbb{N}$ along a sequence $F_j > 1$ with $F_j \to \infty$. -/
theorem not_forall_isFPerfectDensity_of_tendsto_atTop {p : ℝ → ℝ}
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : Integrable p) (hp_norm : ∫ x, p x = 1)
    {F : ℕ → ℝ} (hF1 : ∀ j, 1 < F j)
    (hF_top : Filter.Tendsto F Filter.atTop Filter.atTop) :
    ¬ ∀ j : ℕ, IsFPerfectDensity (F j) p := by
  intro hall
  have hzero : ∀ j : ℕ, fourierTransformDensity p (1 / Real.log (F j)) = 0 := fun j ↦ by
    have h1 := (isFPerfectDensity_iff_fourierTransformDensity_eq_zero
      (hF1 j) hp_nonneg hp_int hp_norm).mp (hall j) (1 : ℤ) one_ne_zero
    simpa only [Int.cast_one] using h1
  have hinv_zero : Filter.Tendsto (fun j ↦ 1 / Real.log (F j)) atTop (nhds 0) := by
    simp_rw [one_div]; exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp hF_top)
  have hcont : Filter.Tendsto (fun j ↦ fourierTransformDensity p (1 / Real.log (F j)))
      atTop (nhds (fourierTransformDensity p 0)) :=
    ((continuous_fourierTransformDensity hp_int).tendsto 0).comp hinv_zero
  have hlim_zero : Filter.Tendsto
      (fun j ↦ fourierTransformDensity p (1 / Real.log (F j))) atTop (nhds 0) := by
    simpa only [hzero] using tendsto_const_nhds
  have hp0 : fourierTransformDensity p 0 = 0 := tendsto_nhds_unique hcont hlim_zero
  rw [fourierTransformDensity_zero, hp_norm, Complex.ofReal_one] at hp0
  exact one_ne_zero hp0

/-- No positive random variable $X$ with a logarithmic density $p$ is $F_j$-perfect for every
$j \in \mathbb{N}$ along a sequence $F_j > 1$ with $F_j \to \infty$. -/
theorem not_forall_isFPerfect_of_tendsto_atTop {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {p : ℝ → ℝ}
    (hp_nonneg : ∀ x, 0 ≤ p x) (hp_int : Integrable p) (hp_norm : ∫ x, p x = 1)
    (hX : P.map X = (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))).map Real.exp)
    {F : ℕ → ℝ} (hF1 : ∀ j, 1 < F j)
    (hF_top : Filter.Tendsto F Filter.atTop Filter.atTop) :
    ¬ ∀ j : ℕ, IsFPerfect (F j) X P := by
  intro hall
  exact not_forall_isFPerfectDensity_of_tendsto_atTop hp_nonneg hp_int hp_norm hF1 hF_top fun j ↦
    (isFPerfect_iff_isFPerfectDensity (hF1 j) hp_nonneg hp_int hX).mp (hall j)

/-- No positive random variable $X$ (without any density assumption) is $F_j$-perfect for every
$j \in \mathbb{N}$ along a sequence $F_j > 1$ with $F_j \to \infty$. -/
theorem not_forall_isFPerfect_of_tendsto_atTop_general {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ}
    (hX : AEMeasurable X P) (hX_pos : ∀ᵐ ω ∂P, 0 < X ω)
    {F : ℕ → ℝ} (hF1 : ∀ j, 1 < F j)
    (hF_top : Filter.Tendsto F Filter.atTop Filter.atTop) :
    ¬ ∀ j : ℕ, IsFPerfect (F j) X P := by
  intro hall
  have hzero : ∀ j : ℕ, ∫ ω, CircleMethod.stdExp (Real.logb (F j) (X ω)) ∂P = 0 := fun j ↦ by
    have hB : ProbabilityTheory.IsBenfordRV (F j) X P :=
      (isFPerfect_iff_isBenfordRV (hF1 j) hX hX_pos).mp (hall j)
    have h1 := (isBenfordRV_iff_forall_integral_stdExp_logb_eq_zero (hF1 j) hX).mp hB 1 le_rfl
    simpa only [Nat.cast_one, one_mul] using h1
  have hlogF_top : Filter.Tendsto (fun j ↦ Real.log (F j)) atTop atTop :=
    Real.tendsto_log_atTop.comp hF_top
  have htend : Filter.Tendsto
      (fun j : ℕ ↦ ∫ ω, CircleMethod.stdExp (Real.logb (F j) (X ω)) ∂P)
      atTop (nhds (∫ _ : Ω, (1 : ℂ) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun j ↦ ?_)
      (integrable_const (1 : ℝ)) (fun j ↦ ae_of_all P fun ω ↦ by rw [CircleMethod.norm_stdExp]) ?_
    · have hlogb : AEMeasurable (fun ω ↦ Real.logb (F j) (X ω)) P :=
        (Real.measurable_log.comp_aemeasurable hX).div_const (Real.log (F j))
      exact (CircleMethod.continuous_stdExp.measurable.comp_aemeasurable hlogb).aestronglyMeasurable
    · refine ae_of_all P fun ω ↦ ?_
      have h0 : Filter.Tendsto (fun j ↦ Real.logb (F j) (X ω)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hlogF_top
      simpa only [CircleMethod.stdExp_zero, Function.comp_def] using
        (CircleMethod.continuous_stdExp.tendsto 0).comp h0
  have hconst : Filter.Tendsto
      (fun j : ℕ ↦ ∫ ω, CircleMethod.stdExp (Real.logb (F j) (X ω)) ∂P)
      atTop (nhds (0 : ℂ)) := by
    simpa only [hzero] using tendsto_const_nhds
  have h01 : (0 : ℂ) = ∫ _ : Ω, (1 : ℂ) ∂P := tendsto_nhds_unique hconst htend
  rw [integral_const, probReal_univ, one_smul] at h01
  exact zero_ne_one h01

/-- For every $K > 0$ and $F > 1$ with $\ln F \le 1 / K$, the Fejér squared-sinc density
`fejerSincDensity K` is $F$-perfect. -/
theorem isFPerfectDensity_fejerSincDensity {K F : ℝ}
    (hK : 0 < K) (hF : 1 < F) (hKF : Real.log F ≤ 1 / K) :
    IsFPerfectDensity F (fejerSincDensity K) := by
  rw [isFPerfectDensity_iff_fourierTransformDensity_eq_zero hF
    (fejerSincDensity_nonneg hK) (integrable_fejerSincDensity hK)
    (integral_fejerSincDensity_eq_one hK)]
  exact fun _ hj ↦ fourierTransformDensity_fejerSincDensity_eq_zero_of_log_le hK hF hKF hj

/-- The probability distribution on $(0, \infty)$ induced by pushing forward Lebesgue measure
weighted by `fejerSincDensity K` along `Real.exp`. -/
noncomputable def fejerLogMeasure (K : ℝ) : Measure ℝ :=
  (volume.withDensity (fun x ↦ ENNReal.ofReal (fejerSincDensity K x))).map Real.exp

theorem fejerLogMeasure_def (K : ℝ) :
    fejerLogMeasure K =
      (volume.withDensity (fun x ↦ ENNReal.ofReal (fejerSincDensity K x))).map Real.exp := rfl

/-- For every $K > 0$, `fejerLogMeasure K` is a probability measure on $\mathbb{R}$. -/
theorem isProbabilityMeasure_fejerLogMeasure {K : ℝ} (hK : 0 < K) :
    IsProbabilityMeasure (fejerLogMeasure K) :=
  isProbabilityMeasure_map_exp_withDensity (fejerSincDensity_nonneg hK)
    (integrable_fejerSincDensity hK) (integral_fejerSincDensity_eq_one hK)

/-- The measure `fejerLogMeasure K` is concentrated on $(0, \infty)$. -/
theorem ae_pos_fejerLogMeasure (K : ℝ) :
    ∀ᵐ x ∂fejerLogMeasure K, 0 < x := by
  rw [fejerLogMeasure_def, ae_map_iff Real.measurable_exp.aemeasurable measurableSet_Ioi]
  exact ae_of_all _ Real.exp_pos

/-- Pushing `fejerLogMeasure K` forward by `Real.log` recovers the weighted Lebesgue measure with
density `fejerSincDensity K`. -/
theorem map_log_fejerLogMeasure (K : ℝ) :
    (fejerLogMeasure K).map Real.log =
      volume.withDensity (fun x ↦ ENNReal.ofReal (fejerSincDensity K x)) := by
  rw [fejerLogMeasure_def, Measure.map_map Real.measurable_log Real.measurable_exp]
  have hcomp : Real.log ∘ Real.exp = id := funext Real.log_exp
  rw [hcomp, Measure.map_id]

/-- For every $K > 0$, the identity random variable under `fejerLogMeasure K` is $F$-perfect for
every $F > 1$ satisfying $\ln F \le 1 / K$. -/
theorem isFPerfect_fejerLogMeasure {K F : ℝ}
    (hK : 0 < K) (hF : 1 < F) (hKF : Real.log F ≤ 1 / K) :
    IsFPerfect F id (fejerLogMeasure K) := by
  rw [isFPerfect_iff_isFPerfectDensity hF (fejerSincDensity_nonneg hK)
    (integrable_fejerSincDensity hK) (Measure.map_id.trans (fejerLogMeasure_def K))]
  exact isFPerfectDensity_fejerSincDensity hK hF hKF

/-- For every $K > 0$, there exists a probability measure $\mu$ on $\mathbb{R}$ concentrated on
$(0, \infty)$ whose pushforward by `Real.log` has density `fejerSincDensity K` and under which
the canonical random variable `id` is $F$-perfect whenever $1 < F$ and $\ln F \le 1 / K$. -/
theorem exists_rv_isFPerfect_of_log_le {K : ℝ} (hK : 0 < K) :
    ∃ (μ : Measure ℝ), IsProbabilityMeasure μ ∧
      (∀ᵐ x ∂μ, 0 < x) ∧
      (μ.map Real.log = volume.withDensity (fun x ↦ ENNReal.ofReal (fejerSincDensity K x))) ∧
      (∀ F : ℝ, 1 < F → Real.log F ≤ 1 / K → IsFPerfect F id μ) :=
  ⟨fejerLogMeasure K, isProbabilityMeasure_fejerLogMeasure hK, ae_pos_fejerLogMeasure K,
    map_log_fejerLogMeasure K, fun _ hF hKF ↦ isFPerfect_fejerLogMeasure hK hF hKF⟩

private lemma normalDensity_nonneg {μ σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 ≤ normalDensity μ σ x := by
  rw [normalDensity_eq_gaussianPDFReal hσ]
  exact gaussianPDFReal_nonneg μ ⟨σ ^ 2, sq_nonneg σ⟩ x

private lemma integrable_normalDensity {μ σ : ℝ} (hσ : 0 < σ) :
    Integrable (normalDensity μ σ) := by
  rw [funext (normalDensity_eq_gaussianPDFReal hσ)]
  exact integrable_gaussianPDFReal μ ⟨σ ^ 2, sq_nonneg σ⟩

private lemma integral_normalDensity_eq_one {μ σ : ℝ} (hσ : 0 < σ) :
    ∫ x, normalDensity μ σ x = 1 := by
  have h0 := fourierTransformDensity_normalDensity (μ := μ) hσ 0
  simp only [fourierTransformDensity_zero, Complex.ofReal_zero, mul_zero, zero_pow two_ne_zero,
    Complex.exp_zero, mul_one] at h0
  exact_mod_cast h0

/-- For every $\mu \in \mathbb{R}$, $\sigma > 0$, and $F > 1$, `normalDensity μ σ` is not
$F$-perfect. -/
theorem not_isFPerfectDensity_normalDensity {μ σ F : ℝ} (hσ : 0 < σ) (hF : 1 < F) :
    ¬ IsFPerfectDensity F (normalDensity μ σ) := by
  rw [isFPerfectDensity_iff_fourierTransformDensity_eq_zero hF
    (normalDensity_nonneg hσ) (integrable_normalDensity hσ) (integral_normalDensity_eq_one hσ)]
  intro hall
  exact fourierTransformDensity_normalDensity_ne_zero hσ ((1 : ℤ) / Real.log F)
    (hall 1 one_ne_zero)

/-- A lognormal random variable with parameters $\mu \in \mathbb{R}$ and $\sigma > 0$ is never
$F$-perfect for any $F > 1$. -/
theorem not_isFPerfect_logNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ σ F : ℝ} (hσ : 0 < σ) (hF : 1 < F)
    (hX : P.map X = TauCeti.Probability.logNormalMeasure μ ⟨σ ^ 2, sq_nonneg σ⟩) :
    ¬ IsFPerfect F X P := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ (sq_pos_of_pos hσ).ne' (congrArg NNReal.toReal h)
  change P.map X = TauCeti.Probability.logNormalMeasure μ v at hX
  have hmap : P.map X =
      (volume.withDensity (fun x ↦ ENNReal.ofReal (normalDensity μ σ x))).map Real.exp := by
    rw [hX, TauCeti.Probability.logNormalMeasure_map_exp,
      ProbabilityTheory.gaussianReal_of_var_ne_zero μ hv,
      funext (normalDensity_eq_gaussianPDFReal hσ)]; rfl
  rw [isFPerfect_iff_isFPerfectDensity hF (normalDensity_nonneg hσ)
    (integrable_normalDensity hσ) hmap]
  exact not_isFPerfectDensity_normalDensity hσ hF

private lemma reflectedGumbelDensity_nonneg (μ β x : ℝ) :
    0 ≤ reflectedGumbelDensity μ β x := by
  rw [reflectedGumbelDensity_eq_gumbelPDFReal_neg]
  exact TauCeti.Probability.gumbelPDFReal_nonneg μ β (-x)

private lemma integrable_reflectedGumbelDensity (μ β : ℝ) :
    Integrable (reflectedGumbelDensity μ β) := by
  rw [funext (reflectedGumbelDensity_eq_gumbelPDFReal_neg μ β)]
  exact (TauCeti.Probability.integrable_gumbelPDFReal μ β).comp_neg

/-- For every $\mu \in \mathbb{R}$, $\beta > 0$, and $F > 1$, `reflectedGumbelDensity μ β` is not
$F$-perfect. -/
theorem not_isFPerfectDensity_reflectedGumbelDensity {μ β F : ℝ} (hβ : 0 < β) (hF : 1 < F) :
    ¬ IsFPerfectDensity F (reflectedGumbelDensity μ β) := by
  rw [isFPerfectDensity_iff_fourierTransformDensity_eq_zero hF
    (reflectedGumbelDensity_nonneg μ β) (integrable_reflectedGumbelDensity μ β)
    (integral_reflectedGumbelDensity_eq_one hβ μ)]
  intro hall
  exact fourierTransformDensity_reflectedGumbelDensity_ne_zero hβ ((1 : ℤ) / Real.log F)
    (hall 1 one_ne_zero)

/-- A log reflected Gumbel random variable with parameters $\mu \in \mathbb{R}$ and $\beta > 0$ is
never $F$-perfect for any $F > 1$. -/
theorem not_isFPerfect_logReflectedGumbel {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {μ β F : ℝ} (hβ : 0 < β) (hF : 1 < F)
    (hX : P.map X = (reflectedGumbelMeasure μ β).map Real.exp) :
    ¬ IsFPerfect F X P := by
  have hmap : P.map X =
      (volume.withDensity
        (fun x ↦ ENNReal.ofReal (reflectedGumbelDensity μ β x))).map Real.exp := by
    rw [hX, reflectedGumbelMeasure_eq_withDensity]
  rw [isFPerfect_iff_isFPerfectDensity hF (reflectedGumbelDensity_nonneg μ β)
    (integrable_reflectedGumbelDensity μ β) hmap]
  exact not_isFPerfectDensity_reflectedGumbelDensity hβ hF

end Papers.arxiv_2308_07773
