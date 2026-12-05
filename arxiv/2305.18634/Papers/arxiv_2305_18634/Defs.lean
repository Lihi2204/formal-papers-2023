module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.LevyKhintchine
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import PaperLib.Probability.LevyProcess.LevyKhintchineDecomp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-!
# Definitions for Multivariate Dickman Distributions and Vervaat Perpetuities

Core definitions for Grabchak and Zhang (`arXiv:2305.18634`):
infinitely divisible distributions $\mathrm{ID}(A, M, b)$ and finite-variation distributions
$\mathrm{ID}_0(M, \gamma)$, background driving Lévy measures $M_\alpha$, the classes
$L_\alpha$ and $L^*_\alpha(\nu, \gamma)$ of $\alpha$-times self-decomposable distributions,
multivariate Dickman distributions $\mathrm{MD}(\sigma)$ and generalized Dickman distributions
$\mathrm{GD}(\theta)$, multivariate Vervaat perpetuities ($\mathrm{MVP}$), bivariate angular
discretizations, and the simulation-study spectral models and moment error metric.

## Main declarations

- `Papers.«arxiv-2305.18634».Vec`: canonical $d$-dimensional Euclidean space
  `EuclideanSpace ℝ (Fin d)`.
- `Papers.«arxiv-2305.18634».unitSphere`: unit sphere $\mathbb{S}^{d-1} \subset \mathbb{R}^d$.
- `Papers.«arxiv-2305.18634».infDivDist`, `Papers.«arxiv-2305.18634».finVarInfDivDist`:
  infinitely divisible laws $\mathrm{ID}(A, M, b)$ and finite-variation laws
  $\mathrm{ID}_0(M, \gamma)$.
- `Papers.«arxiv-2305.18634».bdlmMeasure`, `Papers.«arxiv-2305.18634».IsBDLM`,
  `Papers.«arxiv-2305.18634».IsFiniteBDLM`: background driving Lévy measure $M_\alpha$ and
  admissibility conditions.
- `Papers.«arxiv-2305.18634».IsAlphaSelfDecomposable`, `Papers.«arxiv-2305.18634».alphaStarLaw`,
  `Papers.«arxiv-2305.18634».IsAlphaStarLaw`: the classes $L_\alpha$ and $L^*_\alpha(\nu, \gamma)$.
- `Papers.«arxiv-2305.18634».IsGeneralizedDickman`,
  `Papers.«arxiv-2305.18634».IsMultivariateDickman`,
  `Papers.«arxiv-2305.18634».IsMultivariateVervaatPerpetuity`: generalized Dickman, multivariate
  Dickman, and multivariate Vervaat perpetuity distributions.
- `Papers.«arxiv-2305.18634».discreteSpectralMeasure`,
  `Papers.«arxiv-2305.18634».bivariateAngleMap`,
  `Papers.«arxiv-2305.18634».bivariateDiscretization`,
  `Papers.«arxiv-2305.18634».betaAngularDensity`,
  `Papers.«arxiv-2305.18634».uniformDiscreteSpectralMeasure`,
  `Papers.«arxiv-2305.18634».momentTotalError`: simulation discretization and study models.

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 74–96 (`eq: char func inf div`, `eq: levy measure equation gen`,
  `eq: levy measure equation finite var`, `eq: char func inf div finite variation`).
- `GrabchakZhangArXiv.tex` lines 103–115 (`eq: M alpha`, `eq: finite for MVP alpha`, Definition 1).
- `GrabchakZhangArXiv.tex` lines 146–158 (Definition 2, `eq: char func L*`, `eq: mean and var L*`).
- `GrabchakZhangArXiv.tex` lines 215–243 (`eq: dickman equation`, Definition 3,
  `eq: relation for MD`, `eq: MVP defn`, `eq: finite for MVP`, Definition 4).
- `GrabchakZhangArXiv.tex` lines 273–347 (`eq: sigma k`, Section 4 discretization,
  Section 5 beta and discrete spectral models, `eq:total error`).
-/

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_18634

public section

/-! ### 1. Euclidean carrier and unit sphere -/

/-- The canonical $d$-dimensional Euclidean space $\mathbb{R}^d$. -/
abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The unit sphere $\mathbb{S}^{d-1} = \{x \in \mathbb{R}^d : \|x\| = 1\}$. -/
noncomputable def unitSphere (d : ℕ) : Set (Vec d) := Metric.sphere (0 : Vec d) 1

/-- Definitional unfolding of `unitSphere`. -/
theorem unitSphere_def (d : ℕ) : unitSphere d = Metric.sphere (0 : Vec d) 1 := (rfl)

/-- Membership in `unitSphere d` is unit Euclidean norm. -/
@[simp, grind =]
theorem mem_unitSphere_iff {d : ℕ} {x : Vec d} : x ∈ unitSphere d ↔ ‖x‖ = 1 := by
  unfold unitSphere
  simp

/-- `unitSphere d` is measurable. -/
theorem measurableSet_unitSphere (d : ℕ) : MeasurableSet (unitSphere d) :=
  Metric.isClosed_sphere.measurableSet

/-! ### 2. Infinitely divisible laws $\mathrm{ID}(A, M, b)$ and $\mathrm{ID}_0(M, \gamma)$ -/

/-- A Borel measure $M$ on $\mathbb{R}^d$ has finite variation as a Lévy measure if
$M(\{0\}) = 0$ and $\int \min(\|x\|, 1)\,M(\mathrm{d}x) < \infty$. -/
def HasFiniteVarLevyMeasure {d : ℕ} (M : Measure (Vec d)) : Prop :=
  ProbabilityTheory.IsFiniteVariationLevyMeasure M

/-- Definitional unfolding of `HasFiniteVarLevyMeasure`. -/
@[simp, grind =]
theorem hasFiniteVarLevyMeasure_iff {d : ℕ} {M : Measure (Vec d)} :
    HasFiniteVarLevyMeasure M ↔
      ProbabilityTheory.IsLevyMeasure M ∧ ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂M < ∞ :=
  ProbabilityTheory.isFiniteVariationLevyMeasure_iff

/-- Every finite measure with no atom at zero has `HasFiniteVarLevyMeasure`. -/
theorem hasFiniteVarLevyMeasure_of_isFiniteMeasure {d : ℕ} {M : Measure (Vec d)}
    [IsFiniteMeasure M] (h0 : M {0} = 0) : HasFiniteVarLevyMeasure M := by
  rw [hasFiniteVarLevyMeasure_iff]
  refine ⟨ProbabilityTheory.isLevyMeasure_of_isFiniteMeasure h0, ?_⟩
  refine (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)).trans_lt ?_
  simp [measure_lt_top]

/-- Cumulant generating function of an infinitely divisible distribution $\mathrm{ID}(A, M, b)$
with covariance $A$, Lévy measure $M$, and shift $b \in \mathbb{R}^d$. -/
noncomputable def infDivCgf {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (M : Measure (Vec d)) (b z : Vec d) : ℂ :=
  -((z.ofLp ⬝ᵥ A.mulVec z.ofLp : ℝ) : ℂ) + (⟪b, z⟫ : ℂ) * Complex.I +
    ∫ x, (Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1 -
      ((({x : Vec d | ‖x‖ ≤ 1}.indicator (fun _ ↦ ⟪z, x⟫) x : ℝ) : ℂ) * Complex.I)) ∂M

/-- Evaluation lemma for `infDivCgf`. -/
theorem infDivCgf_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (M : Measure (Vec d)) (b z : Vec d) :
    infDivCgf A M b z =
      -((z.ofLp ⬝ᵥ A.mulVec z.ofLp : ℝ) : ℂ) + (⟪b, z⟫ : ℂ) * Complex.I +
        ∫ x, (Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1 -
          ((({x : Vec d | ‖x‖ ≤ 1}.indicator (fun _ ↦ ⟪z, x⟫) x : ℝ) : ℂ) * Complex.I)) ∂M := by
  delta infDivCgf; rfl

/-- Cumulant generating function of a finite-variation infinitely divisible distribution
$\mathrm{ID}_0(M, \gamma)$ with drift $\gamma \in \mathbb{R}^d$. -/
noncomputable def finVarInfDivCgf {d : ℕ} (M : Measure (Vec d)) (γ z : Vec d) : ℂ :=
  (⟪γ, z⟫ : ℂ) * Complex.I + ∫ x, (Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1) ∂M

/-- Evaluation lemma for `finVarInfDivCgf`. -/
theorem finVarInfDivCgf_def {d : ℕ} (M : Measure (Vec d)) (γ z : Vec d) :
    finVarInfDivCgf M γ z =
      (⟪γ, z⟫ : ℂ) * Complex.I + ∫ x, (Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1) ∂M := by
  delta finVarInfDivCgf; rfl

private lemma norm_trunc_diff_le {d : ℕ} (x : Vec d) :
    ‖({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x - 1 / (1 + ‖x‖ ^ 2)) • x‖ ≤
      min (1 : ℝ) (‖x‖ ^ 2) := by
  by_cases hx : ‖x‖ ≤ 1
  · have h1 : ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x) = 1 :=
      Set.indicator_of_mem hx _
    rw [h1, norm_smul, Real.norm_eq_abs]
    have hden : 0 < 1 + ‖x‖ ^ 2 := by positivity
    have hdiff : |1 - 1 / (1 + ‖x‖ ^ 2)| = ‖x‖ ^ 2 / (1 + ‖x‖ ^ 2) := by
      rw [one_sub_div hden.ne', add_sub_cancel_left, abs_of_nonneg (by positivity)]
    rw [hdiff]
    refine le_min ?_ ?_
    · rw [div_mul_eq_mul_div, div_le_one hden]
      nlinarith [sq_nonneg ‖x‖, norm_nonneg x]
    · rw [div_mul_eq_mul_div, div_le_iff₀ hden]
      nlinarith [sq_nonneg ‖x‖, norm_nonneg x]
  · push Not at hx
    have h1 : ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x) = 0 :=
      Set.indicator_of_notMem (not_le.mpr hx) _
    rw [h1, zero_sub, neg_smul, norm_neg, norm_smul, Real.norm_eq_abs]
    have hden : 0 < 1 + ‖x‖ ^ 2 := by positivity
    rw [abs_of_pos (one_div_pos.mpr hden), one_div_mul_eq_div]
    refine le_min ?_ ?_
    · rw [div_le_one hden]; nlinarith [sq_nonneg (‖x‖ - 1)]
    · rw [div_le_iff₀ hden]; nlinarith [sq_nonneg ‖x‖]

private lemma integrable_trunc_diff {d : ℕ} {M : Measure (Vec d)}
    (hM : ProbabilityTheory.IsLevyMeasure M) :
    Integrable (fun x : Vec d ↦
      ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x - 1 / (1 + ‖x‖ ^ 2)) • x) M := by
  have hmeas_ind : Measurable ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ))) :=
    measurable_const.indicator (measurableSet_le measurable_norm measurable_const)
  have hmeas_den : Measurable (fun x : Vec d ↦ (1 : ℝ) / (1 + ‖x‖ ^ 2)) :=
    measurable_const.div (measurable_const.add (measurable_norm.pow_const 2))
  refine (hM.integrable_min_one_norm_sq).mono'
    ((hmeas_ind.sub hmeas_den).aestronglyMeasurable.smul aestronglyMeasurable_id) ?_
  exact Filter.Eventually.of_forall norm_trunc_diff_le

/-- Canonical `ProbabilityTheory.LevyTriplet d` associated with $\mathrm{ID}(A, M, b)$. -/
noncomputable def levyTripletOfID {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) (M : Measure (Vec d)) (hM : ProbabilityTheory.IsLevyMeasure M)
    (b : Vec d) : ProbabilityTheory.LevyTriplet d where
  drift := b - ∫ x, ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x -
    1 / (1 + ‖x‖ ^ 2)) • x ∂M
  cov := (2 : ℝ) • A
  cov_posSemidef := hA.smul (by norm_num)
  levyMeasure := M
  isLevyMeasure := hM

@[simp]
theorem levyTripletOfID_drift {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) (M : Measure (Vec d)) (hM : ProbabilityTheory.IsLevyMeasure M)
    (b : Vec d) :
    (levyTripletOfID A hA M hM b).drift =
      b - ∫ x, ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x -
        1 / (1 + ‖x‖ ^ 2)) • x ∂M := (rfl)

@[simp]
theorem levyTripletOfID_cov {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) (M : Measure (Vec d)) (hM : ProbabilityTheory.IsLevyMeasure M)
    (b : Vec d) : (levyTripletOfID A hA M hM b).cov = (2 : ℝ) • A := (rfl)

@[simp]
theorem levyTripletOfID_levyMeasure {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) (M : Measure (Vec d)) (hM : ProbabilityTheory.IsLevyMeasure M)
    (b : Vec d) : (levyTripletOfID A hA M hM b).levyMeasure = M := (rfl)

/-- The infinitely divisible probability distribution $\mathrm{ID}(A, M, b)$ on $\mathbb{R}^d$. -/
noncomputable def infDivDist {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) (M : Measure (Vec d)) (hM : ProbabilityTheory.IsLevyMeasure M)
    (b : Vec d) : Measure (Vec d) :=
  ProbabilityTheory.levyKhintchineSemigroup (levyTripletOfID A hA M hM b) 1

/-- Definitional unfolding of `infDivDist`. -/
theorem infDivDist_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) (M : Measure (Vec d)) (hM : ProbabilityTheory.IsLevyMeasure M)
    (b : Vec d) :
    infDivDist A hA M hM b =
      ProbabilityTheory.levyKhintchineSemigroup (levyTripletOfID A hA M hM b) 1 := (rfl)

/-- Every $\mathrm{ID}(A, M, b)$ is a probability measure. -/
instance isProbabilityMeasure_infDivDist {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) (M : Measure (Vec d)) (hM : ProbabilityTheory.IsLevyMeasure M)
    (b : Vec d) : IsProbabilityMeasure (infDivDist A hA M hM b) :=
  ProbabilityTheory.isProbabilityMeasure_levyKhintchineSemigroup _ 1

private lemma norm_exp_sub_one_le {d : ℕ} (z x : Vec d) :
    ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 * (1 + ‖z‖) * min ‖x‖ 1 := by
  have h1 : ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 := by
    calc ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖
        ≤ ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 1 + 1 := by
          have hre : (((⟪z, x⟫ : ℂ) * Complex.I).re) = 0 := by simp
          rw [Complex.norm_exp, hre, Real.exp_zero, norm_one]
      _ = 2 := by norm_num
  have h2 : ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ ≤ 2 * (‖z‖ * ‖x‖) := by
    rcases le_total ‖(⟪z, x⟫ : ℂ) * Complex.I‖ 1 with hle | hge
    · calc ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖
          ≤ 2 * ‖(⟪z, x⟫ : ℂ) * Complex.I‖ := Complex.norm_exp_sub_one_le hle
        _ = 2 * |⟪z, x⟫| := by simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ 2 * (‖z‖ * ‖x‖) := by gcongr; exact abs_real_inner_le_norm z x
    · have habs : 1 ≤ |⟪z, x⟫| := by
        simpa [Complex.norm_real, Real.norm_eq_abs] using hge
      calc ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖
          ≤ 2 := h1
        _ ≤ 2 * |⟪z, x⟫| := by linarith
        _ ≤ 2 * (‖z‖ * ‖x‖) := by gcongr; exact abs_real_inner_le_norm z x
  rcases le_total ‖x‖ 1 with hx | hx
  · rw [min_eq_left hx]
    calc ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖
        ≤ 2 * (‖z‖ * ‖x‖) := h2
      _ ≤ 2 * (1 + ‖z‖) * ‖x‖ := by nlinarith [norm_nonneg z, norm_nonneg x]
  · rw [min_eq_right hx]
    calc ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖
        ≤ 2 := h1
      _ ≤ 2 * (1 + ‖z‖) * 1 := by nlinarith [norm_nonneg z]

private lemma integrable_exp_sub_one_of_finVar {d : ℕ} {M : Measure (Vec d)}
    (hM : HasFiniteVarLevyMeasure M) (z : Vec d) :
    Integrable (fun x : Vec d ↦ Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1) M := by
  have hmeas : AEMeasurable (fun x : Vec d ↦ Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1) M :=
    ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
        continuous_const)).sub continuous_const).aemeasurable
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hmin : ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂M < ∞ := (hasFiniteVarLevyMeasure_iff.mp hM).2
  have hc : ENNReal.ofReal (2 * (1 + ‖z‖)) ≠ ⊤ := ENNReal.ofReal_ne_top
  calc ∫⁻ x, ‖Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1‖ₑ ∂M
      ≤ ∫⁻ x, ENNReal.ofReal (2 * (1 + ‖z‖)) * ENNReal.ofReal (min ‖x‖ 1) ∂M := by
        refine lintegral_mono fun x ↦ ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal (norm_exp_sub_one_le z x)
    _ = ENNReal.ofReal (2 * (1 + ‖z‖)) * ∫⁻ x, ENNReal.ofReal (min ‖x‖ 1) ∂M :=
        lintegral_const_mul' _ _ hc
    _ < ∞ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hc) hmin

/-- Canonical `ProbabilityTheory.LevyTriplet d` for $\mathrm{ID}_0(M, \gamma)$. -/
noncomputable def levyTripletOfFinVar {d : ℕ} (M : Measure (Vec d))
    (hM : HasFiniteVarLevyMeasure M) (γ : Vec d) : ProbabilityTheory.LevyTriplet d where
  drift := γ + ∫ x, (1 / (1 + ‖x‖ ^ 2)) • x ∂M
  cov := 0
  cov_posSemidef := Matrix.PosSemidef.zero
  levyMeasure := M
  isLevyMeasure := (hasFiniteVarLevyMeasure_iff.mp hM).1

@[simp]
theorem levyTripletOfFinVar_drift {d : ℕ} (M : Measure (Vec d))
    (hM : HasFiniteVarLevyMeasure M) (γ : Vec d) :
    (levyTripletOfFinVar M hM γ).drift = γ + ∫ x, (1 / (1 + ‖x‖ ^ 2)) • x ∂M := (rfl)

@[simp]
theorem levyTripletOfFinVar_cov {d : ℕ} (M : Measure (Vec d))
    (hM : HasFiniteVarLevyMeasure M) (γ : Vec d) :
    (levyTripletOfFinVar M hM γ).cov = 0 := (rfl)

@[simp]
theorem levyTripletOfFinVar_levyMeasure {d : ℕ} (M : Measure (Vec d))
    (hM : HasFiniteVarLevyMeasure M) (γ : Vec d) :
    (levyTripletOfFinVar M hM γ).levyMeasure = M := (rfl)

/-- The finite-variation infinitely divisible distribution $\mathrm{ID}_0(M, \gamma)$. -/
noncomputable def finVarInfDivDist {d : ℕ} (M : Measure (Vec d))
    (hM : HasFiniteVarLevyMeasure M) (γ : Vec d) : Measure (Vec d) :=
  ProbabilityTheory.levyKhintchineSemigroup (levyTripletOfFinVar M hM γ) 1

/-- Definitional unfolding of `finVarInfDivDist`. -/
theorem finVarInfDivDist_def {d : ℕ} (M : Measure (Vec d))
    (hM : HasFiniteVarLevyMeasure M) (γ : Vec d) :
    finVarInfDivDist M hM γ =
      ProbabilityTheory.levyKhintchineSemigroup (levyTripletOfFinVar M hM γ) 1 := (rfl)

/-- Every $\mathrm{ID}_0(M, \gamma)$ is a probability measure. -/
instance isProbabilityMeasure_finVarInfDivDist {d : ℕ} (M : Measure (Vec d))
    (hM : HasFiniteVarLevyMeasure M) (γ : Vec d) :
    IsProbabilityMeasure (finVarInfDivDist M hM γ) :=
  ProbabilityTheory.isProbabilityMeasure_levyKhintchineSemigroup _ 1

private lemma integrable_one_div_sq_smul {d : ℕ} {M : Measure (Vec d)}
    (hM : HasFiniteVarLevyMeasure M) :
    Integrable (fun x : Vec d ↦ (1 / (1 + ‖x‖ ^ 2)) • x) M := by
  have hmeas : Measurable (fun x : Vec d ↦ (1 / (1 + ‖x‖ ^ 2)) • x) :=
    (measurable_const.div (measurable_const.add (measurable_norm.pow_const 2))).smul measurable_id
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  refine (lintegral_mono fun x ↦ ?_).trans_lt (hasFiniteVarLevyMeasure_iff.mp hM).2
  rw [← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  rw [norm_smul, Real.norm_eq_abs]
  have hden : 0 < 1 + ‖x‖ ^ 2 := by positivity
  rw [abs_of_pos (one_div_pos.mpr hden), one_div_mul_eq_div]
  refine le_min ?_ ?_
  · rw [div_le_iff₀ hden]; nlinarith [sq_nonneg ‖x‖, norm_nonneg x]
  · rw [div_le_one hden]; nlinarith [sq_nonneg (‖x‖ - 1)]

/-- Lévy–Khintchine exponent of `levyTripletOfFinVar M hM γ` equals `finVarInfDivCgf M γ`. -/
theorem levyKhintchineExponent_levyTripletOfFinVar {d : ℕ} (M : Measure (Vec d))
    (hM : HasFiniteVarLevyMeasure M) (γ z : Vec d) :
    ProbabilityTheory.levyKhintchineExponent (levyTripletOfFinVar M hM γ) z =
      finVarInfDivCgf M γ z := by
  rw [ProbabilityTheory.levyKhintchineExponent_def]
  simp only [levyTripletOfFinVar_drift, levyTripletOfFinVar_cov, levyTripletOfFinVar_levyMeasure,
    Matrix.zero_mulVec, dotProduct_zero, mul_zero, Complex.ofReal_zero, sub_zero]
  have hint1 : Integrable (fun x : Vec d ↦ Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I) - 1) M := by
    simpa only [real_inner_comm] using integrable_exp_sub_one_of_finVar hM z
  have hint2 : Integrable (fun x : Vec d ↦
      (((⟪x, z⟫ / (1 + ‖x‖ ^ 2) : ℝ) : ℂ) * Complex.I)) M := by
    have hsmul := (innerSL ℝ (E := Vec d) z).integrable_comp (integrable_one_div_sq_smul hM)
    have hre : (fun x : Vec d ↦ innerSL ℝ (E := Vec d) z ((1 / (1 + ‖x‖ ^ 2)) • x)) =
        fun x ↦ ⟪x, z⟫ / (1 + ‖x‖ ^ 2) := by
      ext x; simp [innerSL_apply_apply, real_inner_comm, one_div, inv_mul_eq_div]
    rw [hre] at hsmul
    exact hsmul.ofReal.mul_const Complex.I
  have hsub : ∫ x, ProbabilityTheory.levyKhintchineKernel z x ∂M =
      (∫ x, (Complex.exp ((⟪x, z⟫ : ℂ) * Complex.I) - 1) ∂M) -
        ∫ x, (((⟪x, z⟫ / (1 + ‖x‖ ^ 2) : ℝ) : ℂ) * Complex.I) ∂M := by
    simp_rw [ProbabilityTheory.levyKhintchineKernel_def]
    exact integral_sub hint1 hint2
  rw [hsub]
  have hdrift_inner :
      ⟪γ + ∫ x, (1 / (1 + ‖x‖ ^ 2)) • x ∂M, z⟫ =
        ⟪γ, z⟫ + ∫ x, ⟪x, z⟫ / (1 + ‖x‖ ^ 2) ∂M := by
    have hL := (innerSL ℝ (E := Vec d) z).integral_comp_comm (integrable_one_div_sq_smul hM)
    rw [inner_add_left]
    congr 1
    simpa [innerSL_apply_apply, real_inner_comm, one_div, inv_mul_eq_div] using hL.symm
  rw [hdrift_inner, Complex.ofReal_add, add_mul, integral_mul_const, integral_complex_ofReal]
  simp only [finVarInfDivCgf, real_inner_comm z]
  ring

/-- Characteristic function formula for $\mathrm{ID}_0(M, \gamma)$
(`GrabchakZhangArXiv.tex` equation `eq: char func inf div finite variation`). -/
theorem charFun_finVarInfDivDist {d : ℕ} (M : Measure (Vec d))
    (hM : HasFiniteVarLevyMeasure M) (γ z : Vec d) :
    charFun (finVarInfDivDist M hM γ) z = Complex.exp (finVarInfDivCgf M γ z) := by
  rw [finVarInfDivDist_def, ProbabilityTheory.charFun_levyKhintchineSemigroup]
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul]
  rw [levyKhintchineExponent_levyTripletOfFinVar]

/-- Uniqueness characterization of $\mathrm{ID}_0(M, \gamma)$ via characteristic functions. -/
theorem finVarInfDivDist_eq_of_charFun {d : ℕ} {M : Measure (Vec d)}
    (hM : HasFiniteVarLevyMeasure M) {γ : Vec d} {μ : Measure (Vec d)} [IsFiniteMeasure μ]
    (hchar : ∀ z, charFun μ z = Complex.exp (finVarInfDivCgf M γ z)) :
    μ = finVarInfDivDist M hM γ :=
  Measure.ext_of_charFun (funext fun z ↦ (hchar z).trans (charFun_finVarInfDivDist M hM γ z).symm)

/-- Lévy–Khintchine exponent of `levyTripletOfID A hA M hM b` equals `infDivCgf A M b`. -/
theorem levyKhintchineExponent_levyTripletOfID {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) (M : Measure (Vec d)) (hM : ProbabilityTheory.IsLevyMeasure M)
    (b z : Vec d) :
    ProbabilityTheory.levyKhintchineExponent (levyTripletOfID A hA M hM b) z =
      infDivCgf A M b z := by
  rw [ProbabilityTheory.levyKhintchineExponent_def]
  simp only [levyTripletOfID_drift, levyTripletOfID_cov, levyTripletOfID_levyMeasure,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have hint_k : Integrable (ProbabilityTheory.levyKhintchineKernel z) M :=
    ProbabilityTheory.integrable_levyKhintchineKernel hM z
  have hint_d : Integrable (fun x : Vec d ↦
      ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x - 1 / (1 + ‖x‖ ^ 2)) • x) M :=
    integrable_trunc_diff hM
  have hint_dz : Integrable (fun x : Vec d ↦
      (((({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x -
        1 / (1 + ‖x‖ ^ 2)) * ⟪x, z⟫ : ℝ) : ℂ) * Complex.I)) M := by
    have h1 := (innerSL ℝ (E := Vec d) z).integrable_comp hint_d
    have h2 : (fun x : Vec d ↦ innerSL ℝ (E := Vec d) z
        (({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x - 1 / (1 + ‖x‖ ^ 2)) • x)) =
        fun x ↦ ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x - 1 / (1 + ‖x‖ ^ 2)) *
          ⟪x, z⟫ := by
      ext x; simp [innerSL_apply_apply, real_inner_comm]
    rw [h2] at h1
    exact h1.ofReal.mul_const Complex.I
  have hinner :
    ⟪b - ∫ x, ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x - 1 / (1 + ‖x‖ ^ 2)) • x ∂M, z⟫ =
      ⟪b, z⟫ - ∫ x, ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x -
        1 / (1 + ‖x‖ ^ 2)) * ⟪x, z⟫ ∂M := by
    have hL := (innerSL ℝ (E := Vec d) z).integral_comp_comm hint_d
    rw [inner_sub_left]
    congr 1
    simpa [innerSL_apply_apply, real_inner_comm] using hL.symm
  have hsub := integral_sub hint_k hint_dz
  have hpoint : ∀ x : Vec d,
      ProbabilityTheory.levyKhintchineKernel z x -
        (((({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x -
          1 / (1 + ‖x‖ ^ 2)) * ⟪x, z⟫ : ℝ) : ℂ) * Complex.I) =
      Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1 -
        ((({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ ⟪z, x⟫) x : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [ProbabilityTheory.levyKhintchineKernel_def]
    by_cases hx : ‖x‖ ≤ 1
    · have hi1 : ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x) = 1 :=
        Set.indicator_of_mem hx _
      have hi2 : ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ ⟪z, x⟫) x) = ⟪z, x⟫ :=
        Set.indicator_of_mem hx _
      rw [hi1, hi2, real_inner_comm x z]
      push_cast; ring
    · have hi1 : ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x) = 0 :=
        Set.indicator_of_notMem hx _
      have hi2 : ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ ⟪z, x⟫) x) = 0 :=
        Set.indicator_of_notMem hx _
      rw [hi1, hi2, real_inner_comm x z]
      push_cast; ring
  have hpt_eq : ∫ x, (ProbabilityTheory.levyKhintchineKernel z x -
      (((({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x -
        1 / (1 + ‖x‖ ^ 2)) * ⟪x, z⟫ : ℝ) : ℂ) * Complex.I)) ∂M =
      ∫ x, (Complex.exp ((⟪z, x⟫ : ℂ) * Complex.I) - 1 -
        ((({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ ⟪z, x⟫) x : ℝ) : ℂ) * Complex.I)) ∂M :=
    integral_congr_ae (Filter.Eventually.of_forall hpoint)
  have h_id :
      (((⟪b, z⟫ : ℂ) * Complex.I -
        (((∫ x, ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x -
          1 / (1 + ‖x‖ ^ 2)) * ⟪x, z⟫ ∂M : ℝ) : ℂ) * Complex.I)) -
        (((1 / 2 : ℝ) * (2 * (z.ofLp ⬝ᵥ A.mulVec z.ofLp)) : ℝ) : ℂ)) +
        ∫ x, ProbabilityTheory.levyKhintchineKernel z x ∂M =
      -((z.ofLp ⬝ᵥ A.mulVec z.ofLp : ℝ) : ℂ) + (⟪b, z⟫ : ℂ) * Complex.I +
        ((∫ x, ProbabilityTheory.levyKhintchineKernel z x ∂M) -
          (((∫ x, ({y : Vec d | ‖y‖ ≤ 1}.indicator (fun _ ↦ (1 : ℝ)) x -
            1 / (1 + ‖x‖ ^ 2)) * ⟪x, z⟫ ∂M : ℝ) : ℂ) * Complex.I)) := by
    push_cast; ring
  rw [hinner, Complex.ofReal_sub, sub_mul, h_id, ← integral_complex_ofReal, ← integral_mul_const,
    ← hsub, hpt_eq]
  simp only [infDivCgf]

/-- Characteristic function formula for $\mathrm{ID}(A, M, b)$
(`GrabchakZhangArXiv.tex` equation `eq: char func inf div`). -/
theorem charFun_infDivDist {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosSemidef) (M : Measure (Vec d)) (hM : ProbabilityTheory.IsLevyMeasure M)
    (b z : Vec d) :
    charFun (infDivDist A hA M hM b) z = Complex.exp (infDivCgf A M b z) := by
  rw [infDivDist_def, ProbabilityTheory.charFun_levyKhintchineSemigroup]
  simp only [NNReal.coe_one, Complex.ofReal_one, one_mul]
  rw [levyKhintchineExponent_levyTripletOfID]

/-! ### 3. Background driving Lévy measure $M_\alpha$ and classes $L_\alpha$, $L^*_\alpha$ -/

/-- The background driving Lévy measure transformation $M_\alpha$
(`GrabchakZhangArXiv.tex` equation `eq: M alpha`):
$$M_\alpha(B) = \int_{\mathbb{R}^d} \int_0^1 \mathbf{1}_B(y r) (-\log r)^{\alpha - 1}
r^{-1}\,\mathrm{d}r\,\nu(\mathrm{d}y).$$ -/
noncomputable def bdlmMeasure {d : ℕ} (α : ℝ) (ν : Measure (Vec d)) : Measure (Vec d) :=
  Measure.ofMeasurable
    (fun B _ ↦ ∫⁻ y, ∫⁻ r in Ioo (0 : ℝ) 1,
      B.indicator (fun _ ↦ ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r⁻¹)) (r • y) ∂volume ∂ν)
    (by simp)
    (fun f hf hdisj ↦ by
      have hmeas_inner : ∀ i (y : Vec d), Measurable (fun r : ℝ ↦
          (f i).indicator (fun _ ↦ ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r⁻¹)) (r • y)) := by
        intro i y
        have hw : Measurable (fun r : ℝ ↦ ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r⁻¹)) :=
          ENNReal.measurable_ofReal.comp
            (((Real.measurable_log.neg).pow_const (α - 1)).mul measurable_inv)
        exact hw.indicator ((measurable_id.smul_const y) (hf i))
      have hmeas_outer : ∀ i, Measurable (fun y : Vec d ↦ ∫⁻ r in Ioo (0 : ℝ) 1,
          (f i).indicator (fun _ ↦ ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r⁻¹))
            (r • y) ∂volume) := by
        intro i
        have hjoint : Measurable (fun p : Vec d × ℝ ↦
            (f i).indicator (fun _ ↦ ENNReal.ofReal ((-Real.log p.2) ^ (α - 1) * p.2⁻¹))
              (p.2 • p.1)) := by
          have hw : Measurable (fun p : Vec d × ℝ ↦
              ENNReal.ofReal ((-Real.log p.2) ^ (α - 1) * p.2⁻¹)) :=
            ENNReal.measurable_ofReal.comp
              (((Real.measurable_log.comp measurable_snd).neg.pow_const (α - 1)).mul
                measurable_snd.inv)
          exact hw.indicator ((measurable_snd.smul measurable_fst) (hf i))
        exact hjoint.lintegral_prod_right'
      have hinner_eq : ∀ y : Vec d,
          (∫⁻ r in Ioo (0 : ℝ) 1,
            (⋃ i, f i).indicator (fun _ ↦ ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r⁻¹))
              (r • y) ∂volume) =
          ∑' i, ∫⁻ r in Ioo (0 : ℝ) 1,
            (f i).indicator (fun _ ↦ ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r⁻¹))
              (r • y) ∂volume := by
        intro y
        let g : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r⁻¹)
        change (∫⁻ r in Ioo (0 : ℝ) 1, (⋃ i, f i).indicator (fun _ ↦ g r) (r • y) ∂volume) =
          ∑' i, ∫⁻ r in Ioo (0 : ℝ) 1, (f i).indicator (fun _ ↦ g r) (r • y) ∂volume
        let s : ℕ → Set ℝ := fun i ↦ (fun r : ℝ ↦ r • y) ⁻¹' f i
        have hs_meas : ∀ i, MeasurableSet (s i) := fun i ↦ (measurable_id.smul_const y) (hf i)
        have hs_disj : Pairwise (Function.onFun Disjoint s) :=
          fun i j hij ↦ (hdisj hij).preimage _
        have h1 : (fun r : ℝ ↦ (⋃ i, f i).indicator (fun _ ↦ g r) (r • y)) =
            (⋃ i, s i).indicator g := by
          ext r
          by_cases hr : r • y ∈ ⋃ i, f i
          · have hr' : r ∈ ⋃ i, s i := by simpa [s] using hr
            rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr']
          · have hr' : r ∉ ⋃ i, s i := by simpa [s] using hr
            rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr']
        have h2 : ∀ i, (fun r : ℝ ↦ (f i).indicator (fun _ ↦ g r) (r • y)) =
            (s i).indicator g := by
          intro i; ext r
          by_cases hr : r • y ∈ f i
          · have hr' : r ∈ s i := Set.mem_preimage.mpr hr
            rw [Set.indicator_of_mem hr, Set.indicator_of_mem hr']
          · have hr' : r ∉ s i := Set.mem_preimage.not.mpr hr
            rw [Set.indicator_of_notMem hr, Set.indicator_of_notMem hr']
        rw [h1, lintegral_indicator (MeasurableSet.iUnion hs_meas),
          lintegral_iUnion hs_meas hs_disj]
        congr 1
        funext i
        rw [h2 i, lintegral_indicator (hs_meas i)]
      simp_rw [hinner_eq]
      exact lintegral_tsum fun i ↦ (hmeas_outer i).aemeasurable)

/-- Evaluation of `bdlmMeasure α ν` on measurable sets. -/
theorem bdlmMeasure_apply {d : ℕ} (α : ℝ) (ν : Measure (Vec d)) {B : Set (Vec d)}
    (hB : MeasurableSet B) :
    bdlmMeasure α ν B =
      ∫⁻ y, ∫⁻ r in Ioo (0 : ℝ) 1,
        B.indicator (fun _ ↦ ENNReal.ofReal ((-Real.log r) ^ (α - 1) * r⁻¹)) (r • y) ∂volume ∂ν :=
  Measure.ofMeasurable_apply B hB

/-- Admissibility condition for a background driving Lévy measure $\nu$
(`GrabchakZhangArXiv.tex` equation `eq: finite for MVP alpha`): $\nu(\{0\}) = 0$ and
$\int_{\|x\|\le 2} \|x\|^2\,\nu(\mathrm{d}x) +
\int_{\|x\|>2} (\log\|x\|)^\alpha\,\nu(\mathrm{d}x) < \infty$. -/
def IsBDLM {d : ℕ} (α : ℝ) (ν : Measure (Vec d)) : Prop :=
  ν {0} = 0 ∧
    (∫⁻ x in {x : Vec d | ‖x‖ ≤ 2}, ENNReal.ofReal (‖x‖ ^ 2) ∂ν) +
      (∫⁻ x in {x : Vec d | 2 < ‖x‖}, ENNReal.ofReal ((Real.log ‖x‖) ^ α) ∂ν) < ∞

/-- Definitional characterization of `IsBDLM`. -/
@[simp, grind =]
theorem isBDLM_iff {d : ℕ} {α : ℝ} {ν : Measure (Vec d)} :
    IsBDLM α ν ↔ ν {0} = 0 ∧
      (∫⁻ x in {x : Vec d | ‖x‖ ≤ 2}, ENNReal.ofReal (‖x‖ ^ 2) ∂ν) +
        (∫⁻ x in {x : Vec d | 2 < ‖x‖}, ENNReal.ofReal ((Real.log ‖x‖) ^ α) ∂ν) < ∞ :=
  Iff.rfl

/-- Finite BDLM condition: $\nu$ is a finite measure satisfying `IsBDLM α ν`. -/
def IsFiniteBDLM {d : ℕ} (α : ℝ) (ν : Measure (Vec d)) : Prop :=
  IsFiniteMeasure ν ∧ IsBDLM α ν

/-- Definitional characterization of `IsFiniteBDLM`. -/
@[simp, grind =]
theorem isFiniteBDLM_iff {d : ℕ} {α : ℝ} {ν : Measure (Vec d)} :
    IsFiniteBDLM α ν ↔ IsFiniteMeasure ν ∧ IsBDLM α ν := Iff.rfl

/-- **Definition 1** (`GrabchakZhangArXiv.tex` lines 113–115):
Class $L_\alpha$ of $\alpha$-times self-decomposable distributions on $\mathbb{R}^d$. -/
def IsAlphaSelfDecomposable {d : ℕ} (α : ℝ) (μ : Measure (Vec d)) : Prop :=
  0 < α ∧ ∃ (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosSemidef) (b : Vec d)
    (ν : Measure (Vec d)) (_ : IsBDLM α ν) (hM : ProbabilityTheory.IsLevyMeasure (bdlmMeasure α ν)),
    μ = infDivDist A hA (bdlmMeasure α ν) hM b

/-- Definitional characterization of `IsAlphaSelfDecomposable`. -/
theorem isAlphaSelfDecomposable_iff {d : ℕ} {α : ℝ} {μ : Measure (Vec d)} :
    IsAlphaSelfDecomposable α μ ↔
      0 < α ∧ ∃ (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.PosSemidef) (b : Vec d)
        (ν : Measure (Vec d)) (_ : IsBDLM α ν)
        (hM : ProbabilityTheory.IsLevyMeasure (bdlmMeasure α ν)),
        μ = infDivDist A hA (bdlmMeasure α ν) hM b := Iff.rfl

/-- **Definition 2** (`GrabchakZhangArXiv.tex` lines 146–148):
The distribution $L^*_\alpha(\nu, \gamma) = \mathrm{ID}_0(M_\alpha, \gamma)$ for a finite BDLM
$\nu$ and drift $\gamma \in \mathbb{R}^d$. -/
noncomputable def alphaStarLaw {d : ℕ} (α : ℝ) (ν : Measure (Vec d))
    (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d) : Measure (Vec d) :=
  finVarInfDivDist (bdlmMeasure α ν) hM γ

/-- Definitional unfolding of `alphaStarLaw`. -/
theorem alphaStarLaw_def {d : ℕ} (α : ℝ) (ν : Measure (Vec d))
    (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d) :
    alphaStarLaw α ν hM γ = finVarInfDivDist (bdlmMeasure α ν) hM γ := (rfl)

/-- Characteristic function of `alphaStarLaw α ν hM γ` in terms of `finVarInfDivCgf`. -/
theorem charFun_alphaStarLaw_eq_exp {d : ℕ} (α : ℝ) (ν : Measure (Vec d))
    (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ z : Vec d) :
    charFun (alphaStarLaw α ν hM γ) z =
      Complex.exp (finVarInfDivCgf (bdlmMeasure α ν) γ z) := by
  rw [alphaStarLaw_def, charFun_finVarInfDivDist]

/-- Every $L^*_\alpha(\nu, \gamma)$ is a probability measure. -/
instance isProbabilityMeasure_alphaStarLaw {d : ℕ} (α : ℝ) (ν : Measure (Vec d))
    (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d) :
    IsProbabilityMeasure (alphaStarLaw α ν hM γ) :=
  isProbabilityMeasure_finVarInfDivDist _ hM γ

/-- **Definition 2** class predicate: $\mu \in L^*_\alpha$ iff $\mu = L^*_\alpha(\nu, \gamma)$
for some finite BDLM $\nu$ and drift $\gamma \in \mathbb{R}^d$. -/
def IsAlphaStarLaw {d : ℕ} (α : ℝ) (μ : Measure (Vec d)) : Prop :=
  0 < α ∧ ∃ (ν : Measure (Vec d)) (_ : IsFiniteBDLM α ν)
    (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d),
    μ = alphaStarLaw α ν hM γ

/-- Definitional characterization of `IsAlphaStarLaw`. -/
theorem isAlphaStarLaw_iff {d : ℕ} {α : ℝ} {μ : Measure (Vec d)} :
    IsAlphaStarLaw α μ ↔
      0 < α ∧ ∃ (ν : Measure (Vec d)) (_ : IsFiniteBDLM α ν)
        (hM : HasFiniteVarLevyMeasure (bdlmMeasure α ν)) (γ : Vec d),
        μ = alphaStarLaw α ν hM γ := Iff.rfl

/-! ### 4. Multivariate Dickman and Vervaat perpetuity distributions -/

/-- One step of the perpetuity stochastic recurrence $U^{1/\theta}(X + Z)$ on distributions:
pushforward of $U(0,1) \otimes \mu \otimes \nu_1$ under $(u, x, z) \mapsto u^{1/\theta}(x + z)$. -/
noncomputable def perpetuityStepMeasure {d : ℕ} (θ : ℝ)
    (ν₁ μ : Measure (Vec d)) : Measure (Vec d) :=
  ((TauCeti.Probability.uniformMeasure 0 1).prod (μ.prod ν₁)).map
    (fun p : ℝ × Vec d × Vec d ↦ (p.1 ^ θ⁻¹) • (p.2.1 + p.2.2))

/-- Evaluates `perpetuityStepMeasure` by definition. -/
theorem perpetuityStepMeasure_def {d : ℕ} (θ : ℝ) (ν₁ μ : Measure (Vec d)) :
    perpetuityStepMeasure θ ν₁ μ =
      ((TauCeti.Probability.uniformMeasure 0 1).prod (μ.prod ν₁)).map
        (fun p : ℝ × Vec d × Vec d ↦ (p.1 ^ θ⁻¹) • (p.2.1 + p.2.2)) := by
  delta perpetuityStepMeasure; rfl

/-- Generalized Dickman distribution $\mathrm{GD}(\theta)$ on $\mathbb{R}$
(`GrabchakZhangArXiv.tex` equation `eq: dickman equation`):
$X \stackrel{d}{=} U^{1/\theta}(X + 1)$ with $U \sim U(0,1)$ independent of $X$ and $\theta > 0$. -/
def IsGeneralizedDickman (θ : ℝ) (μ : Measure ℝ) : Prop :=
  0 < θ ∧ IsProbabilityMeasure μ ∧
    μ = ((TauCeti.Probability.uniformMeasure 0 1).prod μ).map
      (fun p : ℝ × ℝ ↦ p.1 ^ θ⁻¹ * (p.2 + 1))

/-- Definitional characterization of `IsGeneralizedDickman`. -/
theorem isGeneralizedDickman_iff {θ : ℝ} {μ : Measure ℝ} :
    IsGeneralizedDickman θ μ ↔
      0 < θ ∧ IsProbabilityMeasure μ ∧
        μ = ((TauCeti.Probability.uniformMeasure 0 1).prod μ).map
          (fun p : ℝ × ℝ ↦ p.1 ^ θ⁻¹ * (p.2 + 1)) := Iff.rfl

/-- **Definition 3** (`GrabchakZhangArXiv.tex` lines 221–227):
Multivariate Dickman distribution $\mathrm{MD}(\sigma)$ with spectral measure $\sigma$ on
$\mathbb{S}^{d-1}$ ($\theta = \sigma(\mathbb{S}^{d-1}) > 0$, $\sigma_1 = \sigma / \theta$). -/
def IsMultivariateDickman {d : ℕ} (σ : Measure (Vec d)) (μ : Measure (Vec d)) : Prop :=
  IsFiniteMeasure σ ∧ σ (unitSphere d)ᶜ = 0 ∧ σ ≠ 0 ∧ IsProbabilityMeasure μ ∧
    μ = perpetuityStepMeasure (σ.real Set.univ) ((ENNReal.ofReal (σ.real Set.univ))⁻¹ • σ) μ

/-- Definitional characterization of `IsMultivariateDickman`. -/
theorem isMultivariateDickman_iff {d : ℕ} {σ μ : Measure (Vec d)} :
    IsMultivariateDickman σ μ ↔
      IsFiniteMeasure σ ∧ σ (unitSphere d)ᶜ = 0 ∧ σ ≠ 0 ∧ IsProbabilityMeasure μ ∧
        μ = perpetuityStepMeasure (σ.real Set.univ)
          ((ENNReal.ofReal (σ.real Set.univ))⁻¹ • σ) μ := Iff.rfl

/-- **Definition 4** (`GrabchakZhangArXiv.tex` lines 241–243):
Multivariate Vervaat perpetuity ($\mathrm{MVP}$) with parameters $\theta > 0$ and probability
measure $\nu_1$ satisfying $\int_{\|x\| > 2} \log \|x\|\,\nu_1(\mathrm{d}x) < \infty$. -/
def IsMultivariateVervaatPerpetuity {d : ℕ} (θ : ℝ) (ν₁ μ : Measure (Vec d)) : Prop :=
  0 < θ ∧ IsProbabilityMeasure ν₁ ∧
    (∫⁻ x in {x : Vec d | 2 < ‖x‖}, ENNReal.ofReal (Real.log ‖x‖) ∂ν₁) < ∞ ∧
    IsProbabilityMeasure μ ∧ μ = perpetuityStepMeasure θ ν₁ μ

/-- Definitional characterization of `IsMultivariateVervaatPerpetuity`. -/
theorem isMultivariateVervaatPerpetuity_iff {d : ℕ} {θ : ℝ} {ν₁ μ : Measure (Vec d)} :
    IsMultivariateVervaatPerpetuity θ ν₁ μ ↔
      0 < θ ∧ IsProbabilityMeasure ν₁ ∧
        (∫⁻ x in {x : Vec d | 2 < ‖x‖}, ENNReal.ofReal (Real.log ‖x‖) ∂ν₁) < ∞ ∧
        IsProbabilityMeasure μ ∧ μ = perpetuityStepMeasure θ ν₁ μ := Iff.rfl

/-! ### 5. Simulation discretizations and simulation-study models -/

/-- Finitely supported spectral measure $\sigma_k = \sum_{i=1}^k a_i \delta_{s_i}$
(`GrabchakZhangArXiv.tex` equation `eq: sigma k`). -/
noncomputable def discreteSpectralMeasure {d k : ℕ} (a : Fin k → ℝ) (s : Fin k → Vec d) :
    Measure (Vec d) :=
  ∑ i : Fin k, ENNReal.ofReal (a i) • Measure.dirac (s i)

/-- Definitional unfolding of `discreteSpectralMeasure`. -/
theorem discreteSpectralMeasure_def {d k : ℕ} (a : Fin k → ℝ) (s : Fin k → Vec d) :
    discreteSpectralMeasure a s = ∑ i : Fin k, ENNReal.ofReal (a i) • Measure.dirac (s i) := (rfl)

/-- Polar angle map $\phi \mapsto (\cos \phi, \sin \phi) \in \mathbb{S}^1 \subset \mathbb{R}^2$
(`GrabchakZhangArXiv.tex` line 284). -/
noncomputable def bivariateAngleMap (φ : ℝ) : Vec 2 :=
  WithLp.toLp 2 ![Real.cos φ, Real.sin φ]

/-- Definitional unfolding of `bivariateAngleMap`. -/
theorem bivariateAngleMap_def (φ : ℝ) :
    bivariateAngleMap φ = WithLp.toLp 2 ![Real.cos φ, Real.sin φ] := (rfl)

/-- Coordinate evaluation of `bivariateAngleMap`. -/
@[simp]
theorem bivariateAngleMap_zero (φ : ℝ) : bivariateAngleMap φ 0 = Real.cos φ := (rfl)

/-- Coordinate evaluation of `bivariateAngleMap`. -/
@[simp]
theorem bivariateAngleMap_one (φ : ℝ) : bivariateAngleMap φ 1 = Real.sin φ := (rfl)

/-- Norm of `bivariateAngleMap φ` equals `1`. -/
@[simp]
theorem norm_bivariateAngleMap (φ : ℝ) : ‖bivariateAngleMap φ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [bivariateAngleMap, Fin.sum_univ_two, Real.cos_sq_add_sin_sq]

/-- `bivariateAngleMap φ` lies on the unit circle `unitSphere 2`. -/
theorem bivariateAngleMap_mem_unitSphere (φ : ℝ) : bivariateAngleMap φ ∈ unitSphere 2 := by
  simp [mem_unitSphere_iff]

/-- Evenly spaced angular discretization $\sigma_k$ of a measure $\sigma'$ on $[0, 2\pi)$
(`GrabchakZhangArXiv.tex` lines 316–320):
$d_i = 2\pi i / k$, $\phi_i = d_{i-1}$, $a_i = \sigma'([d_{i-1}, d_i))$,
$s_i = (\cos \phi_i, \sin \phi_i)$. -/
noncomputable def bivariateDiscretization (σ' : Measure ℝ) (k : ℕ) : Measure (Vec 2) :=
  discreteSpectralMeasure
    (fun i : Fin k ↦ σ'.real (Ico (2 * Real.pi * (i : ℝ) / k) (2 * Real.pi * ((i : ℝ) + 1) / k)))
    (fun i : Fin k ↦ bivariateAngleMap (2 * Real.pi * (i : ℝ) / k))

/-- Definitional unfolding of `bivariateDiscretization`. -/
theorem bivariateDiscretization_def (σ' : Measure ℝ) (k : ℕ) :
    bivariateDiscretization σ' k =
      discreteSpectralMeasure
        (fun i : Fin k ↦
          σ'.real (Ico (2 * Real.pi * (i : ℝ) / k) (2 * Real.pi * ((i : ℝ) + 1) / k)))
        (fun i : Fin k ↦ bivariateAngleMap (2 * Real.pi * (i : ℝ) / k)) := (rfl)

/-- Beta angular density $f_{\alpha,\beta}(x) = \frac{(2\pi)^{1-\alpha-\beta}}{B(\alpha, \beta)}
x^{\alpha-1}(2\pi - x)^{\beta-1}$ on $[0, 2\pi)$ (`GrabchakZhangArXiv.tex` line 329). -/
noncomputable def betaAngularDensity (α β x : ℝ) : ℝ :=
  if 0 ≤ x ∧ x < 2 * Real.pi then
    (2 * Real.pi) ^ (1 - α - β) / ProbabilityTheory.beta α β *
      x ^ (α - 1) * (2 * Real.pi - x) ^ (β - 1)
  else 0

/-- Definitional unfolding of `betaAngularDensity`. -/
theorem betaAngularDensity_def (α β x : ℝ) :
    betaAngularDensity α β x =
      if 0 ≤ x ∧ x < 2 * Real.pi then
        (2 * Real.pi) ^ (1 - α - β) / ProbabilityTheory.beta α β *
          x ^ (α - 1) * (2 * Real.pi - x) ^ (β - 1)
      else 0 := (rfl)

/-- Beta spectral measure $\sigma^{\alpha,\beta}$ on $\mathbb{S}^1$ obtained as the pushforward of
$f_{\alpha,\beta}(x)\,\mathrm{d}x$ under $\phi \mapsto (\cos \phi, \sin \phi)$
(`GrabchakZhangArXiv.tex` lines 327–331). -/
noncomputable def betaSpectralMeasure (α β : ℝ) : Measure (Vec 2) :=
  (volume.withDensity fun x ↦ ENNReal.ofReal (betaAngularDensity α β x)).map bivariateAngleMap

/-- Definitional unfolding of `betaSpectralMeasure`. -/
theorem betaSpectralMeasure_def (α β : ℝ) :
    betaSpectralMeasure α β =
      (volume.withDensity fun x ↦ ENNReal.ofReal (betaAngularDensity α β x)).map
        bivariateAngleMap := (rfl)

/-- Uniform discrete spectral measure $\sigma^{(r)} = \sum_{i=1}^r \frac{1}{r} \delta_{s_i}$ with
evenly spaced directions $s_i = (\cos(2\pi (i-1)/r), \sin(2\pi (i-1)/r))$
(`GrabchakZhangArXiv.tex` line 352). -/
noncomputable def uniformDiscreteSpectralMeasure (r : ℕ) : Measure (Vec 2) :=
  discreteSpectralMeasure
    (fun _ : Fin r ↦ (1 : ℝ) / r)
    (fun i : Fin r ↦ bivariateAngleMap (2 * Real.pi * (i : ℝ) / r))

/-- Definitional unfolding of `uniformDiscreteSpectralMeasure`. -/
theorem uniformDiscreteSpectralMeasure_def (r : ℕ) :
    uniformDiscreteSpectralMeasure r =
      discreteSpectralMeasure
        (fun _ : Fin r ↦ (1 : ℝ) / r)
        (fun i : Fin r ↦ bivariateAngleMap (2 * Real.pi * (i : ℝ) / r)) := (rfl)

/-- Total moment error metric $\mathrm{E}_k$ comparing empirical and theoretical first and second
moments of a bivariate vector (`GrabchakZhangArXiv.tex` equation `eq:total error`). -/
noncomputable def momentTotalError (xbar1 xbar2 s1sq s2sq s12 m1 m2 σ1sq σ2sq σ12 : ℝ) : ℝ :=
  Real.sqrt ((xbar1 - m1) ^ 2 + (xbar2 - m2) ^ 2 + (s1sq - σ1sq) ^ 2 +
    (s2sq - σ2sq) ^ 2 + (s12 - σ12) ^ 2)

/-- Definitional unfolding of `momentTotalError`. -/
theorem momentTotalError_def (xbar1 xbar2 s1sq s2sq s12 m1 m2 σ1sq σ2sq σ12 : ℝ) :
    momentTotalError xbar1 xbar2 s1sq s2sq s12 m1 m2 σ1sq σ2sq σ12 =
      Real.sqrt ((xbar1 - m1) ^ 2 + (xbar2 - m2) ^ 2 + (s1sq - σ1sq) ^ 2 +
        (s2sq - σ2sq) ^ 2 + (s12 - σ12) ^ 2) := (rfl)

end

end Papers.arxiv_2305_18634
