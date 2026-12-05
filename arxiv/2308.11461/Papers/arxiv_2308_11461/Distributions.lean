module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Puck te Rietmole, Marc Uetz, "Sequencing
   Stochastic Jobs with a Single Sample", arXiv:2308.11461 (v1),
   https://arxiv.org/abs/2308.11461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11461.Symmetric

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Shape-Uniform and Translation-Identical Distributions (Sections 5.2–5.3)

This module formalizes Subsections 5.2 and 5.3 (including Theorem 13, Theorem 15, and the
two-job weighted translation-identical counterexample Example 16 along with its printed expected
cost correction) of Puck te Rietmole and Marc Uetz, *Sequencing Stochastic Jobs with a Single
Sample*
(`arXiv:2308.11461v1`), inside `namespace Papers.«arxiv-2308.11461»` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.11461».IsUnitMeanBaseDensity`,
  `Papers.«arxiv-2308.11461».IsShapeUniform`,
  `Papers.«arxiv-2308.11461».expectedProcTime_eq_inv_of_isShapeUniform`,
  `Papers.«arxiv-2308.11461».probOrder_SAM_eq_of_isShapeUniform`,
  `Papers.«arxiv-2308.11461».probOrder_SAM_sub_probOrder_SAM_of_isShapeUniform`,
  `Papers.«arxiv-2308.11461».algLe_SAM_RND_of_isShapeUniform`: shape-uniform processing time
  distributions $f_j(x) = \lambda_j g(\lambda_j x)$ with unit-mean base density $g$, expected value
  $\mathbb{E}[P_j] = 1 / \lambda_j$, scaled integral identity, and Theorem 5.5
  ($\mathrm{SAM} \le_{\mathcal{I}} \mathrm{RND}$).
* `Papers.«arxiv-2308.11461».IsBaseDensityWithMean`,
  `Papers.«arxiv-2308.11461».IsTranslationIdentical`,
  `Papers.«arxiv-2308.11461».expectedProcTime_eq_of_isTranslationIdentical`,
  `Papers.«arxiv-2308.11461».probOrder_SAM_sub_probOrder_SAM_of_isTranslationIdentical`,
  `Papers.«arxiv-2308.11461».algLe_SAM_RND_of_isTranslationIdentical`: translation-identical
  processing time distributions $f_j(x) = g(x - E_j + E)$ with $E_j \ge E > 0$, expected value
  $\mathbb{E}[P_j] = E_j$, and Theorem 5.7 ($\mathrm{SAM} \le_{\mathcal{I}} \mathrm{RND}$ under
  uniform weights $w_j = 1$).
* `Papers.«arxiv-2308.11461».weightedTransInstance`,
  `Papers.«arxiv-2308.11461».rog_weightedTransInstance_SAM`,
  `Papers.«arxiv-2308.11461».tendsto_rog_weightedTransInstance_SAM_atTop`,
  `Papers.«arxiv-2308.11461».optCost_weightedTransInstance_ne_four_mul_sq`,
  `Papers.«arxiv-2308.11461».maxCost_weightedTransInstance_ne_five_mul_sq`: genuine two-job
  weighted translation-identical counterexample (Example 5.8) proving
  $\mathrm{rog}_I(\mathrm{SAM}) = 1 - 1/M \to 1$ as $M \to \infty$ together with disproofs of the
  printed $4M^2$ and $5M^2$ expected cost slips in `OneSample.tex:503–505`.
* `Papers.«arxiv-2308.11461».scaledUniformWitnessInstance`,
  `Papers.«arxiv-2308.11461».translationWitnessInstance`: canonical non-degenerate witnesses
  backed by `TauCeti.Probability.uniformMeasure`.

## Source correspondence

* Section 5.2, Definition 5.4 & Theorem 5.5 (`OneSample.tex`, `\label{sec:scaled}`,
  `\label{thm:scaled}`, lines 433–466): shape-uniform distributions up to scaling.
* Section 5.3, Definition 5.6, Theorem 5.7 & Example 5.8 (`OneSample.tex`,
  `\label{sec:translated}`, `\label{ex:weighted_counterexample}`, lines 469–508): translations of
  identical processing time distributions and weighted counterexample.
-/

public section

open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology

namespace Papers.arxiv_2308_11461

/-! ### Part 1: Identical Processing Time Distributions up to Scaling (Section 5.2) -/

/-- A probability density function $g : \mathbb{R} \to \mathbb{R}$ on $\mathbb{R}_{\ge 0}$ with
total integral $1$ and unit expected value $\int_0^\infty x g(x) \, dx = 1$. -/
structure IsUnitMeanBaseDensity (g : ℝ → ℝ) : Prop where
  /-- The base density is pointwise nonnegative. -/
  nonneg : ∀ x, 0 ≤ g x
  /-- The base density vanishes on `(-∞, 0)`. -/
  neg : ∀ x < 0, g x = 0
  /-- The base density is integrable on `ℝ`. -/
  integrable : Integrable g volume
  /-- The base density integrates to `1` over `(0, ∞)`. -/
  integral_one : ∫ x in Set.Ioi (0 : ℝ), g x = 1
  /-- The first-moment integrand `x ↦ x * g x` is integrable on `ℝ`. -/
  mean_integrable : Integrable (fun x ↦ x * g x) volume
  /-- The base density has expected value `1`. -/
  mean_one : ∫ x in Set.Ioi (0 : ℝ), x * g x = 1

@[simp, grind =]
theorem isUnitMeanBaseDensity_iff (g : ℝ → ℝ) :
    IsUnitMeanBaseDensity g ↔
      (∀ x, 0 ≤ g x) ∧ (∀ x < 0, g x = 0) ∧ Integrable g volume ∧
        (∫ x in Set.Ioi (0 : ℝ), g x = 1) ∧ Integrable (fun x ↦ x * g x) volume ∧
        (∫ x in Set.Ioi (0 : ℝ), x * g x = 1) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩,
    fun ⟨h1, h2, h3, h4, h5, h6⟩ ↦ ⟨h1, h2, h3, h4, h5, h6⟩⟩

/-- A scheduling instance $I$ is shape-uniform with base density $g$ and scale parameters
$\lambda_j > 0$ if $g$ is a unit-mean base density on $\mathbb{R}_{\ge 0}$ and the marginal
processing time distributions $P_j$ admit densities $f_j(x) = \lambda_j g(\lambda_j x)$. -/
def IsShapeUniform {n : ℕ} (I : Instance n) (g : ℝ → ℝ) (lam : Fin n → ℝ) : Prop :=
  IsUnitMeanBaseDensity g ∧ (∀ j, 0 < lam j) ∧ HasDensity I (fun j x ↦ lam j * g (lam j * x))

theorem isShapeUniform_def {n : ℕ} (I : Instance n) (g : ℝ → ℝ) (lam : Fin n → ℝ) :
    IsShapeUniform I g lam =
      (IsUnitMeanBaseDensity g ∧ (∀ j, 0 < lam j) ∧
        HasDensity I (fun j x ↦ lam j * g (lam j * x))) := by
  rfl

@[simp, grind =]
theorem isShapeUniform_iff {n : ℕ} (I : Instance n) (g : ℝ → ℝ) (lam : Fin n → ℝ) :
    IsShapeUniform I g lam ↔
      IsUnitMeanBaseDensity g ∧ (∀ j, 0 < lam j) ∧
        HasDensity I (fun j x ↦ lam j * g (lam j * x)) := by
  rfl

/-- For any shape-uniform instance $I$ with scale parameters $\lambda_j > 0$, the expected
processing time of job $j$ is $\mathbb{E}[P_j] = 1 / \lambda_j$. -/
theorem expectedProcTime_eq_inv_of_isShapeUniform {n : ℕ} {I : Instance n} {g : ℝ → ℝ}
    {lam : Fin n → ℝ} (h : IsShapeUniform I g lam) (j : Fin n) :
    I.expectedProcTime j = 1 / lam j := by
  rcases h with ⟨hg, hlam, hf⟩
  rw [hf.expectedProcTime_eq_integral j]
  have hrew : (fun x : ℝ ↦ x * (lam j * g (lam j * x))) =
      fun x : ℝ ↦ (lam j * x) * g (lam j * x) := by
    ext x; ring
  rw [hrew, MeasureTheory.Measure.integral_comp_mul_left (fun u ↦ u * g u) (lam j),
    ← setIntegral_Ioi_zero_eq_full (fun x hx ↦ by simp [hg.neg x hx]), hg.mean_one,
    abs_of_pos (inv_pos.mpr (hlam j)), smul_eq_mul, mul_one, one_div]

/-- For a shape-uniform instance $I$, the WSEPT ordering condition
$w_k / \mathbb{E}[P_k] \le w_j / \mathbb{E}[P_j]$ is equivalent to
$w_k \lambda_k \le w_j \lambda_j$. -/
theorem ratio_le_iff_mul_le_of_isShapeUniform {n : ℕ} {I : Instance n} {g : ℝ → ℝ}
    {lam : Fin n → ℝ} (h : IsShapeUniform I g lam) (j k : Fin n) :
    I.w k / I.expectedProcTime k ≤ I.w j / I.expectedProcTime j ↔
      I.w k * lam k ≤ I.w j * lam j := by
  rw [expectedProcTime_eq_inv_of_isShapeUniform h j,
    expectedProcTime_eq_inv_of_isShapeUniform h k]
  simp only [one_div, div_inv_eq_mul]

private theorem setIntegral_Iic_scale {g : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (b : ℝ) :
    (∫ x in Set.Iic b, a * g (a * x)) = ∫ u in Set.Iic (a * b), g u := by
  rw [← MeasureTheory.integral_indicator measurableSet_Iic,
    ← MeasureTheory.integral_indicator measurableSet_Iic]
  have hrew : (Set.Iic b).indicator (fun x ↦ a * g (a * x)) =
      fun x ↦ a * (Set.Iic (a * b)).indicator g (a * x) := by
    ext x
    by_cases hx : x ≤ b
    · have h1 : x ∈ Set.Iic b := hx
      have h2 : a * x ∈ Set.Iic (a * b) := mul_le_mul_of_nonneg_left hx ha.le
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : x ∉ Set.Iic b := hx
      have h2 : a * x ∉ Set.Iic (a * b) := fun h ↦ hx (le_of_mul_le_mul_left h ha)
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero]
  rw [hrew, MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_mul_left (fun u ↦ (Set.Iic (a * b)).indicator g u) a,
    abs_of_pos (inv_pos.mpr ha), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]

private theorem probOrder_SAM_eq_full_of_isShapeUniform {n : ℕ} {I : Instance n} {g : ℝ → ℝ}
    {lam : Fin n → ℝ} (h : IsShapeUniform I g lam) {j k : Fin n} (hjk : j ≠ k) :
    SAM.probOrder I j k = ∫ y : ℝ,
      g y * ∫ x in Set.Iic (((I.w j * lam j) / (I.w k * lam k)) * y), g x := by
  rcases h with ⟨_, hlam, hf⟩
  rw [probOrder_SAM_eq_full_Iic hf hjk]
  have hrew : (fun y : ℝ ↦ (lam k * g (lam k * y)) *
        ∫ x in Set.Iic ((I.w j / I.w k) * y), lam j * g (lam j * x)) =
      fun y : ℝ ↦ lam k * (g (lam k * y) *
        ∫ u in Set.Iic (((I.w j * lam j) / (I.w k * lam k)) * (lam k * y)), g u) := by
    ext y
    rw [setIntegral_Iic_scale (hlam j)]
    have hmul : lam j * (I.w j / I.w k * y) =
        ((I.w j * lam j) / (I.w k * lam k)) * (lam k * y) := by
      have hlk : lam k ≠ 0 := (hlam k).ne'
      have hwk : I.w k ≠ 0 := (I.w_pos k).ne'
      field_simp
    rw [hmul, mul_assoc]
  rw [hrew, MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_mul_left
      (fun v ↦ g v * ∫ u in Set.Iic (((I.w j * lam j) / (I.w k * lam k)) * v), g u) (lam k),
    abs_of_pos (inv_pos.mpr (hlam k)), smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (hlam k).ne', one_mul]

/-- Scaled iterated-integral formula for $\mathbb{P}[\mathrm{SAM} : j \to k]$ on a shape-uniform
instance $I$ for distinct jobs $j \neq k$:
$\mathbb{P}[\mathrm{SAM} : j \to k] = \int_0^\infty g(y) \int_0^{\frac{w_j \lambda_j}{w_k \lambda_k}
y} g(x) \, dx \, dy$. -/
theorem probOrder_SAM_eq_of_isShapeUniform {n : ℕ} {I : Instance n} {g : ℝ → ℝ}
    {lam : Fin n → ℝ} (h : IsShapeUniform I g lam) {j k : Fin n} (hjk : j ≠ k) :
    SAM.probOrder I j k = ∫ y in Set.Ioi (0 : ℝ),
      g y * ∫ x in Set.Ioc (0 : ℝ) (((I.w j * lam j) / (I.w k * lam k)) * y), g x := by
  rw [probOrder_SAM_eq_full_of_isShapeUniform h hjk,
    ← setIntegral_Ioi_zero_eq_full (fun y hy ↦ by simp [h.1.neg y hy])]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
  rw [setIntegral_Ioc_zero_eq_setIntegral_Iic h.1.neg]

/-- Difference formula for $\mathbb{P}[\mathrm{SAM} : j \to k] - \mathbb{P}[\mathrm{SAM} : k \to j]$
on a shape-uniform instance $I$ for distinct jobs $j \neq k$ with
$w_k \lambda_k \le w_j \lambda_j$. -/
theorem probOrder_SAM_sub_probOrder_SAM_of_isShapeUniform {n : ℕ} {I : Instance n} {g : ℝ → ℝ}
    {lam : Fin n → ℝ} (h : IsShapeUniform I g lam) {j k : Fin n} (hjk : j ≠ k)
    (hle : I.w k * lam k ≤ I.w j * lam j) :
    SAM.probOrder I j k - SAM.probOrder I k j =
      ∫ y in Set.Ioi (0 : ℝ), g y *
        ∫ x in Set.Ioc (((I.w k * lam k) / (I.w j * lam j)) * y)
          (((I.w j * lam j) / (I.w k * lam k)) * y), g x := by
  have hj_pos : 0 < I.w j * lam j := mul_pos (I.w_pos j) (h.2.1 j)
  have hk_pos : 0 < I.w k * lam k := mul_pos (I.w_pos k) (h.2.1 k)
  have hr₁ : 0 ≤ (I.w k * lam k) / (I.w j * lam j) := div_nonneg hk_pos.le hj_pos.le
  have hr₂ : 0 ≤ (I.w j * lam j) / (I.w k * lam k) := div_nonneg hj_pos.le hk_pos.le
  have hratio : (I.w k * lam k) / (I.w j * lam j) ≤ (I.w j * lam j) / (I.w k * lam k) := by
    have h1 : (I.w k * lam k) / (I.w j * lam j) ≤ 1 := (div_le_one hj_pos).mpr hle
    have h2 : 1 ≤ (I.w j * lam j) / (I.w k * lam k) := (one_le_div hk_pos).mpr hle
    exact h1.trans h2
  rw [probOrder_SAM_eq_full_of_isShapeUniform h hjk,
    probOrder_SAM_eq_full_of_isShapeUniform h hjk.symm,
    integral_mul_setIntegral_Iic_sub h.1.nonneg h.1.nonneg h.1.neg h.1.integrable h.1.integrable
      (fun _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy hr₁)
      (fun _ _ hxy ↦ mul_le_mul_of_nonneg_left hxy hr₂)
      (fun y hy ↦ mul_le_mul_of_nonneg_right hratio hy),
    ← setIntegral_Ioi_zero_eq_full (fun y hy ↦ by simp [h.1.neg y hy])]

/-- On a shape-uniform instance $I$, if $w_k / \mathbb{E}[P_k] \le w_j / \mathbb{E}[P_j]$, then
$\mathbb{P}[\mathrm{SAM} : k \to j] \le \mathbb{P}[\mathrm{SAM} : j \to k]$. -/
theorem probOrder_SAM_ge_of_isShapeUniform {n : ℕ} {I : Instance n} {g : ℝ → ℝ}
    {lam : Fin n → ℝ} (h : IsShapeUniform I g lam) {j k : Fin n}
    (hratio : I.w k / I.expectedProcTime k ≤ I.w j / I.expectedProcTime j) :
    SAM.probOrder I k j ≤ SAM.probOrder I j k := by
  by_cases hjk : j = k
  · subst hjk; exact le_rfl
  · have hmul := (ratio_le_iff_mul_le_of_isShapeUniform h j k).mp hratio
    rw [← sub_nonneg, probOrder_SAM_sub_probOrder_SAM_of_isShapeUniform h hjk hmul]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun y _ ↦ mul_nonneg (h.1.nonneg y)
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun x _ ↦ h.1.nonneg x)

/-- On a shape-uniform instance $I$, for distinct jobs $j \neq k$ with
$w_k / \mathbb{E}[P_k] \le w_j / \mathbb{E}[P_j]$,
$\mathbb{P}[\mathrm{SAM} : j \to k] \ge 1/2$. -/
theorem one_half_le_probOrder_SAM_of_isShapeUniform {n : ℕ} {I : Instance n} {g : ℝ → ℝ}
    {lam : Fin n → ℝ} (h : IsShapeUniform I g lam) {j k : Fin n} (hjk : j ≠ k)
    (hratio : I.w k / I.expectedProcTime k ≤ I.w j / I.expectedProcTime j) :
    1 / 2 ≤ SAM.probOrder I j k := by
  have hsum := SAM.probOrder_add_probOrder_eq_one I hjk
  have hle := probOrder_SAM_ge_of_isShapeUniform h hratio
  linarith

/-- On any shape-uniform instance $I$, the relative optimality gap of $\mathrm{SAM}$ is at most
$1/2$. -/
theorem rog_SAM_le_one_half_of_isShapeUniform {n : ℕ} {I : Instance n} {g : ℝ → ℝ}
    {lam : Fin n → ℝ} (h : IsShapeUniform I g lam) : rog I SAM ≤ 1 / 2 :=
  rog_le_one_half_of_probOrder_le_probOrder I SAM fun _ _ hlt ↦
    probOrder_SAM_ge_of_isShapeUniform h hlt.le

/-- Over any family $\mathcal{I}$ of shape-uniform scheduling instances, the worst-case relative
optimality gap of $\mathrm{SAM}$ is at most $1/2$. -/
theorem rogSet_SAM_le_one_half_of_isShapeUniform {n : ℕ} {ℐ : Set (Instance n)}
    (hℐ : ∀ I ∈ ℐ, ∃ (g : ℝ → ℝ) (lam : Fin n → ℝ), IsShapeUniform I g lam) :
    rogSet ℐ SAM ≤ 1 / 2 :=
  (rogSet_le_iff SAM (by norm_num)).mpr fun I hI ↦ by
    rcases hℐ I hI with ⟨_, _, h⟩
    exact rog_SAM_le_one_half_of_isShapeUniform h

/-- **Theorem 5.5**: Over any family $\mathcal{I}$ of shape-uniform scheduling instances sharing an
underlying base density $g$, $\mathrm{SAM}$ dominates $\mathrm{RND}$
($\mathrm{SAM} \le_{\mathcal{I}} \mathrm{RND}$). -/
theorem algLe_SAM_RND_of_isShapeUniform {n : ℕ} {ℐ : Set (Instance n)} {g : ℝ → ℝ}
    (hℐ : ∀ I ∈ ℐ, ∃ lam : Fin n → ℝ, IsShapeUniform I g lam) : AlgLe ℐ SAM RND :=
  (algLe_RND_iff_rogSet_le_one_half ℐ SAM).mpr <|
    rogSet_SAM_le_one_half_of_isShapeUniform fun I hI ↦ ⟨g, hℐ I hI⟩

/-! ### Part 2: Translations of Identical Processing Time Distributions (Section 5.3) -/

/-- A probability density function $g : \mathbb{R} \to \mathbb{R}$ on $\mathbb{R}_{\ge 0}$ with
total integral $1$ and positive finite expected value $E > 0$. -/
structure IsBaseDensityWithMean (g : ℝ → ℝ) (E : ℝ) : Prop where
  /-- The base expected value `E` is strictly positive. -/
  E_pos : 0 < E
  /-- The base density is pointwise nonnegative. -/
  nonneg : ∀ x, 0 ≤ g x
  /-- The base density vanishes on `(-∞, 0)`. -/
  neg : ∀ x < 0, g x = 0
  /-- The base density is integrable on `ℝ`. -/
  integrable : Integrable g volume
  /-- The base density integrates to `1` over `(0, ∞)`. -/
  integral_one : ∫ x in Set.Ioi (0 : ℝ), g x = 1
  /-- The first-moment integrand `x ↦ x * g x` is integrable on `ℝ`. -/
  mean_integrable : Integrable (fun x ↦ x * g x) volume
  /-- The base density has expected value `E`. -/
  mean_eq : ∫ x in Set.Ioi (0 : ℝ), x * g x = E

@[simp, grind =]
theorem isBaseDensityWithMean_iff (g : ℝ → ℝ) (E : ℝ) :
    IsBaseDensityWithMean g E ↔
      0 < E ∧ (∀ x, 0 ≤ g x) ∧ (∀ x < 0, g x = 0) ∧ Integrable g volume ∧
        (∫ x in Set.Ioi (0 : ℝ), g x = 1) ∧ Integrable (fun x ↦ x * g x) volume ∧
        (∫ x in Set.Ioi (0 : ℝ), x * g x = E) :=
  ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

/-- A scheduling instance $I$ has translation-identical processing time distributions for base
density $g$ with expectation $E > 0$ and job parameters $E_j \ge E$ if the marginal distributions
admit densities $f_j(x) = g(x - E_j + E)$ for all jobs $j$. -/
def IsTranslationIdentical {n : ℕ} (I : Instance n) (g : ℝ → ℝ) (E : ℝ)
    (E_ : Fin n → ℝ) : Prop :=
  IsBaseDensityWithMean g E ∧ (∀ j, E ≤ E_ j) ∧ HasDensity I (fun j x ↦ g (x - E_ j + E))

theorem isTranslationIdentical_def {n : ℕ} (I : Instance n) (g : ℝ → ℝ) (E : ℝ)
    (E_ : Fin n → ℝ) :
    IsTranslationIdentical I g E E_ =
      (IsBaseDensityWithMean g E ∧ (∀ j, E ≤ E_ j) ∧
        HasDensity I (fun j x ↦ g (x - E_ j + E))) := by
  rfl

@[simp, grind =]
theorem isTranslationIdentical_iff {n : ℕ} (I : Instance n) (g : ℝ → ℝ) (E : ℝ)
    (E_ : Fin n → ℝ) :
    IsTranslationIdentical I g E E_ ↔
      IsBaseDensityWithMean g E ∧ (∀ j, E ≤ E_ j) ∧
        HasDensity I (fun j x ↦ g (x - E_ j + E)) := by
  rfl

/-- For any translation-identical instance $I$ with shift parameters $E_j \ge E$, the expected
processing time of job $j$ is $\mathbb{E}[P_j] = E_j$. -/
theorem expectedProcTime_eq_of_isTranslationIdentical {n : ℕ} {I : Instance n} {g : ℝ → ℝ}
    {E : ℝ} {E_ : Fin n → ℝ} (h : IsTranslationIdentical I g E E_) (j : Fin n) :
    I.expectedProcTime j = E_ j := by
  rcases h with ⟨hg, _, hf⟩
  rw [hf.expectedProcTime_eq_integral j]
  have hrew : (fun x : ℝ ↦ x * g (x - E_ j + E)) =
      fun x : ℝ ↦ ((x - (E_ j - E)) * g (x - (E_ j - E))) +
        (E_ j - E) * g (x - (E_ j - E)) := by
    ext x
    have hsub : x - (E_ j - E) = x - E_ j + E := by ring
    rw [hsub]; ring
  have hint1 : Integrable (fun x : ℝ ↦ (x - (E_ j - E)) * g (x - (E_ j - E))) volume :=
    hg.mean_integrable.comp_sub_right (E_ j - E)
  have hint2 : Integrable (fun x : ℝ ↦ (E_ j - E) * g (x - (E_ j - E))) volume :=
    (hg.integrable.comp_sub_right (E_ j - E)).const_mul (E_ j - E)
  rw [hrew, MeasureTheory.integral_add hint1 hint2,
    MeasureTheory.integral_sub_right_eq_self (fun u ↦ u * g u) (E_ j - E),
    MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub_right_eq_self g (E_ j - E),
    ← setIntegral_Ioi_zero_eq_full (fun u hu ↦ by simp [hg.neg u hu]), hg.mean_eq,
    ← setIntegral_Ioi_zero_eq_full hg.neg, hg.integral_one]
  ring

private theorem setIntegral_Iic_translate (g : ℝ → ℝ) (c b : ℝ) :
    (∫ x in Set.Iic b, g (x - c)) = ∫ v in Set.Iic (b - c), g v := by
  rw [← MeasureTheory.integral_indicator measurableSet_Iic,
    ← MeasureTheory.integral_indicator measurableSet_Iic]
  have hrew : (Set.Iic b).indicator (fun x ↦ g (x - c)) =
      fun x ↦ (Set.Iic (b - c)).indicator g (x - c) := by
    ext x
    by_cases hx : x ≤ b
    · have h1 : x ∈ Set.Iic b := hx
      have h2 : x - c ∈ Set.Iic (b - c) := sub_le_sub_right hx c
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : x ∉ Set.Iic b := hx
      have h2 : x - c ∉ Set.Iic (b - c) := fun h ↦ hx (by linarith [Set.mem_Iic.mp h])
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  rw [hrew, MeasureTheory.integral_sub_right_eq_self (fun v ↦ (Set.Iic (b - c)).indicator g v) c]

/-- Full-line translated integral representation of $\mathbb{P}[\mathrm{SAM} : j \to k]$ on a
translation-identical instance for distinct jobs $j \neq k$ with $w_j = w_k$. -/
theorem probOrder_SAM_eq_of_isTranslationIdentical {n : ℕ} {I : Instance n} {g : ℝ → ℝ}
    {E : ℝ} {E_ : Fin n → ℝ} (h : IsTranslationIdentical I g E E_) {j k : Fin n} (hjk : j ≠ k)
    (hw : I.w j = I.w k) :
    SAM.probOrder I j k = ∫ u : ℝ,
      g u * ∫ v in Set.Iic (u + (E_ k - E_ j)), g v := by
  rcases h with ⟨_, _, hf⟩
  rw [probOrder_SAM_eq_full_Iic hf hjk, hw, div_self (I.w_pos k).ne']
  have hrew : (fun y : ℝ ↦ g (y - E_ k + E) *
        ∫ x in Set.Iic (1 * y), g (x - E_ j + E)) =
      fun y : ℝ ↦ g (y - (E_ k - E)) *
        ∫ v in Set.Iic ((y - (E_ k - E)) + (E_ k - E_ j)), g v := by
    ext y
    have hsub_k : y - E_ k + E = y - (E_ k - E) := by ring
    have hsub_j : (fun x ↦ g (x - E_ j + E)) = fun x ↦ g (x - (E_ j - E)) := by
      ext x; congr 1; ring
    rw [one_mul, hsub_k, hsub_j, setIntegral_Iic_translate]
    have hbound : y - (E_ j - E) = (y - (E_ k - E)) + (E_ k - E_ j) := by ring
    rw [hbound]
  rw [hrew, MeasureTheory.integral_sub_right_eq_self
    (fun u ↦ g u * ∫ v in Set.Iic (u + (E_ k - E_ j)), g v) (E_ k - E)]

/-- Full-line translated integral representation of $\mathbb{P}[\mathrm{SAM} : k \to j]$ on a
translation-identical instance for distinct jobs $j \neq k$ with $w_j = w_k$. -/
theorem probOrder_SAM_rev_eq_of_isTranslationIdentical {n : ℕ} {I : Instance n} {g : ℝ → ℝ}
    {E : ℝ} {E_ : Fin n → ℝ} (h : IsTranslationIdentical I g E E_) {j k : Fin n} (hjk : j ≠ k)
    (hw : I.w j = I.w k) :
    SAM.probOrder I k j = ∫ u : ℝ,
      g u * ∫ v in Set.Iic (u - (E_ k - E_ j)), g v := by
  rw [probOrder_SAM_eq_of_isTranslationIdentical h hjk.symm hw.symm]
  have hsub : ∀ u : ℝ, u + (E_ j - E_ k) = u - (E_ k - E_ j) := fun u ↦ by ring
  simp_rw [hsub]

/-- Difference formula for $\mathbb{P}[\mathrm{SAM} : j \to k] - \mathbb{P}[\mathrm{SAM} : k \to j]$
on a translation-identical instance for distinct jobs $j \neq k$ with $w_j = w_k$ and
$E_j \le E_k$:
$\mathbb{P}[\mathrm{SAM} : j \to k] - \mathbb{P}[\mathrm{SAM} : k \to j] =
\int_0^\infty g(y) \int_{y - a}^{y + a} g(x) \, dx \, dy$ with $a = E_k - E_j \ge 0$. -/
theorem probOrder_SAM_sub_probOrder_SAM_of_isTranslationIdentical {n : ℕ} {I : Instance n}
    {g : ℝ → ℝ} {E : ℝ} {E_ : Fin n → ℝ} (h : IsTranslationIdentical I g E E_) {j k : Fin n}
    (hjk : j ≠ k) (hw : I.w j = I.w k) (hE : E_ j ≤ E_ k) :
    SAM.probOrder I j k - SAM.probOrder I k j =
      ∫ u in Set.Ioi (0 : ℝ), g u *
        ∫ v in Set.Ioc (u - (E_ k - E_ j)) (u + (E_ k - E_ j)), g v := by
  rw [probOrder_SAM_eq_of_isTranslationIdentical h hjk hw,
    probOrder_SAM_rev_eq_of_isTranslationIdentical h hjk hw,
    integral_mul_setIntegral_Iic_sub h.1.nonneg h.1.nonneg h.1.neg h.1.integrable h.1.integrable
      (fun _ _ hxy ↦ sub_le_sub_right hxy _)
      (fun _ _ hxy ↦ add_le_add_left hxy _)
      (fun u _ ↦ by linarith),
    ← setIntegral_Ioi_zero_eq_full (fun u hu ↦ by simp [h.1.neg u hu])]

/-- On a translation-identical instance $I$ with $w_j = w_k$, if
$\mathbb{E}[P_j] \le \mathbb{E}[P_k]$, then
$\mathbb{P}[\mathrm{SAM} : k \to j] \le \mathbb{P}[\mathrm{SAM} : j \to k]$. -/
theorem probOrder_SAM_ge_of_isTranslationIdentical {n : ℕ} {I : Instance n} {g : ℝ → ℝ}
    {E : ℝ} {E_ : Fin n → ℝ} (h : IsTranslationIdentical I g E E_) {j k : Fin n}
    (hw : I.w j = I.w k) (hE : I.expectedProcTime j ≤ I.expectedProcTime k) :
    SAM.probOrder I k j ≤ SAM.probOrder I j k := by
  by_cases hjk : j = k
  · subst hjk; exact le_rfl
  · rw [expectedProcTime_eq_of_isTranslationIdentical h j,
      expectedProcTime_eq_of_isTranslationIdentical h k] at hE
    rw [← sub_nonneg, probOrder_SAM_sub_probOrder_SAM_of_isTranslationIdentical h hjk hw hE]
    exact MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun u _ ↦ mul_nonneg (h.1.nonneg u)
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun v _ ↦ h.1.nonneg v)

/-- On a translation-identical instance $I$ with $w_j = w_k$, for distinct jobs $j \neq k$ with
$\mathbb{E}[P_j] \le \mathbb{E}[P_k]$, $\mathbb{P}[\mathrm{SAM} : j \to k] \ge 1/2$. -/
theorem one_half_le_probOrder_SAM_of_isTranslationIdentical {n : ℕ} {I : Instance n}
    {g : ℝ → ℝ} {E : ℝ} {E_ : Fin n → ℝ} (h : IsTranslationIdentical I g E E_) {j k : Fin n}
    (hjk : j ≠ k) (hw : I.w j = I.w k)
    (hE : I.expectedProcTime j ≤ I.expectedProcTime k) :
    1 / 2 ≤ SAM.probOrder I j k := by
  have hsum := SAM.probOrder_add_probOrder_eq_one I hjk
  have hle := probOrder_SAM_ge_of_isTranslationIdentical h hw hE
  linarith

/-- On any translation-identical instance $I$ with uniform weights $w_j = 1$, the relative
optimality gap of $\mathrm{SAM}$ is at most $1/2$. -/
theorem rog_SAM_le_one_half_of_isTranslationIdentical {n : ℕ} {I : Instance n} {g : ℝ → ℝ}
    {E : ℝ} {E_ : Fin n → ℝ} (hw : ∀ j, I.w j = 1) (h : IsTranslationIdentical I g E E_) :
    rog I SAM ≤ 1 / 2 := by
  refine rog_le_one_half_of_probOrder_le_probOrder I SAM fun j k hlt ↦ ?_
  have hw_jk : I.w j = I.w k := by rw [hw j, hw k]
  have hmul := (div_lt_div_iff₀ (I.expectedProcTime_pos k) (I.expectedProcTime_pos j)).mp hlt
  rw [hw j, hw k, one_mul, one_mul] at hmul
  exact probOrder_SAM_ge_of_isTranslationIdentical h hw_jk hmul.le

/-- Over any family $\mathcal{I}$ of uniform-weight translation-identical scheduling instances,
the worst-case relative optimality gap of $\mathrm{SAM}$ is at most $1/2$. -/
theorem rogSet_SAM_le_one_half_of_isTranslationIdentical {n : ℕ} {ℐ : Set (Instance n)}
    (hℐ : ∀ I ∈ ℐ, (∀ j, I.w j = 1) ∧
      ∃ (g : ℝ → ℝ) (E : ℝ) (E_ : Fin n → ℝ), IsTranslationIdentical I g E E_) :
    rogSet ℐ SAM ≤ 1 / 2 :=
  (rogSet_le_iff SAM (by norm_num)).mpr fun I hI ↦ by
    rcases hℐ I hI with ⟨hw, _, _, _, h⟩
    exact rog_SAM_le_one_half_of_isTranslationIdentical hw h

/-- **Theorem 5.7**: Over any family $\mathcal{I}$ of scheduling instances with uniform weights
$w_j = 1$ and translation-identical processing time distributions for a base density $g$,
$\mathrm{SAM}$ dominates $\mathrm{RND}$ ($\mathrm{SAM} \le_{\mathcal{I}} \mathrm{RND}$). -/
theorem algLe_SAM_RND_of_isTranslationIdentical {n : ℕ} {ℐ : Set (Instance n)} {g : ℝ → ℝ}
    {E : ℝ} (hℐ : ∀ I ∈ ℐ, (∀ j, I.w j = 1) ∧
      ∃ E_ : Fin n → ℝ, IsTranslationIdentical I g E E_) : AlgLe ℐ SAM RND :=
  (algLe_RND_iff_rogSet_le_one_half ℐ SAM).mpr <|
    rogSet_SAM_le_one_half_of_isTranslationIdentical fun I hI ↦
      ⟨(hℐ I hI).1, g, E, (hℐ I hI).2⟩

/-! ### Part 3: Weighted Translation-Identical Counterexample (Example 5.8) -/

/-- Genuine two-job weighted translation-identical counterexample `weightedTransInstance`
(Example 5.8): weights $w_0 = 1, w_1 = 2$, processing time $P_0 \in \{1, M^2\}$ with weights
$(1 - 1/M, 1/M)$, and $P_1 = P_0 + (1 + \varepsilon)$ translated by $1 + \varepsilon$. -/
noncomputable def weightedTransInstance (M ε : ℝ) (hM : 1 < M) (hε : 0 < ε) : Instance 2 where
  w := ![1, 2]
  P j := if (j : ℕ) = 0 then twoPointMeasure (1 / M) 1 (M ^ 2)
    else twoPointMeasure (1 / M) (2 + ε) (M ^ 2 + 1 + ε)
  w_pos j := by fin_cases j <;> norm_num
  isProb j := by
    fin_cases j
    · exact isProbabilityMeasure_twoPointMeasure (by positivity)
        ((div_le_one (by linarith)).mpr hM.le) 1 (M ^ 2)
    · exact isProbabilityMeasure_twoPointMeasure (by positivity)
        ((div_le_one (by linarith)).mpr hM.le) (2 + ε) (M ^ 2 + 1 + ε)
  P_nonneg j := by
    fin_cases j
    · change twoPointMeasure (1 / M) 1 (M ^ 2) (Set.Iio (0 : ℝ)) = 0
      rw [twoPointMeasure_apply, Measure.dirac_apply' _ measurableSet_Iio,
        Measure.dirac_apply' _ measurableSet_Iio]
      have h1 : (1 : ℝ) ∉ Set.Iio (0 : ℝ) := not_lt.mpr zero_le_one
      have h2 : M ^ 2 ∉ Set.Iio (0 : ℝ) := not_lt.mpr (sq_nonneg M)
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero, mul_zero, add_zero]
    · change twoPointMeasure (1 / M) (2 + ε) (M ^ 2 + 1 + ε) (Set.Iio (0 : ℝ)) = 0
      rw [twoPointMeasure_apply, Measure.dirac_apply' _ measurableSet_Iio,
        Measure.dirac_apply' _ measurableSet_Iio]
      have h1 : 2 + ε ∉ Set.Iio (0 : ℝ) := not_lt.mpr (by linarith)
      have h2 : M ^ 2 + 1 + ε ∉ Set.Iio (0 : ℝ) := not_lt.mpr (by positivity)
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero, mul_zero, add_zero]
  mean_integrable j := by
    fin_cases j <;> exact integrable_twoPointMeasure _ _ _ id
  mean_pos j := by
    fin_cases j
    · change 0 < ∫ x : ℝ, x ∂twoPointMeasure (1 / M) 1 (M ^ 2)
      rw [integral_twoPointMeasure (by positivity) ((div_le_one (by linarith)).mpr hM.le)]
      have hval : (1 - 1 / M) * 1 + 1 / M * M ^ 2 = M + 1 - 1 / M := by
        have hM0 : M ≠ 0 := by linarith
        field_simp; ring
      rw [hval]
      have hinv : 1 / M < 1 := (div_lt_one (by linarith)).mpr hM
      linarith
    · change 0 < ∫ x : ℝ, x ∂twoPointMeasure (1 / M) (2 + ε) (M ^ 2 + 1 + ε)
      rw [integral_twoPointMeasure (by positivity) ((div_le_one (by linarith)).mpr hM.le)]
      have hval : (1 - 1 / M) * (2 + ε) + 1 / M * (M ^ 2 + 1 + ε) = M + 2 + ε - 1 / M := by
        have hM0 : M ≠ 0 := by linarith
        field_simp; ring
      rw [hval]
      have hinv : 1 / M < 1 := (div_lt_one (by linarith)).mpr hM
      linarith

@[simp]
theorem weightedTransInstance_w_zero (M ε : ℝ) (hM : 1 < M) (hε : 0 < ε) :
    (weightedTransInstance M ε hM hε).w 0 = 1 := by
  rfl

@[simp]
theorem weightedTransInstance_w_one (M ε : ℝ) (hM : 1 < M) (hε : 0 < ε) :
    (weightedTransInstance M ε hM hε).w 1 = 2 := by
  rfl

/-- In `weightedTransInstance`, $P_1$ is the pushforward of $P_0$ under translation by
$1 + \varepsilon$. -/
theorem weightedTransInstance_P_one_eq_map (M ε : ℝ) (hM : 1 < M) (hε : 0 < ε) :
    (weightedTransInstance M ε hM hε).P 1 =
      ((weightedTransInstance M ε hM hε).P 0).map (fun x : ℝ ↦ x + (1 + ε)) := by
  refine Measure.ext fun s hs ↦ ?_
  change twoPointMeasure (1 / M) (2 + ε) (M ^ 2 + 1 + ε) s =
    (twoPointMeasure (1 / M) 1 (M ^ 2)).map (fun x : ℝ ↦ x + (1 + ε)) s
  have hmeas : Measurable (fun x : ℝ ↦ x + (1 + ε)) := measurable_id.add_const (1 + ε)
  rw [Measure.map_apply hmeas hs,
    twoPointMeasure_apply, twoPointMeasure_apply,
    Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ (hmeas hs),
    Measure.dirac_apply' _ (hmeas hs)]
  have h1 : ((1 : ℝ) ∈ (fun x : ℝ ↦ x + (1 + ε)) ⁻¹' s) ↔ (2 + ε ∈ s) := by
    simp only [Set.mem_preimage]; rw [show (1 : ℝ) + (1 + ε) = 2 + ε by ring]
  have h2 : (M ^ 2 ∈ (fun x : ℝ ↦ x + (1 + ε)) ⁻¹' s) ↔ (M ^ 2 + 1 + ε ∈ s) := by
    simp only [Set.mem_preimage]; rw [show M ^ 2 + (1 + ε) = M ^ 2 + 1 + ε by ring]
  by_cases hs1 : 2 + ε ∈ s <;> by_cases hs2 : M ^ 2 + 1 + ε ∈ s
  · rw [Set.indicator_of_mem hs1, Set.indicator_of_mem hs2,
      Set.indicator_of_mem (h1.mpr hs1), Set.indicator_of_mem (h2.mpr hs2), Pi.one_apply,
      Pi.one_apply, Pi.one_apply, Pi.one_apply]
  · rw [Set.indicator_of_mem hs1, Set.indicator_of_notMem hs2,
      Set.indicator_of_mem (h1.mpr hs1), Set.indicator_of_notMem (mt h2.mp hs2), Pi.one_apply,
      Pi.one_apply]
  · rw [Set.indicator_of_notMem hs1, Set.indicator_of_mem hs2,
      Set.indicator_of_notMem (mt h1.mp hs1), Set.indicator_of_mem (h2.mpr hs2), Pi.one_apply,
      Pi.one_apply]
  · rw [Set.indicator_of_notMem hs1, Set.indicator_of_notMem hs2,
      Set.indicator_of_notMem (mt h1.mp hs1), Set.indicator_of_notMem (mt h2.mp hs2)]

/-- Exact expected processing time $\mathbb{E}[P_0] = M + 1 - 1/M$ in Example 5.8. -/
theorem expectedProcTime_weightedTransInstance_zero {M ε : ℝ} (hM : 1 < M) (hε : 0 < ε) :
    (weightedTransInstance M ε hM hε).expectedProcTime 0 = M + 1 - 1 / M := by
  rw [Instance.expectedProcTime_apply]
  change ∫ x : ℝ, x ∂twoPointMeasure (1 / M) 1 (M ^ 2) = _
  rw [integral_twoPointMeasure (by positivity) ((div_le_one (by linarith)).mpr hM.le)]
  have hM0 : M ≠ 0 := by linarith
  field_simp; ring

/-- Exact expected processing time $\mathbb{E}[P_1] = M + 2 + \varepsilon - 1/M$ in
Example 5.8. -/
theorem expectedProcTime_weightedTransInstance_one {M ε : ℝ} (hM : 1 < M) (hε : 0 < ε) :
    (weightedTransInstance M ε hM hε).expectedProcTime 1 = M + 2 + ε - 1 / M := by
  rw [Instance.expectedProcTime_apply]
  change ∫ x : ℝ, x ∂twoPointMeasure (1 / M) (2 + ε) (M ^ 2 + 1 + ε) = _
  rw [integral_twoPointMeasure (by positivity) ((div_le_one (by linarith)).mpr hM.le)]
  have hM0 : M ≠ 0 := by linarith
  field_simp; ring

/-- Exact translation identity $\mathbb{E}[P_1] = \mathbb{E}[P_0] + 1 + \varepsilon$ in
Example 5.8. -/
theorem expectedProcTime_weightedTransInstance_one_sub_zero {M ε : ℝ} (hM : 1 < M) (hε : 0 < ε) :
    (weightedTransInstance M ε hM hε).expectedProcTime 1 =
      (weightedTransInstance M ε hM hε).expectedProcTime 0 + 1 + ε := by
  rw [expectedProcTime_weightedTransInstance_zero, expectedProcTime_weightedTransInstance_one]
  ring

private lemma perm_fin2_cases (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Fin.revPerm := by
  by_cases h : σ 0 = 0
  · left
    ext i
    fin_cases i
    · exact congrArg Fin.val h
    · have hne := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
      rw [h] at hne
      change (σ 1 : ℕ) = 1
      omega
  · right
    ext i
    fin_cases i
    · change (σ 0 : ℕ) = 1
      have : (σ 0 : ℕ) ≠ 0 := fun hz ↦ h (Fin.ext hz)
      omega
    · have h0 : σ 0 = 1 := Fin.ext (by
        have : (σ 0 : ℕ) ≠ 0 := fun hz ↦ h (Fin.ext hz)
        omega)
      have hne := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0)
      rw [h0] at hne
      change (σ 1 : ℕ) = 0
      omega

private theorem scheduleCost_weightedTrans_one {M ε : ℝ} (hM : 1 < M) (hε : 0 < ε) :
    scheduleCost (weightedTransInstance M ε hM hε).w
        (weightedTransInstance M ε hM hε).expectedProcTime 1 =
      5 * M + 7 + 2 * ε - 5 / M := by
  rw [scheduleCost_one, Fin.sum_univ_two]
  simp_rw [Finset.sum_filter, Fin.sum_univ_two]
  simp only [Fin.lt_def, Fin.isValue, Fin.val_zero, Fin.val_one, lt_self_iff_false, Nat.not_lt_zero,
    ↓reduceIte, zero_lt_one, add_zero, zero_add, weightedTransInstance_w_zero,
    weightedTransInstance_w_one, expectedProcTime_weightedTransInstance_zero,
    expectedProcTime_weightedTransInstance_one]
  ring

private theorem scheduleCost_weightedTrans_rev {M ε : ℝ} (hM : 1 < M) (hε : 0 < ε) :
    scheduleCost (weightedTransInstance M ε hM hε).w
        (weightedTransInstance M ε hM hε).expectedProcTime Fin.revPerm =
      4 * M + 7 + 3 * ε - 4 / M := by
  rw [scheduleCost_revPerm, Fin.sum_univ_two]
  simp_rw [Finset.sum_filter, Fin.sum_univ_two]
  simp only [Fin.lt_def, Fin.isValue, Fin.val_zero, Fin.val_one, lt_self_iff_false, Nat.not_lt_zero,
    ↓reduceIte, zero_lt_one, add_zero, zero_add, weightedTransInstance_w_zero,
    weightedTransInstance_w_one, expectedProcTime_weightedTransInstance_zero,
    expectedProcTime_weightedTransInstance_one]
  ring

private theorem weightedTrans_cost_diff_pos {M ε : ℝ} (hε_lt : ε < M - 1 / M) :
    4 * M + 7 + 3 * ε - 4 / M < 5 * M + 7 + 2 * ε - 5 / M := by
  have hdiff : (5 * M + 7 + 2 * ε - 5 / M) - (4 * M + 7 + 3 * ε - 4 / M) = M - 1 / M - ε := by
    ring
  linarith

/-- Exact optimal WSEPT expected cost $L_I = 4M + 7 + 3\varepsilon - 4/M$ in Example 5.8 for
$0 < \varepsilon < M - 1/M$. -/
theorem optCost_weightedTransInstance {M ε : ℝ} (hM : 1 < M) (hε : 0 < ε)
    (hε_lt : ε < M - 1 / M) :
    optCost (weightedTransInstance M ε hM hε) = 4 * M + 7 + 3 * ε - 4 / M := by
  let I := weightedTransInstance M ε hM hε
  rw [← scheduleCost_weightedTrans_rev hM hε, optCost_def]
  refine le_antisymm (wsptCost_le_scheduleCost I.w_pos I.expectedProcTime Fin.revPerm) ?_
  rw [wsptCost_def]
  rcases perm_fin2_cases (wsptPerm I.w I.expectedProcTime) with h1 | h2
  · rw [h1, scheduleCost_weightedTrans_one hM hε, scheduleCost_weightedTrans_rev hM hε]
    exact (weightedTrans_cost_diff_pos hε_lt).le
  · rw [h2]

/-- Exact maximum expected cost $H_I = 5M + 7 + 2\varepsilon - 5/M$ in Example 5.8 for
$0 < \varepsilon < M - 1/M$. -/
theorem maxCost_weightedTransInstance {M ε : ℝ} (hM : 1 < M) (hε : 0 < ε)
    (hε_lt : ε < M - 1 / M) :
    maxCost (weightedTransInstance M ε hM hε) = 5 * M + 7 + 2 * ε - 5 / M := by
  let I := weightedTransInstance M ε hM hε
  rw [← scheduleCost_weightedTrans_one hM hε, maxCost_def]
  refine le_antisymm ?_ (scheduleCost_le_maxScheduleCost I.w_pos I.expectedProcTime 1)
  rw [maxScheduleCost_def]
  rcases perm_fin2_cases (wsptPerm I.w I.expectedProcTime * Fin.revPerm) with h1 | h2
  · rw [h1]
  · rw [h2, scheduleCost_weightedTrans_rev hM hε, scheduleCost_weightedTrans_one hM hε]
    exact (weightedTrans_cost_diff_pos hε_lt).le

/-- In Example 5.8, $L_I < H_I$ whenever $0 < \varepsilon < M - 1/M$. -/
theorem optCost_lt_maxCost_weightedTransInstance {M ε : ℝ} (hM : 1 < M) (hε : 0 < ε)
    (hε_lt : ε < M - 1 / M) :
    optCost (weightedTransInstance M ε hM hε) < maxCost (weightedTransInstance M ε hM hε) := by
  rw [optCost_weightedTransInstance hM hε hε_lt, maxCost_weightedTransInstance hM hε hε_lt]
  exact weightedTrans_cost_diff_pos hε_lt

/-- Exact pairwise ordering probability $\mathbb{P}[\mathrm{SAM} : 0 \to 1] = 1 - 1/M$ in
Example 5.8 for all $M > 1$ and $0 < \varepsilon < M - 1/M$. -/
theorem probOrder_SAM_weightedTransInstance_zero_one {M ε : ℝ} (hM : 1 < M) (hε : 0 < ε)
    (hε_lt : ε < M - 1 / M) :
    SAM.probOrder (weightedTransInstance M ε hM hε) 0 1 = 1 - 1 / M := by
  let I := weightedTransInstance M ε hM hε
  have hprob0 := I.isProb 0
  have hprob1 := I.isProb 1
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [probOrder_SAM_eq_prod_measure_real I h01]
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 / I.w 0 < p.2 / I.w 1 ∨ (p.1 / I.w 0 = p.2 / I.w 1 ∧ (0 : Fin 2) < 1)}
  have hS_eq : S = {p : ℝ × ℝ | p.1 / I.w 0 < p.2 / I.w 1} ∪
      ({p : ℝ × ℝ | p.1 / I.w 0 = p.2 / I.w 1} ∩ {p : ℝ × ℝ | (0 : Fin 2) < 1}) := by
    ext p; simp [S]
  have hS : MeasurableSet S := by
    rw [hS_eq]
    exact (measurableSet_lt (measurable_fst.div_const _) (measurable_snd.div_const _)).union
      ((measurableSet_eq_fun (measurable_fst.div_const _)
        (measurable_snd.div_const _)).inter (by simp))
  have hP0 : I.P 0 = twoPointMeasure (1 / M) 1 (M ^ 2) := rfl
  have hP1 : I.P 1 = twoPointMeasure (1 / M) (2 + ε) (M ^ 2 + 1 + ε) := rfl
  have h1_lt : 1 + ε < M ^ 2 := by
    have hM0 : 0 < M := by linarith
    have hgap : (M ^ 2 - 1) - (M - 1 / M) = (M - 1) ^ 2 * (M + 1) / M := by
      have hMne : M ≠ 0 := hM0.ne'
      field_simp; ring
    have hpos : 0 ≤ (M - 1) ^ 2 * (M + 1) / M := by positivity
    linarith
  have hslice_1 : I.P 1 (Prod.mk (1 : ℝ) ⁻¹' S) = 1 := by
    rw [hP1, twoPointMeasure_apply,
      Measure.dirac_apply' _ (hS.preimage measurable_prodMk_left),
      Measure.dirac_apply' _ (hS.preimage measurable_prodMk_left)]
    have hm1 : 2 + ε ∈ Prod.mk (1 : ℝ) ⁻¹' S := by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, I, weightedTransInstance_w_zero,
        weightedTransInstance_w_one]
      left; linarith
    have hm2 : M ^ 2 + 1 + ε ∈ Prod.mk (1 : ℝ) ⁻¹' S := by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, I, weightedTransInstance_w_zero,
        weightedTransInstance_w_one]
      left; nlinarith
    rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Pi.one_apply, Pi.one_apply, mul_one,
      mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hM.le))
        (by positivity)]
    simp
  have hslice_M2 : I.P 1 (Prod.mk (M ^ 2) ⁻¹' S) = 0 := by
    rw [hP1, twoPointMeasure_apply,
      Measure.dirac_apply' _ (hS.preimage measurable_prodMk_left),
      Measure.dirac_apply' _ (hS.preimage measurable_prodMk_left)]
    have hn1 : 2 + ε ∉ Prod.mk (M ^ 2) ⁻¹' S := by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, I, weightedTransInstance_w_zero,
        weightedTransInstance_w_one]
      rintro (h | ⟨h, _⟩) <;> linarith
    have hn2 : M ^ 2 + 1 + ε ∉ Prod.mk (M ^ 2) ⁻¹' S := by
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, S, I, weightedTransInstance_w_zero,
        weightedTransInstance_w_one]
      rintro (h | ⟨h, _⟩) <;> linarith
    rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2, mul_zero, mul_zero, add_zero]
  rw [measureReal_def, Measure.prod_apply hS, hP0, twoPointMeasure_def,
    lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    lintegral_dirac, lintegral_dirac, hslice_1, hslice_M2, smul_eq_mul, smul_eq_mul,
    mul_one, mul_zero, add_zero,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ((div_le_one (by linarith)).mpr hM.le))]

/-- Exact expected cost of `SAM` in Example 5.8 for $0 < \varepsilon < M - 1/M$. -/
theorem cost_weightedTransInstance_SAM {M ε : ℝ} (hM : 1 < M) (hε : 0 < ε)
    (hε_lt : ε < M - 1 / M) :
    cost (weightedTransInstance M ε hM hε) SAM =
      (1 - 1 / M) * (5 * M + 7 + 2 * ε - 5 / M) +
        (1 / M) * (4 * M + 7 + 3 * ε - 4 / M) := by
  let I := weightedTransInstance M ε hM hε
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hsum := SAM.probOrder_add_probOrder_eq_one I h01
  have hp01 := probOrder_SAM_weightedTransInstance_zero_one hM hε hε_lt
  change SAM.probOrder I 0 1 = 1 - 1 / M at hp01
  have hp10 : SAM.probOrder I 1 0 = 1 / M := by linarith
  rw [cost_eq_diag_add_upperTri, Fin.sum_univ_two]
  simp_rw [Finset.sum_filter, Fin.sum_univ_two]
  simp only [I, Fin.lt_def, Fin.isValue, Fin.val_zero, Fin.val_one, lt_self_iff_false,
    Nat.not_lt_zero, ↓reduceIte, zero_lt_one, add_zero, zero_add, hp01, hp10,
    weightedTransInstance_w_zero, weightedTransInstance_w_one,
    expectedProcTime_weightedTransInstance_zero, expectedProcTime_weightedTransInstance_one]
  ring

/-- Exact relative optimality gap $\mathrm{rog}_I(\mathrm{SAM}) = 1 - 1/M$ in Example 5.8 for all
$M > 1$ and $0 < \varepsilon < M - 1/M$. -/
theorem rog_weightedTransInstance_SAM {M ε : ℝ} (hM : 1 < M) (hε : 0 < ε)
    (hε_lt : ε < M - 1 / M) :
    rog (weightedTransInstance M ε hM hε) SAM = 1 - 1 / M := by
  let I := weightedTransInstance M ε hM hε
  have hdiff : maxCost I - optCost I = M - 1 / M - ε := by
    rw [maxCost_weightedTransInstance hM hε hε_lt, optCost_weightedTransInstance hM hε hε_lt]
    ring
  have hsub : cost I SAM - optCost I = (1 - 1 / M) * (M - 1 / M - ε) := by
    rw [cost_weightedTransInstance_SAM hM hε hε_lt, optCost_weightedTransInstance hM hε hε_lt]
    ring
  have hpos : M - 1 / M - ε ≠ 0 := by linarith
  rw [rog_def, hsub, hdiff, mul_div_cancel_right₀ _ hpos]

/-- Rational form $\mathrm{rog}_I(\mathrm{SAM}) = (M^2 - M) / M^2$ in Example 5.8. -/
theorem rog_weightedTransInstance_SAM_eq_sub_div_sq {M ε : ℝ} (hM : 1 < M) (hε : 0 < ε)
    (hε_lt : ε < M - 1 / M) :
    rog (weightedTransInstance M ε hM hε) SAM = (M ^ 2 - M) / M ^ 2 := by
  rw [rog_weightedTransInstance_SAM hM hε hε_lt]
  have hM0 : M ≠ 0 := by linarith
  field_simp

/-- For any $M > 2$ and $0 < \varepsilon < M - 1/M$, algorithm $\mathrm{SAM}$ has relative
optimality gap strictly exceeding $1/2$ (and strictly larger expected cost than $\mathrm{RND}$) on
`weightedTransInstance`. -/
theorem one_half_lt_rog_weightedTransInstance_SAM {M ε : ℝ} (hM : 2 < M) (hε : 0 < ε)
    (hε_lt : ε < M - 1 / M) :
    1 / 2 < rog (weightedTransInstance M ε (by linarith) hε) SAM := by
  rw [rog_weightedTransInstance_SAM (by linarith) hε hε_lt]
  have hinv : 1 / M < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hM
  linarith

/-- As $M \to \infty$ (with fixed $\varepsilon = 1/2$, satisfying $\varepsilon < M - 1/M$ for
$M > 2$), $\mathrm{rog}_I(\mathrm{SAM}) \to 1$ in Example 5.8. -/
theorem tendsto_rog_weightedTransInstance_SAM_atTop :
    Tendsto (fun M : ℝ ↦
        if h : 1 < M then rog (weightedTransInstance M (1 / 2) h (by norm_num)) SAM else 0)
      atTop (𝓝 1) := by
  have hinv : Tendsto (fun M : ℝ ↦ M⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun M : ℝ ↦ 1 - M⁻¹) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hinv
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with M hM
  have hM1 : 1 < M := by linarith
  have hlt : (1 / 2 : ℝ) < M - 1 / M := by
    have : 1 / M < 1 / 2 := one_div_lt_one_div_of_lt (by norm_num : (0 : ℝ) < 2) hM
    linarith
  rw [dite_eq_left hM1, rog_weightedTransInstance_SAM hM1 (by norm_num) hlt, one_div]

/-- Disproof of the printed expected cost (`OneSample.tex`, lines 503–505): for $M \ge 3$ and
$0 < \varepsilon < M - 1/M$, the true optimal expected cost $L_I = 4M + 7 + 3\varepsilon - 4/M$
in Example 16 is strictly smaller than the printed value $4M^2$. -/
theorem optCost_weightedTransInstance_lt_four_mul_sq {M ε : ℝ} (hM : 3 ≤ M) (hε : 0 < ε)
    (hε_lt : ε < M - 1 / M) :
    optCost (weightedTransInstance M ε (by linarith) hε) < 4 * M ^ 2 := by
  rw [optCost_weightedTransInstance (by linarith) hε hε_lt]
  have h1 : 0 < 1 / M := by positivity
  have h4 : 0 < 4 / M := by positivity
  nlinarith

/-- For $M \ge 3$ and $0 < \varepsilon < M - 1/M$, $L_I \neq 4M^2$ in Example 5.8. -/
theorem optCost_weightedTransInstance_ne_four_mul_sq {M ε : ℝ} (hM : 3 ≤ M) (hε : 0 < ε)
    (hε_lt : ε < M - 1 / M) :
    optCost (weightedTransInstance M ε (by linarith) hε) ≠ 4 * M ^ 2 :=
  (optCost_weightedTransInstance_lt_four_mul_sq hM hε hε_lt).ne

/-- Disproof of the printed expected cost (`OneSample.tex`, lines 503–505): for $M \ge 3$ and
$0 < \varepsilon < M - 1/M$, the true maximal expected cost $H_I = 5M + 7 + 2\varepsilon - 5/M$
in Example 16 is strictly smaller than the printed value $5M^2$. -/
theorem maxCost_weightedTransInstance_lt_five_mul_sq {M ε : ℝ} (hM : 3 ≤ M) (hε : 0 < ε)
    (hε_lt : ε < M - 1 / M) :
    maxCost (weightedTransInstance M ε (by linarith) hε) < 5 * M ^ 2 := by
  rw [maxCost_weightedTransInstance (by linarith) hε hε_lt]
  have h1 : 0 < 1 / M := by positivity
  have h5 : 0 < 5 / M := by positivity
  nlinarith

/-- For $M \ge 3$ and $0 < \varepsilon < M - 1/M$, $H_I \neq 5M^2$ in Example 5.8. -/
theorem maxCost_weightedTransInstance_ne_five_mul_sq {M ε : ℝ} (hM : 3 ≤ M) (hε : 0 < ε)
    (hε_lt : ε < M - 1 / M) :
    maxCost (weightedTransInstance M ε (by linarith) hε) ≠ 5 * M ^ 2 :=
  (maxCost_weightedTransInstance_lt_five_mul_sq hM hε hε_lt).ne

/-- As $\varepsilon \to 0^+$, the optimal expected cost $L_I$ of Example 5.8 converges to
$4M + 7 - 4/M$ (distinct from $4M^2$ for all $M \ge 3$). -/
theorem tendsto_optCost_weightedTransInstance_nhdsWithin_zero {M : ℝ} (hM : 1 < M) :
    Tendsto (fun ε : ℝ ↦
        if h : 0 < ε then optCost (weightedTransInstance M ε hM h) else 0)
      (𝓝[>] 0) (𝓝 (4 * M + 7 - 4 / M)) := by
  have hcont : Continuous (fun ε : ℝ ↦ 4 * M + 7 + 3 * ε - 4 / M) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ ↦ 4 * M + 7 + 3 * ε - 4 / M)
      (𝓝[>] 0) (𝓝 (4 * M + 7 - 4 / M)) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hgap : 0 < M - 1 / M := by
    have : 1 / M < 1 := (div_lt_one (by linarith)).mpr hM
    linarith
  filter_upwards [Ioo_mem_nhdsGT hgap] with ε ⟨hε0, hε_lt⟩
  rw [dite_eq_left hε0, optCost_weightedTransInstance hM hε0 hε_lt]

/-- As $\varepsilon \to 0^+$, the maximal expected cost $H_I$ of Example 5.8 converges to
$5M + 7 - 5/M$ (distinct from $5M^2$ for all $M \ge 3$). -/
theorem tendsto_maxCost_weightedTransInstance_nhdsWithin_zero {M : ℝ} (hM : 1 < M) :
    Tendsto (fun ε : ℝ ↦
        if h : 0 < ε then maxCost (weightedTransInstance M ε hM h) else 0)
      (𝓝[>] 0) (𝓝 (5 * M + 7 - 5 / M)) := by
  have hcont : Continuous (fun ε : ℝ ↦ 5 * M + 7 + 2 * ε - 5 / M) := by fun_prop
  have hlim : Tendsto (fun ε : ℝ ↦ 5 * M + 7 + 2 * ε - 5 / M)
      (𝓝[>] 0) (𝓝 (5 * M + 7 - 5 / M)) := by
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hgap : 0 < M - 1 / M := by
    have : 1 / M < 1 := (div_lt_one (by linarith)).mpr hM
    linarith
  filter_upwards [Ioo_mem_nhdsGT hgap] with ε ⟨hε0, hε_lt⟩
  rw [dite_eq_left hε0, maxCost_weightedTransInstance hM hε0 hε_lt]

/-- For $M \ge 2$, the $\varepsilon \to 0^+$ limiting costs $4M + 7 - 4/M$ and $5M + 7 - 5/M$ in
Example 5.8 satisfy $4M + 7 - 4/M < 4M^2$ and $5M + 7 - 5/M < 5M^2$. -/
theorem weightedTransLimit_ne_printed_sq {M : ℝ} (hM : 2 ≤ M) :
    4 * M + 7 - 4 / M < 4 * M ^ 2 ∧ 5 * M + 7 - 5 / M < 5 * M ^ 2 := by
  have h4 : 0 < 4 / M := by positivity
  have h5 : 0 < 5 / M := by positivity
  constructor <;> nlinarith

/-! ### Part 4: Canonical Non-Vacuity Witnesses for Sections 5.2–5.3 -/

/-- `symmetricUnitDensity` (the open-interval uniform density $\frac{1}{2}\mathbf{1}_{(0, 2)}$)
is a unit-mean base density on $\mathbb{R}_{\ge 0}$. -/
theorem isUnitMeanBaseDensity_symmetricUnitDensity :
    IsUnitMeanBaseDensity symmetricUnitDensity := by
  have hf := hasDensity_mkUnitMeanInstance_symmetricUnitDensity (fun _ : Fin 1 ↦ 1)
    (fun _ ↦ zero_lt_one)
  refine ⟨hf.nonneg 0, hf.neg 0, hf.integrable 0, hf.integral_Ioi_eq_one 0,
    hf.mean_integrable 0, ?_⟩
  rw [← hf.expectedProcTime_eq_integral_Ioi 0, expectedProcTime_mkUnitMeanInstance]

/-- `symmetricUnitDensity` is a base density with expected value $E = 1$. -/
theorem isBaseDensityWithMean_symmetricUnitDensity :
    IsBaseDensityWithMean symmetricUnitDensity 1 :=
  { isUnitMeanBaseDensity_symmetricUnitDensity with
    E_pos := zero_lt_one
    mean_eq := isUnitMeanBaseDensity_symmetricUnitDensity.mean_one }

/-- Concrete two-job scaled uniform instance with distinct scale parameters $\lambda = (2, 1)$
backed by `TauCeti.Probability.uniformMeasure 0 1` and `TauCeti.Probability.uniformMeasure 0 2`. -/
noncomputable def scaledUniformWitnessInstance : Instance 2 where
  w := ![1, 1]
  P j := if (j : ℕ) = 0 then TauCeti.Probability.uniformMeasure 0 1
    else TauCeti.Probability.uniformMeasure 0 2
  w_pos j := by fin_cases j <;> norm_num
  isProb j := by
    fin_cases j
    · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 1)
    · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 2)
  P_nonneg j := by
    fin_cases j
    · change TauCeti.Probability.uniformMeasure 0 1 (Set.Iio (0 : ℝ)) = 0
      rw [TauCeti.Probability.uniformMeasure_apply]
      have hdisj : Set.Iio (0 : ℝ) ∩ Set.Ioc (0 : ℝ) 1 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_empty_iff_false,
          iff_false]; rintro ⟨h1, h2, _⟩; linarith
      rw [hdisj, measure_empty, mul_zero]
    · change TauCeti.Probability.uniformMeasure 0 2 (Set.Iio (0 : ℝ)) = 0
      rw [TauCeti.Probability.uniformMeasure_apply]
      have hdisj : Set.Iio (0 : ℝ) ∩ Set.Ioc (0 : ℝ) 2 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_empty_iff_false,
          iff_false]; rintro ⟨h1, h2, _⟩; linarith
      rw [hdisj, measure_empty, mul_zero]
  mean_integrable j := by
    fin_cases j <;>
      exact TauCeti.Probability.integrable_uniformMeasure continuous_id.integrableOn_Ioc
  mean_pos j := by
    fin_cases j
    · change 0 < ∫ x : ℝ, x ∂TauCeti.Probability.uniformMeasure 0 1
      rw [TauCeti.Probability.integral_id_uniformMeasure (by norm_num : (0 : ℝ) < 1)]; norm_num
    · change 0 < ∫ x : ℝ, x ∂TauCeti.Probability.uniformMeasure 0 2
      rw [TauCeti.Probability.integral_id_uniformMeasure (by norm_num : (0 : ℝ) < 2)]; norm_num

/-- `scaledUniformWitnessInstance` satisfies `IsShapeUniform` with distinct scale parameters
$\lambda = (2, 1)$. -/
theorem isShapeUniform_scaledUniformWitnessInstance :
    IsShapeUniform scaledUniformWitnessInstance symmetricUnitDensity ![2, 1] := by
  refine ⟨isUnitMeanBaseDensity_symmetricUnitDensity, fun j ↦ by fin_cases j <;> norm_num, ?_⟩
  have hu := isUnitMeanBaseDensity_symmetricUnitDensity
  refine ⟨fun j x ↦ mul_nonneg (by fin_cases j <;> norm_num) (hu.nonneg _),
    fun j x hx ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · have hmul : ![2, 1] j * x < 0 := mul_neg_of_pos_of_neg (by fin_cases j <;> norm_num) hx
    rw [hu.neg _ hmul, mul_zero]
  · refine ((hu.integrable.comp_mul_left'
        (by fin_cases j <;> norm_num)).const_mul _).aemeasurable
  · fin_cases j
    · change TauCeti.Probability.uniformMeasure 0 1 = volume.withDensity fun x ↦
          ENNReal.ofReal (2 * symmetricUnitDensity (2 * x))
      rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
      refine withDensity_congr_ae ?_
      have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
        rw [ae_iff]
        have hset : {x : ℝ | ¬x ≠ 1} = ({1} : Set ℝ) := by ext x; simp
        rw [hset, Real.volume_singleton]
      filter_upwards [hne] with x hx
      rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal, symmetricUnitDensity_def]
      by_cases h1 : x ∈ Set.Ioo (0 : ℝ) 1
      · have h2 : x ∈ Set.Ioc (0 : ℝ) 1 := ⟨h1.1, h1.2.le⟩
        have h2x : 2 * x ∈ Set.Ioo (0 : ℝ) 2 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
        rw [TauCeti.Probability.uniformPDFReal_of_mem h2, Set.indicator_of_mem h2x]; norm_num
      · have h2 : x ∉ Set.Ioc (0 : ℝ) 1 := fun h ↦ h1 ⟨h.1, lt_of_le_of_ne h.2 hx⟩
        have h2x : 2 * x ∉ Set.Ioo (0 : ℝ) 2 := fun h ↦ h1 ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [TauCeti.Probability.uniformPDFReal_of_notMem h2, Set.indicator_of_notMem h2x, mul_zero]
    · change TauCeti.Probability.uniformMeasure 0 2 = volume.withDensity fun x ↦
          ENNReal.ofReal (1 * symmetricUnitDensity (1 * x))
      rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
      refine withDensity_congr_ae ?_
      have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 2 := by
        rw [ae_iff]
        have hset : {x : ℝ | ¬x ≠ 2} = ({2} : Set ℝ) := by ext x; simp
        rw [hset, Real.volume_singleton]
      filter_upwards [hne] with x hx
      rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal, symmetricUnitDensity_def]
      by_cases h1 : x ∈ Set.Ioo (0 : ℝ) 2
      · have h2 : x ∈ Set.Ioc (0 : ℝ) 2 := ⟨h1.1, h1.2.le⟩
        have h1x : 1 * x ∈ Set.Ioo (0 : ℝ) 2 := by simpa using h1
        rw [TauCeti.Probability.uniformPDFReal_of_mem h2, Set.indicator_of_mem h1x]; norm_num
      · have h2 : x ∉ Set.Ioc (0 : ℝ) 2 := fun h ↦ h1 ⟨h.1, lt_of_le_of_ne h.2 hx⟩
        have h1x : 1 * x ∉ Set.Ioo (0 : ℝ) 2 := by simpa using h1
        rw [TauCeti.Probability.uniformPDFReal_of_notMem h2, Set.indicator_of_notMem h1x, mul_zero]

/-- `scaledUniformWitnessInstance` is strictly non-degenerate ($L_I < H_I$). -/
theorem optCost_lt_maxCost_scaledUniformWitnessInstance :
    optCost scaledUniformWitnessInstance < maxCost scaledUniformWitnessInstance := by
  have hE : ∀ j : Fin 2, scaledUniformWitnessInstance.expectedProcTime j = 1 / ![2, 1] j :=
    expectedProcTime_eq_inv_of_isShapeUniform isShapeUniform_scaledUniformWitnessInstance
  have hw : ∀ j : Fin 2, scaledUniformWitnessInstance.w j = 1 := fun j ↦ by
    fin_cases j <;> rfl
  have hanti : Antitone (fun j ↦
      scaledUniformWitnessInstance.w j / scaledUniformWitnessInstance.expectedProcTime j) := by
    intro i j hij
    dsimp only
    rw [hE i, hE j, hw i, hw j]
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · norm_num
    · exact absurd hij (by decide)
    · exact le_rfl
  rw [← sub_pos, maxCost_sub_optCost_of_antitone_ratio _ hanti]
  simp_rw [Finset.sum_filter, Fin.sum_univ_two, hE, hw]
  norm_num

/-- Concrete two-job uniform-weight translation-identical witness instance ($w = (1, 1)$,
$E_0 = 1, E_1 = 2$) backed by `TauCeti.Probability.uniformMeasure 0 2` and
`TauCeti.Probability.uniformMeasure 1 3`. -/
noncomputable def translationWitnessInstance : Instance 2 where
  w _ := 1
  P j := if (j : ℕ) = 0 then TauCeti.Probability.uniformMeasure 0 2
    else TauCeti.Probability.uniformMeasure 1 3
  w_pos _ := zero_lt_one
  isProb j := by
    fin_cases j
    · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (0 : ℝ) < 2)
    · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num : (1 : ℝ) < 3)
  P_nonneg j := by
    fin_cases j
    · change TauCeti.Probability.uniformMeasure 0 2 (Set.Iio (0 : ℝ)) = 0
      rw [TauCeti.Probability.uniformMeasure_apply]
      have hdisj : Set.Iio (0 : ℝ) ∩ Set.Ioc (0 : ℝ) 2 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_empty_iff_false,
          iff_false]; rintro ⟨h1, h2, _⟩; linarith
      rw [hdisj, measure_empty, mul_zero]
    · change TauCeti.Probability.uniformMeasure 1 3 (Set.Iio (0 : ℝ)) = 0
      rw [TauCeti.Probability.uniformMeasure_apply]
      have hdisj : Set.Iio (0 : ℝ) ∩ Set.Ioc (1 : ℝ) 3 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_empty_iff_false,
          iff_false]; rintro ⟨h1, h2, _⟩; linarith
      rw [hdisj, measure_empty, mul_zero]
  mean_integrable j := by
    fin_cases j <;>
      exact TauCeti.Probability.integrable_uniformMeasure continuous_id.integrableOn_Ioc
  mean_pos j := by
    fin_cases j
    · change 0 < ∫ x : ℝ, x ∂TauCeti.Probability.uniformMeasure 0 2
      rw [TauCeti.Probability.integral_id_uniformMeasure (by norm_num : (0 : ℝ) < 2)]; norm_num
    · change 0 < ∫ x : ℝ, x ∂TauCeti.Probability.uniformMeasure 1 3
      rw [TauCeti.Probability.integral_id_uniformMeasure (by norm_num : (1 : ℝ) < 3)]; norm_num

/-- `translationWitnessInstance` satisfies `IsTranslationIdentical` with uniform weights
$w_j = 1$ and expected processing times $E_0 = 1, E_1 = 2$. -/
theorem isTranslationIdentical_translationWitnessInstance :
    IsTranslationIdentical translationWitnessInstance symmetricUnitDensity 1 ![1, 2] := by
  have hu := isBaseDensityWithMean_symmetricUnitDensity
  refine ⟨hu, fun j ↦ by fin_cases j <;> norm_num, ?_⟩
  refine ⟨fun _ _ ↦ hu.nonneg _, fun j x hx ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · refine hu.neg _ ?_
    fin_cases j <;> simp <;> linarith
  · have hrew : (fun x : ℝ ↦ symmetricUnitDensity (x - ![1, 2] j + 1)) =
        fun x : ℝ ↦ symmetricUnitDensity (x - (![1, 2] j - 1)) := by
      ext x; congr 1; ring
    rw [hrew]
    exact (hu.integrable.comp_sub_right _).aemeasurable
  · fin_cases j
    · change TauCeti.Probability.uniformMeasure 0 2 = volume.withDensity fun x ↦
          ENNReal.ofReal (symmetricUnitDensity (x - 1 + 1))
      rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
      refine withDensity_congr_ae ?_
      have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 2 := by
        rw [ae_iff]
        have hset : {x : ℝ | ¬x ≠ 2} = ({2} : Set ℝ) := by ext x; simp
        rw [hset, Real.volume_singleton]
      filter_upwards [hne] with x hx
      rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal, symmetricUnitDensity_def]
      have hsub : x - 1 + 1 = x := by ring
      rw [hsub]
      by_cases h1 : x ∈ Set.Ioo (0 : ℝ) 2
      · have h2 : x ∈ Set.Ioc (0 : ℝ) 2 := ⟨h1.1, h1.2.le⟩
        rw [TauCeti.Probability.uniformPDFReal_of_mem h2, Set.indicator_of_mem h1]; norm_num
      · have h2 : x ∉ Set.Ioc (0 : ℝ) 2 := fun h ↦ h1 ⟨h.1, lt_of_le_of_ne h.2 hx⟩
        rw [TauCeti.Probability.uniformPDFReal_of_notMem h2, Set.indicator_of_notMem h1]
    · change TauCeti.Probability.uniformMeasure 1 3 = volume.withDensity fun x ↦
          ENNReal.ofReal (symmetricUnitDensity (x - 2 + 1))
      rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
      refine withDensity_congr_ae ?_
      have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 3 := by
        rw [ae_iff]
        have hset : {x : ℝ | ¬x ≠ 3} = ({3} : Set ℝ) := by ext x; simp
        rw [hset, Real.volume_singleton]
      filter_upwards [hne] with x hx
      rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal, symmetricUnitDensity_def]
      by_cases h1 : x ∈ Set.Ioo (1 : ℝ) 3
      · have h2 : x ∈ Set.Ioc (1 : ℝ) 3 := ⟨h1.1, h1.2.le⟩
        have hsub : x - 2 + 1 ∈ Set.Ioo (0 : ℝ) 2 := ⟨by linarith [h1.1], by linarith [h1.2]⟩
        rw [TauCeti.Probability.uniformPDFReal_of_mem h2, Set.indicator_of_mem hsub]; norm_num
      · have h2 : x ∉ Set.Ioc (1 : ℝ) 3 := fun h ↦ h1 ⟨h.1, lt_of_le_of_ne h.2 hx⟩
        have hsub : x - 2 + 1 ∉ Set.Ioo (0 : ℝ) 2 :=
          fun h ↦ h1 ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [TauCeti.Probability.uniformPDFReal_of_notMem h2, Set.indicator_of_notMem hsub]

/-- `translationWitnessInstance` is strictly non-degenerate ($L_I < H_I$). -/
theorem optCost_lt_maxCost_translationWitnessInstance :
    optCost translationWitnessInstance < maxCost translationWitnessInstance := by
  have hE : ∀ j : Fin 2, translationWitnessInstance.expectedProcTime j = ![1, 2] j :=
    expectedProcTime_eq_of_isTranslationIdentical isTranslationIdentical_translationWitnessInstance
  have hw : ∀ j : Fin 2, translationWitnessInstance.w j = 1 := fun _ ↦ rfl
  have hanti : Antitone (fun j ↦
      translationWitnessInstance.w j / translationWitnessInstance.expectedProcTime j) := by
    intro i j hij
    dsimp only
    rw [hE i, hE j, hw i, hw j]
    fin_cases i <;> fin_cases j
    · exact le_rfl
    · norm_num
    · exact absurd hij (by decide)
    · exact le_rfl
  rw [← sub_pos, maxCost_sub_optCost_of_antitone_ratio _ hanti]
  simp_rw [Finset.sum_filter, Fin.sum_univ_two, hE, hw]
  norm_num

end Papers.arxiv_2308_11461
