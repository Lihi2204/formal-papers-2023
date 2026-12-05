module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohsen Heidari, Wojciech Szpankowski,
   "Agnostic PAC Learning of k-juntas Using L2-Polynomial Regression", arXiv:2303.04859 (v1),
   https://arxiv.org/abs/2303.04859v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BooleanFunction.Junta
public import PaperLib.Analysis.BooleanFunction.SpectralCalculus
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Probability.Process.EmpiricalMeasure

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Core Definitions for Agnostic PAC Learning of k-Juntas via L2-Polynomial Regression

Core binary classification setup, vector-space representation of the 0-1 loss, empirical
distribution wrapper, conditional expectation
MMSE predictor, $k$-junta class on the Boolean cube, stochastic and empirical Boolean Fourier
coefficients, triangular threshold randomization measure, and $(\varepsilon, k)$-approximated
polynomial concept classes for `arXiv:2303.04859v1`.

## Main declarations

- `Papers.arxiv_2303_04859.signPred`: binary $\pm 1$ threshold predictor
  `if 0 ≤ t then 1 else -1`.
- `Papers.arxiv_2303_04859.IsBoolLabel`, `Papers.arxiv_2303_04859.IsBoolFunc`: almost-everywhere
  and pointwise $\{-1, 1\}$-valuedness predicates.
- `Papers.arxiv_2303_04859.zeroOneLoss`, `Papers.arxiv_2303_04859.l2Inner`,
  `Papers.arxiv_2303_04859.l2Norm`, `Papers.arxiv_2303_04859.l1Norm`,
  `Papers.arxiv_2303_04859.eq_error_and_inner_prod`: 0-1 generalization loss, $L^2$ inner product
  and norm, and vector-space identity
  $\mathcal{L}_D(g) = \frac{1}{2}(1 - \langle Y, g\rangle_D) = \frac{1}{4}\|Y - g\|_{2,D}^2$.
- `Papers.arxiv_2303_04859.empiricalMeasurePair`,
  `Papers.arxiv_2303_04859.empiricalZeroOneLoss`,
  `Papers.arxiv_2303_04859.empiricalSqLoss`: empirical distribution on $n$ labeled samples and
  empirical 0-1 and squared losses.
- `Papers.arxiv_2303_04859.mmseFn`, `Papers.arxiv_2303_04859.empiricalMMSE`,
  `Papers.arxiv_2303_04859.IsEmpiricalMMSE`: population conditional expectation predictor
  $z \mapsto \mathbb{E}[Y \mid Z = z]$ and empirical MMSE predictor.
- `Papers.arxiv_2303_04859.kJuntaSet`, `Papers.arxiv_2303_04859.kJuntaOpt`,
  `Papers.arxiv_2303_04859.stochFourierCoeff`, `Papers.arxiv_2303_04859.empFourierCoeff`,
  `Papers.arxiv_2303_04859.stochFourierJunta`, `Papers.arxiv_2303_04859.empFourierJunta`:
  $k$-juntas and stochastic/empirical Boolean Fourier coefficients.
- `Papers.arxiv_2303_04859.triDensity`, `Papers.arxiv_2303_04859.triMeasure`,
  `Papers.arxiv_2303_04859.IsPolyApproxClass`, `Papers.arxiv_2303_04859.polyThresholdSets`:
  triangular density $1 - |t|$ on $[-1, 1]$ and $(\varepsilon, k)$-approximated concept classes.

## Source correspondence

- `analysis.tex:4-25`:
  `zeroOneLoss`, `l2Inner`, `l2Norm`, `l1Norm`, `eq_error_and_inner_prod`,
  `empiricalZeroOneLoss`, `empirical_eq_error_and_inner_prod`.
- `main.tex:150-163, 223`, `FourierOrth.tex:40-47`:
  `kJuntaSet`, `kJuntaOpt`, `stochFourierCoeff`, `empFourierCoeff`.
- `generalhypothesis.tex:20-23, 44-49`:
  `IsPolyApproxClass`, `polyThresholdSets`, `triDensity`, `triMeasure`.

## Formalization notes

None in this module (see `Papers/arxiv_2303_04859/README.md` `## Formalization Notes` and
`## Refuted Key Results` for downstream statement discrepancies).
-/

public section
noncomputable section

namespace Papers.arxiv_2303_04859

open MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Sign Predictor and Binary Label Predicates -/

/-- Binary $\pm 1$ sign threshold predictor mapping $t \ge 0$ to $1$ and $t < 0$ to $-1$. -/
def signPred (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

/-- Definitional expansion of `signPred`. -/
lemma signPred_def (t : ℝ) : signPred t = if 0 ≤ t then 1 else -1 := by rfl

/-- `signPred t = 1` if and only if `0 ≤ t`. -/
@[simp, grind =] lemma signPred_eq_one_iff {t : ℝ} : signPred t = 1 ↔ 0 ≤ t := by
  rw [signPred_def]; split_ifs with h
  · simp [h]
  · refine ⟨fun h1 ↦ by norm_num at h1, fun ht ↦ absurd ht h⟩

/-- `signPred t = -1` if and only if `t < 0`. -/
@[simp, grind =] lemma signPred_eq_neg_one_iff {t : ℝ} : signPred t = -1 ↔ t < 0 := by
  rw [signPred_def]; split_ifs with h
  · refine ⟨fun h1 ↦ by norm_num at h1, fun ht ↦ absurd ht (not_lt.mpr h)⟩
  · exact iff_of_true rfl (not_le.mp h)

/-- For `0 ≤ t`, `signPred t = 1`. -/
@[simp] lemma signPred_of_nonneg {t : ℝ} (ht : 0 ≤ t) : signPred t = 1 :=
  signPred_eq_one_iff.mpr ht

/-- For `t < 0`, `signPred t = -1`. -/
@[simp] lemma signPred_of_neg {t : ℝ} (ht : t < 0) : signPred t = -1 :=
  signPred_eq_neg_one_iff.mpr ht

/-- Every value of `signPred` is `1` or `-1`. -/
lemma signPred_eq_one_or_neg_one (t : ℝ) : signPred t = 1 ∨ signPred t = -1 := by
  rw [signPred_def]; split_ifs <;> simp

/-- `signPred t ^ 2 = 1` for all `t : ℝ`. -/
@[simp] lemma signPred_sq (t : ℝ) : signPred t ^ 2 = 1 := by
  rcases signPred_eq_one_or_neg_one t with h | h <;> rw [h] <;> norm_num

/-- `|signPred t| = 1` for all `t : ℝ`. -/
@[simp] lemma abs_signPred (t : ℝ) : |signPred t| = 1 := by
  rcases signPred_eq_one_or_neg_one t with h | h <;> rw [h] <;> norm_num

/-- Pointwise identity `t * signPred t = |t|`. -/
@[simp] lemma mul_signPred (t : ℝ) : t * signPred t = |t| := by
  rw [signPred_def]; split_ifs with h
  · rw [mul_one, abs_of_nonneg h]
  · rw [mul_neg_one, abs_of_neg (not_le.mp h)]

/-- Measurability of `signPred`. -/
@[fun_prop] lemma measurable_signPred : Measurable signPred := by
  have heq : signPred = fun t : ℝ ↦ if 0 ≤ t then (1 : ℝ) else -1 := funext signPred_def
  rw [heq]
  exact Measurable.ite (measurableSet_le measurable_const measurable_id) measurable_const
    measurable_const

/-- On the Boolean cube, `fun x ↦ signPred (F x)` coincides with `BooleanFunction.boolRound F`. -/
lemma signPred_comp_eq_boolRound {ι : Type*} (F : Ω[ι] → ℝ) :
    (fun x ↦ signPred (F x)) = BooleanFunction.boolRound F := by
  ext x; rw [signPred_def, BooleanFunction.boolRound_def]

/-- Predicate asserting that the label coordinate `p.2` takes values in `{-1, 1}` `D`-a.e. -/
def IsBoolLabel {𝓧 : Type*} [MeasurableSpace 𝓧] (D : Measure (𝓧 × ℝ)) : Prop :=
  ∀ᵐ p ∂D, p.2 = 1 ∨ p.2 = -1

/-- Definitional expansion of `IsBoolLabel`. -/
lemma isBoolLabel_def {𝓧 : Type*} [MeasurableSpace 𝓧] (D : Measure (𝓧 × ℝ)) :
    IsBoolLabel D = (∀ᵐ p ∂D, p.2 = 1 ∨ p.2 = -1) := by rfl

/-- Characterization of `IsBoolLabel`. -/
@[simp, grind =] lemma isBoolLabel_iff {𝓧 : Type*} [MeasurableSpace 𝓧] {D : Measure (𝓧 × ℝ)} :
    IsBoolLabel D ↔ ∀ᵐ p ∂D, p.2 = 1 ∨ p.2 = -1 := by rw [isBoolLabel_def]

/-- Under `IsBoolLabel D`, `(p.2)^2 = 1` `D`-a.e. -/
lemma IsBoolLabel.sq_ae_eq_one {𝓧 : Type*} [MeasurableSpace 𝓧] {D : Measure (𝓧 × ℝ)}
    (hD : IsBoolLabel D) : ∀ᵐ p ∂D, p.2 ^ 2 = 1 := by
  filter_upwards [isBoolLabel_iff.mp hD] with p hp
  rcases hp with h | h <;> rw [h] <;> norm_num

/-- Under `IsBoolLabel D`, `|p.2| = 1` `D`-a.e. -/
lemma IsBoolLabel.abs_ae_eq_one {𝓧 : Type*} [MeasurableSpace 𝓧] {D : Measure (𝓧 × ℝ)}
    (hD : IsBoolLabel D) : ∀ᵐ p ∂D, |p.2| = 1 := by
  filter_upwards [isBoolLabel_iff.mp hD] with p hp
  rcases hp with h | h <;> rw [h] <;> norm_num

/-- Under `IsBoolLabel D` and `[IsFiniteMeasure D]`, `Prod.snd` is `D`-integrable. -/
lemma IsBoolLabel.integrable_snd {𝓧 : Type*} [MeasurableSpace 𝓧] {D : Measure (𝓧 × ℝ)}
    [IsFiniteMeasure D] (hD : IsBoolLabel D) : Integrable (fun p : 𝓧 × ℝ ↦ p.2) D := by
  refine (integrable_const (1 : ℝ)).mono' measurable_snd.aestronglyMeasurable ?_
  filter_upwards [hD.abs_ae_eq_one] with p hp
  rw [Real.norm_eq_abs, hp]

/-- Predicate asserting that `g : 𝓧 → ℝ` takes values in `{-1, 1}` everywhere. -/
def IsBoolFunc {𝓧 : Type*} (g : 𝓧 → ℝ) : Prop := ∀ x, g x = 1 ∨ g x = -1

/-- Definitional expansion of `IsBoolFunc`. -/
lemma isBoolFunc_def {𝓧 : Type*} (g : 𝓧 → ℝ) :
    IsBoolFunc g = (∀ x, g x = 1 ∨ g x = -1) := by rfl

/-- Characterization of `IsBoolFunc`. -/
@[simp, grind =] lemma isBoolFunc_iff {𝓧 : Type*} {g : 𝓧 → ℝ} :
    IsBoolFunc g ↔ ∀ x, g x = 1 ∨ g x = -1 := by rw [isBoolFunc_def]

/-- `fun x ↦ signPred (h x)` satisfies `IsBoolFunc`. -/
lemma isBoolFunc_signPred {𝓧 : Type*} (h : 𝓧 → ℝ) :
    IsBoolFunc (fun x ↦ signPred (h x)) :=
  isBoolFunc_iff.mpr fun x ↦ signPred_eq_one_or_neg_one (h x)

/-- If `IsBoolFunc g`, then `g x ^ 2 = 1` everywhere. -/
lemma IsBoolFunc.sq {𝓧 : Type*} {g : 𝓧 → ℝ} (hg : IsBoolFunc g) (x : 𝓧) :
    g x ^ 2 = 1 := by
  rcases isBoolFunc_iff.mp hg x with h | h <;> rw [h] <;> norm_num

/-- If `IsBoolFunc g`, then `|g x| = 1` everywhere. -/
lemma IsBoolFunc.abs_eq_one {𝓧 : Type*} {g : 𝓧 → ℝ} (hg : IsBoolFunc g) (x : 𝓧) :
    |g x| = 1 := by
  rcases isBoolFunc_iff.mp hg x with h | h <;> rw [h] <;> norm_num

/-- On `Ω[ι]`, `IsBoolFunc` coincides with `BooleanFunction.IsBoolValued`. -/
lemma isBoolFunc_iff_isBoolValued {ι : Type*} {g : Ω[ι] → ℝ} :
    IsBoolFunc g ↔ BooleanFunction.IsBoolValued g := by
  rw [isBoolFunc_iff, BooleanFunction.isBoolValued_iff]

/-! ### 0-1 Loss and Vector Space Representation -/

section VectorSpaceLoss
variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- 0-1 generalization loss $\mathcal{L}_D(g) := \mathbb{P}_D[Y \ne g(X)]$ of a predictor
$g : \mathcal{X} \to \mathbb{R}$ under joint measure $D$ on $\mathcal{X} \times \mathbb{R}$. -/
def zeroOneLoss (D : Measure (𝓧 × ℝ)) (g : 𝓧 → ℝ) : ℝ :=
  D.real {p : 𝓧 × ℝ | p.2 ≠ g p.1}

/-- Definitional expansion of `zeroOneLoss`. -/
lemma zeroOneLoss_def (D : Measure (𝓧 × ℝ)) (g : 𝓧 → ℝ) :
    zeroOneLoss D g = D.real {p : 𝓧 × ℝ | p.2 ≠ g p.1} := by rfl

/-- `zeroOneLoss` is always non-negative. -/
lemma zeroOneLoss_nonneg (D : Measure (𝓧 × ℝ)) (g : 𝓧 → ℝ) : 0 ≤ zeroOneLoss D g := by
  rw [zeroOneLoss_def]; exact measureReal_nonneg

/-- Under `[IsProbabilityMeasure D]`, `zeroOneLoss D g ≤ 1`. -/
lemma zeroOneLoss_le_one (D : Measure (𝓧 × ℝ)) [IsProbabilityMeasure D] (g : 𝓧 → ℝ) :
    zeroOneLoss D g ≤ 1 := by
  rw [zeroOneLoss_def]; exact measureReal_le_one

/-- $L^2(D)$ inner product $\langle h_1, h_2 \rangle_D := \mathbb{E}_D[h_1(X, Y) h_2(X, Y)]$. -/
def l2Inner (D : Measure (𝓧 × ℝ)) (h₁ h₂ : 𝓧 × ℝ → ℝ) : ℝ :=
  ∫ p, h₁ p * h₂ p ∂D

/-- Definitional expansion of `l2Inner`. -/
lemma l2Inner_def (D : Measure (𝓧 × ℝ)) (h₁ h₂ : 𝓧 × ℝ → ℝ) :
    l2Inner D h₁ h₂ = ∫ p, h₁ p * h₂ p ∂D := by rfl

/-- $L^2(D)$ norm $\|h\|_{2, D} := \sqrt{\mathbb{E}_D[h(X, Y)^2]}$. -/
def l2Norm (D : Measure (𝓧 × ℝ)) (h : 𝓧 × ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ p, h p ^ 2 ∂D)

/-- Definitional expansion of `l2Norm`. -/
lemma l2Norm_def (D : Measure (𝓧 × ℝ)) (h : 𝓧 × ℝ → ℝ) :
    l2Norm D h = Real.sqrt (∫ p, h p ^ 2 ∂D) := by rfl

/-- `l2Norm` is non-negative. -/
lemma l2Norm_nonneg (D : Measure (𝓧 × ℝ)) (h : 𝓧 × ℝ → ℝ) : 0 ≤ l2Norm D h := by
  rw [l2Norm_def]; exact Real.sqrt_nonneg _

/-- Squared $L^2(D)$ norm equals $\mathbb{E}_D[h^2]$. -/
lemma l2Norm_sq (D : Measure (𝓧 × ℝ)) (h : 𝓧 × ℝ → ℝ) :
    l2Norm D h ^ 2 = ∫ p, h p ^ 2 ∂D := by
  rw [l2Norm_def]; exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- $L^1(D)$ norm $\|h\|_{1, D} := \mathbb{E}_D[|h(X, Y)|]$. -/
def l1Norm (D : Measure (𝓧 × ℝ)) (h : 𝓧 × ℝ → ℝ) : ℝ :=
  ∫ p, |h p| ∂D

/-- Definitional expansion of `l1Norm`. -/
lemma l1Norm_def (D : Measure (𝓧 × ℝ)) (h : 𝓧 × ℝ → ℝ) :
    l1Norm D h = ∫ p, |h p| ∂D := by rfl

/-- `l1Norm` is non-negative. -/
lemma l1Norm_nonneg (D : Measure (𝓧 × ℝ)) (h : 𝓧 × ℝ → ℝ) : 0 ≤ l1Norm D h := by
  rw [l1Norm_def]; exact integral_nonneg fun _ ↦ abs_nonneg _

/-- Squared prediction error $\mathbb{E}_D[(Y - h(X))^2]$. -/
def sqLoss (D : Measure (𝓧 × ℝ)) (h : 𝓧 → ℝ) : ℝ :=
  ∫ p, (p.2 - h p.1) ^ 2 ∂D

/-- Definitional expansion of `sqLoss`. -/
lemma sqLoss_def (D : Measure (𝓧 × ℝ)) (h : 𝓧 → ℝ) :
    sqLoss D h = ∫ p, (p.2 - h p.1) ^ 2 ∂D := by rfl

/-- `sqLoss` equals `l2Norm D (fun p ↦ p.2 - h p.1) ^ 2`. -/
lemma sqLoss_eq_l2Norm_sq (D : Measure (𝓧 × ℝ)) (h : 𝓧 → ℝ) :
    sqLoss D h = l2Norm D (fun p ↦ p.2 - h p.1) ^ 2 := by
  rw [sqLoss_def, l2Norm_sq]

/-- Measurability of `{p : 𝓧 × ℝ | p.2 ≠ g p.1}` when `g` is measurable. -/
lemma measurableSet_ne_pred {g : 𝓧 → ℝ} (hg : Measurable g) :
    MeasurableSet {p : 𝓧 × ℝ | p.2 ≠ g p.1} :=
  (measurableSet_eq_fun measurable_snd (hg.comp measurable_fst)).compl

/-- Pointwise indicator identity for binary $\{-1, 1\}$ values:
$\mathbf{1}_{a \ne b} = \frac{1}{2}(1 - a b) = \frac{1}{4}(a - b)^2$. -/
lemma bool_ne_indicator_eq {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    (if a ≠ b then (1 : ℝ) else 0) = (1 - a * b) / 2 ∧
      (if a ≠ b then (1 : ℝ) else 0) = (a - b) ^ 2 / 4 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num

/-- Vector space representation of the 0-1 loss:
for any measurable $g : \mathcal{X} \to \{-1, 1\}$ under probability measure $D$ with
$\pm 1$ labels,
$\mathcal{L}_D(g) = \frac{1}{2} - \frac{1}{2}\langle Y, g \rangle_D = \frac{1}{4}\|Y - g\|_{2,D}^2$.
-/
theorem eq_error_and_inner_prod (D : Measure (𝓧 × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoolLabel D) {g : 𝓧 → ℝ} (hg_meas : Measurable g) (hg : IsBoolFunc g) :
    zeroOneLoss D g = 1 / 2 - (1 / 2 : ℝ) * l2Inner D Prod.snd (g ∘ Prod.fst) ∧
      zeroOneLoss D g = (1 / 4 : ℝ) * l2Norm D (fun p ↦ p.2 - g p.1) ^ 2 := by
  have hs_meas : MeasurableSet {p : 𝓧 × ℝ | p.2 ≠ g p.1} := measurableSet_ne_pred hg_meas
  have hloss_int : zeroOneLoss D g =
      ∫ p, ({p : 𝓧 × ℝ | p.2 ≠ g p.1}.indicator (fun _ ↦ (1 : ℝ)) p) ∂D := by
    rw [zeroOneLoss_def, integral_indicator hs_meas, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def]
  have hint_prod : Integrable (fun p : 𝓧 × ℝ ↦ p.2 * g p.1) D := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_snd.mul (hg_meas.comp measurable_fst)).aestronglyMeasurable ?_
    filter_upwards [hD.abs_ae_eq_one] with p hp
    rw [Real.norm_eq_abs, abs_mul, hp, hg.abs_eq_one p.1, mul_one]
  have hint_sq : Integrable (fun p : 𝓧 × ℝ ↦ (p.2 - g p.1) ^ 2) D := by
    refine (integrable_const (4 : ℝ)).mono'
      ((measurable_snd.sub (hg_meas.comp measurable_fst)).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hD.abs_ae_eq_one] with p hp
    rw [Real.norm_eq_abs, abs_sq]
    have htri : |p.2 - g p.1| ≤ 2 := by
      calc |p.2 - g p.1| ≤ |p.2| + |g p.1| := abs_sub _ _
        _ = 1 + 1 := by rw [hp, hg.abs_eq_one p.1]
        _ = 2 := by norm_num
    rw [← sq_abs]
    nlinarith [abs_nonneg (p.2 - g p.1)]
  have hae1 : ({p : 𝓧 × ℝ | p.2 ≠ g p.1}.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[D]
      fun p ↦ (1 - p.2 * g p.1) / 2 := by
    filter_upwards [isBoolLabel_iff.mp hD] with p hp
    have h1 := (bool_ne_indicator_eq hp (isBoolFunc_iff.mp hg p.1)).1
    rw [Set.indicator_apply]
    simpa [Set.mem_ofPred_eq] using h1
  have hae2 : ({p : 𝓧 × ℝ | p.2 ≠ g p.1}.indicator (fun _ ↦ (1 : ℝ))) =ᵐ[D]
      fun p ↦ (p.2 - g p.1) ^ 2 / 4 := by
    filter_upwards [isBoolLabel_iff.mp hD] with p hp
    have h2 := (bool_ne_indicator_eq hp (isBoolFunc_iff.mp hg p.1)).2
    rw [Set.indicator_apply]
    simpa [Set.mem_ofPred_eq] using h2
  constructor
  · rw [hloss_int, integral_congr_ae hae1]
    simp_rw [sub_div]
    rw [integral_sub (integrable_const _) (hint_prod.div_const 2), integral_const,
      probReal_univ, smul_eq_mul, one_mul, integral_div, l2Inner_def]
    change 1 / 2 - (∫ p, p.2 * (g ∘ Prod.fst) p ∂D) / 2 =
      1 / 2 - 1 / 2 * ∫ p, p.2 * (g ∘ Prod.fst) p ∂D
    ring
  · rw [hloss_int, integral_congr_ae hae2, integral_div, l2Norm_sq]
    ring

/-! ### Empirical Measure and Empirical Losses -/

/-- Empirical probability measure $\hat{D}$ on $n$ training pairs $S : \mathrm{Fin}\,n \to
\mathcal{X} \times \mathbb{R}$. -/
def empiricalMeasurePair {n : ℕ} (S : Fin n → 𝓧 × ℝ) : Measure (𝓧 × ℝ) :=
  (TauCeti.Probability.empiricalFiniteMeasure S : Measure (𝓧 × ℝ))

/-- Definitional expansion of `empiricalMeasurePair`. -/
lemma empiricalMeasurePair_def {n : ℕ} (S : Fin n → 𝓧 × ℝ) :
    empiricalMeasurePair S =
      (TauCeti.Probability.empiricalFiniteMeasure S : Measure (𝓧 × ℝ)) := by rfl

/-- `empiricalMeasurePair S` is a probability measure whenever `0 < n`. -/
lemma isProbabilityMeasure_empiricalMeasurePair {n : ℕ}
    (hn : 0 < n) (S : Fin n → 𝓧 × ℝ) :
    IsProbabilityMeasure (empiricalMeasurePair S) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [empiricalMeasurePair_def]
  exact TauCeti.Probability.isProbabilityMeasure_empiricalFiniteMeasure S

/-- If all sample labels lie in `{-1, 1}`, then `empiricalMeasurePair S` satisfies `IsBoolLabel`.
-/
lemma isBoolLabel_empiricalMeasurePair {n : ℕ}
    {S : Fin n → 𝓧 × ℝ} (hS : ∀ i, (S i).2 = 1 ∨ (S i).2 = -1) :
    IsBoolLabel (empiricalMeasurePair S) := by
  have hms : MeasurableSet {p : 𝓧 × ℝ | ¬ (p.2 = 1 ∨ p.2 = -1)} :=
    ((measurableSet_eq_fun measurable_snd measurable_const).union
      (measurableSet_eq_fun measurable_snd measurable_const)).compl
  rw [isBoolLabel_iff, ae_iff, empiricalMeasurePair_def,
    TauCeti.Probability.empiricalFiniteMeasure_apply hms]
  have hzero : ∀ i : Fin n,
      {p : 𝓧 × ℝ | ¬ (p.2 = 1 ∨ p.2 = -1)}.indicator (1 : 𝓧 × ℝ → ℝ≥0∞) (S i) = 0 := fun i ↦ by
    rw [Set.indicator_of_notMem]
    simp only [Set.mem_ofPred_eq, not_not]
    exact hS i
  rw [Finset.sum_eq_zero (fun i _ ↦ hzero i), mul_zero]

omit [MeasurableSpace 𝓧] in
/-- Empirical 0-1 loss $\mathcal{L}_{\hat{D}}(g) := \frac{1}{n} \sum_{i=1}^n \mathbf{1}_{y_i \ne
g(x_i)}$. -/
def empiricalZeroOneLoss {n : ℕ} (S : Fin n → 𝓧 × ℝ) (g : 𝓧 → ℝ) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n, if (S i).2 ≠ g (S i).1 then (1 : ℝ) else 0

omit [MeasurableSpace 𝓧] in
/-- Definitional expansion of `empiricalZeroOneLoss`. -/
lemma empiricalZeroOneLoss_def {n : ℕ} (S : Fin n → 𝓧 × ℝ) (g : 𝓧 → ℝ) :
    empiricalZeroOneLoss S g =
      ((n : ℝ)⁻¹) * ∑ i : Fin n, if (S i).2 ≠ g (S i).1 then (1 : ℝ) else 0 := by rfl

/-- `empiricalZeroOneLoss` equals `zeroOneLoss (empiricalMeasurePair S) g` for measurable `g`. -/
lemma empiricalZeroOneLoss_eq_zeroOneLoss {n : ℕ} (S : Fin n → 𝓧 × ℝ)
    {g : 𝓧 → ℝ} (hg : Measurable g) :
    empiricalZeroOneLoss S g = zeroOneLoss (empiricalMeasurePair S) g := by
  rw [zeroOneLoss_def, Measure.real_def, empiricalMeasurePair_def,
    TauCeti.Probability.empiricalFiniteMeasure_apply (measurableSet_ne_pred hg),
    Fintype.card_fin, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    empiricalZeroOneLoss_def]
  congr 1
  rw [ENNReal.toReal_sum (fun i _ ↦ by
    by_cases h : (S i).2 ≠ g (S i).1 <;> simp [Set.indicator, h])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : (S i).2 ≠ g (S i).1 <;> simp [Set.indicator, h]

omit [MeasurableSpace 𝓧] in
/-- Empirical squared loss $\frac{1}{n} \sum_{i=1}^n (y_i - h(x_i))^2$. -/
def empiricalSqLoss {n : ℕ} (S : Fin n → 𝓧 × ℝ) (h : 𝓧 → ℝ) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n, ((S i).2 - h (S i).1) ^ 2

omit [MeasurableSpace 𝓧] in
/-- Definitional expansion of `empiricalSqLoss`. -/
lemma empiricalSqLoss_def {n : ℕ} (S : Fin n → 𝓧 × ℝ) (h : 𝓧 → ℝ) :
    empiricalSqLoss S h = ((n : ℝ)⁻¹) * ∑ i : Fin n, ((S i).2 - h (S i).1) ^ 2 := by rfl

/-- `empiricalSqLoss S h` equals `sqLoss (empiricalMeasurePair S) h` for measurable `h`. -/
lemma empiricalSqLoss_eq_sqLoss {n : ℕ} (S : Fin n → 𝓧 × ℝ)
    {h : 𝓧 → ℝ} (hh : Measurable h) :
    empiricalSqLoss S h = sqLoss (empiricalMeasurePair S) h := by
  rw [sqLoss_def, empiricalMeasurePair_def, empiricalSqLoss_def]
  have hm : Measurable (fun p : 𝓧 × ℝ ↦ (p.2 - h p.1) ^ 2) :=
    (measurable_snd.sub (hh.comp measurable_fst)).pow_const 2
  have hint := TauCeti.Probability.integral_empiricalFiniteMeasure (x := S)
    (f := fun p : 𝓧 × ℝ ↦ (p.2 - h p.1) ^ 2) hm.stronglyMeasurable
  rw [Fintype.card_fin, smul_eq_mul] at hint
  exact hint.symm

omit [MeasurableSpace 𝓧] in
/-- Empirical vector space identity for `empiricalZeroOneLoss` on `0 < n` binary-labeled samples.
-/
theorem empirical_eq_error_and_inner_prod {n : ℕ} (hn : 0 < n)
    {S : Fin n → 𝓧 × ℝ} (hS : ∀ i, (S i).2 = 1 ∨ (S i).2 = -1)
    {g : 𝓧 → ℝ} (hg : IsBoolFunc g) :
    empiricalZeroOneLoss S g =
        1 / 2 - (1 / 2 : ℝ) * (((n : ℝ)⁻¹) * ∑ i : Fin n, (S i).2 * g (S i).1) ∧
      empiricalZeroOneLoss S g = (1 / 4 : ℝ) * empiricalSqLoss S g := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h1 : (∑ i : Fin n, if (S i).2 ≠ g (S i).1 then (1 : ℝ) else 0) =
      ∑ i : Fin n, (1 - (S i).2 * g (S i).1) / 2 :=
    Finset.sum_congr rfl fun i _ ↦ (bool_ne_indicator_eq (hS i) (isBoolFunc_iff.mp hg (S i).1)).1
  have h2 : (∑ i : Fin n, if (S i).2 ≠ g (S i).1 then (1 : ℝ) else 0) =
      ∑ i : Fin n, ((S i).2 - g (S i).1) ^ 2 / 4 :=
    Finset.sum_congr rfl fun i _ ↦ (bool_ne_indicator_eq (hS i) (isBoolFunc_iff.mp hg (S i).1)).2
  constructor
  · rw [empiricalZeroOneLoss_def, h1, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hn0]
  · rw [empiricalZeroOneLoss_def, h2, ← Finset.sum_div, empiricalSqLoss_def]
    ring

end VectorSpaceLoss

/-! ### Conditional Expectation MMSE Predictor -/

section MMSE
variable {𝓧 : Type*} [m𝓧 : MeasurableSpace 𝓧]

private lemma exists_mmse_factorization (D : Measure (𝓧 × ℝ)) :
    ∃ f : 𝓧 → ℝ, Measurable f ∧
      (fun p : 𝓧 × ℝ ↦ f p.1) = D[fun p : 𝓧 × ℝ ↦ p.2 | m𝓧.comap Prod.fst] := by
  have hsm : StronglyMeasurable[m𝓧.comap Prod.fst]
      (D[fun p : 𝓧 × ℝ ↦ p.2 | m𝓧.comap Prod.fst]) := stronglyMeasurable_condExp
  obtain ⟨f, hf_sm, hcomp⟩ := hsm.exists_eq_measurable_comp
  exact ⟨f, hf_sm.measurable, hcomp.symm⟩

/-- Conditional expectation predictor $z \mapsto \mathbb{E}_D[Y \mid Z = z]$ clamped to $[-1, 1]$
for a joint probability distribution $D$ on $\mathcal{Z} \times \mathbb{R}$. -/
def mmseFn (D : Measure (𝓧 × ℝ)) : 𝓧 → ℝ := by
  classical
  exact if _ : IsProbabilityMeasure D then
    fun z ↦ max (-1) (min 1 ((exists_mmse_factorization D).choose z))
  else 0

/-- `mmseFn D` is measurable. -/
@[fun_prop] lemma measurable_mmseFn (D : Measure (𝓧 × ℝ)) : Measurable (mmseFn D) := by
  classical
  have heq : mmseFn D = if _ : IsProbabilityMeasure D then
      fun z ↦ max (-1) (min 1 ((exists_mmse_factorization D).choose z)) else 0 := by
    rw [mmseFn]
  rw [heq]; split_ifs
  · exact measurable_const.max (measurable_const.min (exists_mmse_factorization D).choose_spec.1)
  · exact measurable_const

/-- `|mmseFn D z| ≤ 1` everywhere. -/
lemma abs_mmseFn_le_one (D : Measure (𝓧 × ℝ)) (z : 𝓧) : |mmseFn D z| ≤ 1 := by
  classical
  have heq : mmseFn D = if _ : IsProbabilityMeasure D then
      fun z ↦ max (-1) (min 1 ((exists_mmse_factorization D).choose z)) else 0 := by
    rw [mmseFn]
  rw [heq]; split_ifs
  · rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  · simp

/-- Under `[IsProbabilityMeasure D]` and `IsBoolLabel D`, `fun p ↦ mmseFn D p.1` equals the
conditional expectation `D[Prod.snd | m𝓧.comap Prod.fst]` `D`-almost everywhere. -/
lemma mmseFn_ae_eq_condExp (D : Measure (𝓧 × ℝ)) [hprob : IsProbabilityMeasure D]
    (hD : IsBoolLabel D) :
    (fun p : 𝓧 × ℝ ↦ mmseFn D p.1) =ᵐ[D] D[fun p : 𝓧 × ℝ ↦ p.2 | m𝓧.comap Prod.fst] := by
  classical
  have hcomp : (fun p : 𝓧 × ℝ ↦ (exists_mmse_factorization D).choose p.1) =
      D[fun p : 𝓧 × ℝ ↦ p.2 | m𝓧.comap Prod.fst] :=
    (exists_mmse_factorization D).choose_spec.2
  have hm : m𝓧.comap Prod.fst ≤ (inferInstance : MeasurableSpace (𝓧 × ℝ)) :=
    measurable_fst.comap_le
  have hle1 : D[fun p : 𝓧 × ℝ ↦ p.2 | m𝓧.comap Prod.fst] ≤ᵐ[D] fun _ ↦ (1 : ℝ) := by
    have h1 := condExp_mono (m := m𝓧.comap Prod.fst) hD.integrable_snd (integrable_const (1 : ℝ))
      (by filter_upwards [isBoolLabel_iff.mp hD] with p hp
          rcases hp with h | h
          · rw [h]
          · rw [h]; norm_num)
    rwa [condExp_const hm (1 : ℝ)] at h1
  have hge_neg1 : (fun _ : 𝓧 × ℝ ↦ (-1 : ℝ)) ≤ᵐ[D]
      D[fun p : 𝓧 × ℝ ↦ p.2 | m𝓧.comap Prod.fst] := by
    have h2 := condExp_mono (m := m𝓧.comap Prod.fst) (integrable_const (-1 : ℝ)) hD.integrable_snd
      (by filter_upwards [isBoolLabel_iff.mp hD] with p hp
          rcases hp with h | h
          · rw [h]; norm_num
          · rw [h])
    rwa [condExp_const hm (-1 : ℝ)] at h2
  have hmmse : mmseFn D = fun z ↦ max (-1) (min 1 ((exists_mmse_factorization D).choose z)) := by
    rw [mmseFn, dite_eq_left hprob]
  filter_upwards [hle1, hge_neg1] with p hp1 hpm1
  have hval := congrFun hcomp p
  rw [hmmse]
  dsimp only
  rw [hval, min_eq_right hp1, max_eq_right hpm1]

/-- For any measurable bounded `g : 𝓧 → ℝ`, `∫ p, p.2 * g p.1 ∂D = ∫ p, mmseFn D p.1 * g p.1 ∂D`.
-/
lemma integral_snd_mul_eq_mmseFn_mul (D : Measure (𝓧 × ℝ)) [IsProbabilityMeasure D]
    (hD : IsBoolLabel D) {g : 𝓧 → ℝ} (hg_meas : Measurable g) {C : ℝ} (hg_bdd : ∀ x, |g x| ≤ C) :
    ∫ p : 𝓧 × ℝ, p.2 * g p.1 ∂D = ∫ p : 𝓧 × ℝ, mmseFn D p.1 * g p.1 ∂D := by
  have hm : m𝓧.comap Prod.fst ≤ (inferInstance : MeasurableSpace (𝓧 × ℝ)) :=
    measurable_fst.comap_le
  have hg_sm : StronglyMeasurable[m𝓧.comap Prod.fst] (fun p : 𝓧 × ℝ ↦ g p.1) :=
    (hg_meas.comp (Measurable.of_comap_le le_rfl)).stronglyMeasurable
  have hmul_int : Integrable (fun p : 𝓧 × ℝ ↦ g p.1 * p.2) D := by
    refine (integrable_const (max C 0)).mono'
      ((hg_meas.comp measurable_fst).mul measurable_snd).aestronglyMeasurable ?_
    filter_upwards [hD.abs_ae_eq_one] with p hp
    rw [Real.norm_eq_abs, abs_mul, hp, mul_one]
    exact (hg_bdd p.1).trans (le_max_left C 0)
  have hce := MeasureTheory.condExp_mul_of_stronglyMeasurable_left hg_sm hmul_int hD.integrable_snd
  have hint := MeasureTheory.integral_condExp (μ := D) hm
    (f := (fun p : 𝓧 × ℝ ↦ g p.1) * Prod.snd)
  have hae : ((fun p : 𝓧 × ℝ ↦ g p.1) * Prod.snd) = fun p ↦ p.2 * g p.1 :=
    funext fun _ ↦ mul_comm _ _
  have hce' : D[(fun p : 𝓧 × ℝ ↦ g p.1) * Prod.snd | m𝓧.comap Prod.fst] =ᵐ[D]
      fun p ↦ mmseFn D p.1 * g p.1 := by
    filter_upwards [hce, mmseFn_ae_eq_condExp D hD] with p hp1 hp2
    rw [hp1]; change g p.1 * D[Prod.snd | m𝓧.comap Prod.fst] p = mmseFn D p.1 * g p.1
    rw [← hp2, mul_comm]
  rw [← hae, ← hint, integral_congr_ae hce']

end MMSE

section EmpiricalMMSE
variable {𝓧 : Type*}

/-- Empirical MMSE predictor $\hat{Y}_{MMSE}(x)$ on a sample `S : Fin n → 𝓧 × ℝ`, defined at `x`
as the average of `(S i).2` over indices with `(S i).1 = x` (and `0` outside the sample). -/
def empiricalMMSE {n : ℕ} (S : Fin n → 𝓧 × ℝ) (x : 𝓧) : ℝ :=
  (∑ i : Fin n, ({x} : Set 𝓧).indicator (fun _ ↦ (S i).2) (S i).1) /
    (∑ i : Fin n, ({x} : Set 𝓧).indicator (fun _ ↦ (1 : ℝ)) (S i).1)

/-- Definitional expansion of `empiricalMMSE`. -/
lemma empiricalMMSE_def {n : ℕ} (S : Fin n → 𝓧 × ℝ) (x : 𝓧) :
    empiricalMMSE S x =
      (∑ i : Fin n, ({x} : Set 𝓧).indicator (fun _ ↦ (S i).2) (S i).1) /
        (∑ i : Fin n, ({x} : Set 𝓧).indicator (fun _ ↦ (1 : ℝ)) (S i).1) := by rfl

/-- If sample labels satisfy `|(S i).2| ≤ 1`, then `|empiricalMMSE S x| ≤ 1` everywhere. -/
lemma abs_empiricalMMSE_le_one {n : ℕ} {S : Fin n → 𝓧 × ℝ}
    (hS : ∀ i : Fin n, |(S i).2| ≤ 1) (x : 𝓧) : |empiricalMMSE S x| ≤ 1 := by
  rw [empiricalMMSE_def, abs_div]
  have hden_nn : 0 ≤ ∑ i : Fin n, ({x} : Set 𝓧).indicator (fun _ ↦ (1 : ℝ)) (S i).1 :=
    Finset.sum_nonneg fun i _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  rw [abs_of_nonneg hden_nn]
  rcases eq_or_lt_of_le hden_nn with h0 | hpos
  · rw [← h0, div_zero]; exact zero_le_one
  · refine (div_le_one hpos).mpr ?_
    calc |∑ i : Fin n, ({x} : Set 𝓧).indicator (fun _ ↦ (S i).2) (S i).1|
        ≤ ∑ i : Fin n, |({x} : Set 𝓧).indicator (fun _ ↦ (S i).2) (S i).1| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin n, ({x} : Set 𝓧).indicator (fun _ ↦ (1 : ℝ)) (S i).1 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          by_cases h : (S i).1 ∈ ({x} : Set 𝓧)
          · simp [Set.indicator_of_mem h, hS i]
          · simp [Set.indicator_of_notMem h]

/-- Predicate asserting that `f : 𝓧 → ℝ` agrees with `empiricalMMSE S` at every sample input
`(S i).1` (allowing arbitrary values outside the observed sample). -/
def IsEmpiricalMMSE {n : ℕ} (S : Fin n → 𝓧 × ℝ) (f : 𝓧 → ℝ) : Prop :=
  ∀ i : Fin n, f (S i).1 = empiricalMMSE S (S i).1

/-- Definitional expansion of `IsEmpiricalMMSE`. -/
lemma isEmpiricalMMSE_def {n : ℕ} (S : Fin n → 𝓧 × ℝ) (f : 𝓧 → ℝ) :
    IsEmpiricalMMSE S f = (∀ i : Fin n, f (S i).1 = empiricalMMSE S (S i).1) := by rfl

/-- Characterization of `IsEmpiricalMMSE`. -/
@[simp, grind =] lemma isEmpiricalMMSE_iff {n : ℕ} {S : Fin n → 𝓧 × ℝ}
    {f : 𝓧 → ℝ} : IsEmpiricalMMSE S f ↔ ∀ i : Fin n, f (S i).1 = empiricalMMSE S (S i).1 := by
  rw [isEmpiricalMMSE_def]

/-- `empiricalMMSE S` itself satisfies `IsEmpiricalMMSE S`. -/
lemma isEmpiricalMMSE_self {n : ℕ} (S : Fin n → 𝓧 × ℝ) :
    IsEmpiricalMMSE S (empiricalMMSE S) := isEmpiricalMMSE_iff.mpr fun _ ↦ rfl

/-- Empirical orthogonality: for any `f` satisfying `IsEmpiricalMMSE S f` and any `g : 𝓧 → ℝ`,
`∑ i, (S i).2 * g (S i).1 = ∑ i, f (S i).1 * g (S i).1`. -/
lemma sum_snd_mul_eq_sum_empiricalMMSE_mul {n : ℕ} (S : Fin n → 𝓧 × ℝ)
    {f : 𝓧 → ℝ} (hf : IsEmpiricalMMSE S f) (g : 𝓧 → ℝ) :
    ∑ i : Fin n, (S i).2 * g (S i).1 = ∑ i : Fin n, f (S i).1 * g (S i).1 := by
  classical
  let xs : Finset 𝓧 := Finset.univ.image (fun i : Fin n ↦ (S i).1)
  have hfiber : ∀ (φ : Fin n → ℝ),
      ∑ i : Fin n, φ i = ∑ x ∈ xs, ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ (S j).1 = x), φ i :=
    fun φ ↦ (Finset.sum_fiberwise_of_maps_to
      (fun i _ ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)) φ).symm
  rw [hfiber (fun i ↦ (S i).2 * g (S i).1), hfiber (fun i ↦ f (S i).1 * g (S i).1)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hx
  let idx := Finset.univ.filter (fun j : Fin n ↦ (S j).1 = (S i₀).1)
  have hne : idx.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, rfl⟩⟩
  have hcard : (idx.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  have h1 : ∑ i ∈ idx, (S i).2 * g (S i).1 = (∑ i ∈ idx, (S i).2) * g (S i₀).1 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
  have h2 : ∑ i ∈ idx, f (S i).1 * g (S i).1 =
      (idx.card : ℝ) * (empiricalMMSE S (S i₀).1 * g (S i₀).1) := by
    calc ∑ i ∈ idx, f (S i).1 * g (S i).1
        = ∑ _i ∈ idx, (f (S i₀).1 * g (S i₀).1) :=
            Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
      _ = (idx.card : ℝ) * (f (S i₀).1 * g (S i₀).1) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (idx.card : ℝ) * (empiricalMMSE S (S i₀).1 * g (S i₀).1) := by
            rw [isEmpiricalMMSE_iff.mp hf i₀]
  have hnum : (∑ i : Fin n, ({(S i₀).1} : Set 𝓧).indicator (fun _ ↦ (S i).2) (S i).1) =
      ∑ i ∈ idx, (S i).2 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ (S j).1 = (S i₀).1)]
    have hA : ∑ i ∈ idx, ({(S i₀).1} : Set 𝓧).indicator (fun _ ↦ (S i).2) (S i).1 =
        ∑ i ∈ idx, (S i).2 :=
      Finset.sum_congr rfl fun i hi ↦
        Set.indicator_of_mem (Set.mem_singleton_iff.mpr (Finset.mem_filter.mp hi).2) _
    have hB : ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ ¬(S j).1 = (S i₀).1),
        ({(S i₀).1} : Set 𝓧).indicator (fun _ ↦ (S i).2) (S i).1 = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Finset.mem_filter.mp hi).2) _
    rw [show Finset.univ.filter (fun j : Fin n ↦ (S j).1 = (S i₀).1) = idx from rfl, hA, hB,
      add_zero]
  have hden : (∑ i : Fin n, ({(S i₀).1} : Set 𝓧).indicator (fun _ ↦ (1 : ℝ)) (S i).1) =
      (idx.card : ℝ) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ (S j).1 = (S i₀).1)]
    have hA : ∑ i ∈ idx, ({(S i₀).1} : Set 𝓧).indicator (fun _ ↦ (1 : ℝ)) (S i).1 =
        (idx.card : ℝ) := by
      have hconst : ∑ i ∈ idx, ({(S i₀).1} : Set 𝓧).indicator (fun _ ↦ (1 : ℝ)) (S i).1 =
          ∑ _i ∈ idx, (1 : ℝ) :=
        Finset.sum_congr rfl fun i hi ↦
          Set.indicator_of_mem (Set.mem_singleton_iff.mpr (Finset.mem_filter.mp hi).2) _
      rw [hconst, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hB : ∑ i ∈ Finset.univ.filter (fun j : Fin n ↦ ¬(S j).1 = (S i₀).1),
        ({(S i₀).1} : Set 𝓧).indicator (fun _ ↦ (1 : ℝ)) (S i).1 = 0 :=
      Finset.sum_eq_zero fun i hi ↦
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr (Finset.mem_filter.mp hi).2) _
    rw [show Finset.univ.filter (fun j : Fin n ↦ (S j).1 = (S i₀).1) = idx from rfl, hA, hB,
      add_zero]
  rw [h1, h2, empiricalMMSE_def, hnum, hden]
  field_simp [hcard]

end EmpiricalMMSE

/-! ### k-Juntas and Stochastic Boolean Fourier Coefficients -/

section JuntasAndFourier

/-- Set of Boolean $k$-juntas $g : \Omega[\mathrm{Fin}\,d] \to \{-1, 1\}$ depending on at most
$k$ coordinates. -/
def kJuntaSet (d k : ℕ) : Set (Ω[Fin d] → ℝ) :=
  {g | BooleanFunction.IsBoolValued g ∧
    ∃ J : Finset (Fin d), J.card ≤ k ∧ BooleanFunction.DependsOnlyOn J g}

/-- Definitional expansion of `kJuntaSet`. -/
lemma kJuntaSet_def (d k : ℕ) :
    kJuntaSet d k = {g | BooleanFunction.IsBoolValued g ∧
      ∃ J : Finset (Fin d), J.card ≤ k ∧ BooleanFunction.DependsOnlyOn J g} := by rfl

/-- Membership characterization for `kJuntaSet`. -/
@[simp, grind =] lemma mem_kJuntaSet_iff {d k : ℕ} {g : Ω[Fin d] → ℝ} :
    g ∈ kJuntaSet d k ↔ BooleanFunction.IsBoolValued g ∧
      ∃ J : Finset (Fin d), J.card ≤ k ∧ BooleanFunction.DependsOnlyOn J g := by
  rw [kJuntaSet_def]; rfl

/-- Constant `+1` is a $k$-junta for every `d` and `k`. -/
lemma const_one_mem_kJuntaSet (d k : ℕ) : (fun _ : Ω[Fin d] ↦ (1 : ℝ)) ∈ kJuntaSet d k :=
  mem_kJuntaSet_iff.mpr ⟨fun _ ↦ Or.inl rfl, ∅, Nat.zero_le k, fun _ _ _ ↦ rfl⟩

/-- `kJuntaSet d k` is always nonempty. -/
lemma kJuntaSet_nonempty (d k : ℕ) : (kJuntaSet d k).Nonempty :=
  ⟨_, const_one_mem_kJuntaSet d k⟩

/-- Optimal 0-1 generalization loss $\mathit{opt} = \inf_{g \in \mathcal{H}_k} \mathcal{L}_D(g)$
among all $k$-juntas on $\Omega[\mathrm{Fin}\,d]$. -/
def kJuntaOpt {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) (k : ℕ) : ℝ :=
  sInf (zeroOneLoss D '' kJuntaSet d k)

/-- Definitional expansion of `kJuntaOpt`. -/
lemma kJuntaOpt_def {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) (k : ℕ) :
    kJuntaOpt D k = sInf (zeroOneLoss D '' kJuntaSet d k) := by rfl

/-- `kJuntaOpt D k ≤ zeroOneLoss D g` for every `k`-junta `g ∈ kJuntaSet d k`. -/
lemma kJuntaOpt_le {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) {k : ℕ} {g : Ω[Fin d] → ℝ}
    (hg : g ∈ kJuntaSet d k) : kJuntaOpt D k ≤ zeroOneLoss D g := by
  rw [kJuntaOpt_def]
  exact csInf_le ⟨0, fun _ ⟨_, _, heq⟩ ↦ heq ▸ zeroOneLoss_nonneg D _⟩ ⟨g, hg, rfl⟩

/-- Stochastic Fourier coefficient $a_{\mathcal{S}} := 2^{-d} \mathbb{E}_D[Y \chi_{\mathcal{S}}(X)]$
from `FourierOrth.tex`. -/
def stochFourierCoeff {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) (S : Finset (Fin d)) : ℝ :=
  (1 / (2 : ℝ) ^ d) * ∫ p : Ω[Fin d] × ℝ, p.2 * BooleanFunction.walshChar S p.1 ∂D

/-- Definitional expansion of `stochFourierCoeff`. -/
lemma stochFourierCoeff_def {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) (S : Finset (Fin d)) :
    stochFourierCoeff D S =
      (1 / (2 : ℝ) ^ d) * ∫ p : Ω[Fin d] × ℝ, p.2 * BooleanFunction.walshChar S p.1 ∂D := by rfl

/-- Empirical Fourier coefficient $\hat{a}_{\mathcal{S}} := 2^{-d} \frac{1}{n} \sum_{i=1}^n
y_i \chi_{\mathcal{S}}(x_i)$ from `FourierOrth.tex`. -/
def empFourierCoeff {d n : ℕ} (sample : Fin n → Ω[Fin d] × ℝ) (S : Finset (Fin d)) : ℝ :=
  (1 / (2 : ℝ) ^ d) * (((n : ℝ)⁻¹) *
    ∑ i : Fin n, (sample i).2 * BooleanFunction.walshChar S (sample i).1)

/-- Definitional expansion of `empFourierCoeff`. -/
lemma empFourierCoeff_def {d n : ℕ} (sample : Fin n → Ω[Fin d] × ℝ) (S : Finset (Fin d)) :
    empFourierCoeff sample S = (1 / (2 : ℝ) ^ d) * (((n : ℝ)⁻¹) *
      ∑ i : Fin n, (sample i).2 * BooleanFunction.walshChar S (sample i).1) := by rfl

/-- `empFourierCoeff sample S` equals `stochFourierCoeff (empiricalMeasurePair sample) S`. -/
lemma empFourierCoeff_eq_stochFourierCoeff {d n : ℕ}
    (sample : Fin n → Ω[Fin d] × ℝ) (S : Finset (Fin d)) :
    empFourierCoeff sample S = stochFourierCoeff (empiricalMeasurePair sample) S := by
  rw [stochFourierCoeff_def, empiricalMeasurePair_def, empFourierCoeff_def]
  have hm : Measurable (fun p : Ω[Fin d] × ℝ ↦ p.2 * BooleanFunction.walshChar S p.1) :=
    measurable_snd.mul ((Measurable.of_discrete (f := BooleanFunction.walshChar S)).comp
      measurable_fst)
  have hint := TauCeti.Probability.integral_empiricalFiniteMeasure (x := sample)
    (f := fun p : Ω[Fin d] × ℝ ↦ p.2 * BooleanFunction.walshChar S p.1) hm.stronglyMeasurable
  rw [Fintype.card_fin, smul_eq_mul] at hint
  rw [hint]

/-- Stochastic Fourier projection $f^{\mathcal{J}}(x) := \sum_{\mathcal{S} \subseteq \mathcal{J}}
a_{\mathcal{S}} \chi_{\mathcal{S}}(x)$ on coordinate subset $\mathcal{J} \subseteq [d]$. -/
def stochFourierJunta {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) (J : Finset (Fin d))
    (x : Ω[Fin d]) : ℝ :=
  ∑ S ∈ J.powerset, stochFourierCoeff D S * BooleanFunction.walshChar S x

/-- Definitional expansion of `stochFourierJunta`. -/
lemma stochFourierJunta_def {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) (J : Finset (Fin d))
    (x : Ω[Fin d]) :
    stochFourierJunta D J x =
      ∑ S ∈ J.powerset, stochFourierCoeff D S * BooleanFunction.walshChar S x := by rfl

/-- Empirical Fourier projection $\hat{f}^{\mathcal{J}}(x) := \sum_{\mathcal{S} \subseteq
\mathcal{J}} \hat{a}_{\mathcal{S}} \chi_{\mathcal{S}}(x)$ on coordinate subset
$\mathcal{J} \subseteq [d]$. -/
def empFourierJunta {d n : ℕ} (sample : Fin n → Ω[Fin d] × ℝ) (J : Finset (Fin d))
    (x : Ω[Fin d]) : ℝ :=
  ∑ S ∈ J.powerset, empFourierCoeff sample S * BooleanFunction.walshChar S x

/-- Definitional expansion of `empFourierJunta`. -/
lemma empFourierJunta_def {d n : ℕ} (sample : Fin n → Ω[Fin d] × ℝ) (J : Finset (Fin d))
    (x : Ω[Fin d]) :
    empFourierJunta sample J x =
      ∑ S ∈ J.powerset, empFourierCoeff sample S * BooleanFunction.walshChar S x := by rfl

/-- `stochFourierJunta D J` depends only on coordinates in `J`. -/
lemma dependsOnlyOn_stochFourierJunta {d : ℕ} (D : Measure (Ω[Fin d] × ℝ)) (J : Finset (Fin d)) :
    BooleanFunction.DependsOnlyOn J (stochFourierJunta D J) := by
  intro x y hxy
  rw [stochFourierJunta_def, stochFourierJunta_def]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSJ : S ⊆ J := Finset.mem_powerset.mp hS
  congr 1
  simp only [BooleanFunction.walshChar_def]
  exact Finset.prod_congr rfl fun j hj ↦ by rw [hxy j (hSJ hj)]

/-- `empFourierJunta sample J` depends only on coordinates in `J`. -/
lemma dependsOnlyOn_empFourierJunta {d n : ℕ} (sample : Fin n → Ω[Fin d] × ℝ)
    (J : Finset (Fin d)) :
    BooleanFunction.DependsOnlyOn J (empFourierJunta sample J) := by
  intro x y hxy
  rw [empFourierJunta_def, empFourierJunta_def]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSJ : S ⊆ J := Finset.mem_powerset.mp hS
  congr 1
  simp only [BooleanFunction.walshChar_def]
  exact Finset.prod_congr rfl fun j hj ↦ by rw [hxy j (hSJ hj)]

end JuntasAndFourier

/-! ### Triangular Threshold Measure and Polynomially Approximated Classes -/

section PolynomialClasses

/-- Symmetric triangular density $f_\theta(t) = 1 - |t|$ on $[-1, 1]$ (`generalhypothesis.tex:45`).
-/
def triDensity (t : ℝ) : ℝ := if |t| ≤ 1 then 1 - |t| else 0

/-- Definitional expansion of `triDensity`. -/
lemma triDensity_def (t : ℝ) : triDensity t = if |t| ≤ 1 then 1 - |t| else 0 := by rfl

/-- `triDensity` is non-negative everywhere. -/
lemma triDensity_nonneg (t : ℝ) : 0 ≤ triDensity t := by
  rw [triDensity_def]; split_ifs with h <;> linarith

/-- `triDensity` is measurable. -/
@[fun_prop] lemma measurable_triDensity : Measurable triDensity := by
  have heq : triDensity = fun t : ℝ ↦ if |t| ≤ 1 then 1 - |t| else 0 := funext triDensity_def
  rw [heq]
  exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    (measurable_const.sub continuous_abs.measurable) measurable_const

/-- Probability measure on `ℝ` with density `triDensity t = (1 - |t|) 1_{[-1,1]}(t)`. -/
def triMeasure : Measure ℝ :=
  volume.withDensity (fun t ↦ ENNReal.ofReal (triDensity t))

/-- Definitional expansion of `triMeasure`. -/
lemma triMeasure_def : triMeasure = volume.withDensity (fun t ↦ ENNReal.ofReal (triDensity t)) := by
  rfl

private lemma triDensity_eq_indicator :
    triDensity = (Set.Icc (-1 : ℝ) 1).indicator (fun s ↦ 1 - |s|) := by
  ext t
  rw [triDensity_def, Set.indicator_apply]
  by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
  · have ha : |t| ≤ 1 := abs_le.mpr (Set.mem_Icc.mp ht)
    simp [ht, ha]
  · have ha : ¬ |t| ≤ 1 := fun h ↦ ht (Set.mem_Icc.mpr (abs_le.mp h))
    simp [ht, ha]

private lemma integral_triDensity : ∫ t : ℝ, triDensity t = 1 := by
  rw [triDensity_eq_indicator, integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  have hsub := intervalIntegral.integral_sub (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume))
    (continuous_abs.intervalIntegrable (-1) 1)
  have habs : ∫ t in (-1 : ℝ)..1, |t| = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_abs.intervalIntegrable (-1) 0) (continuous_abs.intervalIntegrable 0 1)]
    have hL : ∫ t in (-1 : ℝ)..0, |t| = ∫ t in (-1 : ℝ)..0, (-t) :=
      intervalIntegral.integral_congr fun t ht ↦ abs_of_nonpos (Set.mem_Icc.mp (by
        simpa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] using ht)).2
    have hR : ∫ t in (0 : ℝ)..1, |t| = ∫ t in (0 : ℝ)..1, t :=
      intervalIntegral.integral_congr fun t ht ↦ abs_of_nonneg (Set.mem_Icc.mp (by
        simpa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using ht)).1
    rw [hL, hR, intervalIntegral.integral_neg, integral_id, integral_id]
    norm_num
  change ∫ t in (-1 : ℝ)..1, (1 : ℝ) - |t| = 1
  rw [hsub, intervalIntegral.integral_const, habs]
  norm_num

/-- `triMeasure` is a probability measure on `ℝ`. -/
scoped instance instIsProbabilityMeasureTriMeasure : IsProbabilityMeasure triMeasure := by
  refine ⟨?_⟩
  rw [triMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint_pos : Integrable triDensity volume := by
    rw [triDensity_eq_indicator]
    exact ((continuous_const.sub continuous_abs).integrableOn_Icc).integrable_indicator
      measurableSet_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint_pos (ae_of_all _ triDensity_nonneg),
    integral_triDensity, ENNReal.ofReal_one]

/-- Space of real multivariate polynomials in `d` variables of total degree at most `k`. -/
def polyDegLE (d k : ℕ) : Submodule ℝ (MvPolynomial (Fin d) ℝ) :=
  MvPolynomial.restrictTotalDegree (Fin d) ℝ k

/-- Definitional expansion of `polyDegLE`. -/
lemma polyDegLE_def (d k : ℕ) :
    polyDegLE d k = MvPolynomial.restrictTotalDegree (Fin d) ℝ k := by rfl

/-- Membership characterization for `polyDegLE`. -/
@[simp, grind =] lemma mem_polyDegLE_iff {d k : ℕ} {p : MvPolynomial (Fin d) ℝ} :
    p ∈ polyDegLE d k ↔ p.totalDegree ≤ k := by
  rw [polyDegLE_def]
  exact MvPolynomial.mem_restrictTotalDegree (Fin d) k p

/-- Evaluation of any `p : MvPolynomial (Fin d) ℝ` on `Fin d → ℝ` is measurable. -/
lemma measurable_mvPolynomial_eval {d : ℕ} (p : MvPolynomial (Fin d) ℝ) :
    Measurable (fun x : Fin d → ℝ ↦ MvPolynomial.eval x p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [measurable_const]
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (measurable_pi_apply i)

/-- $(\varepsilon, k)$-approximated concept class (`generalhypothesis.tex:20-23`):
a class $\mathcal{C}$ of binary functions $c : \mathbb{R}^d \to \{-1, 1\}$ is
$(\varepsilon, k)$-approximated under $D_X$ if every $c \in \mathcal{C}$ can be approximated in
$L^2(D_X)$ within $\varepsilon$ by a polynomial $p \in \mathcal{P}_k$ with integrable squared
error. -/
def IsPolyApproxClass {d : ℕ} (DX : Measure (Fin d → ℝ)) (ε : ℝ) (k : ℕ)
    (𝒞 : Set ((Fin d → ℝ) → ℝ)) : Prop :=
  (∀ c ∈ 𝒞, IsBoolFunc c ∧ Measurable c) ∧
    ∀ c ∈ 𝒞, ∃ p ∈ polyDegLE d k,
      Integrable (fun x ↦ (c x - MvPolynomial.eval x p) ^ 2) DX ∧
        ∫ x, (c x - MvPolynomial.eval x p) ^ 2 ∂DX ≤ ε ^ 2

/-- Definitional expansion of `IsPolyApproxClass`. -/
lemma isPolyApproxClass_def {d : ℕ} (DX : Measure (Fin d → ℝ)) (ε : ℝ) (k : ℕ)
    (𝒞 : Set ((Fin d → ℝ) → ℝ)) :
    IsPolyApproxClass DX ε k 𝒞 = ((∀ c ∈ 𝒞, IsBoolFunc c ∧ Measurable c) ∧
      ∀ c ∈ 𝒞, ∃ p ∈ polyDegLE d k,
        Integrable (fun x ↦ (c x - MvPolynomial.eval x p) ^ 2) DX ∧
          ∫ x, (c x - MvPolynomial.eval x p) ^ 2 ∂DX ≤ ε ^ 2) := by
  rfl

/-- Family of positivity sets $\{\{x \in \mathbb{R}^d \mid p(x) \ge 0\} : p \in \mathcal{P}_k\}$
induced by degree-$\le k$ polynomial threshold classifiers. -/
def polyThresholdSets (d k : ℕ) : Set (Set (Fin d → ℝ)) :=
  {S | ∃ p ∈ polyDegLE d k, S = {x | 0 ≤ MvPolynomial.eval x p}}

/-- Definitional expansion of `polyThresholdSets`. -/
lemma polyThresholdSets_def (d k : ℕ) :
    polyThresholdSets d k = {S | ∃ p ∈ polyDegLE d k, S = {x | 0 ≤ MvPolynomial.eval x p}} := by
  rfl

/-- Membership characterization for `polyThresholdSets`. -/
@[simp, grind =] lemma mem_polyThresholdSets_iff {d k : ℕ} {S : Set (Fin d → ℝ)} :
    S ∈ polyThresholdSets d k ↔ ∃ p ∈ polyDegLE d k, S = {x | 0 ≤ MvPolynomial.eval x p} := by
  rw [polyThresholdSets_def]; rfl

/-- Every set in `polyThresholdSets d k` is Borel measurable. -/
lemma measurableSet_of_mem_polyThresholdSets {d k : ℕ} {S : Set (Fin d → ℝ)}
    (hS : S ∈ polyThresholdSets d k) : MeasurableSet S := by
  obtain ⟨p, _, rfl⟩ := mem_polyThresholdSets_iff.mp hS
  exact measurableSet_le measurable_const (measurable_mvPolynomial_eval p)

end PolynomialClasses

end Papers.arxiv_2303_04859
