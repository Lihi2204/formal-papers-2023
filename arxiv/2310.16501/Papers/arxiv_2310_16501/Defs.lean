module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cong Li, Tianjiao Feng, Xiudeng Zheng,
   Sabin Lessard, Yi Tao, "Noise-induced stochastic Nash equilibrium", arXiv:2310.16501 (v1),
   https://arxiv.org/abs/2310.16501v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Stochastic Nash Equilibrium: Core Definitions and Basic Hierarchy

Core definitions for two-strategy evolutionary games with random $2 \times 2$ payoff matrices,
including expected payoffs, geometric mean payoffs, weak and strong stochastic Nash equilibria
(SNE), stochastically evolutionarily stable (SES) strategies, and the stability and third-order
indices $D$, $G$, $H$, and $\hat{u}$.

## Main declarations

- `PayoffMatrix2`: $2 \times 2$ real payoff matrix `Matrix (Fin 2) (Fin 2) ℝ`.
- `mixVec`: mixed strategy vector $(x, 1 - x)$ in $\mathbb{R}^2$.
- `strategyPayoff`, `strategyDiff`, `contrastPayoff`: bilinear payoff
  $\mathbf{u} \cdot \mathbf{A}\mathbf{v}$, pure-strategy payoff difference
  $(\mathbf{A}\mathbf{v})_1 - (\mathbf{A}\mathbf{v})_2$, and contrast
  $\mathbf{z} \cdot \mathbf{A}\mathbf{z} = a_{11} - a_{12} - a_{21} + a_{22}$.
- `mixedStrategyMatrix`: $2 \times 2$ payoff matrix for two mixed strategies $\mathbf{x},
  \hat{\mathbf{x}}$ (Eq. 2, Eq. A1).
- `discreteFrequencyNext`: discrete-time frequency update $q(t + 1)$ (Eq. 3).
- `IsUniformlyBoundedPos`, `MeasurablePayoff`: uniform positivity/boundedness
  $0 < A \le a_{ij}(\omega) \le B$ and measurability of random payoff matrices.
- `geomMean`, `expectedLogPayoff`: geometric mean
  $GM\langle X \rangle = \exp(\langle \log X \rangle)$ and expected logarithmic payoff
  $Q(u, v) = \langle \log(\mathbf{u} \cdot \mathbf{A}\mathbf{v}) \rangle$ (Eq. A2).
- `IsSNE`, `IsWeakSNE`, `IsStrongSNE`, `IsSES`: stochastic Nash equilibrium, weak SNE,
  strong SNE, and the analytical SES criterion (Eq. 4–7, Eq. A8, lines 512–520).
- `stabilityIndexD`, `thirdOrderIndexG`, `thirdOrderIndexH`, `criticalThresholdU`: stability
  index $D$, third-order coefficients $G, H$, and threshold $\hat{u}$ (Eq. 6, 12, A14, A22a–b).

## Source correspondence

- `Li_etal_Stochastic_Nash_arXiv.tex`, `arXiv:2310.16501v1`:
  - Eq. (1)–(7) (lines 140–206): random payoff matrix $\mathbf{A}(t)$, mixed-strategy payoff
    matrix, discrete recurrence $q(t+1)$, analytical SES conditions (citing Zheng et al. 2017),
    geometric mean, SNE, weak SNE, strong SNE, and the hierarchy
    $\text{strong SNE} \Rightarrow \text{SES} \Rightarrow \text{SNE}$.
  - Eq. (12) (lines 260–266) and Eq. (A1), (A2), (A11), (A14), (A22a)–(A22b) (lines 372–382,
    478, 493, 613–619): $Q(u, v)$, $\mathbf{z} \cdot \mathbf{A}(t)\mathbf{z}$, $D$, $G$, $H$,
    and $\hat{u}$.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for algebraic discrepancies in
later sections (Eq. (11), lines 578–581/640–642, Eq. (A28), and Example A2).
-/

public section

namespace Papers.arxiv_2310_16501

open MeasureTheory

/-- A $2 \times 2$ real payoff matrix for a two-strategy evolutionary game. -/
abbrev PayoffMatrix2 : Type := Matrix (Fin 2) (Fin 2) ℝ

/-- The mixed strategy vector $\mathbf{x} = (x, 1 - x) \in \mathbb{R}^2$. -/
noncomputable def mixVec (x : ℝ) : Fin 2 → ℝ := ![x, 1 - x]

@[simp]
lemma mixVec_apply_zero (x : ℝ) : mixVec x 0 = x := by
  simp [mixVec]

@[simp]
lemma mixVec_apply_one (x : ℝ) : mixVec x 1 = 1 - x := by
  simp [mixVec]

/-- Expected payoff $\mathbf{u} \cdot \mathbf{M}\mathbf{v}$ to mixed strategy
$\mathbf{u} = (u, 1-u)$ against $\mathbf{v} = (v, 1-v)$ under payoff matrix $\mathbf{M}$. -/
noncomputable def strategyPayoff (M : PayoffMatrix2) (u v : ℝ) : ℝ :=
  dotProduct (mixVec u) (M.mulVec (mixVec v))

@[simp]
lemma strategyPayoff_eq (M : PayoffMatrix2) (u v : ℝ) :
    strategyPayoff M u v =
      u * v * M 0 0 + u * (1 - v) * M 0 1 +
        (1 - u) * v * M 1 0 + (1 - u) * (1 - v) * M 1 1 := by
  simp only [strategyPayoff, dotProduct, Matrix.mulVec, Fin.sum_univ_two, mixVec_apply_zero,
    mixVec_apply_one]
  ring

lemma strategyPayoff_pure_zero (M : PayoffMatrix2) (v : ℝ) :
    strategyPayoff M 0 v = v * M 1 0 + (1 - v) * M 1 1 := by
  simp only [strategyPayoff_eq]
  ring

lemma strategyPayoff_pure_one (M : PayoffMatrix2) (v : ℝ) :
    strategyPayoff M 1 v = v * M 0 0 + (1 - v) * M 0 1 := by
  simp only [strategyPayoff_eq]
  ring

/-- The $2 \times 2$ payoff matrix for two mixed strategies $\mathbf{x} = (x, 1 - x)$ and
$\hat{\mathbf{x}} = (\hat{x}, 1 - \hat{x})$ (Eq. 2, Eq. A1). -/
noncomputable def mixedStrategyMatrix (M : PayoffMatrix2) (x xHat : ℝ) : PayoffMatrix2 :=
  Matrix.of ![![strategyPayoff M x x, strategyPayoff M x xHat],
    ![strategyPayoff M xHat x, strategyPayoff M xHat xHat]]

@[simp]
lemma mixedStrategyMatrix_apply (M : PayoffMatrix2) (x xHat : ℝ) :
    mixedStrategyMatrix M x xHat 0 0 = strategyPayoff M x x ∧
      mixedStrategyMatrix M x xHat 0 1 = strategyPayoff M x xHat ∧
      mixedStrategyMatrix M x xHat 1 0 = strategyPayoff M xHat x ∧
      mixedStrategyMatrix M x xHat 1 1 = strategyPayoff M xHat xHat := by
  simp [mixedStrategyMatrix]

/-- One-step frequency update $q(t+1) = \frac{q\pi_{\mathbf{x}}}{q\pi_{\mathbf{x}} +
(1-q)\pi_{\hat{\mathbf{x}}}}$ for two mixed strategies $\mathbf{x}, \hat{\mathbf{x}}$
(Eq. 3). -/
noncomputable def discreteFrequencyNext (M : PayoffMatrix2) (x xHat q : ℝ) : ℝ :=
  let piX := q * strategyPayoff M x x + (1 - q) * strategyPayoff M x xHat
  let piXHat := q * strategyPayoff M xHat x + (1 - q) * strategyPayoff M xHat xHat
  (q * piX) / (q * piX + (1 - q) * piXHat)

lemma discreteFrequencyNext_def (M : PayoffMatrix2) (x xHat q : ℝ) :
    discreteFrequencyNext M x xHat q =
      (q * (q * strategyPayoff M x x + (1 - q) * strategyPayoff M x xHat)) /
        (q * (q * strategyPayoff M x x + (1 - q) * strategyPayoff M x xHat) +
          (1 - q) * (q * strategyPayoff M xHat x + (1 - q) * strategyPayoff M xHat xHat)) := by
  simp [discreteFrequencyNext]

lemma discreteFrequencyNext_zero (M : PayoffMatrix2) (x xHat : ℝ) :
    discreteFrequencyNext M x xHat 0 = 0 := by
  simp [discreteFrequencyNext]

lemma discreteFrequencyNext_one (M : PayoffMatrix2) (x xHat : ℝ)
    (hpos : strategyPayoff M x x ≠ 0) :
    discreteFrequencyNext M x xHat 1 = 1 := by
  simp only [discreteFrequencyNext, one_mul, sub_self, zero_mul, add_zero, div_self hpos]

/-- Pure-strategy payoff difference $(\mathbf{M}\mathbf{v})_1 - (\mathbf{M}\mathbf{v})_2$
against mixed strategy $\mathbf{v} = (v, 1 - v)$. -/
noncomputable def strategyDiff (M : PayoffMatrix2) (v : ℝ) : ℝ :=
  (M.mulVec (mixVec v)) 0 - (M.mulVec (mixVec v)) 1

@[simp]
lemma strategyDiff_eq (M : PayoffMatrix2) (v : ℝ) :
    strategyDiff M v = (M 0 0 - M 1 0) * v - (M 1 1 - M 0 1) * (1 - v) := by
  simp only [strategyDiff, Matrix.mulVec, dotProduct, Fin.sum_univ_two, mixVec_apply_zero,
    mixVec_apply_one]
  ring

lemma strategyPayoff_sub_self (M : PayoffMatrix2) (u v : ℝ) :
    strategyPayoff M u v - strategyPayoff M v v = (u - v) * strategyDiff M v := by
  simp only [strategyPayoff_eq, strategyDiff_eq]
  ring

lemma strategyPayoff_eq_add_mul_diff (M : PayoffMatrix2) (u v : ℝ) :
    strategyPayoff M u v = strategyPayoff M 0 v + u * strategyDiff M v := by
  simp only [strategyPayoff_eq, strategyDiff_eq]
  ring

/-- Contrast payoff $\mathbf{z} \cdot \mathbf{M}\mathbf{z} = m_{11} - m_{12} - m_{21} + m_{22}$
for $\mathbf{z} = (1, -1)$. -/
noncomputable def contrastPayoff (M : PayoffMatrix2) : ℝ :=
  M 0 0 - M 0 1 - M 1 0 + M 1 1

lemma contrastPayoff_def (M : PayoffMatrix2) :
    contrastPayoff M = M 0 0 - M 0 1 - M 1 0 + M 1 1 := by
  simp [contrastPayoff]

lemma strategyDiff_sub_strategyDiff (M : PayoffMatrix2) (u v : ℝ) :
    strategyDiff M u - strategyDiff M v = (u - v) * contrastPayoff M := by
  simp only [strategyDiff_eq, contrastPayoff_def]
  ring

/-- Uniform positivity and boundedness of a random payoff matrix: $0 < A \le a_{ij}(\omega) \le B$
for all $\omega \in \Omega$ and $i, j \in \{0, 1\}$. -/
def IsUniformlyBoundedPos {Ω : Type*} (A : Ω → PayoffMatrix2) (lo hi : ℝ) : Prop :=
  0 < lo ∧ ∀ ω i j, lo ≤ A ω i j ∧ A ω i j ≤ hi

@[simp]
lemma isUniformlyBoundedPos_iff {Ω : Type*} (A : Ω → PayoffMatrix2) (lo hi : ℝ) :
    IsUniformlyBoundedPos A lo hi ↔ 0 < lo ∧ ∀ ω i j, lo ≤ A ω i j ∧ A ω i j ≤ hi :=
  Iff.rfl

lemma IsUniformlyBoundedPos.lo_pos {Ω : Type*} {A : Ω → PayoffMatrix2} {lo hi : ℝ}
    (h : IsUniformlyBoundedPos A lo hi) : 0 < lo := h.1

lemma IsUniformlyBoundedPos.entry_ge {Ω : Type*} {A : Ω → PayoffMatrix2} {lo hi : ℝ}
    (h : IsUniformlyBoundedPos A lo hi) (ω : Ω) (i j : Fin 2) : lo ≤ A ω i j :=
  (h.2 ω i j).1

lemma IsUniformlyBoundedPos.entry_le {Ω : Type*} {A : Ω → PayoffMatrix2} {lo hi : ℝ}
    (h : IsUniformlyBoundedPos A lo hi) (ω : Ω) (i j : Fin 2) : A ω i j ≤ hi :=
  (h.2 ω i j).2

lemma IsUniformlyBoundedPos.lo_le_hi {Ω : Type*} {A : Ω → PayoffMatrix2} {lo hi : ℝ}
    (h : IsUniformlyBoundedPos A lo hi) (ω : Ω) : lo ≤ hi :=
  (h.2 ω 0 0).1.trans (h.2 ω 0 0).2

lemma IsUniformlyBoundedPos.strategyPayoff_ge {Ω : Type*} {A : Ω → PayoffMatrix2} {lo hi : ℝ}
    (h : IsUniformlyBoundedPos A lo hi) (ω : Ω) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    lo ≤ strategyPayoff (A ω) u v := by
  have h00 := (h.2 ω 0 0).1
  have h01 := (h.2 ω 0 1).1
  have h10 := (h.2 ω 1 0).1
  have h11 := (h.2 ω 1 1).1
  have hu0 : 0 ≤ u := hu.1
  have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hv0 : 0 ≤ v := hv.1
  have hv1 : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
  have hsum : u * v + u * (1 - v) + (1 - u) * v + (1 - u) * (1 - v) = 1 := by ring
  rw [strategyPayoff_eq]
  nlinarith [mul_nonneg hu0 hv0, mul_nonneg hu0 hv1, mul_nonneg hu1 hv0, mul_nonneg hu1 hv1]

lemma IsUniformlyBoundedPos.strategyPayoff_pos {Ω : Type*} {A : Ω → PayoffMatrix2} {lo hi : ℝ}
    (h : IsUniformlyBoundedPos A lo hi) (ω : Ω) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    0 < strategyPayoff (A ω) u v :=
  lt_of_lt_of_le h.1 (h.strategyPayoff_ge ω hu hv)

lemma IsUniformlyBoundedPos.strategyPayoff_le {Ω : Type*} {A : Ω → PayoffMatrix2} {lo hi : ℝ}
    (h : IsUniformlyBoundedPos A lo hi) (ω : Ω) {u v : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    strategyPayoff (A ω) u v ≤ hi := by
  have h00 := (h.2 ω 0 0).2
  have h01 := (h.2 ω 0 1).2
  have h10 := (h.2 ω 1 0).2
  have h11 := (h.2 ω 1 1).2
  have hu0 : 0 ≤ u := hu.1
  have hu1 : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hv0 : 0 ≤ v := hv.1
  have hv1 : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
  have hsum : u * v + u * (1 - v) + (1 - u) * v + (1 - u) * (1 - v) = 1 := by ring
  rw [strategyPayoff_eq]
  nlinarith [mul_nonneg hu0 hv0, mul_nonneg hu0 hv1, mul_nonneg hu1 hv0, mul_nonneg hu1 hv1]

lemma IsUniformlyBoundedPos.abs_strategyDiff_le {Ω : Type*} {A : Ω → PayoffMatrix2} {lo hi : ℝ}
    (h : IsUniformlyBoundedPos A lo hi) (ω : Ω) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |strategyDiff (A ω) v| ≤ hi - lo := by
  have hv0 : 0 ≤ v := hv.1
  have hv1 : 0 ≤ 1 - v := sub_nonneg.mpr hv.2
  have h00 := h.2 ω 0 0
  have h01 := h.2 ω 0 1
  have h10 := h.2 ω 1 0
  have h11 := h.2 ω 1 1
  rw [strategyDiff_eq, abs_le]
  constructor <;> nlinarith

lemma IsUniformlyBoundedPos.abs_contrastPayoff_le {Ω : Type*} {A : Ω → PayoffMatrix2} {lo hi : ℝ}
    (h : IsUniformlyBoundedPos A lo hi) (ω : Ω) :
    |contrastPayoff (A ω)| ≤ 2 * (hi - lo) := by
  have h00 := h.2 ω 0 0
  have h01 := h.2 ω 0 1
  have h10 := h.2 ω 1 0
  have h11 := h.2 ω 1 1
  rw [contrastPayoff_def, abs_le]
  constructor <;> linarith

/-- Entrywise measurability of a random $2 \times 2$ payoff matrix. -/
def MeasurablePayoff {Ω : Type*} [MeasurableSpace Ω] (A : Ω → PayoffMatrix2) : Prop :=
  ∀ i j, Measurable (fun ω ↦ A ω i j)

@[simp]
lemma measurablePayoff_iff {Ω : Type*} [MeasurableSpace Ω] (A : Ω → PayoffMatrix2) :
    MeasurablePayoff A ↔ ∀ i j, Measurable (fun ω ↦ A ω i j) :=
  Iff.rfl

lemma MeasurablePayoff.measurable_entry {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → PayoffMatrix2} (hA : MeasurablePayoff A) (i j : Fin 2) :
    Measurable (fun ω ↦ A ω i j) :=
  hA i j

lemma MeasurablePayoff.measurable_strategyPayoff {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → PayoffMatrix2} (hA : MeasurablePayoff A) (u v : ℝ) :
    Measurable (fun ω ↦ strategyPayoff (A ω) u v) := by
  have h00 := hA 0 0
  have h01 := hA 0 1
  have h10 := hA 1 0
  have h11 := hA 1 1
  simp only [strategyPayoff_eq]
  fun_prop

lemma MeasurablePayoff.measurable_strategyDiff {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → PayoffMatrix2} (hA : MeasurablePayoff A) (v : ℝ) :
    Measurable (fun ω ↦ strategyDiff (A ω) v) := by
  have h00 := hA 0 0
  have h01 := hA 0 1
  have h10 := hA 1 0
  have h11 := hA 1 1
  simp only [strategyDiff_eq]
  fun_prop

lemma MeasurablePayoff.measurable_contrastPayoff {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → PayoffMatrix2} (hA : MeasurablePayoff A) :
    Measurable (fun ω ↦ contrastPayoff (A ω)) := by
  have h00 := hA 0 0
  have h01 := hA 0 1
  have h10 := hA 1 0
  have h11 := hA 1 1
  simp only [contrastPayoff_def]
  fun_prop

lemma MeasurablePayoff.measurable_det {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → PayoffMatrix2} (hA : MeasurablePayoff A) :
    Measurable (fun ω ↦ (A ω).det) := by
  have h00 := hA 0 0
  have h01 := hA 0 1
  have h10 := hA 1 0
  have h11 := hA 1 1
  simp only [Matrix.det_fin_two]
  fun_prop

/-- Geometric mean $GM\langle X \rangle = \exp(\langle \log X \rangle)$ of a positive random
variable. -/
noncomputable def geomMean {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (X : Ω → ℝ) : ℝ :=
  Real.exp (∫ ω, Real.log (X ω) ∂ℙ)

/-- Expected logarithmic payoff
$Q(u, v) = \langle \log(\mathbf{u} \cdot \mathbf{A}\mathbf{v}) \rangle$. -/
noncomputable def expectedLogPayoff {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (u v : ℝ) : ℝ :=
  ∫ ω, Real.log (strategyPayoff (A ω) u v) ∂ℙ

lemma expectedLogPayoff_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (u v : ℝ) :
    expectedLogPayoff ℙ A u v = ∫ ω, Real.log (strategyPayoff (A ω) u v) ∂ℙ := by
  simp [expectedLogPayoff]

lemma geomMean_strategyPayoff_eq_exp {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (u v : ℝ) :
    geomMean ℙ (fun ω ↦ strategyPayoff (A ω) u v) = Real.exp (expectedLogPayoff ℙ A u v) := by
  simp [geomMean, expectedLogPayoff]

/-- A mixed strategy $\hat{\mathbf{x}} = (\hat{x}, 1 - \hat{x})$ with $\hat{x} \in [0, 1]$ is a
*stochastic Nash equilibrium* (SNE) if
$GM\langle \mathbf{x} \cdot \mathbf{A}\hat{\mathbf{x}} \rangle \le
GM\langle \hat{\mathbf{x}} \cdot \mathbf{A}\hat{\mathbf{x}} \rangle$ for all
$x \in [0, 1]$. -/
def IsSNE {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (A : Ω → PayoffMatrix2)
    (xHat : ℝ) : Prop :=
  xHat ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      geomMean ℙ (fun ω ↦ strategyPayoff (A ω) x xHat) ≤
        geomMean ℙ (fun ω ↦ strategyPayoff (A ω) xHat xHat)

/-- A mixed strategy $\hat{\mathbf{x}} = (\hat{x}, 1 - \hat{x})$ with $\hat{x} \in [0, 1]$ is a
*weak stochastic Nash equilibrium* (weak SNE) if
$GM\langle \mathbf{x} \cdot \mathbf{A}\hat{\mathbf{x}} \rangle =
GM\langle \hat{\mathbf{x}} \cdot \mathbf{A}\hat{\mathbf{x}} \rangle$ for all $x \in [0, 1]$. -/
def IsWeakSNE {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (A : Ω → PayoffMatrix2)
    (xHat : ℝ) : Prop :=
  xHat ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      geomMean ℙ (fun ω ↦ strategyPayoff (A ω) x xHat) =
        geomMean ℙ (fun ω ↦ strategyPayoff (A ω) xHat xHat)

/-- A mixed strategy $\hat{\mathbf{x}} = (\hat{x}, 1 - \hat{x})$ with $\hat{x} \in [0, 1]$ is a
*strong stochastic Nash equilibrium* (strong SNE) if
$GM\langle \mathbf{x} \cdot \mathbf{A}\hat{\mathbf{x}} \rangle <
GM\langle \hat{\mathbf{x}} \cdot \mathbf{A}\hat{\mathbf{x}} \rangle$ for all
$x \in [0, 1]$ with $x \ne \hat{x}$. -/
def IsStrongSNE {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (A : Ω → PayoffMatrix2)
    (xHat : ℝ) : Prop :=
  xHat ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ xHat →
      geomMean ℙ (fun ω ↦ strategyPayoff (A ω) x xHat) <
        geomMean ℙ (fun ω ↦ strategyPayoff (A ω) xHat xHat)

/-- A mixed strategy $\hat{\mathbf{x}} = (\hat{x}, 1 - \hat{x})$ with $\hat{x} \in [0, 1]$ is
*stochastically evolutionarily stable* (SES) if against every $x \in [0, 1]$ with $x \ne \hat{x}$,
either $Q(x, \hat{x}) < Q(\hat{x}, \hat{x})$, or $Q(x, \hat{x}) = Q(\hat{x}, \hat{x})$ and
$\left\langle \frac{\hat{\mathbf{x}} \cdot \mathbf{A}\mathbf{x} -
\mathbf{x} \cdot \mathbf{A}\mathbf{x}}{\hat{\mathbf{x}} \cdot \mathbf{A}\hat{\mathbf{x}}}
\right\rangle > 0$. -/
def IsSES {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω) (A : Ω → PayoffMatrix2)
    (xHat : ℝ) : Prop :=
  xHat ∈ Set.Icc (0 : ℝ) 1 ∧
    ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ xHat →
      expectedLogPayoff ℙ A x xHat < expectedLogPayoff ℙ A xHat xHat ∨
        (expectedLogPayoff ℙ A x xHat = expectedLogPayoff ℙ A xHat xHat ∧
          0 < ∫ ω, ((strategyPayoff (A ω) xHat x - strategyPayoff (A ω) x x) /
            strategyPayoff (A ω) xHat xHat) ∂ℙ)

lemma IsSNE.mem_Icc {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : Ω → PayoffMatrix2} {xHat : ℝ} (h : IsSNE ℙ A xHat) :
    xHat ∈ Set.Icc (0 : ℝ) 1 := h.1

lemma IsWeakSNE.mem_Icc {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : Ω → PayoffMatrix2} {xHat : ℝ} (h : IsWeakSNE ℙ A xHat) :
    xHat ∈ Set.Icc (0 : ℝ) 1 := h.1

lemma IsStrongSNE.mem_Icc {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : Ω → PayoffMatrix2} {xHat : ℝ} (h : IsStrongSNE ℙ A xHat) :
    xHat ∈ Set.Icc (0 : ℝ) 1 := h.1

lemma IsSES.mem_Icc {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : Ω → PayoffMatrix2} {xHat : ℝ} (h : IsSES ℙ A xHat) :
    xHat ∈ Set.Icc (0 : ℝ) 1 := h.1

lemma isSES_iff_expectedLogPayoff {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (xHat : ℝ) :
    IsSES ℙ A xHat ↔
      xHat ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ xHat →
          expectedLogPayoff ℙ A x xHat < expectedLogPayoff ℙ A xHat xHat ∨
            (expectedLogPayoff ℙ A x xHat = expectedLogPayoff ℙ A xHat xHat ∧
              0 < ∫ ω, ((strategyPayoff (A ω) xHat x - strategyPayoff (A ω) x x) /
                strategyPayoff (A ω) xHat xHat) ∂ℙ) :=
  Iff.rfl

lemma isSNE_iff_expectedLogPayoff {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (xHat : ℝ) :
    IsSNE ℙ A xHat ↔
      xHat ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          expectedLogPayoff ℙ A x xHat ≤ expectedLogPayoff ℙ A xHat xHat := by
  simp only [IsSNE, geomMean_strategyPayoff_eq_exp, Real.exp_le_exp]

lemma isWeakSNE_iff_expectedLogPayoff {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (xHat : ℝ) :
    IsWeakSNE ℙ A xHat ↔
      xHat ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          expectedLogPayoff ℙ A x xHat = expectedLogPayoff ℙ A xHat xHat := by
  simp only [IsWeakSNE, geomMean_strategyPayoff_eq_exp, Real.exp_eq_exp]

lemma isStrongSNE_iff_expectedLogPayoff {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) (xHat : ℝ) :
    IsStrongSNE ℙ A xHat ↔
      xHat ∈ Set.Icc (0 : ℝ) 1 ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, x ≠ xHat →
          expectedLogPayoff ℙ A x xHat < expectedLogPayoff ℙ A xHat xHat := by
  simp only [IsStrongSNE, geomMean_strategyPayoff_eq_exp, Real.exp_lt_exp]

/-- Every strong SNE is stochastically evolutionarily stable (SES). -/
theorem IsStrongSNE.isSES {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : Ω → PayoffMatrix2} {xHat : ℝ} (h : IsStrongSNE ℙ A xHat) :
    IsSES ℙ A xHat := by
  rw [isStrongSNE_iff_expectedLogPayoff] at h
  exact ⟨h.1, fun x hx hne ↦ Or.inl (h.2 x hx hne)⟩

/-- Every stochastically evolutionarily stable (SES) strategy is a SNE. -/
theorem IsSES.isSNE {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : Ω → PayoffMatrix2} {xHat : ℝ} (h : IsSES ℙ A xHat) :
    IsSNE ℙ A xHat := by
  rw [isSNE_iff_expectedLogPayoff]
  refine ⟨h.1, fun x hx ↦ ?_⟩
  by_cases hne : x = xHat
  · subst hne; exact le_rfl
  · rcases h.2 x hx hne with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq

/-- Every strong SNE is a SNE. -/
theorem IsStrongSNE.isSNE {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : Ω → PayoffMatrix2} {xHat : ℝ} (h : IsStrongSNE ℙ A xHat) :
    IsSNE ℙ A xHat :=
  h.isSES.isSNE

/-- Every weak SNE is a SNE. -/
theorem IsWeakSNE.isSNE {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : Ω → PayoffMatrix2} {xHat : ℝ} (h : IsWeakSNE ℙ A xHat) :
    IsSNE ℙ A xHat :=
  ⟨h.1, fun x hx ↦ le_of_eq (h.2 x hx)⟩

/-- A weak SNE is never a strong SNE because $[0, 1]$ contains a strategy distinct
from $\hat{x}$. -/
theorem IsWeakSNE.not_isStrongSNE {Ω : Type*} [MeasurableSpace Ω] {ℙ : Measure Ω}
    {A : Ω → PayoffMatrix2} {xHat : ℝ} (h : IsWeakSNE ℙ A xHat) :
    ¬ IsStrongSNE ℙ A xHat := by
  intro hs
  by_cases h0 : xHat = 0
  · subst h0
    have hlt := hs.2 1 ⟨zero_le_one, le_rfl⟩ one_ne_zero
    have heq := h.2 1 ⟨zero_le_one, le_rfl⟩
    linarith
  · have hlt := hs.2 0 ⟨le_rfl, zero_le_one⟩ (Ne.symm h0)
    have heq := h.2 0 ⟨le_rfl, zero_le_one⟩
    linarith

/-- Stability index
$D = \left\langle \frac{(\mathbf{z} \cdot \mathbf{A}\mathbf{z})^2}{\det \mathbf{A}} \right\rangle$,
using Lean division $0 / 0 = 0$ when $\det \mathbf{A} = 0$. -/
noncomputable def stabilityIndexD {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) : ℝ :=
  ∫ ω, ((contrastPayoff (A ω)) ^ 2 / (A ω).det) ∂ℙ

lemma stabilityIndexD_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) :
    stabilityIndexD ℙ A = ∫ ω, ((contrastPayoff (A ω)) ^ 2 / (A ω).det) ∂ℙ := by
  simp [stabilityIndexD]

/-- Third-order coefficient $G = \left\langle \frac{(\mathbf{z} \cdot \mathbf{A}\mathbf{z})^3}
{(\det \mathbf{A})^2} (a_{11} - a_{12}) \right\rangle$. -/
noncomputable def thirdOrderIndexG {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) : ℝ :=
  ∫ ω, ((contrastPayoff (A ω)) ^ 3 / ((A ω).det) ^ 2 * (A ω 0 0 - A ω 0 1)) ∂ℙ

lemma thirdOrderIndexG_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) :
    thirdOrderIndexG ℙ A =
      ∫ ω, ((contrastPayoff (A ω)) ^ 3 / ((A ω).det) ^ 2 * (A ω 0 0 - A ω 0 1)) ∂ℙ := by
  simp [thirdOrderIndexG]

/-- Third-order coefficient $H = \left\langle \frac{(\mathbf{z} \cdot \mathbf{A}\mathbf{z})^3}
{(\det \mathbf{A})^2} (a_{21} - a_{22}) \right\rangle$. -/
noncomputable def thirdOrderIndexH {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) : ℝ :=
  ∫ ω, ((contrastPayoff (A ω)) ^ 3 / ((A ω).det) ^ 2 * (A ω 1 0 - A ω 1 1)) ∂ℙ

lemma thirdOrderIndexH_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) :
    thirdOrderIndexH ℙ A =
      ∫ ω, ((contrastPayoff (A ω)) ^ 3 / ((A ω).det) ^ 2 * (A ω 1 0 - A ω 1 1)) ∂ℙ := by
  simp [thirdOrderIndexH]

/-- Critical threshold $\hat{u} = \left\langle \frac{\alpha^3 \beta}{(\det \mathbf{A})^2}
\right\rangle / \left\langle \frac{\alpha^4}{(\det \mathbf{A})^2} \right\rangle$ with
$\alpha = \mathbf{z} \cdot \mathbf{A}\mathbf{z}$ and $\beta = a_{22} - a_{21}$. -/
noncomputable def criticalThresholdU {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) : ℝ :=
  (∫ ω, ((contrastPayoff (A ω)) ^ 3 * (A ω 1 1 - A ω 1 0) / ((A ω).det) ^ 2) ∂ℙ) /
    (∫ ω, ((contrastPayoff (A ω)) ^ 4 / ((A ω).det) ^ 2) ∂ℙ)

lemma criticalThresholdU_def {Ω : Type*} [MeasurableSpace Ω] (ℙ : Measure Ω)
    (A : Ω → PayoffMatrix2) :
    criticalThresholdU ℙ A =
      (∫ ω, ((contrastPayoff (A ω)) ^ 3 * (A ω 1 1 - A ω 1 0) / ((A ω).det) ^ 2) ∂ℙ) /
        (∫ ω, ((contrastPayoff (A ω)) ^ 4 / ((A ω).det) ^ 2) ∂ℙ) := by
  simp [criticalThresholdU]

end Papers.arxiv_2310_16501

end
