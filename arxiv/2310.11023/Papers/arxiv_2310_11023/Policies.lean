module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chung-Han Hsieh, Xin-Yu Wang, "Robust
   Trading in a Generalized Lattice Market", arXiv:2310.11023 (v1),
   https://arxiv.org/abs/2310.11023v1, DOI: https://doi.org/10.1016/j.jedc.2025.105083. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Cantelli
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2310_11023.LatticeMarket

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Probability.Moments.Variance

/-!
# Multi-Double Linear Policies, Survivability, Probabilistic Positivity, and Gain-Loss Preliminaries

This module formalizes under standard Lean axioms the multi-double linear trading policies,
recursive long-short account dynamics, robust positive expectation (RPE) property, survivability,
probabilistic positivity, zero-weight gain-loss behavior, and expected logarithmic growth
identities from Chung-Han Hsieh and Xin-Yu Wang, *Robust Trading in a Generalized Lattice Market*
(`arXiv:2310.11023v1`).

## Main declarations

- `Papers.arxiv_2310_11023.DoubleLinearPolicy`,
  `Papers.arxiv_2310_11023.IsAdmissiblePolicy`,
  `Papers.arxiv_2310_11023.IsInteriorPolicy`: parameter structure $(\alpha, w, v, V_0, r_f)$
  and admissibility / interiority predicates for $n$-asset multi-double linear policies.
- `Papers.arxiv_2310_11023.assetInitValue`, `Papers.arxiv_2310_11023.longFactor`,
  `Papers.arxiv_2310_11023.shortFactor`, `Papers.arxiv_2310_11023.longAccount`,
  `Papers.arxiv_2310_11023.shortAccount`, `Papers.arxiv_2310_11023.longPolicy`,
  `Papers.arxiv_2310_11023.shortPolicy`, `Papers.arxiv_2310_11023.assetPolicy`,
  `Papers.arxiv_2310_11023.totalAccount`: multi-double linear trading policies, growth factors,
  and closed-form and recursive long-short account value dynamics.
- `Papers.arxiv_2310_11023.cumGainLoss`, `Papers.arxiv_2310_11023.expectedGainLoss`,
  `Papers.arxiv_2310_11023.HasRPE`: cumulative trading gain-loss $\mathcal{G}(k)$, expected
  cumulative gain-loss $\overline{\mathcal{G}}(k)$, and the robust positive expectation property,
  along with $L^2(\mu)$ and Bochner integrability results on binary lattice processes.
- `Papers.arxiv_2310_11023.survivability_nonneg_of_binary`,
  `Papers.arxiv_2310_11023.lemma_survivability_nonneg`,
  `Papers.arxiv_2310_11023.lemma_survivability_pos`,
  `Papers.arxiv_2310_11023.totalAccount_pos_ae_of_interior`: almost-sure nonnegativity and
  strict positivity (no bankruptcy) of long, short, and overall account values.
- `Papers.arxiv_2310_11023.lemma_probabilistic_positivity`,
  `Papers.arxiv_2310_11023.lemma_probabilistic_positivity_gainLoss`: Cantelli--Paley--Zygmund
  lower bounds on $\mathbb{P}(V(k) > \theta \mathbb{E}[V(k)])$ and
  $\mathbb{P}(\mathcal{G}(k) > \theta \overline{\mathcal{G}}(k) - (1 - \theta) V_0)$.
- `Papers.arxiv_2310_11023.lemma_zero_weight_gain_loss`,
  `Papers.arxiv_2310_11023.lemma_zero_weight_gain_loss_rf_zero`: deterministic gain-loss
  formulas when all asset weights vanish ($w_i = 0$).
- `Papers.arxiv_2310_11023.expectedUpCount`,
  `Papers.arxiv_2310_11023.expectedUpCount_nonneg`,
  `Papers.arxiv_2310_11023.expectedUpCount_le`,
  `Papers.arxiv_2310_11023.lemma_sum_expected_log_long`,
  `Papers.arxiv_2310_11023.lemma_sum_expected_log_short`,
  `Papers.arxiv_2310_11023.lemma_sum_expected_log_long_rf`: expected upward return count
  $\mathbb{E}[H_i(k)]$ and exact linear decomposition of summed expected logarithmic returns.
- `Papers.arxiv_2310_11023.nontrivialTwoAssetPolicy`,
  `Papers.arxiv_2310_11023.nontrivialTwoAssetPolicy_interior`: concrete non-degenerate
  2-asset interior policy benchmark witnessing joint hypothesis satisfiability.

## Source correspondence

- Section 2.2: `DoubleLinearPolicy`, `IsAdmissiblePolicy`, `IsInteriorPolicy`, `assetInitValue`,
  `longFactor`, `shortFactor`, `longAccount`, `shortAccount`, `longPolicy`, `shortPolicy`,
  `assetPolicy`, `totalAccount`, `longAccount_zero`, `shortAccount_zero`, `longAccount_succ`,
  `shortAccount_succ`, `totalAccount_zero`, `totalAccount_eq_sum_factors`.
- Section 2.3, Definition 2.1: `cumGainLoss`, `expectedGainLoss`,
  `HasRPE`, `expectedGainLoss_eq_integral_cumGainLoss`.
- Section 3.1, Lemma 3.1: `survivability_nonneg_of_binary`,
  `lemma_survivability_nonneg`, `lemma_survivability_pos`, `totalAccount_pos_ae_of_interior`.
- Section 3.1, Lemma 3.2:
  `lemma_probabilistic_positivity`.
- Section 3.2, gain-loss rewrite and Lemma 3.3:
  `lemma_probabilistic_positivity_gainLoss`, `lemma_zero_weight_gain_loss`,
  `lemma_zero_weight_gain_loss_rf_zero`.
- Section 3.2, Lemma 3.5:
  `expectedUpCount`, `expectedUpCount_nonneg`, `expectedUpCount_le`,
  `lemma_sum_expected_log_long`, `lemma_sum_expected_log_short`,
  `lemma_sum_expected_log_long_rf`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2310_11023

section PolicyDefinitions

/-- Parameter tuple $(\alpha, w, v, V_0, r_f)$ for an $n$-asset multi-double linear trading
policy, comprising the long-position capital fraction $\alpha$, asset weight vector $w$, initial
asset allocation weights $v$, initial account value $V_0$, and per-period risk-free rate $r_f$. -/
@[ext]
structure DoubleLinearPolicy (n : ℕ) where
  /-- Fraction $\alpha \in [0, 1]$ of initial asset capital allocated to long positions. -/
  α : ℝ
  /-- Trading weight $w_i \in [0, 1]$ for each asset $i$. -/
  w : Fin n → ℝ
  /-- Initial portfolio allocation fraction $v_i \in [0, 1]$ for each asset $i$. -/
  v : Fin n → ℝ
  /-- Initial total account value $V_0 > 0$. -/
  v₀ : ℝ
  /-- Per-period risk-free interest rate $r_f \ge 0$. -/
  rf : ℝ

/-- Admissibility predicate for a multi-double linear policy: $\alpha \in [0, 1]$, $w_i \in [0, 1]$
and $v_i \in [0, 1]$ for all $i$, $\sum_{i=1}^n v_i = 1$, $V_0 > 0$, and $r_f \ge 0$. -/
@[expose]
def IsAdmissiblePolicy {n : ℕ} (pol : DoubleLinearPolicy n) : Prop :=
  pol.α ∈ Set.Icc 0 1 ∧ (∀ i, pol.w i ∈ Set.Icc 0 1) ∧
    (∀ i, pol.v i ∈ Set.Icc 0 1) ∧ (∑ i, pol.v i = 1) ∧ 0 < pol.v₀ ∧ 0 ≤ pol.rf

/-- Unfolding equality for `IsAdmissiblePolicy`. -/
theorem isAdmissiblePolicy_def {n : ℕ} (pol : DoubleLinearPolicy n) :
    IsAdmissiblePolicy pol =
      (pol.α ∈ Set.Icc 0 1 ∧ (∀ i, pol.w i ∈ Set.Icc 0 1) ∧
        (∀ i, pol.v i ∈ Set.Icc 0 1) ∧ (∑ i, pol.v i = 1) ∧ 0 < pol.v₀ ∧ 0 ≤ pol.rf) :=
  rfl

theorem isAdmissiblePolicy_iff {n : ℕ} (pol : DoubleLinearPolicy n) :
    IsAdmissiblePolicy pol ↔
      (pol.α ∈ Set.Icc 0 1 ∧ (∀ i, pol.w i ∈ Set.Icc 0 1) ∧
        (∀ i, pol.v i ∈ Set.Icc 0 1) ∧ (∑ i, pol.v i = 1) ∧ 0 < pol.v₀ ∧ 0 ≤ pol.rf) :=
  Iff.rfl

/-- Interior multi-double linear policy predicate: $\alpha \in (0, 1)$, $w_i \in (0, 1)$ for all
$i$, $v_i \in [0, 1]$ for all $i$, $\sum_{i=1}^n v_i = 1$, $V_0 > 0$, and $r_f \ge 0$. -/
@[expose]
def IsInteriorPolicy {n : ℕ} (pol : DoubleLinearPolicy n) : Prop :=
  pol.α ∈ Set.Ioo 0 1 ∧ (∀ i, pol.w i ∈ Set.Ioo 0 1) ∧
    (∀ i, pol.v i ∈ Set.Icc 0 1) ∧ (∑ i, pol.v i = 1) ∧ 0 < pol.v₀ ∧ 0 ≤ pol.rf

/-- Unfolding equality for `IsInteriorPolicy`. -/
theorem isInteriorPolicy_def {n : ℕ} (pol : DoubleLinearPolicy n) :
    IsInteriorPolicy pol =
      (pol.α ∈ Set.Ioo 0 1 ∧ (∀ i, pol.w i ∈ Set.Ioo 0 1) ∧
        (∀ i, pol.v i ∈ Set.Icc 0 1) ∧ (∑ i, pol.v i = 1) ∧ 0 < pol.v₀ ∧ 0 ≤ pol.rf) :=
  rfl

theorem isInteriorPolicy_iff {n : ℕ} (pol : DoubleLinearPolicy n) :
    IsInteriorPolicy pol ↔
      (pol.α ∈ Set.Ioo 0 1 ∧ (∀ i, pol.w i ∈ Set.Ioo 0 1) ∧
        (∀ i, pol.v i ∈ Set.Icc 0 1) ∧ (∑ i, pol.v i = 1) ∧ 0 < pol.v₀ ∧ 0 ≤ pol.rf) :=
  Iff.rfl

/-- Every interior multi-double linear policy is admissible. -/
lemma IsInteriorPolicy.isAdmissiblePolicy {n : ℕ} {pol : DoubleLinearPolicy n}
    (h : IsInteriorPolicy pol) : IsAdmissiblePolicy pol :=
  ⟨Set.Ioo_subset_Icc_self h.1, fun i ↦ Set.Ioo_subset_Icc_self (h.2.1 i), h.2.2⟩

/-- Any admissible policy allocates strictly positive initial capital $v_i > 0$ to at least
one asset $i$ (since $\sum_i v_i = 1$). -/
lemma IsAdmissiblePolicy.exists_v_pos {n : ℕ} {pol : DoubleLinearPolicy n}
    (h : IsAdmissiblePolicy pol) : ∃ i, 0 < pol.v i := by
  by_contra! hle
  have hzero : ∀ i, pol.v i = 0 := fun i ↦ le_antisymm (hle i) (h.2.2.1 i).1
  have hsum : ∑ i, pol.v i = 0 := Finset.sum_eq_zero fun i _ ↦ hzero i
  linarith [h.2.2.2.1]

/-- Initial capital $V_{i,0} = v_i V_0$ allocated to asset $i$. -/
@[expose]
def assetInitValue {n : ℕ} (pol : DoubleLinearPolicy n) (i : Fin n) : ℝ :=
  pol.v i * pol.v₀

/-- Cumulative long-position growth factor
$R_{i+}(k) = \prod_{j=0}^{k-1} ((1 + r_f) + w_i (X_i(j) - r_f))$ for asset $i$ up to stage $k$. -/
@[expose]
def longFactor {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) : ℝ :=
  ∏ j ∈ Finset.range k, ((1 + pol.rf) + pol.w i * (X i j ω - pol.rf))

/-- Cumulative short-position growth factor
$R_{i-}(k) = \prod_{j=0}^{k-1} (1 - w_i X_i(j))$ for asset $i$ up to stage $k$. -/
@[expose]
def shortFactor {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) : ℝ :=
  ∏ j ∈ Finset.range k, (1 - pol.w i * X i j ω)

/-- Long-position account value $V_{i,L}(k) = \alpha V_{i,0} R_{i+}(k)$ for asset $i$ at stage
$k$. -/
def longAccount {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) : ℝ :=
  pol.α * assetInitValue pol i * longFactor pol X i k ω

/-- Short-position account value $V_{i,S}(k) = (1 - \alpha) V_{i,0} R_{i-}(k)$ for asset $i$ at
stage $k$. -/
def shortAccount {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) : ℝ :=
  (1 - pol.α) * assetInitValue pol i * shortFactor pol X i k ω

/-- Linear long-position trading policy $\pi_{i,L}(k) = w_i V_{i,L}(k)$ for asset $i$ at stage
$k$. -/
def longPolicy {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) : ℝ :=
  pol.w i * longAccount pol X i k ω

/-- Linear short-position trading policy $\pi_{i,S}(k) = -w_i V_{i,S}(k)$ for asset $i$ at stage
$k$. -/
def shortPolicy {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) : ℝ :=
  -pol.w i * shortAccount pol X i k ω

/-- Combined double linear trading policy $\pi_i(k) = \pi_{i,L}(k) + \pi_{i,S}(k)$ for asset $i$
at stage $k$. -/
def assetPolicy {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) : ℝ :=
  longPolicy pol X i k ω + shortPolicy pol X i k ω

/-- Overall portfolio account value $V(k) = \sum_{i=1}^n (V_{i,L}(k) + V_{i,S}(k))$ at stage
$k$. -/
def totalAccount {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  ∑ i : Fin n, (longAccount pol X i k ω + shortAccount pol X i k ω)

@[simp]
theorem longFactor_zero {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) : longFactor pol X i 0 ω = 1 := by
  change (∏ j ∈ Finset.range 0, ((1 + pol.rf) + pol.w i * (X i j ω - pol.rf))) = 1
  simp

@[simp]
theorem shortFactor_zero {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) : shortFactor pol X i 0 ω = 1 := by
  change (∏ j ∈ Finset.range 0, (1 - pol.w i * X i j ω)) = 1
  simp

/-- One-step multiplicative update for `longFactor`. -/
theorem longFactor_succ {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) :
    longFactor pol X i (k + 1) ω =
      longFactor pol X i k ω * ((1 + pol.rf) + pol.w i * (X i k ω - pol.rf)) := by
  change (∏ j ∈ Finset.range (k + 1), ((1 + pol.rf) + pol.w i * (X i j ω - pol.rf))) = _
  rw [Finset.prod_range_succ]
  rfl

/-- One-step multiplicative update for `shortFactor`. -/
theorem shortFactor_succ {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) :
    shortFactor pol X i (k + 1) ω =
      shortFactor pol X i k ω * (1 - pol.w i * X i k ω) := by
  change (∏ j ∈ Finset.range (k + 1), (1 - pol.w i * X i j ω)) = _
  rw [Finset.prod_range_succ]
  rfl

/-- Initial long-position account value $V_{i,L}(0) = \alpha V_{i,0}$. -/
theorem longAccount_zero {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) :
    longAccount pol X i 0 ω = pol.α * assetInitValue pol i := by
  change pol.α * assetInitValue pol i * longFactor pol X i 0 ω = _
  rw [longFactor_zero, mul_one]

/-- Initial short-position account value $V_{i,S}(0) = (1 - \alpha) V_{i,0}$. -/
theorem shortAccount_zero {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (ω : Ω) :
    shortAccount pol X i 0 ω = (1 - pol.α) * assetInitValue pol i := by
  change (1 - pol.α) * assetInitValue pol i * shortFactor pol X i 0 ω = _
  rw [shortFactor_zero, mul_one]

/-- Recursive long-position account value dynamics
$V_{i,L}(k+1) = V_{i,L}(k) + \pi_{i,L}(k) X_i(k) + (V_{i,L}(k) - \pi_{i,L}(k)) r_f$. -/
theorem longAccount_succ {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) :
    longAccount pol X i (k + 1) ω =
      longAccount pol X i k ω + longPolicy pol X i k ω * X i k ω +
        (longAccount pol X i k ω - longPolicy pol X i k ω) * pol.rf := by
  change pol.α * assetInitValue pol i * longFactor pol X i (k + 1) ω = _
  rw [longFactor_succ]
  dsimp [longAccount, longPolicy]
  ring

/-- Recursive short-position account value dynamics
$V_{i,S}(k+1) = V_{i,S}(k) + \pi_{i,S}(k) X_i(k)$. -/
theorem shortAccount_succ {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) (ω : Ω) :
    shortAccount pol X i (k + 1) ω =
      shortAccount pol X i k ω + shortPolicy pol X i k ω * X i k ω := by
  change (1 - pol.α) * assetInitValue pol i * shortFactor pol X i (k + 1) ω = _
  rw [shortFactor_succ]
  dsimp [shortAccount, shortPolicy]
  ring

/-- Initial overall portfolio account value $V(0) = V_0$ for any admissible policy. -/
theorem totalAccount_zero {n : ℕ} {pol : DoubleLinearPolicy n} (hpol : IsAdmissiblePolicy pol)
    {Ω : Type*} (X : Fin n → ℕ → Ω → ℝ) (ω : Ω) :
    totalAccount pol X 0 ω = pol.v₀ := by
  simp only [totalAccount, longAccount_zero, shortAccount_zero, assetInitValue]
  have hterm : ∀ i : Fin n,
      pol.α * (pol.v i * pol.v₀) + (1 - pol.α) * (pol.v i * pol.v₀) = pol.v i * pol.v₀ := by
    intro i
    ring
  simp_rw [hterm, ← Finset.sum_mul, hpol.2.2.2.1, one_mul]

/-- Closed-form decomposition of the overall account value
$V(k) = \sum_{i=1}^n V_{i,0} (\alpha R_{i+}(k) + (1 - \alpha) R_{i-}(k))$. -/
theorem totalAccount_eq_sum_factors {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    totalAccount pol X k ω =
      ∑ i : Fin n, assetInitValue pol i *
        (pol.α * longFactor pol X i k ω + (1 - pol.α) * shortFactor pol X i k ω) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [longAccount, shortAccount]
  ring

end PolicyDefinitions

section GainLossAndRPE

/-- Cumulative trading gain-loss function $\mathcal{G}(k) = V(k) - V_0$ up to stage $k$. -/
def cumGainLoss {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  totalAccount pol X k ω - pol.v₀

/-- Expected cumulative trading gain-loss function
$\overline{\mathcal{G}}(k) = \mathbb{E}[V(k)] - V_0$ up to stage $k$. -/
noncomputable def expectedGainLoss {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (pol : DoubleLinearPolicy n) (X : Fin n → ℕ → Ω → ℝ) (k : ℕ) : ℝ :=
  (∫ ω, totalAccount pol X k ω ∂μ) - pol.v₀

/-- Closed-form decomposition of cumulative gain-loss
$\mathcal{G}(k) = \sum_{i=1}^n V_{i,0} (\alpha R_{i+}(k) + (1 - \alpha) R_{i-}(k) - 1)$
for any admissible policy. -/
theorem cumGainLoss_eq_sum_factors {n : ℕ} {pol : DoubleLinearPolicy n}
    (hpol : IsAdmissiblePolicy pol) {Ω : Type*} (X : Fin n → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    cumGainLoss pol X k ω =
      ∑ i : Fin n, assetInitValue pol i *
        (pol.α * longFactor pol X i k ω + (1 - pol.α) * shortFactor pol X i k ω - 1) := by
  have hv₀ : pol.v₀ = ∑ i : Fin n, assetInitValue pol i := by
    simp only [assetInitValue, ← Finset.sum_mul, hpol.2.2.2.1, one_mul]
  rw [cumGainLoss, totalAccount_eq_sum_factors, hv₀, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Robust positive expectation (RPE) property of a multi-double linear trading policy:
$\overline{\mathcal{G}}(k) > 0$ and $\mathcal{G}(k) \in L^2(\mu)$ for all $k > 1$. -/
@[expose]
def HasRPE {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (pol : DoubleLinearPolicy n) (X : Fin n → ℕ → Ω → ℝ) : Prop :=
  (∀ k > 1, 0 < expectedGainLoss μ pol X k) ∧ (∀ k > 1, MemLp (cumGainLoss pol X k) 2 μ)

/-- Unfolding equality for `HasRPE`. -/
theorem hasRPE_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (pol : DoubleLinearPolicy n) (X : Fin n → ℕ → Ω → ℝ) :
    HasRPE μ pol X =
      ((∀ k > 1, 0 < expectedGainLoss μ pol X k) ∧ (∀ k > 1, MemLp (cumGainLoss pol X k) 2 μ)) :=
  rfl

theorem hasRPE_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (pol : DoubleLinearPolicy n) (X : Fin n → ℕ → Ω → ℝ) :
    HasRPE μ pol X ↔
      ((∀ k > 1, 0 < expectedGainLoss μ pol X k) ∧ (∀ k > 1, MemLp (cumGainLoss pol X k) 2 μ)) :=
  Iff.rfl

/-- Agreement of `expectedGainLoss μ pol X k` with the expectation $\mathbb{E}[\mathcal{G}(k)]$. -/
theorem expectedGainLoss_eq_integral_cumGainLoss {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (pol : DoubleLinearPolicy n)
    {X : Fin n → ℕ → Ω → ℝ} (k : ℕ) (hint : Integrable (totalAccount pol X k) μ) :
    expectedGainLoss μ pol X k = ∫ ω, cumGainLoss pol X k ω ∂μ := by
  simp only [expectedGainLoss, cumGainLoss]
  rw [integral_sub hint (integrable_const pol.v₀), integral_const, probReal_univ, one_smul]

private lemma measurable_prod_range {Ω : Type*} [MeasurableSpace Ω] {f : ℕ → Ω → ℝ}
    (hf : ∀ j, Measurable (f j)) (k : ℕ) :
    Measurable (fun ω ↦ ∏ j ∈ Finset.range k, f j ω) := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty]
    exact measurable_const
  | succ k ih =>
    simp_rw [Finset.prod_range_succ]
    exact ih.mul (hf k)

private lemma memLp_prod_range_binary {n m : ℕ} (cfg : LatticeConfig n m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k))
    (hbin : ∀ i k, ∀ᵐ ω ∂μ, X i k ω = cfg.u i ∨ X i k ω = cfg.d i)
    (g : ℝ → ℝ) (hg : Continuous g) (i : Fin n) (k : ℕ) :
    MemLp (fun ω ↦ ∏ j ∈ Finset.range k, g (X i j ω)) 2 μ := by
  let M : ℝ := max |g (cfg.u i)| |g (cfg.d i)|
  have hM : 0 ≤ M := le_trans (abs_nonneg _) (le_max_left _ _)
  have hbin_i : ∀ᵐ ω ∂μ, ∀ j, X i j ω = cfg.u i ∨ X i j ω = cfg.d i := ae_all_iff.mpr (hbin i)
  refine MemLp.of_bound
    (measurable_prod_range (fun j ↦ hg.measurable.comp (hmeas i j)) k).aestronglyMeasurable
    (M ^ k) ?_
  filter_upwards [hbin_i] with ω hω
  rw [Real.norm_eq_abs]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, abs_mul, pow_succ]
    refine mul_le_mul ih ?_ (abs_nonneg _) (pow_nonneg hM k)
    rcases hω k with hu | hd
    · rw [hu]
      exact le_max_left _ _
    · rw [hd]
      exact le_max_right _ _

/-- Measurability of `longFactor pol X i k` when all returns $X_i(s)$ are measurable. -/
theorem measurable_longFactor {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k)) (i : Fin n) (k : ℕ) :
    Measurable (longFactor pol X i k) :=
  measurable_prod_range
    (fun j ↦ (by fun_prop : Continuous fun x ↦
      (1 + pol.rf) + pol.w i * (x - pol.rf)).measurable.comp (hmeas i j)) k

/-- Measurability of `shortFactor pol X i k` when all returns $X_i(s)$ are measurable. -/
theorem measurable_shortFactor {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k)) (i : Fin n) (k : ℕ) :
    Measurable (shortFactor pol X i k) :=
  measurable_prod_range
    (fun j ↦ (by fun_prop : Continuous fun x ↦ 1 - pol.w i * x).measurable.comp (hmeas i j)) k

/-- Measurability of `longAccount pol X i k` when all returns $X_i(s)$ are measurable. -/
theorem measurable_longAccount {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*} [MeasurableSpace Ω]
    {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k)) (i : Fin n) (k : ℕ) :
    Measurable (longAccount pol X i k) :=
  measurable_const.mul (measurable_longFactor pol hmeas i k)

/-- Measurability of `shortAccount pol X i k` when all returns $X_i(s)$ are measurable. -/
theorem measurable_shortAccount {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k))
    (i : Fin n) (k : ℕ) :
    Measurable (shortAccount pol X i k) :=
  measurable_const.mul (measurable_shortFactor pol hmeas i k)

/-- Measurability of `totalAccount pol X k` when all returns $X_i(s)$ are measurable. -/
theorem measurable_totalAccount {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k)) (k : ℕ) :
    Measurable (totalAccount pol X k) :=
  Finset.measurable_sum Finset.univ fun i _ ↦
    (measurable_longAccount pol hmeas i k).add (measurable_shortAccount pol hmeas i k)

/-- Measurability of `cumGainLoss pol X k` when all returns $X_i(s)$ are measurable. -/
theorem measurable_cumGainLoss {n : ℕ} (pol : DoubleLinearPolicy n) {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k)) (k : ℕ) :
    Measurable (cumGainLoss pol X k) :=
  (measurable_totalAccount pol hmeas k).sub measurable_const

/-- Square-integrability of `longFactor pol X i k` on any binary return process. -/
theorem memLp_longFactor {n m : ℕ} (cfg : LatticeConfig n m) (pol : DoubleLinearPolicy n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k))
    (hbin : ∀ i k, ∀ᵐ ω ∂μ, X i k ω = cfg.u i ∨ X i k ω = cfg.d i) (i : Fin n) (k : ℕ) :
    MemLp (longFactor pol X i k) 2 μ :=
  memLp_prod_range_binary cfg μ hmeas hbin
    (fun x ↦ (1 + pol.rf) + pol.w i * (x - pol.rf)) (by fun_prop) i k

/-- Square-integrability of `shortFactor pol X i k` on any binary return process. -/
theorem memLp_shortFactor {n m : ℕ} (cfg : LatticeConfig n m) (pol : DoubleLinearPolicy n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k))
    (hbin : ∀ i k, ∀ᵐ ω ∂μ, X i k ω = cfg.u i ∨ X i k ω = cfg.d i) (i : Fin n) (k : ℕ) :
    MemLp (shortFactor pol X i k) 2 μ :=
  memLp_prod_range_binary cfg μ hmeas hbin (fun x ↦ 1 - pol.w i * x) (by fun_prop) i k

/-- Square-integrability of `totalAccount pol X k` on any binary return process. -/
theorem memLp_totalAccount {n m : ℕ} (cfg : LatticeConfig n m) (pol : DoubleLinearPolicy n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k))
    (hbin : ∀ i k, ∀ᵐ ω ∂μ, X i k ω = cfg.u i ∨ X i k ω = cfg.d i) (k : ℕ) :
    MemLp (totalAccount pol X k) 2 μ := by
  change MemLp (fun ω ↦ ∑ i : Fin n, (longAccount pol X i k ω + shortAccount pol X i k ω)) 2 μ
  refine memLp_finsetSum Finset.univ fun i _ ↦ ?_
  exact ((memLp_longFactor cfg pol μ hmeas hbin i k).const_mul _).add
    ((memLp_shortFactor cfg pol μ hmeas hbin i k).const_mul _)

/-- Square-integrability of `cumGainLoss pol X k` on any binary return process. -/
theorem memLp_cumGainLoss {n m : ℕ} (cfg : LatticeConfig n m) (pol : DoubleLinearPolicy n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k))
    (hbin : ∀ i k, ∀ᵐ ω ∂μ, X i k ω = cfg.u i ∨ X i k ω = cfg.d i) (k : ℕ) :
    MemLp (cumGainLoss pol X k) 2 μ :=
  (memLp_totalAccount cfg pol μ hmeas hbin k).sub (memLp_const pol.v₀)

/-- Bochner integrability of `longFactor pol X i k` on any binary return process. -/
theorem integrable_longFactor {n m : ℕ} (cfg : LatticeConfig n m) (pol : DoubleLinearPolicy n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k))
    (hbin : ∀ i k, ∀ᵐ ω ∂μ, X i k ω = cfg.u i ∨ X i k ω = cfg.d i) (i : Fin n) (k : ℕ) :
    Integrable (longFactor pol X i k) μ :=
  (memLp_longFactor cfg pol μ hmeas hbin i k).integrable one_le_two

/-- Bochner integrability of `shortFactor pol X i k` on any binary return process. -/
theorem integrable_shortFactor {n m : ℕ} (cfg : LatticeConfig n m) (pol : DoubleLinearPolicy n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k))
    (hbin : ∀ i k, ∀ᵐ ω ∂μ, X i k ω = cfg.u i ∨ X i k ω = cfg.d i) (i : Fin n) (k : ℕ) :
    Integrable (shortFactor pol X i k) μ :=
  (memLp_shortFactor cfg pol μ hmeas hbin i k).integrable one_le_two

/-- Bochner integrability of `totalAccount pol X k` on any binary return process. -/
theorem integrable_totalAccount {n m : ℕ} (cfg : LatticeConfig n m) (pol : DoubleLinearPolicy n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k))
    (hbin : ∀ i k, ∀ᵐ ω ∂μ, X i k ω = cfg.u i ∨ X i k ω = cfg.d i) (k : ℕ) :
    Integrable (totalAccount pol X k) μ :=
  (memLp_totalAccount cfg pol μ hmeas hbin k).integrable one_le_two

/-- Bochner integrability of `cumGainLoss pol X k` on any binary return process. -/
theorem integrable_cumGainLoss {n m : ℕ} (cfg : LatticeConfig n m) (pol : DoubleLinearPolicy n)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ} (hmeas : ∀ i k, Measurable (X i k))
    (hbin : ∀ i k, ∀ᵐ ω ∂μ, X i k ω = cfg.u i ∨ X i k ω = cfg.d i) (k : ℕ) :
    Integrable (cumGainLoss pol X k) μ :=
  (memLp_cumGainLoss cfg pol μ hmeas hbin k).integrable one_le_two

end GainLossAndRPE

section SurvivabilityAndPositivity

private lemma long_step_pos {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {pol : DoubleLinearPolicy n} {i : Fin n}
    (hw : pol.w i ∈ Set.Icc 0 1) (hrf : 0 ≤ pol.rf) {x : ℝ}
    (hx : x = cfg.u i ∨ x = cfg.d i) :
    0 < (1 + pol.rf) + pol.w i * (x - pol.rf) := by
  have hid : (1 + pol.rf) + pol.w i * (x - pol.rf) =
      (1 - pol.w i) * (1 + pol.rf) + pol.w i * (1 + x) := by
    ring
  rw [hid]
  have hx1 : 0 < 1 + x := by
    rcases hx with rfl | rfl
    · linarith [(hbounds i).2.2.1]
    · linarith [(hbounds i).1]
  rcases hw.1.eq_or_lt with hw0 | hw_pos
  · rw [← hw0]
    linarith
  · exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hw.2) (by linarith))
      (mul_pos hw_pos hx1)

private lemma short_step_pos {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {pol : DoubleLinearPolicy n} {i : Fin n}
    (hw : pol.w i ∈ Set.Icc 0 1) {x : ℝ}
    (hx : x = cfg.u i ∨ x = cfg.d i) :
    0 < 1 - pol.w i * x := by
  have hx1 : 0 < 1 - x := by
    rcases hx with rfl | rfl
    · linarith [(hbounds i).2.2.2]
    · linarith [(hbounds i).2.1]
  have hid : 1 - pol.w i * x = (1 - pol.w i) + pol.w i * (1 - x) := by ring
  rw [hid]
  rcases hw.1.eq_or_lt with hw0 | hw_pos
  · rw [← hw0]
    linarith
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hw.2) (mul_pos hw_pos hx1)

/-- Pathwise survivability (nonnegativity) of long, short, and overall account values on any
sample path with binary returns $X_i(k)(\omega) \in \{u_i, d_i\}$. -/
theorem survivability_nonneg_of_binary {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {pol : DoubleLinearPolicy n}
    (hpol : IsAdmissiblePolicy pol) {Ω : Type*} {X : Fin n → ℕ → Ω → ℝ} {ω : Ω}
    (hbin : ∀ i k, X i k ω = cfg.u i ∨ X i k ω = cfg.d i) (i : Fin n) (k : ℕ) :
    0 ≤ longAccount pol X i k ω ∧ 0 ≤ shortAccount pol X i k ω ∧
      0 ≤ totalAccount pol X k ω := by
  have hlong_asset : ∀ r k, 0 ≤ longAccount pol X r k ω := fun r k ↦ by
    refine mul_nonneg (mul_nonneg hpol.1.1 (mul_nonneg (hpol.2.2.1 r).1 hpol.2.2.2.2.1.le)) ?_
    exact Finset.prod_nonneg fun j _ ↦
      (long_step_pos hbounds (hpol.2.1 r) hpol.2.2.2.2.2 (hbin r j)).le
  have hshort_asset : ∀ r k, 0 ≤ shortAccount pol X r k ω := fun r k ↦ by
    refine mul_nonneg
      (mul_nonneg (sub_nonneg.mpr hpol.1.2) (mul_nonneg (hpol.2.2.1 r).1 hpol.2.2.2.2.1.le)) ?_
    exact Finset.prod_nonneg fun j _ ↦ (short_step_pos hbounds (hpol.2.1 r) (hbin r j)).le
  refine ⟨hlong_asset i k, hshort_asset i k, ?_⟩
  exact Finset.sum_nonneg fun r _ ↦ add_nonneg (hlong_asset r k) (hshort_asset r k)

/-- Almost-sure survivability (nonnegativity): for any admissible multi-double linear policy in a
lattice market with $-1 < d_i < 0 < u_i < 1$, $V_{i,L}(k) \ge 0$, $V_{i,S}(k) \ge 0$, and
$V(k) \ge 0$ hold for all $i$ and $k$ with probability one. -/
theorem lemma_survivability_nonneg {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {pol : DoubleLinearPolicy n}
    (hpol : IsAdmissiblePolicy pol) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Fin n → ℕ → Ω → ℝ}
    (hbin : ∀ i k, ∀ᵐ ω ∂μ, X i k ω = cfg.u i ∨ X i k ω = cfg.d i) :
    ∀ᵐ ω ∂μ, ∀ i k, 0 ≤ longAccount pol X i k ω ∧ 0 ≤ shortAccount pol X i k ω ∧
      0 ≤ totalAccount pol X k ω := by
  have hbin_all : ∀ᵐ ω ∂μ, ∀ i k, X i k ω = cfg.u i ∨ X i k ω = cfg.d i :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr (hbin i)
  filter_upwards [hbin_all] with ω hω i k
  exact survivability_nonneg_of_binary hbounds hpol hω i k

/-- Strict almost-sure survivability: if $v_i > 0$, $w_i \in (0, 1)$, and $\alpha \in (0, 1)$ for
an admissible policy, then $V_{i,L}(k) > 0$, $V_{i,S}(k) > 0$, and $V(k) > 0$ for all $k$ with
probability one. -/
theorem lemma_survivability_pos {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {pol : DoubleLinearPolicy n}
    (hpol : IsAdmissiblePolicy pol) (hα : pol.α ∈ Set.Ioo 0 1) {i : Fin n}
    (hv : 0 < pol.v i) (hw : pol.w i ∈ Set.Ioo 0 1) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {X : Fin n → ℕ → Ω → ℝ}
    (hbin : ∀ r k, ∀ᵐ ω ∂μ, X r k ω = cfg.u r ∨ X r k ω = cfg.d r) :
    ∀ᵐ ω ∂μ, ∀ k, 0 < longAccount pol X i k ω ∧ 0 < shortAccount pol X i k ω ∧
      0 < totalAccount pol X k ω := by
  have hbin_all : ∀ᵐ ω ∂μ, ∀ r k, X r k ω = cfg.u r ∨ X r k ω = cfg.d r :=
    ae_all_iff.mpr fun r ↦ ae_all_iff.mpr (hbin r)
  have hw_icc : pol.w i ∈ Set.Icc 0 1 := Set.Ioo_subset_Icc_self hw
  filter_upwards [hbin_all] with ω hω k
  have hinit_pos : 0 < assetInitValue pol i := mul_pos hv hpol.2.2.2.2.1
  have hlong_pos : 0 < longAccount pol X i k ω := by
    refine mul_pos (mul_pos hα.1 hinit_pos) ?_
    exact Finset.prod_pos fun j _ ↦ long_step_pos hbounds hw_icc hpol.2.2.2.2.2 (hω i j)
  have hshort_pos : 0 < shortAccount pol X i k ω := by
    refine mul_pos (mul_pos (sub_pos.mpr hα.2) hinit_pos) ?_
    exact Finset.prod_pos fun j _ ↦ short_step_pos hbounds hw_icc (hω i j)
  have hsum_ge : longAccount pol X i k ω + shortAccount pol X i k ω ≤ totalAccount pol X k ω := by
    refine Finset.single_le_sum
      (f := fun r ↦ longAccount pol X r k ω + shortAccount pol X r k ω)
      (fun r _ ↦ ?_) (Finset.mem_univ i)
    have hnn := survivability_nonneg_of_binary hbounds hpol hω r k
    exact add_nonneg hnn.1 hnn.2.1
  exact ⟨hlong_pos, hshort_pos, lt_of_lt_of_le (add_pos hlong_pos hshort_pos) hsum_ge⟩

/-- Almost-sure strict positivity of the overall account value $V(k) > 0$ for any interior
multi-double linear policy. -/
theorem totalAccount_pos_ae_of_interior {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {pol : DoubleLinearPolicy n}
    (hpol : IsInteriorPolicy pol) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : Fin n → ℕ → Ω → ℝ}
    (hbin : ∀ r k, ∀ᵐ ω ∂μ, X r k ω = cfg.u r ∨ X r k ω = cfg.d r) :
    ∀ᵐ ω ∂μ, ∀ k, 0 < totalAccount pol X k ω := by
  obtain ⟨i, hv⟩ := hpol.isAdmissiblePolicy.exists_v_pos
  filter_upwards [lemma_survivability_pos hbounds hpol.isAdmissiblePolicy hpol.1 hv (hpol.2.1 i)
    μ hbin] with ω hω k
  exact (hω k).2.2

private lemma integral_pos_of_pos_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : Ω → ℝ} (hint : Integrable Z μ) (hpos : ∀ᵐ ω ∂μ, 0 < Z ω) :
    0 < ∫ ω, Z ω ∂μ := by
  have hnn : 0 ≤ᵐ[μ] Z := hpos.mono fun _ h ↦ h.le
  rcases (integral_nonneg_of_ae hnn).eq_or_lt with heq | hlt
  · exfalso
    have hzero : Z =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg_ae hnn hint).mp heq.symm
    have hfalse : ∀ᵐ ω ∂μ, False := by
      filter_upwards [hpos, hzero] with ω h1 h2
      rw [h2, Pi.zero_apply] at h1
      exact lt_irrefl 0 h1
    obtain ⟨_, h⟩ := hfalse.exists
    exact h
  · exact hlt

/-- Probabilistic positivity lower bound for interior multi-double linear policies:
$\mathbb{P}(V(k) > \theta \mathbb{E}[V(k)]) \ge
\frac{(1 - \theta)^2 \mathbb{E}[V(k)]^2}{\mathrm{var}(V(k)) + (1 - \theta)^2 \mathbb{E}[V(k)]^2}$
for all $\theta \in [0, 1]$. While stated for $k > 1$ in the source, the inequality holds for all
$k \in \mathbb{N}$. -/
theorem lemma_probabilistic_positivity {n m : ℕ} [NeZero m]
    {cfg : LatticeConfig n m} (hcfg : IsAdmissibleLatticeConfig cfg)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ} (hproc : IsGeneralizedLatticeProcess cfg μ X)
    {pol : DoubleLinearPolicy n} (hpol : IsInteriorPolicy pol)
    (k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    ((1 - θ) ^ 2 * (∫ ω, totalAccount pol X k ω ∂μ) ^ 2) /
      (ProbabilityTheory.variance (totalAccount pol X k) μ +
        (1 - θ) ^ 2 * (∫ ω, totalAccount pol X k ω ∂μ) ^ 2) ≤
      μ.real {ω | θ * (∫ ω', totalAccount pol X k ω' ∂μ) < totalAccount pol X k ω} := by
  rcases hθ.2.eq_or_lt with rfl | hθ_lt
  · simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      zero_div]
    exact measureReal_nonneg
  · have hZ_lp : MemLp (totalAccount pol X k) 2 μ :=
      memLp_totalAccount cfg pol μ hproc.1 hproc.2.1 k
    have hZ_int : Integrable (totalAccount pol X k) μ := hZ_lp.integrable one_le_two
    have hZ_pos_ae : ∀ᵐ ω ∂μ, 0 < totalAccount pol X k ω := by
      filter_upwards [totalAccount_pos_ae_of_interior hcfg.1 hpol μ hproc.2.1] with ω hω
      exact hω k
    have hZ_mean_pos : 0 < ∫ ω, totalAccount pol X k ω ∂μ :=
      integral_pos_of_pos_ae hZ_int hZ_pos_ae
    have ht_pos : 0 < (1 - θ) * ∫ ω, totalAccount pol X k ω ∂μ :=
      mul_pos (sub_pos.mpr hθ_lt) hZ_mean_pos
    have hcant := ProbabilityTheory.div_le_measureReal_sub_integral_gt_neg hZ_lp ht_pos
    have hset :
        {ω | -((1 - θ) * ∫ ω', totalAccount pol X k ω' ∂μ) <
          totalAccount pol X k ω - μ[totalAccount pol X k]} =
        {ω | θ * (∫ ω', totalAccount pol X k ω' ∂μ) < totalAccount pol X k ω} := by
      ext ω
      simp only [Set.mem_ofPred_eq]
      constructor <;> intro h <;> linarith
    rw [mul_pow, hset] at hcant
    exact hcant

/-- Gain-loss formulation of probabilistic positivity:
$\mathbb{P}(\mathcal{G}(k) > \theta \overline{\mathcal{G}}(k) - (1 - \theta) V_0) \ge
\frac{(1 - \theta)^2 (\overline{\mathcal{G}}(k) + V_0)^2}
{\mathrm{var}(\mathcal{G}(k)) + (1 - \theta)^2 (\overline{\mathcal{G}}(k) + V_0)^2}$
for all $\theta \in [0, 1]$. -/
theorem lemma_probabilistic_positivity_gainLoss {n m : ℕ} [NeZero m]
    {cfg : LatticeConfig n m} (hcfg : IsAdmissibleLatticeConfig cfg)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ} (hproc : IsGeneralizedLatticeProcess cfg μ X)
    {pol : DoubleLinearPolicy n} (hpol : IsInteriorPolicy pol)
    (k : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1) :
    ((1 - θ) ^ 2 * (expectedGainLoss μ pol X k + pol.v₀) ^ 2) /
      (ProbabilityTheory.variance (cumGainLoss pol X k) μ +
        (1 - θ) ^ 2 * (expectedGainLoss μ pol X k + pol.v₀) ^ 2) ≤
      μ.real {ω | θ * expectedGainLoss μ pol X k - (1 - θ) * pol.v₀ < cumGainLoss pol X k ω} := by
  have hmean : expectedGainLoss μ pol X k + pol.v₀ = ∫ ω, totalAccount pol X k ω ∂μ := by
    simp [expectedGainLoss]
  have hvar : ProbabilityTheory.variance (cumGainLoss pol X k) μ =
      ProbabilityTheory.variance (totalAccount pol X k) μ := by
    have hfun : cumGainLoss pol X k = fun ω ↦ totalAccount pol X k ω + (-pol.v₀) := by
      ext ω
      simp [cumGainLoss, sub_eq_add_neg]
    rw [hfun]
    exact ProbabilityTheory.variance_add_const
      (measurable_totalAccount pol hproc.1 k).aestronglyMeasurable (-pol.v₀)
  have hset :
      {ω | θ * expectedGainLoss μ pol X k - (1 - θ) * pol.v₀ < cumGainLoss pol X k ω} =
      {ω | θ * (∫ ω', totalAccount pol X k ω' ∂μ) < totalAccount pol X k ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, cumGainLoss, expectedGainLoss]
    constructor <;> intro h <;> linarith
  rw [hmean, hvar, hset]
  exact lemma_probabilistic_positivity hcfg μ hproc hpol k hθ

end SurvivabilityAndPositivity

section ZeroWeightAndExpectedLog

/-- Zero-weight cumulative gain-loss identity: when $w_i = 0$ for all $i$,
$\mathcal{G}(k) = \alpha ((1 + r_f)^k - 1) V_0 \ge 0$ for every stage $k$ and outcome $\omega$. -/
theorem lemma_zero_weight_gain_loss {n : ℕ} {pol : DoubleLinearPolicy n}
    (hpol : IsAdmissiblePolicy pol) (hw : ∀ i, pol.w i = 0)
    {Ω : Type*} (X : Fin n → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    cumGainLoss pol X k ω = pol.α * ((1 + pol.rf) ^ k - 1) * pol.v₀ ∧
      0 ≤ cumGainLoss pol X k ω := by
  have hlong : ∀ i, longFactor pol X i k ω = (1 + pol.rf) ^ k := fun i ↦ by
    simp [longFactor, hw i]
  have hshort : ∀ i, shortFactor pol X i k ω = 1 := fun i ↦ by
    simp [shortFactor, hw i]
  have htot : totalAccount pol X k ω = (pol.α * (1 + pol.rf) ^ k + (1 - pol.α)) * pol.v₀ := by
    rw [totalAccount_eq_sum_factors]
    simp_rw [hlong, hshort, assetInitValue]
    have hterm : ∀ i : Fin n,
        pol.v i * pol.v₀ * (pol.α * (1 + pol.rf) ^ k + (1 - pol.α) * 1) =
          pol.v i * ((pol.α * (1 + pol.rf) ^ k + (1 - pol.α)) * pol.v₀) := fun i ↦ by
      ring
    simp_rw [hterm, ← Finset.sum_mul, hpol.2.2.2.1, one_mul]
  have hgain : cumGainLoss pol X k ω = pol.α * ((1 + pol.rf) ^ k - 1) * pol.v₀ := by
    rw [cumGainLoss, htot]
    ring
  refine ⟨hgain, ?_⟩
  rw [hgain]
  have hpow : 1 ≤ (1 + pol.rf) ^ k := one_le_pow₀ (by linarith [hpol.2.2.2.2.2])
  exact mul_nonneg (mul_nonneg hpol.1.1 (sub_nonneg.mpr hpow)) hpol.2.2.2.2.1.le

/-- Zero-weight cumulative gain-loss simplification when the risk-free rate is zero ($r_f = 0$):
$\mathcal{G}(k) = 0$ for all $k$ and $\omega$. -/
theorem lemma_zero_weight_gain_loss_rf_zero {n : ℕ} {pol : DoubleLinearPolicy n}
    (hpol : IsAdmissiblePolicy pol) (hw : ∀ i, pol.w i = 0) (hrf : pol.rf = 0)
    {Ω : Type*} (X : Fin n → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) :
    cumGainLoss pol X k ω = 0 := by
  rw [(lemma_zero_weight_gain_loss hpol hw X k ω).1, hrf]
  simp

/-- Expected number of upward returns $\mathbb{E}[H_i(k)] = \sum_{j=0}^{k-1} p_i(j)$ for asset
$i$ up to stage $k$. -/
noncomputable def expectedUpCount {n m : ℕ} (cfg : LatticeConfig n m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k, upProb cfg μ X i j

@[simp]
theorem expectedUpCount_zero {n m : ℕ} (cfg : LatticeConfig n m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) :
    expectedUpCount cfg μ X i 0 = 0 := by simp [expectedUpCount]

/-- One-step additive update for `expectedUpCount`. -/
theorem expectedUpCount_succ {n m : ℕ} (cfg : LatticeConfig n m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) :
    expectedUpCount cfg μ X i (k + 1) = expectedUpCount cfg μ X i k + upProb cfg μ X i k := by
  simp [expectedUpCount, Finset.sum_range_succ]

/-- Nonnegativity $0 \le \mathbb{E}[H_i(k)]$ of the expected upward return count. -/
theorem expectedUpCount_nonneg {n m : ℕ} (cfg : LatticeConfig n m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) :
    0 ≤ expectedUpCount cfg μ X i k :=
  Finset.sum_nonneg fun j _ ↦ by rw [upProb_ofNat]; exact measureReal_nonneg

/-- Upper bound $\mathbb{E}[H_i(k)] \le k$ of the expected upward return count on a probability
space. -/
theorem expectedUpCount_le {n m : ℕ} (cfg : LatticeConfig n m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (k : ℕ) :
    expectedUpCount cfg μ X i k ≤ k := by
  have hle : expectedUpCount cfg μ X i k ≤ ∑ _ ∈ Finset.range k, (1 : ℝ) :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [upProb_ofNat]
      exact (measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)).trans_eq probReal_univ
  simpa using hle

/-- Strict positivity of the per-period long-position growth factors
$(1 + r_f) + w_i (u_i - r_f) > 0$ and $(1 + r_f) + w_i (d_i - r_f) > 0$ under movement bounds,
$w_i \in [0, 1]$, and $r_f \ge 0$. -/
theorem longStepFactor_pos_of_mem_Icc {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {pol : DoubleLinearPolicy n} {i : Fin n}
    (hw : pol.w i ∈ Set.Icc 0 1) (hrf : 0 ≤ pol.rf) :
    0 < (1 + pol.rf) + pol.w i * (cfg.u i - pol.rf) ∧
      0 < (1 + pol.rf) + pol.w i * (cfg.d i - pol.rf) :=
  ⟨long_step_pos hbounds hw hrf (Or.inl rfl), long_step_pos hbounds hw hrf (Or.inr rfl)⟩

/-- Strict positivity of the per-period short-position growth factors
$1 - w_i u_i > 0$ and $1 - w_i d_i > 0$ under movement bounds and $w_i \in [0, 1]$. -/
theorem shortStepFactor_pos_of_mem_Icc {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) {pol : DoubleLinearPolicy n} {i : Fin n}
    (hw : pol.w i ∈ Set.Icc 0 1) :
    0 < 1 - pol.w i * cfg.u i ∧ 0 < 1 - pol.w i * cfg.d i :=
  ⟨short_step_pos hbounds hw (Or.inl rfl), short_step_pos hbounds hw (Or.inr rfl)⟩

private lemma sum_integral_comp_eq_expectedUpCount {n m : ℕ} (cfg : LatticeConfig n m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ}
    (hbounds : InMovementBounds cfg) (hmeas : ∀ i k, Measurable (X i k))
    (hbin : ∀ i k, ∀ᵐ ω ∂μ, X i k ω = cfg.u i ∨ X i k ω = cfg.d i)
    (g : ℝ → ℝ) (i : Fin n) (k : ℕ) :
    ∑ j ∈ Finset.range k, ∫ ω, g (X i j ω) ∂μ =
      expectedUpCount cfg μ X i k * g (cfg.u i) +
        ((k : ℝ) - expectedUpCount cfg μ X i k) * g (cfg.d i) := by
  have hstage : ∀ j : ℕ, ∫ ω, g (X i j ω) ∂μ =
      upProb cfg μ X i j * g (cfg.u i) + (1 - upProb cfg μ X i j) * g (cfg.d i) := by
    intro j
    let A : Set Ω := {ω | X i j ω = cfg.u i}
    have hA : MeasurableSet A := (hmeas i j) (measurableSet_singleton (cfg.u i))
    have h_ae : (fun ω ↦ g (X i j ω)) =ᵐ[μ]
        fun ω ↦ g (cfg.u i) * A.indicator (1 : Ω → ℝ) ω +
          g (cfg.d i) * (1 - A.indicator (1 : Ω → ℝ) ω) := by
      filter_upwards [hbin i j] with ω hω
      rcases hω with hu | hd
      · have hmem : ω ∈ A := hu
        simp [hu, Set.indicator_of_mem hmem]
      · have hnmem : ω ∉ A := by
          simp only [A, Set.mem_ofPred_eq, hd]
          exact (hbounds.u_ne_d i).symm
        simp [hd, Set.indicator_of_notMem hnmem]
    have hint_ind : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hA
    have hint_one_sub : Integrable (fun ω ↦ (1 : ℝ) - A.indicator (1 : Ω → ℝ) ω) μ :=
      (integrable_const (1 : ℝ)).sub hint_ind
    have h_int_ind : ∫ ω, A.indicator (1 : Ω → ℝ) ω ∂μ = μ.real A := by
      rw [integral_indicator hA]
      simp [Measure.real]
    have h_int_one_sub : ∫ ω, ((1 : ℝ) - A.indicator (1 : Ω → ℝ) ω) ∂μ = 1 - μ.real A := by
      rw [integral_sub (integrable_const (1 : ℝ)) hint_ind, integral_const, probReal_univ,
        one_smul, h_int_ind]
    rw [integral_congr_ae h_ae,
      integral_add (hint_ind.const_mul _) (hint_one_sub.const_mul _),
      integral_const_mul, integral_const_mul, h_int_ind, h_int_one_sub, upProb_ofNat]
    dsimp only [A]
    ring
  simp_rw [hstage, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rfl

/-- Sum of expected single-period logarithmic long-position growth factors without risk-free rate
over $k$ stages:
$\sum_{j=0}^{k-1} \mathbb{E}[\log(1 + w_i X_i(j))] =
\mathbb{E}[H_i(k)] \log(1 + w_i u_i) + (k - \mathbb{E}[H_i(k)]) \log(1 + w_i d_i)$.
While stated in the source for $k \ge 1$, $w_i \in [0, 1]$, and binary initial history, the
expectation identity holds for all $k \in \mathbb{N}$ and all weights $w_i \in \mathbb{R}$. -/
theorem lemma_sum_expected_log_long {n m : ℕ} [NeZero m] (cfg : LatticeConfig n m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ}
    (hbounds : InMovementBounds cfg) (hproc : IsGeneralizedLatticeProcess cfg μ X)
    (pol : DoubleLinearPolicy n) (i : Fin n) (k : ℕ) :
    ∑ j ∈ Finset.range k, ∫ ω, Real.log (1 + pol.w i * X i j ω) ∂μ =
      expectedUpCount cfg μ X i k * Real.log (1 + pol.w i * cfg.u i) +
        ((k : ℝ) - expectedUpCount cfg μ X i k) * Real.log (1 + pol.w i * cfg.d i) :=
  sum_integral_comp_eq_expectedUpCount cfg μ hbounds hproc.1 hproc.2.1
    (fun x ↦ Real.log (1 + pol.w i * x)) i k

/-- Sum of expected single-period logarithmic short-position growth factors over $k$ stages:
$\sum_{j=0}^{k-1} \mathbb{E}[\log(1 - w_i X_i(j))] =
\mathbb{E}[H_i(k)] \log(1 - w_i u_i) + (k - \mathbb{E}[H_i(k)]) \log(1 - w_i d_i)$.
While stated in the source for $k \ge 1$, $w_i \in [0, 1]$, and binary initial history, the
expectation identity holds for all $k \in \mathbb{N}$ and all weights $w_i \in \mathbb{R}$. -/
theorem lemma_sum_expected_log_short {n m : ℕ} [NeZero m] (cfg : LatticeConfig n m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ}
    (hbounds : InMovementBounds cfg) (hproc : IsGeneralizedLatticeProcess cfg μ X)
    (pol : DoubleLinearPolicy n) (i : Fin n) (k : ℕ) :
    ∑ j ∈ Finset.range k, ∫ ω, Real.log (1 - pol.w i * X i j ω) ∂μ =
      expectedUpCount cfg μ X i k * Real.log (1 - pol.w i * cfg.u i) +
        ((k : ℝ) - expectedUpCount cfg μ X i k) * Real.log (1 - pol.w i * cfg.d i) :=
  sum_integral_comp_eq_expectedUpCount cfg μ hbounds hproc.1 hproc.2.1
    (fun x ↦ Real.log (1 - pol.w i * x)) i k

/-- Sum of expected single-period logarithmic long-position growth factors with risk-free rate
$r_f$ over $k$ stages:
$\sum_{j=0}^{k-1} \mathbb{E}[\log((1 + r_f) + w_i (X_i(j) - r_f))] =
\mathbb{E}[H_i(k)] \log((1 + r_f) + w_i (u_i - r_f)) +
(k - \mathbb{E}[H_i(k)]) \log((1 + r_f) + w_i (d_i - r_f))$. -/
theorem lemma_sum_expected_log_long_rf {n m : ℕ} [NeZero m] (cfg : LatticeConfig n m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ}
    (hbounds : InMovementBounds cfg) (hproc : IsGeneralizedLatticeProcess cfg μ X)
    (pol : DoubleLinearPolicy n) (i : Fin n) (k : ℕ) :
    ∑ j ∈ Finset.range k, ∫ ω, Real.log ((1 + pol.rf) + pol.w i * (X i j ω - pol.rf)) ∂μ =
      expectedUpCount cfg μ X i k * Real.log ((1 + pol.rf) + pol.w i * (cfg.u i - pol.rf)) +
        ((k : ℝ) - expectedUpCount cfg μ X i k) *
          Real.log ((1 + pol.rf) + pol.w i * (cfg.d i - pol.rf)) :=
  sum_integral_comp_eq_expectedUpCount cfg μ hbounds hproc.1 hproc.2.1
    (fun x ↦ Real.log ((1 + pol.rf) + pol.w i * (x - pol.rf))) i k

end ZeroWeightAndExpectedLog

section PolicyBenchmark

/-- A concrete non-degenerate 2-asset interior multi-double linear policy with asymmetric
weights $w = (1/2, 1/3)$, initial portfolio allocation $v = (2/5, 3/5)$, initial capital
$V_0 = 100$, and positive risk-free rate $r_f = 1/50$. -/
noncomputable def nontrivialTwoAssetPolicy : DoubleLinearPolicy 2 where
  α := 1 / 2
  w := ![1 / 2, 1 / 3]
  v := ![2 / 5, 3 / 5]
  v₀ := 100
  rf := 1 / 50

/-- Interiority of the 2-asset benchmark policy `nontrivialTwoAssetPolicy`. -/
theorem nontrivialTwoAssetPolicy_interior : IsInteriorPolicy nontrivialTwoAssetPolicy := by
  refine ⟨by dsimp [nontrivialTwoAssetPolicy]; norm_num,
    fun i ↦ by fin_cases i <;> dsimp [nontrivialTwoAssetPolicy] <;> norm_num,
    fun i ↦ by fin_cases i <;> dsimp [nontrivialTwoAssetPolicy] <;> norm_num,
    by simp [nontrivialTwoAssetPolicy, Fin.sum_univ_two]; norm_num,
    by dsimp [nontrivialTwoAssetPolicy]; norm_num,
    by dsimp [nontrivialTwoAssetPolicy]; norm_num⟩

/-- Admissibility of the 2-asset benchmark policy `nontrivialTwoAssetPolicy`. -/
theorem nontrivialTwoAssetPolicy_admissible : IsAdmissiblePolicy nontrivialTwoAssetPolicy :=
  nontrivialTwoAssetPolicy_interior.isAdmissiblePolicy

/-- Joint intended-domain witness combining `nontrivialTwoAssetConfig` and
`nontrivialTwoAssetPolicy` on an infinite-horizon 2-asset, 2-lag generalized lattice process,
verifying strict survivability and probabilistic positivity at $k = 2$ and $\theta = 1 / 2$. -/
theorem exists_nontrivialTwoAsset_probPositivity :
    ∃ (μ : Measure (ℕ → (Fin 2 → Bool))),
      IsProbabilityMeasure μ ∧
      ∃ (X : Fin 2 → ℕ → (ℕ → (Fin 2 → Bool)) → ℝ),
        IsGeneralizedLatticeProcess nontrivialTwoAssetConfig μ X ∧
        (∀ᵐ ω ∂μ, ∀ k, 0 < totalAccount nontrivialTwoAssetPolicy X k ω) ∧
        ((1 - (1 / 2 : ℝ)) ^ 2 * (∫ ω, totalAccount nontrivialTwoAssetPolicy X 2 ω ∂μ) ^ 2) /
          (ProbabilityTheory.variance (totalAccount nontrivialTwoAssetPolicy X 2) μ +
            (1 - (1 / 2 : ℝ)) ^ 2 *
              (∫ ω, totalAccount nontrivialTwoAssetPolicy X 2 ω ∂μ) ^ 2) ≤
          μ.real {ω | (1 / 2 : ℝ) * (∫ ω', totalAccount nontrivialTwoAssetPolicy X 2 ω' ∂μ) <
            totalAccount nontrivialTwoAssetPolicy X 2 ω} := by
  obtain ⟨μ, hμ, X, hproc⟩ := exists_nontrivialTwoAssetProcess
  refine ⟨μ, hμ, X, hproc, ?_, ?_⟩
  · exact totalAccount_pos_ae_of_interior nontrivialTwoAssetConfig_admissible.1
      nontrivialTwoAssetPolicy_interior μ hproc.2.1
  · exact lemma_probabilistic_positivity nontrivialTwoAssetConfig_admissible μ hproc
      nontrivialTwoAssetPolicy_interior 2 ⟨by norm_num, by norm_num⟩

end PolicyBenchmark

end Papers.arxiv_2310_11023
