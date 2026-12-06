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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Trim
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Generalized Lattice Market with Serial and Asset Correlations

This module formalizes the generalized multi-asset lattice market with Markov serial memory and
cross-asset return correlations from Chung-Han Hsieh and Xin-Yu Wang, *Robust Trading in a
Generalized Lattice Market* (`arXiv:2310.11023v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_11023.LatticeConfig`: parameter configuration `(u, d, Φ, Γ, xInit)` for
  $n$ assets with serial memory length $m$.
- `Papers.arxiv_2310_11023.InMovementBounds`, `Papers.arxiv_2310_11023.IsBinaryHistory`,
  `Papers.arxiv_2310_11023.condUpProb`, `Papers.arxiv_2310_11023.HasBoundedCondProb`,
  `Papers.arxiv_2310_11023.HasStrictCondProb`,
  `Papers.arxiv_2310_11023.IsAdmissibleLatticeConfig`: movement-factor bounds $-1 < d_i < 0 <
  u_i < 1$, binary return histories, and conditional upward return probabilities.
- `Papers.arxiv_2310_11023.extendedReturn`, `Papers.arxiv_2310_11023.pastHistory`,
  `Papers.arxiv_2310_11023.historySigma`, `Papers.arxiv_2310_11023.historySigma_le`,
  `Papers.arxiv_2310_11023.pastFiltration`, `Papers.arxiv_2310_11023.pastFiltration_le`,
  `Papers.arxiv_2310_11023.historySigma_le_pastFiltration`,
  `Papers.arxiv_2310_11023.IsGeneralizedLatticeProcess`: integer-indexed return trajectory
  including initial conditions, lag-$m$ history $\sigma$-algebra, full past filtration, and
  order-$m$ Markov conditional probability law.
- `Papers.arxiv_2310_11023.initUpProb`, `Papers.arxiv_2310_11023.upProb`,
  `Papers.arxiv_2310_11023.upProb_mem_Icc`,
  `Papers.arxiv_2310_11023.integral_extendedReturn_eq`,
  `Papers.arxiv_2310_11023.lemma_prob_recursion`: marginal upward return probability recursion
  across all stages $k \in \mathbb{N}$.
- `Papers.arxiv_2310_11023.fig_binomial_lattice_stage_zero`,
  `Papers.arxiv_2310_11023.fig_binomial_lattice_stage_one`: two-asset, one-lag transition
  probability formulas at stages $k = 0$ and $k = 1$.
- `Papers.arxiv_2310_11023.exists_generalizedLatticeProcess`: infinite-horizon existence of a
  probability measure and generalized lattice return process via Ionescu--Tulcea `trajMeasure`.
- `Papers.arxiv_2310_11023.nontrivialTwoAssetConfig`,
  `Papers.arxiv_2310_11023.nontrivialTwoAssetConfig_admissible`,
  `Papers.arxiv_2310_11023.nontrivialTwoAssetConfig_strictCondProb`: concrete non-degenerate
  2-asset, 2-lag admissible lattice configuration with nonzero serial and cross-asset correlations.

## Source correspondence

- Section 2.1, Equations (1)–(2): `LatticeConfig`, `InMovementBounds`, `IsBinaryHistory`,
  `condUpProb`, `HasBoundedCondProb`, `IsAdmissibleLatticeConfig`, `IsGeneralizedLatticeProcess`.
- Section 2.1, Figure 1: `fig_binomial_lattice_stage_zero`,
  `fig_binomial_lattice_stage_one`, `fig_binomial_lattice_stage_zero_diag_zero`,
  `fig_binomial_lattice_stage_one_up`, `fig_binomial_lattice_stage_one_down`.
- Section 3.3, Lemma 3.4: `initUpProb`,
  `upProb`, `upProb_mem_Icc`, `integral_extendedReturn_eq`, `lemma_prob_recursion`.
- Infinite-horizon realization and intended-domain non-vacuity: `exists_generalizedLatticeProcess`,
  `nontrivialTwoAssetConfig`.

## Formalization Notes

None.
-/

public section

open MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2310_11023

section ConfigAndPredicates

/-- Configuration parameters for an $n$-asset generalized lattice market with memory length $m$,
comprising upward return factors $u_i$, downward return factors $d_i$, serial autocorrelation
coefficients $\Phi_{i,j}$ ($0 \le j \le m$), cross-asset correlation coefficients $\Gamma_{i,\ell}$,
and initial historical returns $x_i(-(j+1))$ ($0 \le j < m$). -/
@[ext]
structure LatticeConfig (n m : ℕ) where
  /-- Upward per-period return movement factors $u_i$. -/
  u : Fin n → ℝ
  /-- Downward per-period return movement factors $d_i$. -/
  d : Fin n → ℝ
  /-- Serial autocorrelation coefficients $\Phi_{i,j}$ for lags $0 \le j \le m$. -/
  Φ : Fin n → Fin (m + 1) → ℝ
  /-- Cross-asset correlation coefficients $\Gamma_{i,\ell}$ for assets $i, \ell$. -/
  Γ : Fin n → Fin n → ℝ
  /-- Initial historical returns $x_i(-(j+1))$ for $0 \le j < m$. -/
  xInit : Fin n → Fin m → ℝ

/-- Movement factor bounds $-1 < d_i < 0 < u_i < 1$ for every asset $i$. -/
@[expose]
def InMovementBounds {n m : ℕ} (cfg : LatticeConfig n m) : Prop :=
  ∀ i, -1 < cfg.d i ∧ cfg.d i < 0 ∧ 0 < cfg.u i ∧ cfg.u i < 1

/-- Unfolding equality for `InMovementBounds`. -/
theorem inMovementBounds_def {n m : ℕ} (cfg : LatticeConfig n m) :
    InMovementBounds cfg = ∀ i, -1 < cfg.d i ∧ cfg.d i < 0 ∧ 0 < cfg.u i ∧ cfg.u i < 1 :=
  rfl

theorem inMovementBounds_iff {n m : ℕ} (cfg : LatticeConfig n m) :
    InMovementBounds cfg ↔ ∀ i, -1 < cfg.d i ∧ cfg.d i < 0 ∧ 0 < cfg.u i ∧ cfg.u i < 1 := by rfl

/-- Strict ordering $d_i < u_i$ implied by `InMovementBounds`. -/
lemma InMovementBounds.d_lt_u {n m : ℕ} {cfg : LatticeConfig n m}
    (h : InMovementBounds cfg) (i : Fin n) : cfg.d i < cfg.u i := by
  have hi := h i
  linarith

/-- Positivity of $u_i - d_i$ implied by `InMovementBounds`. -/
lemma InMovementBounds.u_sub_d_pos {n m : ℕ} {cfg : LatticeConfig n m}
    (h : InMovementBounds cfg) (i : Fin n) : 0 < cfg.u i - cfg.d i :=
  sub_pos.mpr (h.d_lt_u i)

/-- Distinctness $u_i \ne d_i$ implied by `InMovementBounds`. -/
lemma InMovementBounds.u_ne_d {n m : ℕ} {cfg : LatticeConfig n m}
    (h : InMovementBounds cfg) (i : Fin n) : cfg.u i ≠ cfg.d i :=
  (h.d_lt_u i).ne'

/-- A lag-$m$ history $h : \mathrm{Fin}\, n \to \mathrm{Fin}\, m \to \mathbb{R}$ is binary if
every entry $h_{i,j}$ takes values in $\{u_i, d_i\}$. -/
@[expose]
def IsBinaryHistory {n m : ℕ} (cfg : LatticeConfig n m) (h : Fin n → Fin m → ℝ) : Prop :=
  ∀ i j, h i j = cfg.u i ∨ h i j = cfg.d i

/-- Unfolding equality for `IsBinaryHistory`. -/
theorem isBinaryHistory_def {n m : ℕ} (cfg : LatticeConfig n m) (h : Fin n → Fin m → ℝ) :
    IsBinaryHistory cfg h = ∀ i j, h i j = cfg.u i ∨ h i j = cfg.d i :=
  rfl

theorem isBinaryHistory_iff {n m : ℕ} (cfg : LatticeConfig n m) (h : Fin n → Fin m → ℝ) :
    IsBinaryHistory cfg h ↔ ∀ i j, h i j = cfg.u i ∨ h i j = cfg.d i := by rfl

/-- Conditional probability of an upward return for asset $i$ given the previous $m$ stages
$h_{r,j} = X_r(k - (j+1))$ ($0 \le j < m$), defined as
$\Phi_{i,0} + \sum_{j=0}^{m-1} \Phi_{i,j+1} h_{i,j} + \sum_{\ell=0}^{n-1} \Gamma_{i,\ell}
h_{\ell,0}$. -/
@[expose]
def condUpProb {n m : ℕ} (cfg : LatticeConfig n m) [NeZero m]
    (h : Fin n → Fin m → ℝ) (i : Fin n) : ℝ :=
  cfg.Φ i 0 + ∑ j : Fin m, cfg.Φ i j.succ * h i j + ∑ ℓ : Fin n, cfg.Γ i ℓ * h ℓ 0

/-- Unfolding equality for `condUpProb`. -/
theorem condUpProb_def {n m : ℕ} (cfg : LatticeConfig n m) [NeZero m]
    (h : Fin n → Fin m → ℝ) (i : Fin n) :
    condUpProb cfg h i =
      cfg.Φ i 0 + ∑ j : Fin m, cfg.Φ i j.succ * h i j + ∑ ℓ : Fin n, cfg.Γ i ℓ * h ℓ 0 :=
  rfl

/-- Conditional upward probabilities lie in $[0, 1]$ on every binary lag-$m$ history. -/
@[expose]
def HasBoundedCondProb {n m : ℕ} (cfg : LatticeConfig n m) [NeZero m] : Prop :=
  ∀ h, IsBinaryHistory cfg h → ∀ i, condUpProb cfg h i ∈ Set.Icc 0 1

/-- Unfolding equality for `HasBoundedCondProb`. -/
theorem hasBoundedCondProb_def {n m : ℕ} (cfg : LatticeConfig n m) [NeZero m] :
    HasBoundedCondProb cfg =
      ∀ h, IsBinaryHistory cfg h → ∀ i, condUpProb cfg h i ∈ Set.Icc 0 1 :=
  rfl

theorem hasBoundedCondProb_iff {n m : ℕ} (cfg : LatticeConfig n m) [NeZero m] :
    HasBoundedCondProb cfg ↔
      ∀ h, IsBinaryHistory cfg h → ∀ i, condUpProb cfg h i ∈ Set.Icc 0 1 := by rfl

/-- Conditional upward probabilities lie strictly in $(0, 1)$ on every binary lag-$m$ history. -/
@[expose]
def HasStrictCondProb {n m : ℕ} (cfg : LatticeConfig n m) [NeZero m] : Prop :=
  ∀ h, IsBinaryHistory cfg h → ∀ i, condUpProb cfg h i ∈ Set.Ioo 0 1

/-- Unfolding equality for `HasStrictCondProb`. -/
theorem hasStrictCondProb_def {n m : ℕ} (cfg : LatticeConfig n m) [NeZero m] :
    HasStrictCondProb cfg =
      ∀ h, IsBinaryHistory cfg h → ∀ i, condUpProb cfg h i ∈ Set.Ioo 0 1 :=
  rfl

theorem hasStrictCondProb_iff {n m : ℕ} (cfg : LatticeConfig n m) [NeZero m] :
    HasStrictCondProb cfg ↔
      ∀ h, IsBinaryHistory cfg h → ∀ i, condUpProb cfg h i ∈ Set.Ioo 0 1 := by rfl

/-- Strict conditional upward probabilities imply bounded conditional upward probabilities. -/
lemma HasStrictCondProb.hasBoundedCondProb {n m : ℕ} {cfg : LatticeConfig n m} [NeZero m]
    (h : HasStrictCondProb cfg) : HasBoundedCondProb cfg :=
  fun hist hhist i ↦ Set.Ioo_subset_Icc_self (h hist hhist i)

/-- A generalized lattice configuration is admissible if movement factors satisfy
$-1 < d_i < 0 < u_i < 1$, initial history is binary, and conditional upward probabilities
lie in $[0, 1]$ on all binary histories. -/
@[expose]
def IsAdmissibleLatticeConfig {n m : ℕ} (cfg : LatticeConfig n m) [NeZero m] : Prop :=
  InMovementBounds cfg ∧ IsBinaryHistory cfg cfg.xInit ∧ HasBoundedCondProb cfg

/-- Unfolding equality for `IsAdmissibleLatticeConfig`. -/
theorem isAdmissibleLatticeConfig_def {n m : ℕ} (cfg : LatticeConfig n m) [NeZero m] :
    IsAdmissibleLatticeConfig cfg =
      (InMovementBounds cfg ∧ IsBinaryHistory cfg cfg.xInit ∧ HasBoundedCondProb cfg) :=
  rfl

theorem isAdmissibleLatticeConfig_iff {n m : ℕ} (cfg : LatticeConfig n m) [NeZero m] :
    IsAdmissibleLatticeConfig cfg ↔
      (InMovementBounds cfg ∧ IsBinaryHistory cfg cfg.xInit ∧ HasBoundedCondProb cfg) := by rfl

end ConfigAndPredicates

section HistoryAndProcess

/-- Extended return process $X_i(t)$ for $t \in \mathbb{Z}$, returning $X_i(t)$ for $t \ge 0$,
the initial condition $x_i(t)$ for $-m \le t < 0$, and $d_i$ for $t < -m$. -/
@[expose]
def extendedReturn {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (t : ℤ) (ω : Ω) : ℝ :=
  if h0 : 0 ≤ t then
    X i t.toNat ω
  else if hm : -(m : ℤ) ≤ t then
    cfg.xInit i ⟨(-t - 1).toNat, by omega⟩
  else
    cfg.d i

/-- For nonnegative integer stage $s : \mathbb{N}$, `extendedReturn` agrees with $X_i(s)$. -/
lemma extendedReturn_ofNat {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (s : ℕ) (ω : Ω) :
    extendedReturn cfg X i (s : ℤ) ω = X i s ω := by
  simp [extendedReturn]

/-- At initial lag $-(j+1)$ for $j : \mathrm{Fin}\, m$, `extendedReturn` equals $x_i(-(j+1))$. -/
lemma extendedReturn_neg_succ {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (j : Fin m) (ω : Ω) :
    extendedReturn cfg X i (-(j.val + 1 : ℤ)) ω = cfg.xInit i j := by
  have h0 : ¬ (0 ≤ -(j.val + 1 : ℤ)) := by omega
  have hm : -(m : ℤ) ≤ -(j.val + 1 : ℤ) := by omega
  rw [extendedReturn, dite_eq_right h0, dite_eq_left hm]
  congr 1
  ext
  simp

/-- Below $-m$, `extendedReturn` defaults to $d_i$. -/
lemma extendedReturn_of_lt_neg {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) {t : ℤ} (ht : t < -(m : ℤ)) (ω : Ω) :
    extendedReturn cfg X i t ω = cfg.d i := by
  rw [extendedReturn, dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Measurability of `extendedReturn cfg X i t` when each $X_i(s)$ is measurable. -/
lemma measurable_extendedReturn {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → ℕ → Ω → ℝ}
    (hX : ∀ i s, Measurable (X i s)) (i : Fin n) (t : ℤ) :
    Measurable (extendedReturn cfg X i t) := by
  by_cases h0 : 0 ≤ t
  · have heq : extendedReturn cfg X i t = X i t.toNat := by
      ext ω
      rw [extendedReturn, dite_eq_left h0]
    rw [heq]
    exact hX i t.toNat
  · by_cases hm : -(m : ℤ) ≤ t
    · have heq : extendedReturn cfg X i t = fun _ ↦ cfg.xInit i ⟨(-t - 1).toNat, by omega⟩ := by
        ext ω
        rw [extendedReturn, dite_eq_right h0, dite_eq_left hm]
      rw [heq]
      exact measurable_const
    · have heq : extendedReturn cfg X i t = fun _ ↦ cfg.d i := by
        ext ω
        rw [extendedReturn, dite_eq_right h0, dite_eq_right hm]
      rw [heq]
      exact measurable_const

/-- Lag-$m$ history vector $X(k-1 : k-m)$ at stage $k \in \mathbb{N}$, indexed by asset $i$
and lag offset $j \in \{0, \dots, m-1\}$ corresponding to stage $k - (j+1)$. -/
@[expose]
def pastHistory {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) : Fin n → Fin m → ℝ :=
  fun i j ↦ extendedReturn cfg X i ((k : ℤ) - (j.val + 1 : ℤ)) ω

@[simp]
theorem pastHistory_apply {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (k : ℕ) (ω : Ω) (i : Fin n) (j : Fin m) :
    pastHistory cfg X k ω i j = extendedReturn cfg X i ((k : ℤ) - (j.val + 1 : ℤ)) ω :=
  rfl

/-- Measurability of `pastHistory cfg X k` when each $X_i(s)$ is measurable. -/
lemma measurable_pastHistory {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    [MeasurableSpace Ω] {X : Fin n → ℕ → Ω → ℝ}
    (hX : ∀ i s, Measurable (X i s)) (k : ℕ) :
    Measurable (pastHistory cfg X k) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    measurable_extendedReturn cfg hX i ((k : ℤ) - (j.val + 1 : ℤ))

/-- The $\sigma$-algebra $\sigma(X(k-1 : k-m))$ generated by the lag-$m$ past history at
stage $k$. -/
@[instance_reducible]
def historySigma {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (k : ℕ) : MeasurableSpace Ω :=
  MeasurableSpace.comap (pastHistory cfg X k) MeasurableSpace.pi

/-- When all returns $X_i(s)$ are measurable, `historySigma cfg X k` is a sub-$\sigma$-algebra
of the ambient measurable space. -/
theorem historySigma_le {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    [mΩ : MeasurableSpace Ω] {X : Fin n → ℕ → Ω → ℝ}
    (hX : ∀ i s, Measurable (X i s)) (k : ℕ) :
    historySigma cfg X k ≤ mΩ :=
  (measurable_pastHistory cfg hX k).comap_le

/-- The full past filtration $\mathcal{F}_{k} = \sigma(X_r(s) : r < n, s < k)$ generated by all
asset returns strictly before stage $k$ (equal to $\bot$ at stage $k = 0$). -/
@[instance_reducible]
def pastFiltration {n : ℕ} {Ω : Type*} (X : Fin n → ℕ → Ω → ℝ) (k : ℕ) :
    MeasurableSpace Ω :=
  ⨆ (r : Fin n) (s : Fin k), MeasurableSpace.comap (X r s.val) inferInstance

/-- At stage $k = 0$, there are no prior stages, so `pastFiltration X 0 = ⊥`. -/
theorem pastFiltration_zero {n : ℕ} {Ω : Type*} (X : Fin n → ℕ → Ω → ℝ) :
    pastFiltration X 0 = ⊥ := by
  simp [pastFiltration]

/-- When all returns $X_i(s)$ are measurable, `pastFiltration X k` is a sub-$\sigma$-algebra of the
ambient measurable space. -/
theorem pastFiltration_le {n : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {X : Fin n → ℕ → Ω → ℝ} (hX : ∀ i s, Measurable (X i s)) (k : ℕ) :
    pastFiltration X k ≤ mΩ :=
  iSup_le fun r ↦ iSup_le fun s ↦ (hX r s.val).comap_le

/-- Every return $X_i(s)$ at stage $s < k$ is measurable with respect to `pastFiltration X k`. -/
theorem measurable_pastFiltration_of_lt {n : ℕ} {Ω : Type*} (X : Fin n → ℕ → Ω → ℝ)
    {i : Fin n} {s k : ℕ} (hs : s < k) :
    Measurable[pastFiltration X k] (X i s) :=
  measurable_iff_comap_le.mpr
    (le_iSup₂ (f := fun r (t : Fin k) ↦ MeasurableSpace.comap (X r t.val) inferInstance)
      i ⟨s, hs⟩)

/-- The lag-$m$ history $\sigma$-algebra `historySigma cfg X k` is contained in the full past
filtration `pastFiltration X k`. -/
theorem historySigma_le_pastFiltration {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*}
    (X : Fin n → ℕ → Ω → ℝ) (k : ℕ) :
    historySigma cfg X k ≤ pastFiltration X k := by
  let _ := pastFiltration X k
  rw [historySigma]
  refine Measurable.comap_le (measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun j ↦ ?_)
  dsimp only [pastHistory]
  by_cases h0 : 0 ≤ (k : ℤ) - (j.val + 1 : ℤ)
  · have hlt : ((k : ℤ) - (j.val + 1 : ℤ)).toNat < k := by omega
    have heq : (fun ω ↦ extendedReturn cfg X r ((k : ℤ) - (j.val + 1 : ℤ)) ω) =
        X r ((k : ℤ) - (j.val + 1 : ℤ)).toNat := by
      ext ω
      rw [extendedReturn, dite_eq_left h0]
    rw [heq]
    exact measurable_pastFiltration_of_lt X hlt
  · by_cases hm : -(m : ℤ) ≤ (k : ℤ) - (j.val + 1 : ℤ)
    · have heq : (fun ω ↦ extendedReturn cfg X r ((k : ℤ) - (j.val + 1 : ℤ)) ω) =
          fun _ ↦ cfg.xInit r ⟨(-((k : ℤ) - (j.val + 1 : ℤ)) - 1).toNat, by omega⟩ := by
        ext ω
        rw [extendedReturn, dite_eq_right h0, dite_eq_left hm]
      rw [heq]
      exact measurable_const
    · have heq : (fun ω ↦ extendedReturn cfg X r ((k : ℤ) - (j.val + 1 : ℤ)) ω) =
          fun _ ↦ cfg.d r := by
        ext ω
        rw [extendedReturn, dite_eq_right h0, dite_eq_right hm]
      rw [heq]
      exact measurable_const

/-- A stochastic process $X_i(k)$ ($i < n$, $k \in \mathbb{N}$) on $(\Omega, \mathcal{F}, \mu)$
is a generalized lattice process for configuration `cfg` if each $X_i(k)$ is measurable, takes
values in $\{u_i, d_i\}$ almost surely, and satisfies the order-$m$ Markov law
$\mathbb{P}(X_i(k) = u_i \mid \mathcal{F}_{k-1}) = \mathrm{condUpProb}(X(k-1:k-m))_i$
almost surely with respect to the full past filtration $\mathcal{F}_{k-1} =$
`pastFiltration X k`. -/
@[expose]
def IsGeneralizedLatticeProcess {n m : ℕ} (cfg : LatticeConfig n m) [NeZero m]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Fin n → ℕ → Ω → ℝ) : Prop :=
  (∀ i k, Measurable (X i k)) ∧
  (∀ i k, ∀ᵐ ω ∂μ, X i k ω = cfg.u i ∨ X i k ω = cfg.d i) ∧
  (∀ i k, μ[Set.indicator {ω | X i k ω = cfg.u i} 1 | pastFiltration X k] =ᵐ[μ]
    fun ω ↦ condUpProb cfg (pastHistory cfg X k ω) i)

/-- Unfolding equality for `IsGeneralizedLatticeProcess`. -/
theorem isGeneralizedLatticeProcess_def {n m : ℕ} (cfg : LatticeConfig n m) [NeZero m]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Fin n → ℕ → Ω → ℝ) :
    IsGeneralizedLatticeProcess cfg μ X =
      ((∀ i k, Measurable (X i k)) ∧
       (∀ i k, ∀ᵐ ω ∂μ, X i k ω = cfg.u i ∨ X i k ω = cfg.d i) ∧
       (∀ i k, μ[Set.indicator {ω | X i k ω = cfg.u i} 1 | pastFiltration X k] =ᵐ[μ]
         fun ω ↦ condUpProb cfg (pastHistory cfg X k ω) i)) :=
  rfl

theorem isGeneralizedLatticeProcess_iff {n m : ℕ} (cfg : LatticeConfig n m) [NeZero m]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Fin n → ℕ → Ω → ℝ) :
    IsGeneralizedLatticeProcess cfg μ X ↔
      ((∀ i k, Measurable (X i k)) ∧
       (∀ i k, ∀ᵐ ω ∂μ, X i k ω = cfg.u i ∨ X i k ω = cfg.d i) ∧
       (∀ i k, μ[Set.indicator {ω | X i k ω = cfg.u i} 1 | pastFiltration X k] =ᵐ[μ]
         fun ω ↦ condUpProb cfg (pastHistory cfg X k ω) i)) := by rfl

/-- Marginalizing the full-past Markov condition of a generalized lattice process down to the
lag-$m$ history $\sigma$-algebra `historySigma cfg X k` preserves
$\mathbb{P}(X_i(k) = u_i \mid X(k-1:k-m)) = \mathrm{condUpProb}(X(k-1:k-m))_i$
almost surely. -/
theorem IsGeneralizedLatticeProcess.condExp_historySigma {n m : ℕ} [NeZero m]
    {cfg : LatticeConfig n m} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {X : Fin n → ℕ → Ω → ℝ}
    (hproc : IsGeneralizedLatticeProcess cfg μ X) (i : Fin n) (k : ℕ) :
    μ[Set.indicator {ω | X i k ω = cfg.u i} 1 | historySigma cfg X k] =ᵐ[μ]
      fun ω ↦ condUpProb cfg (pastHistory cfg X k ω) i := by
  let A : Set Ω := {ω | X i k ω = cfg.u i}
  let g : Ω → ℝ := fun ω ↦ condUpProb cfg (pastHistory cfg X k ω) i
  have hm₁₂ : historySigma cfg X k ≤ pastFiltration X k :=
    historySigma_le_pastFiltration cfg X k
  have hm₂ : pastFiltration X k ≤ mΩ := pastFiltration_le hproc.1 k
  have hm₁ : historySigma cfg X k ≤ mΩ := hm₁₂.trans hm₂
  have hg_meas : Measurable[historySigma cfg X k] g := by
    have hcont : Continuous (fun h : Fin n → Fin m → ℝ ↦ condUpProb cfg h i) := by
      unfold condUpProb
      fun_prop
    exact hcont.measurable.comp (Measurable.of_comap_le le_rfl)
  have hg_int : Integrable g μ :=
    (integrable_congr (hproc.2.2 i k)).mp integrable_condExp
  calc
    μ[A.indicator (1 : Ω → ℝ) | historySigma cfg X k]
        =ᵐ[μ] μ[μ[A.indicator (1 : Ω → ℝ) | pastFiltration X k] | historySigma cfg X k] :=
      (condExp_condExp_of_le hm₁₂ hm₂).symm
    _ =ᵐ[μ] μ[g | historySigma cfg X k] := condExp_congr_ae (hproc.2.2 i k)
    _ = g := condExp_of_stronglyMeasurable hm₁ hg_meas.stronglyMeasurable hg_int

end HistoryAndProcess

section ProbabilityRecursion

/-- Initial upward return probability $p_i(-(j+1)) = (x_i(-(j+1)) - d_i) / (u_i - d_i)$
for $0 \le j < m$. -/
@[expose]
noncomputable def initUpProb {n m : ℕ} (cfg : LatticeConfig n m) (i : Fin n) (j : Fin m) : ℝ :=
  (cfg.xInit i j - cfg.d i) / (cfg.u i - cfg.d i)

/-- Under movement bounds and binary initial history, `initUpProb cfg i j ∈ [0, 1]`. -/
lemma initUpProb_mem_Icc {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) (hinit : IsBinaryHistory cfg cfg.xInit)
    (i : Fin n) (j : Fin m) :
    initUpProb cfg i j ∈ Set.Icc 0 1 := by
  have hud : 0 < cfg.u i - cfg.d i := hbounds.u_sub_d_pos i
  rcases hinit i j with h | h <;> simp [initUpProb, h, div_self hud.ne']

/-- Marginal probability $p_i(t) = \mathbb{P}(X_i(t) = u_i)$ for $t \ge 0$, extended to
initial lags $-m \le t < 0$ via `initUpProb` and $0$ for $t < -m$. -/
noncomputable def upProb {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (t : ℤ) : ℝ :=
  if h0 : 0 ≤ t then
    μ.real {ω | X i t.toNat ω = cfg.u i}
  else if hm : -(m : ℤ) ≤ t then
    initUpProb cfg i ⟨(-t - 1).toNat, by omega⟩
  else
    0

/-- At nonnegative stage $s : \mathbb{N}$, `upProb` equals $\mu_{\mathbb{R}}\{X_i(s) = u_i\}$. -/
lemma upProb_ofNat {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (s : ℕ) :
    upProb cfg μ X i (s : ℤ) = μ.real {ω | X i s ω = cfg.u i} := by
  simp [upProb]

/-- At initial lag $-(j+1)$ for $j : \mathrm{Fin}\, m$, `upProb` equals `initUpProb cfg i j`. -/
lemma upProb_neg_succ {n m : ℕ} (cfg : LatticeConfig n m) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (j : Fin m) :
    upProb cfg μ X i (-(j.val + 1 : ℤ)) = initUpProb cfg i j := by
  have h0 : ¬ (0 ≤ -(j.val + 1 : ℤ)) := by omega
  have hm : -(m : ℤ) ≤ -(j.val + 1 : ℤ) := by omega
  rw [upProb, dite_eq_right h0, dite_eq_left hm]
  congr 1
  ext
  simp

/-- Under a probability measure, movement bounds, and binary initial history, `upProb` lies
in $[0, 1]$ at every integer stage $t \in \mathbb{Z}$. -/
theorem upProb_mem_Icc {n m : ℕ} {cfg : LatticeConfig n m} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hbounds : InMovementBounds cfg) (hinit : IsBinaryHistory cfg cfg.xInit)
    (X : Fin n → ℕ → Ω → ℝ) (i : Fin n) (t : ℤ) :
    upProb cfg μ X i t ∈ Set.Icc 0 1 := by
  by_cases h0 : 0 ≤ t
  · rw [upProb, dite_eq_left h0]
    exact ⟨measureReal_nonneg, by simp⟩
  · by_cases hm : -(m : ℤ) ≤ t
    · rw [upProb, dite_eq_right h0, dite_eq_left hm]
      exact initUpProb_mem_Icc hbounds hinit i _
    · rw [upProb, dite_eq_right h0, dite_eq_right hm]
      exact ⟨le_rfl, zero_le_one⟩

private lemma integrable_extendedReturn {n m : ℕ} (cfg : LatticeConfig n m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ}
    (hmeas : ∀ i k, Measurable (X i k))
    (hbin : ∀ i k, ∀ᵐ ω ∂μ, X i k ω = cfg.u i ∨ X i k ω = cfg.d i)
    (i : Fin n) (t : ℤ) :
    Integrable (extendedReturn cfg X i t) μ := by
  by_cases h0 : 0 ≤ t
  · refine Integrable.of_bound (measurable_extendedReturn cfg hmeas i t).aestronglyMeasurable
      (max |cfg.u i| |cfg.d i|) ?_
    filter_upwards [hbin i t.toNat] with ω hω
    rw [extendedReturn, dite_eq_left h0, Real.norm_eq_abs]
    rcases hω with hu | hd
    · rw [hu]
      exact le_max_left _ _
    · rw [hd]
      exact le_max_right _ _
  · by_cases hm : -(m : ℤ) ≤ t
    · have heq : extendedReturn cfg X i t = fun _ ↦ cfg.xInit i ⟨(-t - 1).toNat, by omega⟩ := by
        ext ω
        rw [extendedReturn, dite_eq_right h0, dite_eq_left hm]
      rw [heq]
      exact integrable_const _
    · have heq : extendedReturn cfg X i t = fun _ ↦ cfg.d i := by
        ext ω
        rw [extendedReturn, dite_eq_right h0, dite_eq_right hm]
      rw [heq]
      exact integrable_const _

/-- Expected value identity $\mathbb{E}[X_i(t)] = (u_i - d_i) p_i(t) + d_i$ for every integer
stage $t \in \mathbb{Z}$. -/
theorem integral_extendedReturn_eq {n m : ℕ} (cfg : LatticeConfig n m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {X : Fin n → ℕ → Ω → ℝ}
    (hbounds : InMovementBounds cfg)
    (hmeas : ∀ i k, Measurable (X i k))
    (hbin : ∀ i k, ∀ᵐ ω ∂μ, X i k ω = cfg.u i ∨ X i k ω = cfg.d i)
    (i : Fin n) (t : ℤ) :
    ∫ ω, extendedReturn cfg X i t ω ∂μ = (cfg.u i - cfg.d i) * upProb cfg μ X i t + cfg.d i := by
  by_cases h0 : 0 ≤ t
  · rw [upProb, dite_eq_left h0]
    let A : Set Ω := {ω | X i t.toNat ω = cfg.u i}
    have hA : MeasurableSet A := (hmeas i t.toNat) (measurableSet_singleton (cfg.u i))
    have h_ae : extendedReturn cfg X i t =ᵐ[μ]
        fun ω ↦ (cfg.u i - cfg.d i) * A.indicator (1 : Ω → ℝ) ω + cfg.d i := by
      filter_upwards [hbin i t.toNat] with ω hω
      rw [extendedReturn, dite_eq_left h0]
      rcases hω with hu | hd
      · have hmem : ω ∈ A := hu
        simp [hu, Set.indicator_of_mem hmem]
      · have hnmem : ω ∉ A := by
          simp only [A, Set.mem_ofPred_eq, hd]
          exact (hbounds.u_ne_d i).symm
        simp [hd, Set.indicator_of_notMem hnmem]
    have hint_ind : Integrable (A.indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator hA
    rw [integral_congr_ae h_ae, integral_add (hint_ind.const_mul _) (integrable_const _),
      integral_const_mul, integral_indicator hA]
    simp [A, Measure.real]
  · by_cases hm : -(m : ℤ) ≤ t
    · have hud : cfg.u i - cfg.d i ≠ 0 := (hbounds.u_sub_d_pos i).ne'
      have heq : extendedReturn cfg X i t = fun _ ↦ cfg.xInit i ⟨(-t - 1).toNat, by omega⟩ := by
        ext ω
        rw [extendedReturn, dite_eq_right h0, dite_eq_left hm]
      rw [heq, upProb, dite_eq_right h0, dite_eq_left hm, integral_const, probReal_univ, one_smul,
        initUpProb, mul_div_cancel₀ _ hud, sub_add_cancel]
    · have heq : extendedReturn cfg X i t = fun _ ↦ cfg.d i := by
        ext ω
        rw [extendedReturn, dite_eq_right h0, dite_eq_right hm]
      rw [heq, upProb, dite_eq_right h0, dite_eq_right hm, integral_const, probReal_univ,
        one_smul, mul_zero, zero_add]

/-- Marginal probability recursion across all stages $k \in \mathbb{N}$:
$p_i(k) = \Phi_{i,0} + \sum_{j=1}^m \Phi_{i,j} ((u_i - d_i) p_i(k-j) + d_i) +
\sum_{\ell=1}^n \Gamma_{i,\ell} ((u_\ell - d_\ell) p_\ell(k-1) + d_\ell)$. -/
theorem lemma_prob_recursion {n m : ℕ} [NeZero m] (cfg : LatticeConfig n m)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : Fin n → ℕ → Ω → ℝ)
    (hbounds : InMovementBounds cfg) (hproc : IsGeneralizedLatticeProcess cfg μ X)
    (i : Fin n) (k : ℕ) :
    upProb cfg μ X i k =
      cfg.Φ i 0 +
        ∑ j : Fin m, cfg.Φ i j.succ *
          ((cfg.u i - cfg.d i) * upProb cfg μ X i ((k : ℤ) - (j.val + 1 : ℤ)) + cfg.d i) +
        ∑ ℓ : Fin n, cfg.Γ i ℓ *
          ((cfg.u ℓ - cfg.d ℓ) * upProb cfg μ X ℓ ((k : ℤ) - 1) + cfg.d ℓ) := by
  have hcond := hproc.condExp_historySigma i k
  rcases hproc with ⟨hmeas, hbin, -⟩
  let A : Set Ω := {ω | X i k ω = cfg.u i}
  have hA : MeasurableSet A := (hmeas i k) (measurableSet_singleton (cfg.u i))
  have hsig := historySigma_le cfg hmeas k
  have hstep1 : upProb cfg μ X i k = ∫ ω, (μ[A.indicator 1 | historySigma cfg X k]) ω ∂μ := by
    rw [upProb_ofNat, integral_condExp hsig, integral_indicator hA]
    simp [A, Measure.real]
  have hstep2 : ∫ ω, (μ[A.indicator 1 | historySigma cfg X k]) ω ∂μ =
      ∫ ω, condUpProb cfg (pastHistory cfg X k ω) i ∂μ :=
    integral_congr_ae hcond
  have hint_lag : ∀ j : Fin m, Integrable
      (fun ω ↦ cfg.Φ i j.succ * extendedReturn cfg X i ((k : ℤ) - (j.val + 1 : ℤ)) ω) μ :=
    fun j ↦ (integrable_extendedReturn cfg μ hmeas hbin i _).const_mul _
  have hint_cross : ∀ ℓ : Fin n,
      Integrable (fun ω ↦ cfg.Γ i ℓ * extendedReturn cfg X ℓ ((k : ℤ) - 1) ω) μ :=
    fun ℓ ↦ (integrable_extendedReturn cfg μ hmeas hbin ℓ _).const_mul _
  have hint_sum_lag : Integrable
      (fun ω ↦ ∑ j : Fin m,
        cfg.Φ i j.succ * extendedReturn cfg X i ((k : ℤ) - (j.val + 1 : ℤ)) ω) μ :=
    integrable_finsetSum _ fun j _ ↦ hint_lag j
  have hint_sum_cross : Integrable
      (fun ω ↦ ∑ ℓ : Fin n, cfg.Γ i ℓ * extendedReturn cfg X ℓ ((k : ℤ) - 1) ω) μ :=
    integrable_finsetSum _ fun ℓ _ ↦ hint_cross ℓ
  have hcond_eq : (fun ω ↦ condUpProb cfg (pastHistory cfg X k ω) i) =
      fun ω ↦ cfg.Φ i 0 +
        (∑ j : Fin m, cfg.Φ i j.succ * extendedReturn cfg X i ((k : ℤ) - (j.val + 1 : ℤ)) ω) +
        (∑ ℓ : Fin n, cfg.Γ i ℓ * extendedReturn cfg X ℓ ((k : ℤ) - 1) ω) := by
    ext ω
    simp [condUpProb, pastHistory]
  rw [hstep1, hstep2, hcond_eq]
  rw [integral_add _ hint_sum_cross, integral_add (integrable_const _) hint_sum_lag,
    integral_const, probReal_univ, one_smul,
    integral_finsetSum _ fun j _ ↦ hint_lag j,
    integral_finsetSum _ fun ℓ _ ↦ hint_cross ℓ]
  · congr 1
    · congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [integral_const_mul, integral_extendedReturn_eq cfg μ hbounds hmeas hbin]
    · refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [integral_const_mul, integral_extendedReturn_eq cfg μ hbounds hmeas hbin]
  · exact (integrable_const _).add hint_sum_lag

end ProbabilityRecursion

section BinomialLatticeFigure

/-- Two-asset, one-lag conditional upward probability for Asset 1 at stage $k = 0$,
depending on the initial realized returns $(x_1(-1), x_2(-1))$. -/
theorem fig_binomial_lattice_stage_zero {Ω : Type*} (cfg : LatticeConfig 2 1)
    (X : Fin 2 → ℕ → Ω → ℝ) (ω : Ω) :
    condUpProb cfg (pastHistory cfg X 0 ω) 0 =
      cfg.Φ 0 0 + (cfg.Φ 0 1 + cfg.Γ 0 0) * cfg.xInit 0 0 + cfg.Γ 0 1 * cfg.xInit 1 0 := by
  have h0 : extendedReturn cfg X 0 ((0 : ℕ) - ((0 : Fin 1).val + 1 : ℤ)) ω = cfg.xInit 0 0 := by
    simpa using extendedReturn_neg_succ cfg X 0 (0 : Fin 1) ω
  have h1 : extendedReturn cfg X 1 ((0 : ℕ) - ((0 : Fin 1).val + 1 : ℤ)) ω = cfg.xInit 1 0 := by
    simpa using extendedReturn_neg_succ cfg X 1 (0 : Fin 1) ω
  simp only [condUpProb, pastHistory, Fin.sum_univ_one, Fin.sum_univ_two, Fin.succ_zero_eq_one,
    h0, h1]
  ring

/-- Two-asset, one-lag conditional upward probability for Asset 1 at stage $k = 1$,
depending on the stage-$0$ realized returns $(X_1(0), X_2(0))$. -/
theorem fig_binomial_lattice_stage_one {Ω : Type*} (cfg : LatticeConfig 2 1)
    (X : Fin 2 → ℕ → Ω → ℝ) (ω : Ω) :
    condUpProb cfg (pastHistory cfg X 1 ω) 0 =
      cfg.Φ 0 0 + (cfg.Φ 0 1 + cfg.Γ 0 0) * X 0 0 ω + cfg.Γ 0 1 * X 1 0 ω := by
  have h0 : extendedReturn cfg X 0 ((1 : ℕ) - ((0 : Fin 1).val + 1 : ℤ)) ω = X 0 0 ω := by
    simpa using extendedReturn_ofNat cfg X 0 0 ω
  have h1 : extendedReturn cfg X 1 ((1 : ℕ) - ((0 : Fin 1).val + 1 : ℤ)) ω = X 1 0 ω := by
    simpa using extendedReturn_ofNat cfg X 1 0 ω
  simp only [condUpProb, pastHistory, Fin.sum_univ_one, Fin.sum_univ_two, Fin.succ_zero_eq_one,
    h0, h1]
  ring

/-- Stage-$0$ transition formula under the diagonal-zero convention $\Gamma_{1,1} = 0$,
yielding $\Phi_{1,0} + \Phi_{1,1} x_1(-1) + \Gamma_{1,2} x_2(-1)$. -/
theorem fig_binomial_lattice_stage_zero_diag_zero {Ω : Type*} (cfg : LatticeConfig 2 1)
    (hΓ : cfg.Γ 0 0 = 0) (X : Fin 2 → ℕ → Ω → ℝ) (ω : Ω) :
    condUpProb cfg (pastHistory cfg X 0 ω) 0 =
      cfg.Φ 0 0 + cfg.Φ 0 1 * cfg.xInit 0 0 + cfg.Γ 0 1 * cfg.xInit 1 0 := by
  rw [fig_binomial_lattice_stage_zero, hΓ, add_zero]

/-- Stage-$1$ upper-branch transition formula under $\Gamma_{1,1} = 0$ and $X_1(0) = u_1$,
yielding $\Phi_{1,0} + \Phi_{1,1} u_1 + \Gamma_{1,2} X_2(0)$. -/
theorem fig_binomial_lattice_stage_one_up {Ω : Type*} (cfg : LatticeConfig 2 1)
    (hΓ : cfg.Γ 0 0 = 0) (X : Fin 2 → ℕ → Ω → ℝ) (ω : Ω) (hu : X 0 0 ω = cfg.u 0) :
    condUpProb cfg (pastHistory cfg X 1 ω) 0 =
      cfg.Φ 0 0 + cfg.Φ 0 1 * cfg.u 0 + cfg.Γ 0 1 * X 1 0 ω := by
  rw [fig_binomial_lattice_stage_one, hΓ, add_zero, hu]

/-- Stage-$1$ lower-branch transition formula under $\Gamma_{1,1} = 0$ and $X_1(0) = d_1$,
yielding $\Phi_{1,0} + \Phi_{1,1} d_1 + \Gamma_{1,2} X_2(0)$. -/
theorem fig_binomial_lattice_stage_one_down {Ω : Type*} (cfg : LatticeConfig 2 1)
    (hΓ : cfg.Γ 0 0 = 0) (X : Fin 2 → ℕ → Ω → ℝ) (ω : Ω) (hd : X 0 0 ω = cfg.d 0) :
    condUpProb cfg (pastHistory cfg X 1 ω) 0 =
      cfg.Φ 0 0 + cfg.Φ 0 1 * cfg.d 0 + cfg.Γ 0 1 * X 1 0 ω := by
  rw [fig_binomial_lattice_stage_one, hΓ, add_zero, hd]

end BinomialLatticeFigure

section TrajectoryExistence

private def bernoulliFactor (p : ℝ) (x : Bool) : ℝ :=
  if x then p else 1 - p

private lemma bernoulliFactor_nonneg {p : ℝ} (hp : p ∈ Set.Icc 0 1) (x : Bool) :
    0 ≤ bernoulliFactor p x := by
  cases x <;> simp [bernoulliFactor, hp.1, hp.2]

private lemma sum_bernoulliFactor (p : ℝ) :
    ∑ x : Bool, bernoulliFactor p x = 1 := by
  simp [bernoulliFactor]

private noncomputable def prodBernoulliWeight {n : ℕ} (p : Fin n → ℝ) (b : Fin n → Bool) :
    ℝ≥0∞ :=
  ∏ i : Fin n, ENNReal.ofReal (bernoulliFactor (p i) (b i))

private lemma sum_prodBernoulliWeight {n : ℕ} (p : Fin n → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) :
    ∑ b : Fin n → Bool, prodBernoulliWeight p b = 1 := by
  unfold prodBernoulliWeight
  rw [← Fintype.prod_sum (fun i (x : Bool) ↦ ENNReal.ofReal (bernoulliFactor (p i) x))]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [Fintype.sum_bool, ← ENNReal.ofReal_add (bernoulliFactor_nonneg (hp i) true)
    (bernoulliFactor_nonneg (hp i) false)]
  simp [bernoulliFactor]

private noncomputable def prodBernoulliPMF {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) : PMF (Fin n → Bool) :=
  PMF.ofFintype (prodBernoulliWeight p) (sum_prodBernoulliWeight p hp)

private lemma integral_indicator_prodBernoulliPMF {n : ℕ} (p : Fin n → ℝ)
    (hp : ∀ i, p i ∈ Set.Icc 0 1) (i : Fin n) :
    ∫ b : Fin n → Bool, Set.indicator {b : Fin n → Bool | b i = true} 1 b
      ∂(prodBernoulliPMF p hp).toMeasure = p i := by
  rw [PMF.integral_eq_sum]
  have hterm : ∀ b : Fin n → Bool,
      ((prodBernoulliPMF p hp) b).toReal • Set.indicator {b : Fin n → Bool | b i = true} 1 b =
        ∏ r : Fin n, if r = i then (if b r then p i else 0) else bernoulliFactor (p r) (b r) := by
    intro b
    have hw : ((prodBernoulliPMF p hp) b).toReal = ∏ r : Fin n, bernoulliFactor (p r) (b r) := by
      simp only [prodBernoulliPMF, PMF.ofFintype_apply, prodBernoulliWeight, ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      exact ENNReal.toReal_ofReal (bernoulliFactor_nonneg (hp r) (b r))
    rw [smul_eq_mul, hw]
    by_cases hbi : b i = true
    · have hmem : b ∈ {b : Fin n → Bool | b i = true} := hbi
      rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      by_cases hri : r = i
      · subst hri
        simp [hbi, bernoulliFactor]
      · simp [hri]
    · have hnmem : b ∉ {b : Fin n → Bool | b i = true} := hbi
      have hbf : b i = false := Bool.eq_false_iff.mpr hbi
      rw [Set.indicator_of_notMem hnmem, mul_zero]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [hbf]
  simp_rw [hterm]
  rw [← Fintype.prod_sum
      (fun r (x : Bool) ↦ if r = i then (if x then p i else 0) else bernoulliFactor (p r) x),
    Finset.prod_eq_single i]
  · simp
  · intro r _ hri
    simp only [hri, ↓reduceIte]
    exact sum_bernoulliFactor (p r)
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

private def canonicalReturn {n m : ℕ} (cfg : LatticeConfig n m)
    (i : Fin n) (k : ℕ) (ω : ℕ → (Fin n → Bool)) : ℝ :=
  if ω k i then cfg.u i else cfg.d i

private lemma measurable_canonicalReturn {n m : ℕ} (cfg : LatticeConfig n m)
    (i : Fin n) (k : ℕ) :
    Measurable (canonicalReturn cfg i k) := by
  have hcoord : Measurable (fun ω : ℕ → (Fin n → Bool) ↦ ω k i) :=
    (measurable_pi_apply i).comp (measurable_pi_apply k)
  exact (Measurable.of_discrete (f := fun b : Bool ↦ if b then cfg.u i else cfg.d i)).comp hcoord

private lemma canonicalReturn_binary {n m : ℕ} (cfg : LatticeConfig n m)
    (i : Fin n) (k : ℕ) (ω : ℕ → (Fin n → Bool)) :
    canonicalReturn cfg i k ω = cfg.u i ∨ canonicalReturn cfg i k ω = cfg.d i := by
  cases h : ω k i <;> simp [canonicalReturn, h]

private lemma indicator_canonicalReturn_eq {n m : ℕ} {cfg : LatticeConfig n m}
    (hbounds : InMovementBounds cfg) (i : Fin n) (k : ℕ) :
    Set.indicator {ω : ℕ → (Fin n → Bool) | canonicalReturn cfg i k ω = cfg.u i}
        (1 : (ℕ → (Fin n → Bool)) → ℝ) =
      fun ω ↦ Set.indicator {b : Fin n → Bool | b i = true} (1 : (Fin n → Bool) → ℝ) (ω k) := by
  ext ω
  cases h : ω k i
  · have hne : cfg.d i ≠ cfg.u i := (hbounds.u_ne_d i).symm
    have hn1 : ω ∉ {ω : ℕ → (Fin n → Bool) | canonicalReturn cfg i k ω = cfg.u i} := by
      simp [canonicalReturn, h, hne]
    have hn2 : ω k ∉ {b : Fin n → Bool | b i = true} := by
      simp [h]
    rw [Set.indicator_of_notMem hn1, Set.indicator_of_notMem hn2]
  · have hm1 : ω ∈ {ω : ℕ → (Fin n → Bool) | canonicalReturn cfg i k ω = cfg.u i} := by
      simp [canonicalReturn, h]
    have hm2 : ω k ∈ {b : Fin n → Bool | b i = true} := by
      simp [h]
    rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2, Pi.one_apply, Pi.one_apply]

private lemma pastHistory_canonicalReturn_zero {n m : ℕ} (cfg : LatticeConfig n m)
    (ω : ℕ → (Fin n → Bool)) :
    pastHistory cfg (canonicalReturn cfg) 0 ω = cfg.xInit := by
  ext i j
  simpa [pastHistory] using extendedReturn_neg_succ cfg (canonicalReturn cfg) i j ω

private def prefixHistory {n m : ℕ} (cfg : LatticeConfig n m) (a : ℕ)
    (x : Π _ : Finset.Iic a, (Fin n → Bool)) : Fin n → Fin m → ℝ :=
  fun i j ↦
    if h : j.val ≤ a then
      if x ⟨a - j.val, Finset.mem_Iic.mpr (Nat.sub_le a j.val)⟩ i then cfg.u i else cfg.d i
    else
      cfg.xInit i ⟨j.val - a - 1, by omega⟩

private lemma prefixHistory_isBinary {n m : ℕ} (cfg : LatticeConfig n m)
    (hinit : IsBinaryHistory cfg cfg.xInit) (a : ℕ)
    (x : Π _ : Finset.Iic a, (Fin n → Bool)) :
    IsBinaryHistory cfg (prefixHistory cfg a x) := by
  intro i j
  by_cases h : j.val ≤ a
  · cases hb : x ⟨a - j.val, Finset.mem_Iic.mpr (Nat.sub_le a j.val)⟩ i <;>
      simp [prefixHistory, h, hb]
  · simp only [prefixHistory, dite_eq_right h]
    exact hinit i _

private lemma pastHistory_canonicalReturn_succ {n m : ℕ} (cfg : LatticeConfig n m)
    (a : ℕ) (ω : ℕ → (Fin n → Bool)) :
    pastHistory cfg (canonicalReturn cfg) (a + 1) ω =
      prefixHistory cfg a (Preorder.frestrictLe a ω) := by
  ext i j
  simp only [pastHistory, prefixHistory]
  by_cases h : j.val ≤ a
  · have h0 : 0 ≤ (((a + 1 : ℕ) : ℤ) - (j.val + 1 : ℤ)) := by omega
    have hnat : (((a + 1 : ℕ) : ℤ) - (j.val + 1 : ℤ)).toNat = a - j.val := by omega
    rw [extendedReturn, dite_eq_left h0, hnat, dite_eq_left h]
    rfl
  · have h0 : ¬ (0 ≤ (((a + 1 : ℕ) : ℤ) - (j.val + 1 : ℤ))) := by omega
    have hm : -(m : ℤ) ≤ (((a + 1 : ℕ) : ℤ) - (j.val + 1 : ℤ)) := by omega
    rw [extendedReturn, dite_eq_right h0, dite_eq_left hm, dite_eq_right h]
    congr 1
    ext
    simp

private lemma pastFiltration_canonicalReturn_succ_le {n m : ℕ} (cfg : LatticeConfig n m)
    (a : ℕ) :
    pastFiltration (canonicalReturn cfg) (a + 1) ≤
      MeasurableSpace.comap
        (Preorder.frestrictLe (π := fun _ : ℕ ↦ Fin n → Bool) a) MeasurableSpace.pi := by
  refine iSup_le fun r ↦ iSup_le fun s ↦ Measurable.comap_le ?_
  have hs_le : s.val ≤ a := Nat.lt_succ_iff.mp s.isLt
  have hcoord : Measurable[MeasurableSpace.comap
      (Preorder.frestrictLe (π := fun _ : ℕ ↦ Fin n → Bool) a) MeasurableSpace.pi]
      (fun ω : ℕ → (Fin n → Bool) ↦ ω s.val r) := by
    have heq : (fun ω : ℕ → (Fin n → Bool) ↦ ω s.val r) =
        (fun x : Π _ : Finset.Iic a, (Fin n → Bool) ↦
          x ⟨s.val, Finset.mem_Iic.mpr hs_le⟩ r) ∘ Preorder.frestrictLe a := rfl
    rw [heq]
    exact Measurable.of_discrete.comp (Measurable.of_comap_le le_rfl)
  exact (Measurable.of_discrete (f := fun b : Bool ↦ if b then cfg.u r else cfg.d r)).comp
    hcoord

private noncomputable def latticeStepKernel {n m : ℕ} (cfg : LatticeConfig n m) [NeZero m]
    (hinit : IsBinaryHistory cfg cfg.xInit) (hprob : HasBoundedCondProb cfg) (a : ℕ) :
    ProbabilityTheory.Kernel (Π _ : Finset.Iic a, (Fin n → Bool)) (Fin n → Bool) :=
  ProbabilityTheory.Kernel.ofFunOfCountable fun x ↦
    (prodBernoulliPMF (condUpProb cfg (prefixHistory cfg a x))
      (hprob _ (prefixHistory_isBinary cfg hinit a x))).toMeasure

private instance instIsMarkovKernel_latticeStepKernel {n m : ℕ} (cfg : LatticeConfig n m)
    [NeZero m] (hinit : IsBinaryHistory cfg cfg.xInit) (hprob : HasBoundedCondProb cfg) (a : ℕ) :
    ProbabilityTheory.IsMarkovKernel (latticeStepKernel cfg hinit hprob a) :=
  ⟨fun _ ↦ PMF.toMeasure.isProbabilityMeasure _⟩

private lemma map_trajMeasure_zero {X : ℕ → Type*} [∀ k, MeasurableSpace (X k)]
    (μ₀ : Measure (X 0))
    (κ : (a : ℕ) → ProbabilityTheory.Kernel (Π _ : Finset.Iic a, X _) (X (a + 1)))
    [∀ a, ProbabilityTheory.IsMarkovKernel (κ a)] :
    (ProbabilityTheory.Kernel.trajMeasure μ₀ κ).map (fun ω ↦ ω 0) = μ₀ := by
  let e := MeasurableEquiv.piUnique (fun i : Finset.Iic 0 ↦ X i)
  have heq : (fun ω : Π k, X k ↦ ω 0) = e ∘ Preorder.frestrictLe 0 := by
    ext ω
    rfl
  have hfrestrict : (ProbabilityTheory.Kernel.trajMeasure μ₀ κ).map (Preorder.frestrictLe 0) =
      μ₀.map e.symm := by
    rw [ProbabilityTheory.Kernel.trajMeasure,
      Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0),
      ProbabilityTheory.Kernel.traj_map_frestrictLe, ProbabilityTheory.Kernel.partialTraj_le le_rfl]
    ext s hs
    rw [Measure.bind_apply hs (ProbabilityTheory.Kernel.measurable _).aemeasurable]
    have hdet : ∀ a,
        (ProbabilityTheory.Kernel.deterministic
          (Preorder.frestrictLe₂ (π := X) le_rfl)
          (Preorder.measurable_frestrictLe₂ le_rfl) a) s = s.indicator 1 a := by
      intro a
      rw [ProbabilityTheory.Kernel.deterministic_apply, Measure.dirac_apply' _ hs]
      rfl
    simp_rw [hdet]
    exact lintegral_indicator_one hs
  rw [heq, ← Measure.map_map e.measurable (Preorder.measurable_frestrictLe 0), hfrestrict,
    Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]

private lemma condExp_canonicalReturn_zero_of_map {n m : ℕ} (cfg : LatticeConfig n m) [NeZero m]
    (hbounds : InMovementBounds cfg) (hinit : IsBinaryHistory cfg cfg.xInit)
    (hprob : HasBoundedCondProb cfg)
    (μ : Measure (ℕ → (Fin n → Bool))) [IsProbabilityMeasure μ]
    (hmap : μ.map (fun ω : ℕ → (Fin n → Bool) ↦ ω 0) =
      (prodBernoulliPMF (condUpProb cfg cfg.xInit) (hprob cfg.xInit hinit)).toMeasure)
    (i : Fin n) :
    μ[Set.indicator {ω | canonicalReturn cfg i 0 ω = cfg.u i} 1 |
        pastFiltration (canonicalReturn cfg) 0] =ᵐ[μ]
      fun ω ↦ condUpProb cfg (pastHistory cfg (canonicalReturn cfg) 0 ω) i := by
  have hf_meas : StronglyMeasurable
      (Set.indicator {b : Fin n → Bool | b i = true} (1 : (Fin n → Bool) → ℝ)) :=
    (Measurable.of_discrete).stronglyMeasurable
  rw [pastFiltration_zero, condExp_bot, indicator_canonicalReturn_eq hbounds i 0]
  refine Filter.Eventually.of_forall fun ω ↦ ?_
  dsimp only
  rw [← integral_map (measurable_pi_apply 0).aemeasurable hf_meas.aestronglyMeasurable, hmap,
    pastHistory_canonicalReturn_zero]
  exact integral_indicator_prodBernoulliPMF (condUpProb cfg cfg.xInit) (hprob cfg.xInit hinit) i

private lemma condExp_canonicalReturn_succ_of_condDistrib {n m : ℕ} (cfg : LatticeConfig n m)
    [NeZero m] (hbounds : InMovementBounds cfg) (hinit : IsBinaryHistory cfg cfg.xInit)
    (hprob : HasBoundedCondProb cfg)
    (μ : Measure (ℕ → (Fin n → Bool))) [IsProbabilityMeasure μ]
    (a : ℕ)
    (hcd_ker : ProbabilityTheory.condDistrib (fun ω : ℕ → (Fin n → Bool) ↦ ω (a + 1))
      (Preorder.frestrictLe a) μ =ᵐ[μ.map (Preorder.frestrictLe a)]
      latticeStepKernel cfg hinit hprob a)
    (i : Fin n) :
    μ[Set.indicator {ω | canonicalReturn cfg i (a + 1) ω = cfg.u i} 1 |
        pastFiltration (canonicalReturn cfg) (a + 1)] =ᵐ[μ]
      fun ω ↦ condUpProb cfg (pastHistory cfg (canonicalReturn cfg) (a + 1) ω) i := by
  let m₁ := pastFiltration (canonicalReturn cfg) (a + 1)
  let m₂ := MeasurableSpace.comap
    (Preorder.frestrictLe (π := fun _ : ℕ ↦ Fin n → Bool) a) MeasurableSpace.pi
  let f : (ℕ → (Fin n → Bool)) → ℝ :=
    fun ω ↦ Set.indicator {b : Fin n → Bool | b i = true} 1 (ω (a + 1))
  let g : (ℕ → (Fin n → Bool)) → ℝ :=
    fun ω ↦ condUpProb cfg (pastHistory cfg (canonicalReturn cfg) (a + 1) ω) i
  have hm₁₂ : m₁ ≤ m₂ := pastFiltration_canonicalReturn_succ_le cfg a
  have hm₂ := (Preorder.measurable_frestrictLe (X := fun _ : ℕ ↦ Fin n → Bool) a).comap_le
  have hf_sm : StronglyMeasurable
      (Set.indicator {b : Fin n → Bool | b i = true} (1 : (Fin n → Bool) → ℝ)) :=
    (Measurable.of_discrete).stronglyMeasurable
  have hf_int : Integrable f μ := by
    refine Integrable.of_bound
      (hf_sm.comp_measurable (measurable_pi_apply (a + 1))).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    by_cases h : ω (a + 1) ∈ {b : Fin n → Bool | b i = true}
    · simp [f, Set.indicator_of_mem h]
    · simp [f, Set.indicator_of_notMem h]
  have hcd : μ[f | m₂] =ᵐ[μ]
      fun ω ↦ ∫ b, Set.indicator {b : Fin n → Bool | b i = true} 1 b
        ∂(ProbabilityTheory.condDistrib (fun ω : ℕ → (Fin n → Bool) ↦ ω (a + 1))
            (Preorder.frestrictLe a) μ (Preorder.frestrictLe a ω)) :=
    ProbabilityTheory.condExp_ae_eq_integral_condDistrib
      (Preorder.measurable_frestrictLe a) (measurable_pi_apply (a + 1)).aemeasurable hf_sm hf_int
  have hcd_ae : ∀ᵐ ω ∂μ,
      ProbabilityTheory.condDistrib (fun ω : ℕ → (Fin n → Bool) ↦ ω (a + 1))
        (Preorder.frestrictLe a) μ (Preorder.frestrictLe a ω) =
      latticeStepKernel cfg hinit hprob a (Preorder.frestrictLe a ω) :=
    ae_of_ae_map (Preorder.measurable_frestrictLe a).aemeasurable hcd_ker
  have hm₂_eq : μ[f | m₂] =ᵐ[μ] g := by
    filter_upwards [hcd, hcd_ae] with ω h1 h2
    rw [h1, h2]
    change ∫ b, Set.indicator {b : Fin n → Bool | b i = true} 1 b
      ∂(prodBernoulliPMF
        (condUpProb cfg (prefixHistory cfg a (Preorder.frestrictLe a ω))) _).toMeasure =
      condUpProb cfg (pastHistory cfg (canonicalReturn cfg) (a + 1) ω) i
    rw [integral_indicator_prodBernoulliPMF, pastHistory_canonicalReturn_succ]
  have hg_meas_m₁ : Measurable[m₁] g := by
    have hcont : Continuous (fun h : Fin n → Fin m → ℝ ↦ condUpProb cfg h i) := by
      unfold condUpProb
      fun_prop
    have hg_meas_hist : Measurable[historySigma cfg (canonicalReturn cfg) (a + 1)] g :=
      hcont.measurable.comp (Measurable.of_comap_le le_rfl)
    exact hg_meas_hist.mono (historySigma_le_pastFiltration cfg _ (a + 1)) le_rfl
  have hg_int : Integrable g μ := by
    refine Integrable.of_bound (hg_meas_m₁.mono (hm₁₂.trans hm₂) le_rfl).aestronglyMeasurable
      1 (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hb : IsBinaryHistory cfg (pastHistory cfg (canonicalReturn cfg) (a + 1) ω) := by
      rw [pastHistory_canonicalReturn_succ]
      exact prefixHistory_isBinary cfg hinit a (Preorder.frestrictLe a ω)
    have hmem := hprob _ hb i
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hmem.1], hmem.2⟩
  rw [indicator_canonicalReturn_eq hbounds i (a + 1)]
  calc
    μ[f | m₁] =ᵐ[μ] μ[μ[f | m₂] | m₁] := (condExp_condExp_of_le hm₁₂ hm₂).symm
    _ =ᵐ[μ] μ[g | m₁] := condExp_congr_ae hm₂_eq
    _ = g := condExp_of_stronglyMeasurable (hm₁₂.trans hm₂) hg_meas_m₁.stronglyMeasurable hg_int

/-- For any admissible $n$-asset, $m$-lag lattice configuration (`m ≥ 1`), there exists
a probability measure $\mu$ on infinite binary trajectories
$\mathbb{N} \to (\mathrm{Fin}\, n \to \mathrm{Bool})$ (constructed via Ionescu--Tulcea `trajMeasure`
with product-Bernoulli transition kernels) and a return process $X$ forming a generalized lattice
process. -/
theorem exists_generalizedLatticeProcess {n m : ℕ} [NeZero m]
    (cfg : LatticeConfig n m) (hcfg : IsAdmissibleLatticeConfig cfg) :
    ∃ (μ : Measure (ℕ → (Fin n → Bool))),
      IsProbabilityMeasure μ ∧
      ∃ (X : Fin n → ℕ → (ℕ → (Fin n → Bool)) → ℝ),
        IsGeneralizedLatticeProcess cfg μ X := by
  rcases hcfg with ⟨hbounds, hinit, hprob⟩
  let μ₀ := (prodBernoulliPMF (condUpProb cfg cfg.xInit) (hprob cfg.xInit hinit)).toMeasure
  have hμ₀ : IsProbabilityMeasure μ₀ := PMF.toMeasure.isProbabilityMeasure _
  let κ := latticeStepKernel cfg hinit hprob
  have hκ : ∀ a, ProbabilityTheory.IsMarkovKernel (κ a) :=
    instIsMarkovKernel_latticeStepKernel cfg hinit hprob
  let μ := ProbabilityTheory.Kernel.trajMeasure (X := fun _ : ℕ ↦ Fin n → Bool) μ₀ κ
  have hμ : IsProbabilityMeasure μ := inferInstance
  refine ⟨μ, hμ, canonicalReturn cfg, ?_, ?_, ?_⟩
  · intro i k
    exact measurable_canonicalReturn cfg i k
  · intro i k
    exact Filter.Eventually.of_forall (canonicalReturn_binary cfg i k)
  · intro i k
    cases k with
    | zero =>
      exact condExp_canonicalReturn_zero_of_map cfg hbounds hinit hprob μ
        (map_trajMeasure_zero (X := fun _ : ℕ ↦ Fin n → Bool) μ₀ κ) i
    | succ a =>
      exact condExp_canonicalReturn_succ_of_condDistrib cfg hbounds hinit hprob μ a
        (ProbabilityTheory.Kernel.condDistrib_trajMeasure (X := fun _ : ℕ ↦ Fin n → Bool)) i

end TrajectoryExistence

section NontrivialBenchmark

/-- A concrete non-degenerate 2-asset, 2-lag generalized lattice configuration with asymmetric
movement bounds, mixed binary initial history, and nonzero serial and cross-asset correlations. -/
@[expose]
noncomputable def nontrivialTwoAssetConfig : LatticeConfig 2 2 where
  u := ![(1 : ℝ) / 5, 1 / 4]
  d := ![-(1 : ℝ) / 5, -(1 : ℝ) / 6]
  Φ := ![![(1 : ℝ) / 2, 1 / 4, -(1 : ℝ) / 4], ![(1 : ℝ) / 2, -(1 : ℝ) / 5, 1 / 5]]
  Γ := ![![0, (1 : ℝ) / 4], ![-(1 : ℝ) / 4, 0]]
  xInit := ![![(1 : ℝ) / 5, -(1 : ℝ) / 5], ![-(1 : ℝ) / 6, 1 / 4]]

private lemma nontrivialTwoAssetConfig_bounds :
    InMovementBounds nontrivialTwoAssetConfig := by
  intro i
  fin_cases i <;> dsimp [nontrivialTwoAssetConfig] <;> norm_num

private lemma nontrivialTwoAssetConfig_init :
    IsBinaryHistory nontrivialTwoAssetConfig nontrivialTwoAssetConfig.xInit := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [nontrivialTwoAssetConfig]

private lemma nontrivialTwoAssetConfig_entry_abs_le {h : Fin 2 → Fin 2 → ℝ}
    (hh : IsBinaryHistory nontrivialTwoAssetConfig h) (i j : Fin 2) :
    |h i j| ≤ 1 / 4 := by
  rcases hh i j with hval | hval <;>
    (rw [hval]; fin_cases i <;> dsimp [nontrivialTwoAssetConfig] <;> norm_num)

/-- Strict conditional upward return probabilities $p_i \in (0, 1)$ on all binary histories
for `nontrivialTwoAssetConfig`. -/
theorem nontrivialTwoAssetConfig_strictCondProb :
    HasStrictCondProb nontrivialTwoAssetConfig := by
  intro h hh i
  have h00_bounds := abs_le.mp (nontrivialTwoAssetConfig_entry_abs_le hh 0 0)
  have h01_bounds := abs_le.mp (nontrivialTwoAssetConfig_entry_abs_le hh 0 1)
  have h10_bounds := abs_le.mp (nontrivialTwoAssetConfig_entry_abs_le hh 1 0)
  have h11_bounds := abs_le.mp (nontrivialTwoAssetConfig_entry_abs_le hh 1 1)
  fin_cases i
  · simp only [condUpProb, Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    dsimp [nontrivialTwoAssetConfig]
    exact ⟨by linarith, by linarith⟩
  · simp only [condUpProb, Fin.sum_univ_two, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    dsimp [nontrivialTwoAssetConfig]
    exact ⟨by linarith, by linarith⟩

/-- Admissibility of the 2-asset, 2-lag benchmark configuration `nontrivialTwoAssetConfig`. -/
theorem nontrivialTwoAssetConfig_admissible :
    IsAdmissibleLatticeConfig nontrivialTwoAssetConfig :=
  ⟨nontrivialTwoAssetConfig_bounds, nontrivialTwoAssetConfig_init,
    nontrivialTwoAssetConfig_strictCondProb.hasBoundedCondProb⟩

/-- The serial correlation matrix `nontrivialTwoAssetConfig.Φ` is nonzero. -/
theorem nontrivialTwoAssetConfig_phi_ne_zero :
    nontrivialTwoAssetConfig.Φ ≠ 0 := by
  intro h
  have h0 : nontrivialTwoAssetConfig.Φ 0 0 = 0 := congrFun (congrFun h 0) 0
  simp [nontrivialTwoAssetConfig] at h0

/-- The cross-asset correlation matrix `nontrivialTwoAssetConfig.Γ` is nonzero. -/
theorem nontrivialTwoAssetConfig_gamma_ne_zero :
    nontrivialTwoAssetConfig.Γ ≠ 0 := by
  intro h
  have h01 : nontrivialTwoAssetConfig.Γ 0 1 = 0 := congrFun (congrFun h 0) 1
  simp [nontrivialTwoAssetConfig] at h01

/-- Existence of an infinite-horizon generalized lattice return process realizing
`nontrivialTwoAssetConfig`. -/
theorem exists_nontrivialTwoAssetProcess :
    ∃ (μ : Measure (ℕ → (Fin 2 → Bool))),
      IsProbabilityMeasure μ ∧
      ∃ (X : Fin 2 → ℕ → (ℕ → (Fin 2 → Bool)) → ℝ),
        IsGeneralizedLatticeProcess nontrivialTwoAssetConfig μ X :=
  exists_generalizedLatticeProcess nontrivialTwoAssetConfig nontrivialTwoAssetConfig_admissible

end NontrivialBenchmark

end Papers.arxiv_2310_11023
