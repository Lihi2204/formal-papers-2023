module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Żuławiński, Aleksandra Grzesiek,
   Radosław Zimroz, Agnieszka Wyłomańska, "Identification and validation of periodic
   autoregressive model with additive noise: finite-variance case", arXiv:2308.11265 (v2),
   https://arxiv.org/abs/2308.11265v2, DOI: https://doi.org/10.1016/j.cam.2023.115131. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.TimeSeries.WhiteNoise
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Probability.Independence.DisjointBlocks

import Mathlib.Algebra.Ring.Periodic

/-!
# Core Definitions for Noise-Corrupted Periodic Autoregressive Models

This module defines the foundational objects for the finite-variance periodic autoregressive
model with additive noise ($\mathrm{PAR}(p)$ with additive noise), its periodic correlation
property, its residual process, its $T$-dimensional and trimmed $(T - p)$-dimensional block
residual vectors, its residual matrix $\mathbf{A}$, and its residual covariance matrix
$\mathbf{\Gamma}^R$.

## Main declarations

- `Papers.arxiv_2308_11265.IsPeriodicCoeff`, `Papers.arxiv_2308_11265.extCoeff`: $T$-periodic
  autoregressive coefficients $\phi_1(t), \dots, \phi_p(t)$ and the $-1$/zero-padded extended
  coefficient sequence $\phi_j(t)$ for $j \in \mathbb{Z}$ with $\phi_0(t) = -1$.
- `Papers.arxiv_2308_11265.IsPeriodicallyCorrelated`: periodic correlation of a second-order
  discrete-time process with period $T$.
- `Papers.arxiv_2308_11265.IsIIDZeroMeanVar`, `Papers.arxiv_2308_11265.IsPAR`,
  `Papers.arxiv_2308_11265.IsNoiseCorruptedPAR`, `Papers.arxiv_2308_11265.minBlockMultiple`:
  i.i.d. zero-mean finite-variance innovations and noise, the pure $\mathrm{PAR}(p)$ model, the
  noise-corrupted $\mathrm{PAR}(p)$ model $Y_t = X_t + Z_t$, and the $KT$-period lifting when
  $p \ge T$.
- `Papers.arxiv_2308_11265.residual`, `Papers.arxiv_2308_11265.residualVec`,
  `Papers.arxiv_2308_11265.trimmedResidualVec`, `Papers.arxiv_2308_11265.innovBlockVec`,
  `Papers.arxiv_2308_11265.noiseBlockVec`, `Papers.arxiv_2308_11265.residualMatrix`,
  `Papers.arxiv_2308_11265.residualCovMatrix`, `Papers.arxiv_2308_11265.residualCovEntry`:
  residual sequence, $T$-dimensional and trimmed residual blocks, Appendix A matrix factor, and
  residual covariance matrix.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.11265v2`):

- Section 2, Definition 1, Eqs. (1)–(2): `IsPeriodicCoeff`, `IsIIDZeroMeanVar`, `IsPAR`,
  `IsNoiseCorruptedPAR`, `minBlockMultiple`, and `IsNoiseCorruptedPAR.transfer_period_mul`.
- Section 2, Eq. (3) (periodically correlated property): `IsPeriodicallyCorrelated`,
  `isPeriodicallyCorrelated_of_isWeaklyStationary`, and
  `IsNoiseCorruptedPAR.isPeriodicallyCorrelated`.
- Section 2, Eqs. (5)–(7): `residual`, `residualVec`, `trimmedResidualVec`, `extCoeff`, and
  `residualCovEntry`.
- Appendix A, Eqs. (A.1)–(A.3): `innovBlockVec`, `noiseBlockVec`, `residualMatrix`, and
  `residualCovMatrix`.

## Formalization notes

See `Papers/arxiv_2308_11265/README.md` (`## Formalization Notes`) for the lag-$1$ cross-covariance
of adjacent $T$-dimensional residual blocks $\mathbf{R}_n$ and $\mathbf{R}_{n+1}$.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix ProbabilityTheory

namespace Papers.arxiv_2308_11265

/-! ### Periodic coefficients and extended coefficients -/

section PeriodicCoefficients

/-- Periodicity of the autoregressive coefficient family $\phi_1(t), \dots, \phi_p(t)$ with period
$T$: $\phi_j(t + T) = \phi_j(t)$ for all $1 \le j \le p$ and all $t \in \mathbb{Z}$. -/
def IsPeriodicCoeff (T p : ℕ) (φ : ℕ → ℤ → ℝ) : Prop :=
  ∀ j ∈ Finset.Icc 1 p, ∀ t : ℤ, φ j (t + (T : ℤ)) = φ j t

/-- Definitional equality for `IsPeriodicCoeff`. -/
lemma isPeriodicCoeff_def (T p : ℕ) (φ : ℕ → ℤ → ℝ) :
    IsPeriodicCoeff T p φ =
      ∀ j ∈ Finset.Icc 1 p, ∀ t : ℤ, φ j (t + (T : ℤ)) = φ j t :=
  rfl

/-- Unfolding equivalence characterizing `IsPeriodicCoeff`. -/
@[simp, grind =]
lemma isPeriodicCoeff_iff {T p : ℕ} {φ : ℕ → ℤ → ℝ} :
    IsPeriodicCoeff T p φ ↔
      ∀ j ∈ Finset.Icc 1 p, ∀ t : ℤ, φ j (t + (T : ℤ)) = φ j t :=
  Iff.rfl

/-- One-period shift invariance of a periodic autoregressive coefficient $\phi_j$ for
$1 \le j \le p$. -/
theorem IsPeriodicCoeff.add_period {T p : ℕ} {φ : ℕ → ℤ → ℝ}
    (hφ : IsPeriodicCoeff T p φ) {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p) (t : ℤ) :
    φ j (t + (T : ℤ)) = φ j t :=
  hφ j (Finset.mem_Icc.mpr ⟨hj1, hjp⟩) t

/-- Integer-multiple period shift invariance $\phi_j(t + kT) = \phi_j(t)$ for $1 \le j \le p$
and $k \in \mathbb{Z}$. -/
theorem IsPeriodicCoeff.add_zsmul_period {T p : ℕ} {φ : ℕ → ℤ → ℝ}
    (hφ : IsPeriodicCoeff T p φ) {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p) (k t : ℤ) :
    φ j (t + k * (T : ℤ)) = φ j t := by
  have hp : Function.Periodic (φ j) (T : ℤ) := fun u ↦ hφ.add_period hj1 hjp u
  exact hp.int_mul k t

/-- Extended autoregressive coefficient $\phi_j(t)$ indexed by $j \in \mathbb{Z}$, with
$\phi_0(t) = -1$, $\phi_j(t)$ as given for $1 \le j \le p$, and $\phi_j(t) = 0$ outside
$\{0, \dots, p\}$. -/
def extCoeff (p : ℕ) (φ : ℕ → ℤ → ℝ) (j t : ℤ) : ℝ :=
  if j = 0 then -1 else if 1 ≤ j ∧ j ≤ (p : ℤ) then φ j.natAbs t else 0

/-- Definitional equality for `extCoeff`. -/
lemma extCoeff_def (p : ℕ) (φ : ℕ → ℤ → ℝ) (j t : ℤ) :
    extCoeff p φ j t =
      if j = 0 then -1 else if 1 ≤ j ∧ j ≤ (p : ℤ) then φ j.natAbs t else 0 :=
  rfl

/-- At lag $0$, the extended coefficient equals $-1$. -/
@[simp]
lemma extCoeff_zero (p : ℕ) (φ : ℕ → ℤ → ℝ) (t : ℤ) :
    extCoeff p φ 0 t = -1 := by
  rw [extCoeff_def, ite_eq_left rfl]

/-- At an in-range natural lag $1 \le j \le p$, the extended coefficient recovers $\phi_j(t)$. -/
@[simp]
lemma extCoeff_natCast (p : ℕ) (φ : ℕ → ℤ → ℝ) {j : ℕ} (hj1 : 1 ≤ j) (hjp : j ≤ p) (t : ℤ) :
    extCoeff p φ (j : ℤ) t = φ j t := by
  have hne : (j : ℤ) ≠ 0 := by omega
  have hrange : (1 : ℤ) ≤ (j : ℤ) ∧ (j : ℤ) ≤ (p : ℤ) := ⟨by omega, by omega⟩
  rw [extCoeff_def, ite_eq_right (fun h ↦ hne h), ite_eq_left hrange, Int.natAbs_natCast]

/-- At any negative lag $j < 0$, the extended coefficient vanishes. -/
@[simp]
lemma extCoeff_of_lt_zero (p : ℕ) (φ : ℕ → ℤ → ℝ) {j : ℤ} (hj : j < 0) (t : ℤ) :
    extCoeff p φ j t = 0 := by
  rw [extCoeff_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- At any lag $j > p$, the extended coefficient vanishes. -/
@[simp]
lemma extCoeff_of_gt (p : ℕ) (φ : ℕ → ℤ → ℝ) {j : ℤ} (hj : (p : ℤ) < j) (t : ℤ) :
    extCoeff p φ j t = 0 := by
  rw [extCoeff_def, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- One-period shift invariance of the extended coefficient `extCoeff`. -/
theorem IsPeriodicCoeff.extCoeff_add_period {T p : ℕ} {φ : ℕ → ℤ → ℝ}
    (hφ : IsPeriodicCoeff T p φ) (j t : ℤ) :
    extCoeff p φ j (t + (T : ℤ)) = extCoeff p φ j t := by
  rw [extCoeff_def, extCoeff_def]
  split_ifs with h0 hr
  · rfl
  · exact hφ.add_period (by omega) (by omega) t
  · rfl

/-- Integer-multiple period shift invariance of the extended coefficient `extCoeff`. -/
theorem IsPeriodicCoeff.extCoeff_add_zsmul {T p : ℕ} {φ : ℕ → ℤ → ℝ}
    (hφ : IsPeriodicCoeff T p φ) (j k t : ℤ) :
    extCoeff p φ j (t + k * (T : ℤ)) = extCoeff p φ j t := by
  have hp : Function.Periodic (extCoeff p φ j) (T : ℤ) := fun u ↦ hφ.extCoeff_add_period j u
  exact hp.int_mul k t

end PeriodicCoefficients

/-! ### Periodically correlated processes -/

section PeriodicallyCorrelated

/-- A discrete-time second-order process $Y : \mathbb{Z} \to \Omega \to \mathbb{R}$ is
periodically correlated with period $T$ under $P$ if every coordinate belongs to $L^2(P)$, its mean
satisfies $\mathbb{E}[Y_{t+T}] = \mathbb{E}[Y_t]$, and its covariance satisfies
$\mathrm{Cov}(Y_{t+T}, Y_{t+h+T}) = \mathrm{Cov}(Y_t, Y_{t+h})$ for all $t, h \in \mathbb{Z}$. -/
def IsPeriodicallyCorrelated (T : ℕ) {Ω : Type*} [MeasurableSpace Ω] (Y : ℤ → Ω → ℝ)
    (P : Measure Ω) : Prop :=
  (∀ t : ℤ, MemLp (Y t) 2 P) ∧
    (∀ t : ℤ, ∫ ω, Y (t + (T : ℤ)) ω ∂P = ∫ ω, Y t ω ∂P) ∧
    (∀ t h : ℤ, cov[Y (t + (T : ℤ)), Y (t + h + (T : ℤ)); P] = cov[Y t, Y (t + h); P])

/-- Definitional equality for `IsPeriodicallyCorrelated`. -/
lemma isPeriodicallyCorrelated_def (T : ℕ) {Ω : Type*} [MeasurableSpace Ω] (Y : ℤ → Ω → ℝ)
    (P : Measure Ω) :
    IsPeriodicallyCorrelated T Y P =
      ((∀ t : ℤ, MemLp (Y t) 2 P) ∧
        (∀ t : ℤ, ∫ ω, Y (t + (T : ℤ)) ω ∂P = ∫ ω, Y t ω ∂P) ∧
        (∀ t h : ℤ, cov[Y (t + (T : ℤ)), Y (t + h + (T : ℤ)); P] = cov[Y t, Y (t + h); P])) :=
  rfl

/-- Unfolding equivalence characterizing `IsPeriodicallyCorrelated`. -/
@[grind =]
lemma isPeriodicallyCorrelated_iff {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℤ → Ω → ℝ} {P : Measure Ω} :
    IsPeriodicallyCorrelated T Y P ↔
      (∀ t : ℤ, MemLp (Y t) 2 P) ∧
        (∀ t : ℤ, ∫ ω, Y (t + (T : ℤ)) ω ∂P = ∫ ω, Y t ω ∂P) ∧
        (∀ t h : ℤ, cov[Y (t + (T : ℤ)), Y (t + h + (T : ℤ)); P] = cov[Y t, Y (t + h); P]) :=
  Iff.rfl

/-- Every weakly stationary process is periodically correlated for any period $T \in \mathbb{N}$. -/
theorem isPeriodicallyCorrelated_of_isWeaklyStationary (T : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℤ → Ω → ℝ} {P : Measure Ω} (hY : IsWeaklyStationary Y P) :
    IsPeriodicallyCorrelated T Y P := by
  refine ⟨hY.memLp, fun t ↦ (hY.integral_eq (t + (T : ℤ))).trans (hY.integral_eq t).symm,
    fun t h ↦ ?_⟩
  have h1 := hY.cov_eq (t + (T : ℤ)) (t + h + (T : ℤ))
  have h2 := hY.cov_eq t (t + h)
  rw [h1, h2, show (t + (T : ℤ)) - (t + h + (T : ℤ)) = t - (t + h) by ring]

/-- Integer-multiple period shift invariance of covariance for a periodically correlated
process: $\mathrm{Cov}(Y_{t + kT}, Y_{s + kT}) = \mathrm{Cov}(Y_t, Y_s)$ for all
$t, s, k \in \mathbb{Z}$. -/
theorem IsPeriodicallyCorrelated.cov_add_zsmul {T : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {Y : ℤ → Ω → ℝ} {P : Measure Ω} (hY : IsPeriodicallyCorrelated T Y P) (t s k : ℤ) :
    cov[Y (t + k * (T : ℤ)), Y (s + k * (T : ℤ)); P] = cov[Y t, Y s; P] := by
  let h : ℤ := s - t
  let f : ℤ → ℝ := fun u ↦ cov[Y u, Y (u + h); P]
  have hp : Function.Periodic f (T : ℤ) := by
    intro u
    change cov[Y (u + (T : ℤ)), Y (u + (T : ℤ) + h); P] = cov[Y u, Y (u + h); P]
    have hadd : u + (T : ℤ) + h = u + h + (T : ℤ) := by ring
    rw [hadd]
    exact hY.2.2 u h
  have hmul := hp.int_mul k t
  change cov[Y (t + k * (T : ℤ)), Y (t + k * (T : ℤ) + (s - t)); P] =
    cov[Y t, Y (t + (s - t)); P] at hmul
  have h1 : t + k * (T : ℤ) + (s - t) = s + k * (T : ℤ) := by ring
  have h2 : t + (s - t) = s := by ring
  rwa [h1, h2] at hmul

end PeriodicallyCorrelated

/-! ### I.i.d. zero-mean finite-variance sequences, PAR(p), and noise-corrupted PAR(p) -/

section Models

/-- A sequence $\xi : \mathbb{Z} \to \Omega \to \mathbb{R}$ is i.i.d. with mean zero and finite
variance $\sigma^2$ under $P$ if it is mutually independent, identically distributed with $\xi_0$,
square-integrable at every time, centered, and of constant variance $\sigma^2$. -/
def IsIIDZeroMeanVar {Ω : Type*} [MeasurableSpace Ω] (ξ : ℤ → Ω → ℝ) (σSq : ℝ)
    (P : Measure Ω) : Prop :=
  iIndepFun ξ P ∧
    (∀ t : ℤ, IdentDistrib (ξ t) (ξ 0) P P) ∧
    (∀ t : ℤ, MemLp (ξ t) 2 P) ∧
    (∀ t : ℤ, ∫ ω, ξ t ω ∂P = 0) ∧
    (∀ t : ℤ, Var[ξ t; P] = σSq)

/-- Definitional equality for `IsIIDZeroMeanVar`. -/
lemma isIIDZeroMeanVar_def {Ω : Type*} [MeasurableSpace Ω] (ξ : ℤ → Ω → ℝ) (σSq : ℝ)
    (P : Measure Ω) :
    IsIIDZeroMeanVar ξ σSq P =
      (iIndepFun ξ P ∧
        (∀ t : ℤ, IdentDistrib (ξ t) (ξ 0) P P) ∧
        (∀ t : ℤ, MemLp (ξ t) 2 P) ∧
        (∀ t : ℤ, ∫ ω, ξ t ω ∂P = 0) ∧
        (∀ t : ℤ, Var[ξ t; P] = σSq)) :=
  rfl

/-- Unfolding equivalence characterizing `IsIIDZeroMeanVar`. -/
@[grind =]
lemma isIIDZeroMeanVar_iff {Ω : Type*} [MeasurableSpace Ω] {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    {P : Measure Ω} :
    IsIIDZeroMeanVar ξ σSq P ↔
      iIndepFun ξ P ∧
        (∀ t : ℤ, IdentDistrib (ξ t) (ξ 0) P P) ∧
        (∀ t : ℤ, MemLp (ξ t) 2 P) ∧
        (∀ t : ℤ, ∫ ω, ξ t ω ∂P = 0) ∧
        (∀ t : ℤ, Var[ξ t; P] = σSq) :=
  Iff.rfl

/-- Mutual independence of an `IsIIDZeroMeanVar` sequence. -/
lemma IsIIDZeroMeanVar.iIndepFun {Ω : Type*} [MeasurableSpace Ω] {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    {P : Measure Ω} (h : IsIIDZeroMeanVar ξ σSq P) : iIndepFun ξ P :=
  h.1

/-- Identical distribution of every coordinate of an `IsIIDZeroMeanVar` sequence with index $0$. -/
lemma IsIIDZeroMeanVar.identDistrib {Ω : Type*} [MeasurableSpace Ω] {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    {P : Measure Ω} (h : IsIIDZeroMeanVar ξ σSq P) (t : ℤ) : IdentDistrib (ξ t) (ξ 0) P P :=
  h.2.1 t

/-- Square-integrability of every coordinate of an `IsIIDZeroMeanVar` sequence. -/
lemma IsIIDZeroMeanVar.memLp {Ω : Type*} [MeasurableSpace Ω] {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    {P : Measure Ω} (h : IsIIDZeroMeanVar ξ σSq P) (t : ℤ) : MemLp (ξ t) 2 P :=
  h.2.2.1 t

/-- Zero expectation of every coordinate of an `IsIIDZeroMeanVar` sequence. -/
lemma IsIIDZeroMeanVar.integral_eq_zero {Ω : Type*} [MeasurableSpace Ω] {ξ : ℤ → Ω → ℝ}
    {σSq : ℝ} {P : Measure Ω} (h : IsIIDZeroMeanVar ξ σSq P) (t : ℤ) : ∫ ω, ξ t ω ∂P = 0 :=
  h.2.2.2.1 t

/-- Constant variance $\sigma^2$ of every coordinate of an `IsIIDZeroMeanVar` sequence. -/
lemma IsIIDZeroMeanVar.variance_eq {Ω : Type*} [MeasurableSpace Ω] {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    {P : Measure Ω} (h : IsIIDZeroMeanVar ξ σSq P) (t : ℤ) : Var[ξ t; P] = σSq :=
  h.2.2.2.2 t

/-- An `IsIIDZeroMeanVar` hypothesis witnesses that the underlying measure $P$ is a probability
measure. -/
lemma IsIIDZeroMeanVar.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {ξ : ℤ → Ω → ℝ}
    {σSq : ℝ} {P : Measure Ω} (h : IsIIDZeroMeanVar ξ σSq P) : IsProbabilityMeasure P :=
  h.iIndepFun.isProbabilityMeasure

/-- Any `IsIIDZeroMeanVar` sequence is weak white noise with the same variance $\sigma^2$. -/
theorem IsIIDZeroMeanVar.isWhiteNoise {Ω : Type*} [MeasurableSpace Ω] {ξ : ℤ → Ω → ℝ} {σSq : ℝ}
    {P : Measure Ω} (h : IsIIDZeroMeanVar ξ σSq P) : IsWhiteNoise ξ σSq P :=
  ⟨h.memLp, h.integral_eq_zero, h.variance_eq,
    fun t s hts ↦ (h.iIndepFun.indepFun hts).covariance_eq_zero (h.memLp t) (h.memLp s)⟩

/-- Nonnegativity of the variance $\sigma^2$ of an `IsIIDZeroMeanVar` sequence. -/
theorem IsIIDZeroMeanVar.sigmaSq_nonneg {Ω : Type*} [MeasurableSpace Ω] {ξ : ℤ → Ω → ℝ}
    {σSq : ℝ} {P : Measure Ω} (h : IsIIDZeroMeanVar ξ σSq P) : 0 ≤ σSq :=
  h.isWhiteNoise.sigmaSq_nonneg

/-- Second moment $\mathbb{E}[\xi_t^2] = \sigma^2$ for an `IsIIDZeroMeanVar` sequence. -/
theorem IsIIDZeroMeanVar.integral_sq_eq {Ω : Type*} [MeasurableSpace Ω] {ξ : ℤ → Ω → ℝ}
    {σSq : ℝ} {P : Measure Ω} (h : IsIIDZeroMeanVar ξ σSq P) (t : ℤ) :
    ∫ ω, (ξ t ω) ^ 2 ∂P = σSq := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  exact h.isWhiteNoise.integral_sq_eq t

/-- Orthogonality $\mathbb{E}[\xi_t \xi_s] = 0$ for distinct indices $t \neq s$ in an
`IsIIDZeroMeanVar` sequence. -/
theorem IsIIDZeroMeanVar.integral_mul_eq_zero {Ω : Type*} [MeasurableSpace Ω] {ξ : ℤ → Ω → ℝ}
    {σSq : ℝ} {P : Measure Ω} (h : IsIIDZeroMeanVar ξ σSq P) {t s : ℤ} (hts : t ≠ s) :
    ∫ ω, ξ t ω * ξ s ω ∂P = 0 := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  exact h.isWhiteNoise.integral_mul_eq_zero hts

/-- Pure finite-variance periodic autoregressive model $\mathrm{PAR}(p)$ with period $T > 0$,
periodic coefficients $\phi_1, \dots, \phi_p$, and i.i.d. zero-mean finite-variance innovations
$\xi$ satisfying $X_t - \sum_{j=1}^p \phi_j(t) X_{t-j} = \xi_t$. -/
def IsPAR (p T : ℕ) (φ : ℕ → ℤ → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (X ξ : ℤ → Ω → ℝ) (σξSq : ℝ) (P : Measure Ω) : Prop :=
  0 < T ∧
    IsPeriodicCoeff T p φ ∧
    IsIIDZeroMeanVar ξ σξSq P ∧
    (∀ t : ℤ, MemLp (X t) 2 P) ∧
    (∀ t : ℤ, ∀ ω : Ω, X t ω - ∑ j ∈ Finset.Icc 1 p, φ j t * X (t - (j : ℤ)) ω = ξ t ω)

/-- Definitional equality for `IsPAR`. -/
lemma isPAR_def (p T : ℕ) (φ : ℕ → ℤ → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (X ξ : ℤ → Ω → ℝ) (σξSq : ℝ) (P : Measure Ω) :
    IsPAR p T φ X ξ σξSq P =
      (0 < T ∧
        IsPeriodicCoeff T p φ ∧
        IsIIDZeroMeanVar ξ σξSq P ∧
        (∀ t : ℤ, MemLp (X t) 2 P) ∧
        (∀ t : ℤ, ∀ ω : Ω, X t ω - ∑ j ∈ Finset.Icc 1 p, φ j t * X (t - (j : ℤ)) ω = ξ t ω)) :=
  rfl

/-- Unfolding equivalence characterizing `IsPAR`. -/
@[grind =]
lemma isPAR_iff {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {X ξ : ℤ → Ω → ℝ} {σξSq : ℝ} {P : Measure Ω} :
    IsPAR p T φ X ξ σξSq P ↔
      0 < T ∧
        IsPeriodicCoeff T p φ ∧
        IsIIDZeroMeanVar ξ σξSq P ∧
        (∀ t : ℤ, MemLp (X t) 2 P) ∧
        (∀ t : ℤ, ∀ ω : Ω, X t ω - ∑ j ∈ Finset.Icc 1 p, φ j t * X (t - (j : ℤ)) ω = ξ t ω) :=
  Iff.rfl

/-- Positivity of the period $T$ of a $\mathrm{PAR}(p)$ model. -/
lemma IsPAR.period_pos {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {X ξ : ℤ → Ω → ℝ} {σξSq : ℝ} {P : Measure Ω} (h : IsPAR p T φ X ξ σξSq P) : 0 < T :=
  h.1

/-- Periodicity of the coefficients of a $\mathrm{PAR}(p)$ model. -/
lemma IsPAR.isPeriodicCoeff {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {X ξ : ℤ → Ω → ℝ} {σξSq : ℝ} {P : Measure Ω} (h : IsPAR p T φ X ξ σξSq P) :
    IsPeriodicCoeff T p φ :=
  h.2.1

/-- Innovation distribution and independence assumption of a $\mathrm{PAR}(p)$ model. -/
lemma IsPAR.innov_iid {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {X ξ : ℤ → Ω → ℝ} {σξSq : ℝ} {P : Measure Ω} (h : IsPAR p T φ X ξ σξSq P) :
    IsIIDZeroMeanVar ξ σξSq P :=
  h.2.2.1

/-- Square-integrability of every coordinate $X_t$ of a finite-variance $\mathrm{PAR}(p)$
model. -/
lemma IsPAR.memLp {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {X ξ : ℤ → Ω → ℝ} {σξSq : ℝ} {P : Measure Ω} (h : IsPAR p T φ X ξ σξSq P) (t : ℤ) :
    MemLp (X t) 2 P :=
  h.2.2.2.1 t

/-- Defining autoregressive recurrence equation $X_t - \sum_{j=1}^p \phi_j(t) X_{t-j} = \xi_t$ of
a $\mathrm{PAR}(p)$ model. -/
lemma IsPAR.eq {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {X ξ : ℤ → Ω → ℝ} {σξSq : ℝ} {P : Measure Ω} (h : IsPAR p T φ X ξ σξSq P) (t : ℤ)
    (ω : Ω) :
    X t ω - ∑ j ∈ Finset.Icc 1 p, φ j t * X (t - (j : ℤ)) ω = ξ t ω :=
  h.2.2.2.2 t ω

/-- Noise-corrupted $\mathrm{PAR}(p)$ model $Y_t = X_t + Z_t$, where $X$ is a finite-variance
$\mathrm{PAR}(p)$ model with innovations $\xi$ and $Z$ is an independent i.i.d. zero-mean
finite-variance additive noise sequence. -/
def IsNoiseCorruptedPAR (p T : ℕ) (φ : ℕ → ℤ → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Y X ξ Z : ℤ → Ω → ℝ) (σξSq σZSq : ℝ) (P : Measure Ω) : Prop :=
  IsPAR p T φ X ξ σξSq P ∧
    IsIIDZeroMeanVar Z σZSq P ∧
    IndepFun (fun ω t ↦ ξ t ω) (fun ω t ↦ Z t ω) P ∧
    (∀ t : ℤ, ∀ ω : Ω, Y t ω = X t ω + Z t ω)

/-- Definitional equality for `IsNoiseCorruptedPAR`. -/
lemma isNoiseCorruptedPAR_def (p T : ℕ) (φ : ℕ → ℤ → ℝ) {Ω : Type*} [MeasurableSpace Ω]
    (Y X ξ Z : ℤ → Ω → ℝ) (σξSq σZSq : ℝ) (P : Measure Ω) :
    IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P =
      (IsPAR p T φ X ξ σξSq P ∧
        IsIIDZeroMeanVar Z σZSq P ∧
        IndepFun (fun ω t ↦ ξ t ω) (fun ω t ↦ Z t ω) P ∧
        (∀ t : ℤ, ∀ ω : Ω, Y t ω = X t ω + Z t ω)) :=
  rfl

/-- Unfolding equivalence characterizing `IsNoiseCorruptedPAR`. -/
@[grind =]
lemma isNoiseCorruptedPAR_iff {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω} :
    IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P ↔
      IsPAR p T φ X ξ σξSq P ∧
        IsIIDZeroMeanVar Z σZSq P ∧
        IndepFun (fun ω t ↦ ξ t ω) (fun ω t ↦ Z t ω) P ∧
        (∀ t : ℤ, ∀ ω : Ω, Y t ω = X t ω + Z t ω) :=
  Iff.rfl

/-- The underlying pure $\mathrm{PAR}(p)$ model of a noise-corrupted $\mathrm{PAR}(p)$ model. -/
lemma IsNoiseCorruptedPAR.par {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) :
    IsPAR p T φ X ξ σξSq P :=
  h.1

/-- The additive noise distribution and independence hypothesis of a noise-corrupted
$\mathrm{PAR}(p)$ model. -/
lemma IsNoiseCorruptedPAR.noise_iid {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) :
    IsIIDZeroMeanVar Z σZSq P :=
  h.2.1

/-- Independence between the innovation sequence $\xi$ and the additive noise sequence $Z$. -/
lemma IsNoiseCorruptedPAR.indep_innov_noise {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) :
    IndepFun (fun ω t ↦ ξ t ω) (fun ω t ↦ Z t ω) P :=
  h.2.2.1

/-- Additive observation equation $Y_t = X_t + Z_t$ of a noise-corrupted $\mathrm{PAR}(p)$
model. -/
lemma IsNoiseCorruptedPAR.add_eq {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (t : ℤ) (ω : Ω) :
    Y t ω = X t ω + Z t ω :=
  h.2.2.2 t ω

/-- A noise-corrupted $\mathrm{PAR}(p)$ model implies that $P$ is a probability measure. -/
lemma IsNoiseCorruptedPAR.isProbabilityMeasure {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) :
    IsProbabilityMeasure P :=
  h.par.innov_iid.isProbabilityMeasure

/-- Every coordinate $Y_t$ of a finite-variance noise-corrupted $\mathrm{PAR}(p)$ model belongs
to $L^2(P)$. -/
theorem IsNoiseCorruptedPAR.memLp {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (t : ℤ) :
    MemLp (Y t) 2 P := by
  have heq : Y t = fun ω ↦ X t ω + Z t ω := funext (h.add_eq t)
  rw [heq]
  exact (h.par.memLp t).add (h.noise_iid.memLp t)

/-- The expectation of $Y_t = X_t + Z_t$ equals the expectation of $X_t$. -/
theorem IsNoiseCorruptedPAR.integral_eq {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
    {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) (t : ℤ) :
    ∫ ω, Y t ω ∂P = ∫ ω, X t ω ∂P := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have heq : Y t = fun ω ↦ X t ω + Z t ω := funext (h.add_eq t)
  rw [heq, integral_add ((h.par.memLp t).integrable one_le_two)
    ((h.noise_iid.memLp t).integrable one_le_two), h.noise_iid.integral_eq_zero t, add_zero]

/-- If every coordinate $X_t$ of the pure $\mathrm{PAR}(p)$ component is measurable with respect
to the $\sigma$-algebra generated by the innovation sequence $\xi$, then $\mathrm{Cov}(X_t, Z_s)
= 0$ for all $t, s \in \mathbb{Z}$. -/
theorem IsNoiseCorruptedPAR.cov_pure_noise_eq_zero {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P)
    (hX_meas : ∀ t : ℤ, Measurable[TauCeti.Probability.blockSigma ξ Set.univ] (X t)) (t s : ℤ) :
    cov[X t, Z s; P] = 0 := by
  let mPi : MeasurableSpace (ℤ → ℝ) := inferInstance
  have hle_block :
      TauCeti.Probability.blockSigma ξ Set.univ ≤
        MeasurableSpace.comap (fun ω (u : ℤ) ↦ ξ u ω) mPi := by
    rw [TauCeti.Probability.blockSigma_le_iff]
    intro i _
    have hcomp : ξ i = (fun g : ℤ → ℝ ↦ g i) ∘ (fun ω (u : ℤ) ↦ ξ u ω) := rfl
    rw [hcomp]
    exact (measurable_pi_apply i).comp (comap_measurable _)
  have hle_X :
      MeasurableSpace.comap (X t) inferInstance ≤
        MeasurableSpace.comap (fun ω (u : ℤ) ↦ ξ u ω) mPi :=
    (hX_meas t).comap_le.trans hle_block
  have hle_Z :
      MeasurableSpace.comap (Z s) inferInstance ≤
        MeasurableSpace.comap (fun ω (u : ℤ) ↦ Z u ω) mPi := by
    have hcomp : Z s = (fun g : ℤ → ℝ ↦ g s) ∘ (fun ω (u : ℤ) ↦ Z u ω) := rfl
    rw [hcomp]
    exact ((measurable_pi_apply s).comp (comap_measurable (fun ω (u : ℤ) ↦ Z u ω))).comap_le
  have hind : IndepFun (X t) (Z s) P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le ((IndepFun_iff_Indep _ _ _).mp h.indep_innov_noise) hle_X hle_Z
  exact hind.covariance_eq_zero (h.par.memLp t) (h.noise_iid.memLp s)

/-- If the pure $\mathrm{PAR}(p)$ process $X$ is periodically correlated with period $T$ and
uncorrelated with the additive noise $Z$, then the noise-corrupted process $Y = X + Z$ is also
periodically correlated with period $T$. -/
theorem IsNoiseCorruptedPAR.isPeriodicallyCorrelated {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P)
    (hX : IsPeriodicallyCorrelated T X P)
    (hXZ : ∀ t s : ℤ, cov[X t, Z s; P] = 0) :
    IsPeriodicallyCorrelated T Y P := by
  have _ : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hZ_pc : IsPeriodicallyCorrelated T Z P :=
    isPeriodicallyCorrelated_of_isWeaklyStationary T h.noise_iid.isWhiteNoise.isWeaklyStationary
  have hcov_Y (u v : ℤ) : cov[Y u, Y v; P] = cov[X u, X v; P] + cov[Z u, Z v; P] := by
    have hu : Y u = X u + Z u := funext (h.add_eq u)
    have hv : Y v = X v + Z v := funext (h.add_eq v)
    rw [hu, hv,
      covariance_add_left (h.par.memLp u) (h.noise_iid.memLp u)
        ((h.par.memLp v).add (h.noise_iid.memLp v)),
      covariance_add_right (h.par.memLp u) (h.par.memLp v) (h.noise_iid.memLp v),
      covariance_add_right (h.noise_iid.memLp u) (h.par.memLp v) (h.noise_iid.memLp v),
      hXZ u v, covariance_comm (Z u) (X v), hXZ v u]
    ring
  refine ⟨h.memLp, fun t ↦ ?_, fun t l ↦ ?_⟩
  · rw [h.integral_eq (t + (T : ℤ)), h.integral_eq t, hX.2.1 t]
  · rw [hcov_Y (t + (T : ℤ)) (t + l + (T : ℤ)), hcov_Y t (t + l),
      hX.2.2 t l, hZ_pc.2.2 t l]

/-- Lifting a period-$T$ noise-corrupted $\mathrm{PAR}(p)$ model to any positive multiple period
$K T$ ($1 \le K$), used when $p \ge T$. -/
theorem IsNoiseCorruptedPAR.transfer_period_mul {p T : ℕ} {φ : ℕ → ℤ → ℝ} {Ω : Type*}
    [MeasurableSpace Ω] {Y X ξ Z : ℤ → Ω → ℝ} {σξSq σZSq : ℝ} {P : Measure Ω}
    (h : IsNoiseCorruptedPAR p T φ Y X ξ Z σξSq σZSq P) {K : ℕ} (hK : 1 ≤ K) :
    IsNoiseCorruptedPAR p (K * T) φ Y X ξ Z σξSq σZSq P := by
  refine ⟨⟨Nat.mul_pos hK h.par.period_pos, fun j hj t ↦ ?_, h.par.innov_iid, h.par.memLp,
    h.par.eq⟩, h.noise_iid, h.indep_innov_noise, h.add_eq⟩
  rw [Nat.cast_mul]
  exact h.par.isPeriodicCoeff.add_zsmul_period (Finset.mem_Icc.mp hj).1
    (Finset.mem_Icc.mp hj).2 (K : ℤ) t

/-- Minimal block multiple $K = \lfloor p / T \rfloor + 1$ satisfying $p < K T$ when $0 < T$. -/
def minBlockMultiple (p T : ℕ) : ℕ :=
  p / T + 1

/-- Definitional equality for `minBlockMultiple`. -/
lemma minBlockMultiple_def (p T : ℕ) :
    minBlockMultiple p T = p / T + 1 :=
  rfl

/-- `minBlockMultiple p T` is always positive. -/
lemma minBlockMultiple_pos (p T : ℕ) : 0 < minBlockMultiple p T :=
  Nat.succ_pos _

/-- Whenever $0 < T$, the multiple $K = \mathrm{minBlockMultiple}(p, T)$ satisfies $p < K T$. -/
theorem lt_minBlockMultiple_mul (p : ℕ) {T : ℕ} (hT : 0 < T) :
    p < minBlockMultiple p T * T := by
  rw [minBlockMultiple_def, add_mul, one_mul]
  have hmod : p % T < T := Nat.mod_lt p hT
  have hdiv : T * (p / T) + p % T = p := Nat.div_add_mod p T
  nlinarith

/-- Minimality of `minBlockMultiple p T`: any natural number $K$ satisfying $p < K T$ satisfies
$\mathrm{minBlockMultiple}(p, T) \le K$. -/
theorem minBlockMultiple_le_of_lt_mul {p T K : ℕ} (hK : p < K * T) :
    minBlockMultiple p T ≤ K := by
  rw [minBlockMultiple_def]
  by_contra hlt
  have hle : K ≤ p / T := Nat.lt_succ_iff.mp (Nat.not_le.mp hlt)
  have hmul : K * T ≤ p / T * T := Nat.mul_le_mul_right T hle
  have hdiv : p / T * T ≤ p := Nat.div_mul_le_self p T
  omega

end Models

/-! ### Residuals, block vectors, and covariance matrix definitions -/

section ResidualDefinitions

/-- Residual $R_t = Y_t - \sum_{j=1}^p \phi_j(t) Y_{t-j}$ of a $\mathrm{PAR}(p)$ model. -/
def residual (p : ℕ) (φ : ℕ → ℤ → ℝ) {Ω : Type*} (Y : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) : ℝ :=
  Y t ω - ∑ j ∈ Finset.Icc 1 p, φ j t * Y (t - (j : ℤ)) ω

/-- Definitional equality for `residual`. -/
lemma residual_def (p : ℕ) (φ : ℕ → ℤ → ℝ) {Ω : Type*} (Y : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    residual p φ Y t ω = Y t ω - ∑ j ∈ Finset.Icc 1 p, φ j t * Y (t - (j : ℤ)) ω :=
  rfl

/-- Pointwise evaluation of `residual`. -/
@[simp, grind =]
lemma residual_apply (p : ℕ) (φ : ℕ → ℤ → ℝ) {Ω : Type*} (Y : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    residual p φ Y t ω = Y t ω - ∑ j ∈ Finset.Icc 1 p, φ j t * Y (t - (j : ℤ)) ω :=
  rfl

/-- $T$-dimensional residual block vector $\mathbf{R}_n = [R_{nT+1}, \dots, R_{(n+1)T}]$ in
`EuclideanSpace ℝ (Fin T)`. -/
noncomputable def residualVec (T : ℕ) {Ω : Type*} (R : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) :
    EuclideanSpace ℝ (Fin T) :=
  WithLp.toLp 2 fun l : Fin T ↦ R (n * (T : ℤ) + (l : ℤ) + 1) ω

/-- Definitional equality for `residualVec`. -/
lemma residualVec_def (T : ℕ) {Ω : Type*} (R : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) :
    residualVec T R n ω = WithLp.toLp 2 fun l : Fin T ↦ R (n * (T : ℤ) + (l : ℤ) + 1) ω :=
  rfl

/-- Coordinatewise evaluation of `residualVec`. -/
@[simp, grind =]
lemma residualVec_apply (T : ℕ) {Ω : Type*} (R : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) (l : Fin T) :
    residualVec T R n ω l = R (n * (T : ℤ) + (l : ℤ) + 1) ω :=
  rfl

/-- Trimmed $(T - p)$-dimensional residual block $[R_{nT+p+1}, \dots, R_{(n+1)T}]$ omitting the
first $p$ entries of block $n$. -/
noncomputable def trimmedResidualVec (p T : ℕ) {Ω : Type*} (R : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) :
    EuclideanSpace ℝ (Fin (T - p)) :=
  WithLp.toLp 2 fun l : Fin (T - p) ↦ R (n * (T : ℤ) + (p : ℤ) + (l : ℤ) + 1) ω

/-- Definitional equality for `trimmedResidualVec`. -/
lemma trimmedResidualVec_def (p T : ℕ) {Ω : Type*} (R : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) :
    trimmedResidualVec p T R n ω =
      WithLp.toLp 2 fun l : Fin (T - p) ↦ R (n * (T : ℤ) + (p : ℤ) + (l : ℤ) + 1) ω :=
  rfl

/-- Coordinatewise evaluation of `trimmedResidualVec`. -/
@[simp, grind =]
lemma trimmedResidualVec_apply (p T : ℕ) {Ω : Type*} (R : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω)
    (l : Fin (T - p)) :
    trimmedResidualVec p T R n ω l = R (n * (T : ℤ) + (p : ℤ) + (l : ℤ) + 1) ω :=
  rfl

/-- Innovation block vector $\bm{\xi}_n = [\xi_{nT+1}, \dots, \xi_{nT+T}]$ of length $T$. -/
def innovBlockVec (T : ℕ) {Ω : Type*} (ξ : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) : Fin T → ℝ :=
  fun l ↦ ξ (n * (T : ℤ) + (l : ℤ) + 1) ω

/-- Definitional equality for `innovBlockVec`. -/
lemma innovBlockVec_def (T : ℕ) {Ω : Type*} (ξ : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) :
    innovBlockVec T ξ n ω = fun (l : Fin T) ↦ ξ (n * (T : ℤ) + (l : ℤ) + 1) ω :=
  rfl

/-- Coordinatewise evaluation of `innovBlockVec`. -/
@[simp, grind =]
lemma innovBlockVec_apply (T : ℕ) {Ω : Type*} (ξ : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) (l : Fin T) :
    innovBlockVec T ξ n ω l = ξ (n * (T : ℤ) + (l : ℤ) + 1) ω :=
  rfl

/-- Noise block vector $\mathbf{Z}_n = [Z_{nT+T}, \dots, Z_{nT+1-p}]$ of length $p + T$. -/
def noiseBlockVec (p T : ℕ) {Ω : Type*} (Z : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) :
    Fin (p + T) → ℝ :=
  fun k ↦ Z (n * (T : ℤ) + (T : ℤ) - (k : ℤ)) ω

/-- Definitional equality for `noiseBlockVec`. -/
lemma noiseBlockVec_def (p T : ℕ) {Ω : Type*} (Z : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω) :
    noiseBlockVec p T Z n ω = fun (k : Fin (p + T)) ↦ Z (n * (T : ℤ) + (T : ℤ) - (k : ℤ)) ω :=
  rfl

/-- Coordinatewise evaluation of `noiseBlockVec`. -/
@[simp, grind =]
lemma noiseBlockVec_apply (p T : ℕ) {Ω : Type*} (Z : ℤ → Ω → ℝ) (n : ℤ) (ω : Ω)
    (k : Fin (p + T)) :
    noiseBlockVec p T Z n ω k = Z (n * (T : ℤ) + (T : ℤ) - (k : ℤ)) ω :=
  rfl

/-- The $(p + T) \times T$ residual matrix $\mathbf{A}$ with $(k, l)$-entry
$a_{kl} = -\phi_{k + l + 1 - T}(l + 1)$ (in $0$-based `Fin` indexing), using $\phi_0 = -1$ and
$\phi_j = 0$ for $j \notin \{0, \dots, p\}$. -/
def residualMatrix (p T : ℕ) (φ : ℕ → ℤ → ℝ) : Matrix (Fin (p + T)) (Fin T) ℝ :=
  Matrix.of fun k l ↦ -extCoeff p φ ((k : ℤ) + (l : ℤ) + 1 - (T : ℤ)) ((l : ℤ) + 1)

/-- Definitional equality for `residualMatrix`. -/
lemma residualMatrix_def (p T : ℕ) (φ : ℕ → ℤ → ℝ) :
    residualMatrix p T φ =
      Matrix.of fun (k : Fin (p + T)) (l : Fin T) ↦
        -extCoeff p φ ((k : ℤ) + (l : ℤ) + 1 - (T : ℤ)) ((l : ℤ) + 1) :=
  rfl

/-- Entrywise evaluation of `residualMatrix`. -/
@[simp, grind =]
lemma residualMatrix_apply (p T : ℕ) (φ : ℕ → ℤ → ℝ) (k : Fin (p + T)) (l : Fin T) :
    residualMatrix p T φ k l = -extCoeff p φ ((k : ℤ) + (l : ℤ) + 1 - (T : ℤ)) ((l : ℤ) + 1) :=
  rfl

/-- The $T \times T$ residual covariance matrix
$\mathbf{\Gamma}^R = \sigma_\xi^2 \mathbf{I}_T + \sigma_Z^2 \mathbf{A}' \mathbf{A}$. -/
def residualCovMatrix (p T : ℕ) (φ : ℕ → ℤ → ℝ) (σξSq σZSq : ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  σξSq • (1 : Matrix (Fin T) (Fin T) ℝ) +
    σZSq • ((residualMatrix p T φ).transpose * residualMatrix p T φ)

/-- Definitional equality for `residualCovMatrix`. -/
lemma residualCovMatrix_def (p T : ℕ) (φ : ℕ → ℤ → ℝ) (σξSq σZSq : ℝ) :
    residualCovMatrix p T φ σξSq σZSq =
      σξSq • (1 : Matrix (Fin T) (Fin T) ℝ) +
        σZSq • ((residualMatrix p T φ).transpose * residualMatrix p T φ) :=
  rfl

/-- Entrywise evaluation of `residualCovMatrix`. -/
@[simp, grind =]
lemma residualCovMatrix_apply (p T : ℕ) (φ : ℕ → ℤ → ℝ) (σξSq σZSq : ℝ) (k l : Fin T) :
    residualCovMatrix p T φ σξSq σZSq k l =
      σξSq * (if k = l then 1 else 0) +
        σZSq * ∑ m : Fin (p + T), residualMatrix p T φ m k * residualMatrix p T φ m l := by
  rw [residualCovMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, Matrix.one_apply, Matrix.mul_apply]
  rfl

/-- Explicit piecewise entry formula $\gamma^R(k, l)$ for the residual covariance matrix, using
integer bounds `Finset.Icc (0 : ℤ) ...` to avoid truncated natural subtraction. -/
def residualCovEntry (p T : ℕ) (φ : ℕ → ℤ → ℝ) (σξSq σZSq : ℝ) (k l : Fin T) : ℝ :=
  if k = l then
    σξSq + σZSq * ∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ), (extCoeff p φ j ((k : ℤ) + 1)) ^ 2
  else if k < l then
    σZSq * ∑ j ∈ Finset.Icc (0 : ℤ) ((p : ℤ) + (k : ℤ) - (l : ℤ)),
      extCoeff p φ j ((k : ℤ) + 1) * extCoeff p φ (j + (l : ℤ) - (k : ℤ)) ((l : ℤ) + 1)
  else
    σZSq * ∑ j ∈ Finset.Icc (0 : ℤ) ((p : ℤ) + (l : ℤ) - (k : ℤ)),
      extCoeff p φ j ((l : ℤ) + 1) * extCoeff p φ (j + (k : ℤ) - (l : ℤ)) ((k : ℤ) + 1)

/-- Definitional equality for `residualCovEntry`. -/
lemma residualCovEntry_def (p T : ℕ) (φ : ℕ → ℤ → ℝ) (σξSq σZSq : ℝ) (k l : Fin T) :
    residualCovEntry p T φ σξSq σZSq k l =
      if k = l then
        σξSq + σZSq * ∑ j ∈ Finset.Icc (0 : ℤ) (p : ℤ), (extCoeff p φ j ((k : ℤ) + 1)) ^ 2
      else if k < l then
        σZSq * ∑ j ∈ Finset.Icc (0 : ℤ) ((p : ℤ) + (k : ℤ) - (l : ℤ)),
          extCoeff p φ j ((k : ℤ) + 1) * extCoeff p φ (j + (l : ℤ) - (k : ℤ)) ((l : ℤ) + 1)
      else
        σZSq * ∑ j ∈ Finset.Icc (0 : ℤ) ((p : ℤ) + (l : ℤ) - (k : ℤ)),
          extCoeff p φ j ((l : ℤ) + 1) * extCoeff p φ (j + (k : ℤ) - (l : ℤ)) ((k : ℤ) + 1) :=
  rfl

end ResidualDefinitions

end Papers.arxiv_2308_11265
