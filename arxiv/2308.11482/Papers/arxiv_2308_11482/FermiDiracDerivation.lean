module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Yang, "On Polymer Statistical
   Mechanics: From Gaussian Distribution to Maxwell-Boltzmann Distribution to Fermi-Dirac
   Distribution", arXiv:2308.11482 (v1), https://arxiv.org/abs/2308.11482. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11482.CentralLimitAndBayes
public import TauCeti.Probability.Distributions.Rademacher.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Derivation of the Fermi-Dirac Distribution from Maxwell-Boltzmann Chain Statistics

Formalizes the central derivation of `arXiv:2308.11482v1`: combining a symmetric two-point
displacement prior `K ∈ {-1/2, 1/2}` with independent temperature-dependent Gaussian
(Maxwell-Boltzmann) chain fluctuations `S_n ~ N(νBar, k_B * T / k₀)` yields total deformed
chain length `Y = K + S_n`, whose Mixed Bayes posterior `P(K = -1/2 | y ≤ Y ≤ y + δ)` converges
as `δ → 0⁺` to the Fermi-Dirac occupancy distribution `1 / (exp ((ε - μ) / (k_B * T)) + 1)`
with `ε = k₀ * y` and `μ = k₀ * νBar`, while `P(K = 1/2 | y ≤ Y ≤ y + δ)` converges to the
hole occupancy distribution `1 / (exp (-(ε - μ) / (k_B * T)) + 1)`.

## Main declarations

* `Papers.«arxiv-2308.11482».symmetricHalfStepPMF`: two-point symmetric prior `P_K(±1/2) = 1/2`.
* `Papers.«arxiv-2308.11482».condMaxwellBoltzmannPDF` and
  `Papers.«arxiv-2308.11482».marginalChainLengthPDF`: conditional and marginal densities of
  `Y = K + S_n`.
* `Papers.«arxiv-2308.11482».fermiDiracDist` and `Papers.«arxiv-2308.11482».fermiDiracHoleDist`:
  Fermi-Dirac electron and hole occupancy functions.
* `Papers.«arxiv-2308.11482».mixedBayes_neg_half_eq_fermiDirac` and
  `Papers.«arxiv-2308.11482».mixedBayes_pos_half_eq_fermiDiracHole`: exact algebraic Bayes
  reductions to the Fermi-Dirac electron and hole distributions.
* `Papers.«arxiv-2308.11482».polymerChain_mixedBayes_fermiDirac`: end-to-end measure-theoretic
  Mixed Bayes posterior convergence theorem for `Y = K + S_n`, instantiated non-vacuously on
  `canonicalPolymerChainMeasure`.
* `Papers.arxiv_2308_11482.fermiDiracDist_eq_one_sub_fermiDiracHoleDist`,
  `Papers.arxiv_2308_11482.tendsto_fermiDiracDist_zeroTemp_below`,
  `Papers.arxiv_2308_11482.tendsto_fermiDiracDist_zeroTemp_above`,
  `Papers.arxiv_2308_11482.tendsto_fermiDiracHoleDist_stiffLimit_of_lt`,
  `Papers.arxiv_2308_11482.tendsto_fermiDiracHoleDist_stiffLimit`, and
  `Papers.arxiv_2308_11482.tendsto_fermiDiracDist_highTemp`: particle-hole duality and
  stiff-chain / soft-chain asymptotic limits.

## Source correspondence

* `shang_dft.tex` (`arXiv:2308.11482v1`), Section 3: Eqs. (3.8)–(3.14), and the
  stiff-chain / soft-chain limits.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2308_11482

/-! ### Two-Point Input Prior and Conditional Maxwell-Boltzmann Densities -/

/-- Symmetric two-point discrete probability mass function `P_K(1/2) = 1/2`, `P_K(-1/2) = 1/2`,
and `0` elsewhere. -/
@[expose] def symmetricHalfStepPMF (k : ℝ) : ℝ :=
  if k = 1 / 2 ∨ k = -(1 / 2 : ℝ) then 1 / 2 else 0

theorem symmetricHalfStepPMF_def (k : ℝ) :
    symmetricHalfStepPMF k = if k = 1 / 2 ∨ k = -(1 / 2 : ℝ) then 1 / 2 else 0 :=
  rfl

theorem symmetricHalfStepPMF_pos_half : symmetricHalfStepPMF (1 / 2 : ℝ) = 1 / 2 := by
  simp [symmetricHalfStepPMF_def]

theorem symmetricHalfStepPMF_neg_half : symmetricHalfStepPMF (-(1 / 2 : ℝ)) = 1 / 2 := by
  simp [symmetricHalfStepPMF_def]

/-- The two-point symmetric mass function sums to `1` over `{-(1 / 2), 1 / 2}`. -/
theorem sum_symmetricHalfStepPMF_eq_one :
    ∑ k ∈ ({-(1 / 2 : ℝ), 1 / 2} : Finset ℝ), symmetricHalfStepPMF k = 1 := by
  rw [Finset.sum_pair (by norm_num), symmetricHalfStepPMF_neg_half, symmetricHalfStepPMF_pos_half]
  norm_num

/-- Conditional Maxwell-Boltzmann probability density `f_{Y|K}(y | k)` for total deformed chain
length `Y = K + S_n` given input displacement `K = k`. -/
@[expose] def condMaxwellBoltzmannPDF (νBar k₀ k_B T k y : ℝ) : ℝ :=
  Real.sqrt (k₀ / (2 * Real.pi * k_B * T)) *
    Real.exp (-k₀ / (2 * k_B * T) * (y - νBar - k) ^ 2)

theorem condMaxwellBoltzmannPDF_def (νBar k₀ k_B T k y : ℝ) :
    condMaxwellBoltzmannPDF νBar k₀ k_B T k y =
      Real.sqrt (k₀ / (2 * Real.pi * k_B * T)) *
        Real.exp (-k₀ / (2 * k_B * T) * (y - νBar - k) ^ 2) :=
  rfl

/-- `condMaxwellBoltzmannPDF` is the shifted temperature-dependent Gaussian density
`tempGaussianPDF νBar k₀ k_B T (y - k)`. -/
theorem condMaxwellBoltzmannPDF_eq_tempGaussianPDF_sub (νBar k₀ k_B T k y : ℝ) :
    condMaxwellBoltzmannPDF νBar k₀ k_B T k y = tempGaussianPDF νBar k₀ k_B T (y - k) := by
  rw [condMaxwellBoltzmannPDF_def, tempGaussianPDF_def]
  congr 2
  ring

/-- Marginal probability density `f_Y(y)` of the total deformed chain length `Y = K + S_n`
under the symmetric two-point input prior `P_K(±1/2) = 1/2`. -/
@[expose] def marginalChainLengthPDF (νBar k₀ k_B T y : ℝ) : ℝ :=
  (1 / 2 : ℝ) * condMaxwellBoltzmannPDF νBar k₀ k_B T (1 / 2) y +
    (1 / 2 : ℝ) * condMaxwellBoltzmannPDF νBar k₀ k_B T (-(1 / 2)) y

theorem marginalChainLengthPDF_def (νBar k₀ k_B T y : ℝ) :
    marginalChainLengthPDF νBar k₀ k_B T y =
      (1 / 2 : ℝ) * condMaxwellBoltzmannPDF νBar k₀ k_B T (1 / 2) y +
        (1 / 2 : ℝ) * condMaxwellBoltzmannPDF νBar k₀ k_B T (-(1 / 2)) y :=
  rfl

/-- Strict positivity of `marginalChainLengthPDF` for `k₀ > 0`, `k_B > 0`, `T > 0`. -/
theorem marginalChainLengthPDF_pos {k₀ k_B T : ℝ} (hk₀ : 0 < k₀) (hkB : 0 < k_B) (hT : 0 < T)
    (νBar y : ℝ) :
    0 < marginalChainLengthPDF νBar k₀ k_B T y := by
  rw [marginalChainLengthPDF_def, condMaxwellBoltzmannPDF_eq_tempGaussianPDF_sub,
    condMaxwellBoltzmannPDF_eq_tempGaussianPDF_sub]
  have h1 := tempGaussianPDF_pos hk₀ hkB hT νBar (y - 1 / 2)
  have h2 := tempGaussianPDF_pos hk₀ hkB hT νBar (y - -(1 / 2))
  linarith

/-! ### Fermi-Dirac Electron and Hole Distributions -/

/-- Fermi-Dirac electron occupancy distribution
`f_FD(ε, μ, k_B, T) = 1 / (exp ((ε - μ) / (k_B * T)) + 1)`. -/
@[expose] def fermiDiracDist (ε μ k_B T : ℝ) : ℝ :=
  1 / (Real.exp ((ε - μ) / (k_B * T)) + 1)

theorem fermiDiracDist_def (ε μ k_B T : ℝ) :
    fermiDiracDist ε μ k_B T = 1 / (Real.exp ((ε - μ) / (k_B * T)) + 1) :=
  rfl

/-- Fermi-Dirac hole occupancy distribution
`f_hole(ε, μ, k_B, T) = 1 / (exp (-(ε - μ) / (k_B * T)) + 1)`. -/
@[expose] def fermiDiracHoleDist (ε μ k_B T : ℝ) : ℝ :=
  1 / (Real.exp (-(ε - μ) / (k_B * T)) + 1)

theorem fermiDiracHoleDist_def (ε μ k_B T : ℝ) :
    fermiDiracHoleDist ε μ k_B T = 1 / (Real.exp (-(ε - μ) / (k_B * T)) + 1) :=
  rfl

/-- **Bayes Posterior Reduction to Fermi-Dirac Distribution (`k = -1/2`)**:
for `k₀ > 0`, `k_B > 0`, `T > 0`, the Mixed Bayes posterior ratio
`P_K(-1/2) * f_{Y|K}(y | -1/2) / f_Y(y)` simplifies to
`1 / (exp (k₀ * (y - νBar) / (k_B * T)) + 1) = fermiDiracDist (k₀ * y) (k₀ * νBar) k_B T`. -/
theorem mixedBayes_neg_half_eq_fermiDirac {k₀ k_B T : ℝ} (hk₀ : 0 < k₀) (hkB : 0 < k_B)
    (hT : 0 < T) (νBar y : ℝ) :
    (symmetricHalfStepPMF (-(1 / 2 : ℝ)) *
        condMaxwellBoltzmannPDF νBar k₀ k_B T (-(1 / 2)) y) /
      marginalChainLengthPDF νBar k₀ k_B T y =
      fermiDiracDist (k₀ * y) (k₀ * νBar) k_B T := by
  rw [symmetricHalfStepPMF_neg_half, marginalChainLengthPDF_def,
    condMaxwellBoltzmannPDF_def, condMaxwellBoltzmannPDF_def, fermiDiracDist_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpref : 0 < Real.sqrt (k₀ / (2 * Real.pi * k_B * T)) :=
    Real.sqrt_pos.mpr (by positivity)
  set A : ℝ := Real.sqrt (k₀ / (2 * Real.pi * k_B * T))
  set ePos : ℝ := Real.exp (-k₀ / (2 * k_B * T) * (y - νBar - 1 / 2) ^ 2)
  set eNeg : ℝ := Real.exp (-k₀ / (2 * k_B * T) * (y - νBar - -(1 / 2)) ^ 2)
  have heNeg_ne : eNeg ≠ 0 := Real.exp_ne_zero _
  have hnum : (1 / 2 : ℝ) * (A * eNeg) = ((1 / 2 : ℝ) * A * eNeg) * 1 := by ring
  have hden :
      (1 / 2 : ℝ) * (A * ePos) + (1 / 2 : ℝ) * (A * eNeg) =
        ((1 / 2 : ℝ) * A * eNeg) * (ePos / eNeg + 1) := by
    field_simp [heNeg_ne]
  have hfac_ne : (1 / 2 : ℝ) * A * eNeg ≠ 0 := by positivity
  conv_lhs => rw [hden, hnum]
  rw [mul_div_mul_left _ _ hfac_ne]
  congr 1
  have hratio : ePos / eNeg = Real.exp ((k₀ * y - k₀ * νBar) / (k_B * T)) := by
    simp only [ePos, eNeg, ← Real.exp_sub]
    congr 1
    field_simp [hkB.ne', hT.ne']
    ring
  rw [hratio]

/-- **Bayes Posterior Reduction to Fermi-Dirac Hole Distribution (`k = +1/2`)**:
for `k₀ > 0`, `k_B > 0`, `T > 0`, the Mixed Bayes posterior ratio
`P_K(1/2) * f_{Y|K}(y | 1/2) / f_Y(y)` simplifies to
`1 / (exp (-(k₀ * y - k₀ * νBar) / (k_B * T)) + 1) = fermiDiracHoleDist (k₀ * y) (k₀ * νBar) k_B T`.
-/
theorem mixedBayes_pos_half_eq_fermiDiracHole {k₀ k_B T : ℝ} (hk₀ : 0 < k₀) (hkB : 0 < k_B)
    (hT : 0 < T) (νBar y : ℝ) :
    (symmetricHalfStepPMF (1 / 2 : ℝ) *
        condMaxwellBoltzmannPDF νBar k₀ k_B T (1 / 2) y) /
      marginalChainLengthPDF νBar k₀ k_B T y =
      fermiDiracHoleDist (k₀ * y) (k₀ * νBar) k_B T := by
  rw [symmetricHalfStepPMF_pos_half, marginalChainLengthPDF_def,
    condMaxwellBoltzmannPDF_def, condMaxwellBoltzmannPDF_def, fermiDiracHoleDist_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpref : 0 < Real.sqrt (k₀ / (2 * Real.pi * k_B * T)) :=
    Real.sqrt_pos.mpr (by positivity)
  set A : ℝ := Real.sqrt (k₀ / (2 * Real.pi * k_B * T))
  set ePos : ℝ := Real.exp (-k₀ / (2 * k_B * T) * (y - νBar - 1 / 2) ^ 2)
  set eNeg : ℝ := Real.exp (-k₀ / (2 * k_B * T) * (y - νBar - -(1 / 2)) ^ 2)
  have hePos_ne : ePos ≠ 0 := Real.exp_ne_zero _
  have hnum : (1 / 2 : ℝ) * (A * ePos) = ((1 / 2 : ℝ) * A * ePos) * 1 := by ring
  have hden :
      (1 / 2 : ℝ) * (A * ePos) + (1 / 2 : ℝ) * (A * eNeg) =
        ((1 / 2 : ℝ) * A * ePos) * (eNeg / ePos + 1) := by
    field_simp [hePos_ne]
    ring
  have hfac_ne : (1 / 2 : ℝ) * A * ePos ≠ 0 := by positivity
  conv_lhs => rw [hden, hnum]
  rw [mul_div_mul_left _ _ hfac_ne]
  congr 1
  have hratio : eNeg / ePos = Real.exp (-(k₀ * y - k₀ * νBar) / (k_B * T)) := by
    simp only [ePos, eNeg, ← Real.exp_sub]
    congr 1
    field_simp [hkB.ne', hT.ne']
    ring
  rw [hratio]

/-- Particle-hole complement identity:
`fermiDiracDist ε μ k_B T = 1 - fermiDiracHoleDist ε μ k_B T`. -/
theorem fermiDiracDist_eq_one_sub_fermiDiracHoleDist (ε μ k_B T : ℝ) :
    fermiDiracDist ε μ k_B T = 1 - fermiDiracHoleDist ε μ k_B T := by
  rw [fermiDiracDist_def, fermiDiracHoleDist_def]
  set u : ℝ := (ε - μ) / (k_B * T)
  have hneg : -(ε - μ) / (k_B * T) = -u := by simp only [u]; ring
  rw [hneg, Real.exp_neg]
  have hexp_ne : Real.exp u ≠ 0 := Real.exp_ne_zero u
  have hden1 : Real.exp u + 1 ≠ 0 := by positivity
  have hden2 : (Real.exp u)⁻¹ + 1 ≠ 0 := by positivity
  field_simp [hexp_ne, hden1, hden2]
  ring

/-- Strict positivity and upper bound `0 < fermiDiracDist ε μ k_B T < 1`. -/
theorem fermiDiracDist_pos_and_lt_one (ε μ k_B T : ℝ) :
    0 < fermiDiracDist ε μ k_B T ∧ fermiDiracDist ε μ k_B T < 1 := by
  rw [fermiDiracDist_def]
  have hexp : 0 < Real.exp ((ε - μ) / (k_B * T)) := Real.exp_pos _
  refine ⟨by positivity, ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- Half-filling at the Fermi energy `ε = μ`: `fermiDiracDist μ μ k_B T = 1 / 2`. -/
@[simp]
theorem fermiDiracDist_self_eq_half (μ k_B T : ℝ) :
    fermiDiracDist μ μ k_B T = 1 / 2 := by
  rw [fermiDiracDist_def, sub_self, zero_div, Real.exp_zero]
  norm_num

/-- Strict antitone monotonicity of `fermiDiracDist` in energy `ε` for `k_B > 0` and `T > 0`. -/
theorem fermiDiracDist_strictAnti_energy {k_B T : ℝ} (hkB : 0 < k_B) (hT : 0 < T) (μ : ℝ)
    {ε₁ ε₂ : ℝ} (hε : ε₁ < ε₂) :
    fermiDiracDist ε₂ μ k_B T < fermiDiracDist ε₁ μ k_B T := by
  rw [fermiDiracDist_def, fermiDiracDist_def]
  have hdiv : (ε₁ - μ) / (k_B * T) < (ε₂ - μ) / (k_B * T) :=
    div_lt_div_of_pos_right (by linarith) (by positivity)
  have hexp : Real.exp ((ε₁ - μ) / (k_B * T)) < Real.exp ((ε₂ - μ) / (k_B * T)) :=
    Real.exp_lt_exp.mpr hdiv
  exact one_div_lt_one_div_of_lt (by linarith [Real.exp_pos ((ε₁ - μ) / (k_B * T))])
    (by linarith)

/-! ### End-to-End Probabilistic Derivation and Canonical Product Realization -/

/-- **Main Theorem (Probabilistic Derivation of Fermi-Dirac Statistics)**:
let `(Ω, mΩ, P)` be a probability space carrying independent random variables `K : Ω → ℝ`
(with symmetric two-point law `P.real {ω | K ω = 1/2} = P.real {ω | K ω = -1/2} = 1/2`) and
`S : Ω → ℝ` (with temperature-dependent Gaussian / Maxwell-Boltzmann law
`gaussianReal νBar (tempVarianceNNReal k₀ k_B T)` for `k₀ > 0`, `k_B > 0`, `T > 0`), and let
`Y = K + S` be the total deformed chain length. Then for every `y : ℝ`, the Mixed Bayes
small-interval conditional probabilities `P(K = -1/2 | y ≤ Y ≤ y + δ)` and
`P(K = 1/2 | y ≤ Y ≤ y + δ)` converge as `δ → 0⁺` to the Fermi-Dirac electron and hole
occupancy distributions at energy `ε = k₀ * y` and chemical potential `μ = k₀ * νBar`. -/
theorem polymerChain_mixedBayes_fermiDirac {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {K S : Ω → ℝ}
    (hK_meas : Measurable K) (hS_meas : Measurable S) (hindep : IndepFun K S P)
    (hK_pos : P.real {ω | K ω = 1 / 2} = 1 / 2)
    (hK_neg : P.real {ω | K ω = -(1 / 2 : ℝ)} = 1 / 2)
    {k₀ k_B T : ℝ} (hk₀ : 0 < k₀) (hkB : 0 < k_B) (hT : 0 < T) {νBar : ℝ}
    (hS_law : HasLaw S (gaussianReal νBar (tempVarianceNNReal k₀ k_B T)) P) (y : ℝ) :
    Tendsto (fun δ : ℝ ↦
        P.real ({ω | K ω = -(1 / 2 : ℝ)} ∩
            {ω | y ≤ K ω + S ω ∧ K ω + S ω ≤ y + δ}) /
          P.real {ω | y ≤ K ω + S ω ∧ K ω + S ω ≤ y + δ})
      (𝓝[>] 0) (𝓝 (fermiDiracDist (k₀ * y) (k₀ * νBar) k_B T)) ∧
    Tendsto (fun δ : ℝ ↦
        P.real ({ω | K ω = 1 / 2} ∩
            {ω | y ≤ K ω + S ω ∧ K ω + S ω ≤ y + δ}) /
          P.real {ω | y ≤ K ω + S ω ∧ K ω + S ω ≤ y + δ})
      (𝓝[>] 0) (𝓝 (fermiDiracHoleDist (k₀ * y) (k₀ * νBar) k_B T)) := by
  let s : Finset ℝ := {-(1 / 2 : ℝ), 1 / 2}
  let fCond : ℝ → ℝ → ℝ := fun k t ↦ condMaxwellBoltzmannPDF νBar k₀ k_B T k t
  have hK_supp : ∀ᵐ ω ∂P, K ω ∈ s := by
    have hdisj : Disjoint {ω | K ω = -(1 / 2 : ℝ)} {ω | K ω = 1 / 2} := by
      rw [Set.disjoint_left]
      intro ω h1 h2
      have heq : (-(1 / 2 : ℝ)) = 1 / 2 := h1.symm.trans h2
      norm_num at heq
    have hunion_eq :
        ({ω | K ω ∈ s} : Set Ω) = {ω | K ω = -(1 / 2 : ℝ)} ∪ {ω | K ω = 1 / 2} := by
      ext ω; simp [s, or_comm]
    have hmeas1 : MeasurableSet {ω | K ω = -(1 / 2 : ℝ)} :=
      hK_meas (measurableSet_singleton _)
    have hmeas2 : MeasurableSet {ω | K ω = 1 / 2} :=
      hK_meas (measurableSet_singleton _)
    have hm1 : P {ω | K ω = -(1 / 2 : ℝ)} = ENNReal.ofReal (1 / 2 : ℝ) := by
      conv_rhs => rw [← hK_neg]
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
    have hm2 : P {ω | K ω = 1 / 2} = ENNReal.ofReal (1 / 2 : ℝ) := by
      conv_rhs => rw [← hK_pos]
      rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P _)]
    have huniv : P {ω | K ω ∈ s} = 1 := by
      rw [hunion_eq, measure_union hdisj hmeas2, hm1, hm2,
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    rw [ae_iff]
    exact (prob_compl_eq_zero_iff (hK_meas s.measurableSet)).mpr huniv
  have hS_dens :
      P.map S = volume.withDensity (fun t ↦ ENNReal.ofReal (tempGaussianPDF νBar k₀ k_B T t)) := by
    rw [hS_law.map_eq,
      ProbabilityTheory.gaussianReal_of_var_ne_zero νBar (tempVarianceNNReal_ne_zero hk₀ hkB hT)]
    congr 1
    ext t
    rw [ProbabilityTheory.gaussianPDF_def, tempGaussianPDF_eq_gaussianPDFReal hk₀ hkB hT]
  have hg_meas : Measurable (fun t ↦ tempGaussianPDF νBar k₀ k_B T t) := by
    simp_rw [tempGaussianPDF_def]; fun_prop
  have hcond : ∀ k ∈ s,
      (P.restrict {ω | K ω = k}).map (fun ω ↦ K ω + S ω) =
        volume.withDensity (fun t ↦ ENNReal.ofReal (P.real {ω | K ω = k} * fCond k t)) := by
    intro k _
    simpa only [fCond, condMaxwellBoltzmannPDF_eq_tempGaussianPDF_sub] using
      additive_cond_withDensity hK_meas hS_meas hindep hg_meas hS_dens k
  have hfCond_meas : ∀ k ∈ s, Measurable (fCond k) := fun k _ ↦ by
    unfold fCond condMaxwellBoltzmannPDF; fun_prop
  have hfCond_nonneg : ∀ k ∈ s, ∀ t, 0 ≤ fCond k t := fun k _ t ↦ by
    rw [show fCond k t = tempGaussianPDF νBar k₀ k_B T (t - k) from
      condMaxwellBoltzmannPDF_eq_tempGaussianPDF_sub νBar k₀ k_B T k t]
    exact (tempGaussianPDF_pos hk₀ hkB hT νBar (t - k)).le
  have hfCond_cont : ∀ k ∈ s, ContinuousAt (fCond k) y := fun k _ ↦ by
    have hcont : Continuous (fCond k) := by unfold fCond condMaxwellBoltzmannPDF; fun_prop
    exact hcont.continuousAt
  have hfCond_int : ∀ k ∈ s, IntegrableOn (fCond k) (Set.Icc y (y + 1)) volume := fun k _ ↦ by
    have hcont : Continuous (fCond k) := by unfold fCond condMaxwellBoltzmannPDF; fun_prop
    exact hcont.continuousOn.integrableOn_Icc
  have hmarg_eq :
      (∑ k' ∈ s, P.real {ω | K ω = k'} * fCond k' y) = marginalChainLengthPDF νBar k₀ k_B T y := by
    rw [Finset.sum_pair (by norm_num), hK_neg, hK_pos, marginalChainLengthPDF_def, add_comm]
  have hmarg_pos : 0 < ∑ k' ∈ s, P.real {ω | K ω = k'} * fCond k' y := by
    rw [hmarg_eq]
    exact marginalChainLengthPDF_pos hk₀ hkB hT νBar y
  have hY_meas : Measurable (fun ω ↦ K ω + S ω) := hK_meas.add hS_meas
  refine ⟨?_, ?_⟩
  · have hlim := mixedBayes_smallInterval_limit hK_meas hY_meas hK_supp hfCond_meas hfCond_nonneg
      hcond hfCond_cont hfCond_int hmarg_pos (-(1 / 2 : ℝ)) (by simp [s])
    have hval :
        P.real {ω | K ω = -(1 / 2 : ℝ)} * fCond (-(1 / 2 : ℝ)) y /
            (∑ k' ∈ s, P.real {ω | K ω = k'} * fCond k' y) =
          fermiDiracDist (k₀ * y) (k₀ * νBar) k_B T := by
      rw [hmarg_eq]
      have hnum_eq :
          P.real {ω | K ω = -(1 / 2 : ℝ)} * fCond (-(1 / 2 : ℝ)) y =
            symmetricHalfStepPMF (-(1 / 2 : ℝ)) *
              condMaxwellBoltzmannPDF νBar k₀ k_B T (-(1 / 2)) y := by
        rw [hK_neg, symmetricHalfStepPMF_neg_half]
      rw [hnum_eq]
      exact mixedBayes_neg_half_eq_fermiDirac hk₀ hkB hT νBar y
    rwa [hval] at hlim
  · have hlim := mixedBayes_smallInterval_limit hK_meas hY_meas hK_supp hfCond_meas hfCond_nonneg
      hcond hfCond_cont hfCond_int hmarg_pos (1 / 2 : ℝ) (by simp [s])
    have hval :
        P.real {ω | K ω = 1 / 2} * fCond (1 / 2) y /
            (∑ k' ∈ s, P.real {ω | K ω = k'} * fCond k' y) =
          fermiDiracHoleDist (k₀ * y) (k₀ * νBar) k_B T := by
      rw [hmarg_eq]
      have hnum_eq :
          P.real {ω | K ω = 1 / 2} * fCond (1 / 2) y =
            symmetricHalfStepPMF (1 / 2 : ℝ) *
              condMaxwellBoltzmannPDF νBar k₀ k_B T (1 / 2) y := by
        rw [hK_pos, symmetricHalfStepPMF_pos_half]
      rw [hnum_eq]
      exact mixedBayes_pos_half_eq_fermiDiracHole hk₀ hkB hT νBar y
    rwa [hval] at hlim

/-- Canonical product probability space `rademacherMeasure.prod (gaussianReal νBar v)`
realizing the two-point symmetric displacement input `K(r, s) = (1 / 2) * r` and independent
Maxwell-Boltzmann chain fluctuation `S(r, s) = s`. -/
@[expose] def canonicalPolymerChainMeasure (νBar k₀ k_B T : ℝ) : Measure (ℝ × ℝ) :=
  TauCeti.Probability.rademacherMeasure.prod (gaussianReal νBar (tempVarianceNNReal k₀ k_B T))

/-- Joint non-vacuity witness: on `canonicalPolymerChainMeasure νBar k₀ k_B T`, all hypotheses of
`polymerChain_mixedBayes_fermiDirac` are simultaneously satisfied by `K(p) = (1/2) * p.1` and
`S(p) = p.2`. -/
theorem canonicalPolymerChainMeasure_satisfies_hypotheses (νBar k₀ k_B T : ℝ) :
    IsProbabilityMeasure (canonicalPolymerChainMeasure νBar k₀ k_B T) ∧
      Measurable (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1) ∧
      Measurable (fun p : ℝ × ℝ ↦ p.2) ∧
      IndepFun (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1) (fun p : ℝ × ℝ ↦ p.2)
        (canonicalPolymerChainMeasure νBar k₀ k_B T) ∧
      (canonicalPolymerChainMeasure νBar k₀ k_B T).real
        {p : ℝ × ℝ | (1 / 2 : ℝ) * p.1 = 1 / 2} = 1 / 2 ∧
      (canonicalPolymerChainMeasure νBar k₀ k_B T).real
        {p : ℝ × ℝ | (1 / 2 : ℝ) * p.1 = -(1 / 2 : ℝ)} = 1 / 2 ∧
      HasLaw (fun p : ℝ × ℝ ↦ p.2) (gaussianReal νBar (tempVarianceNNReal k₀ k_B T))
        (canonicalPolymerChainMeasure νBar k₀ k_B T) := by
  have hprob : IsProbabilityMeasure (canonicalPolymerChainMeasure νBar k₀ k_B T) := by
    unfold canonicalPolymerChainMeasure; infer_instance
  have hK_meas : Measurable (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1) := by fun_prop
  have hS_meas : Measurable (fun p : ℝ × ℝ ↦ p.2) := by fun_prop
  have hindep :
      IndepFun (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1) (fun p : ℝ × ℝ ↦ p.2)
        (canonicalPolymerChainMeasure νBar k₀ k_B T) := by
    rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
    intro A B hA hB
    let A' : Set ℝ := (fun x : ℝ ↦ (1 / 2 : ℝ) * x) ⁻¹' A
    have hA' : MeasurableSet A' := (by fun_prop : Measurable fun x : ℝ ↦ (1 / 2 : ℝ) * x) hA
    have hpre1 : (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1) ⁻¹' A = A' ×ˢ Set.univ := by
      ext p; simp [A']
    have hpre2 : (fun p : ℝ × ℝ ↦ p.2) ⁻¹' B = Set.univ ×ˢ B := by
      ext p; simp
    rw [hpre1, hpre2, Set.prod_inter_prod, Set.inter_univ, Set.univ_inter,
      canonicalPolymerChainMeasure, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
      measure_univ, measure_univ, mul_one, one_mul]
  have hK_pos :
      (canonicalPolymerChainMeasure νBar k₀ k_B T).real
        {p : ℝ × ℝ | (1 / 2 : ℝ) * p.1 = 1 / 2} = 1 / 2 := by
    have hset :
        {p : ℝ × ℝ | (1 / 2 : ℝ) * p.1 = 1 / 2} = ({(1 : ℝ)} : Set ℝ) ×ˢ Set.univ := by
      ext p; constructor
      · intro hp; simp only [Set.mem_ofPred_eq] at hp; simp; linarith
      · intro hp; simp at hp; simp [hp]
    rw [hset, canonicalPolymerChainMeasure, Measure.real, Measure.prod_prod,
      TauCeti.Probability.rademacherMeasure_singleton, measure_univ, mul_one]
    simp
  have hK_neg :
      (canonicalPolymerChainMeasure νBar k₀ k_B T).real
        {p : ℝ × ℝ | (1 / 2 : ℝ) * p.1 = -(1 / 2 : ℝ)} = 1 / 2 := by
    have hset :
        {p : ℝ × ℝ | (1 / 2 : ℝ) * p.1 = -(1 / 2 : ℝ)} =
          ({(-1 : ℝ)} : Set ℝ) ×ˢ Set.univ := by
      ext p; constructor
      · intro hp; simp only [Set.mem_ofPred_eq] at hp; simp; linarith
      · intro hp; simp at hp; simp [hp]
    rw [hset, canonicalPolymerChainMeasure, Measure.real, Measure.prod_prod,
      TauCeti.Probability.rademacherMeasure_singleton, measure_univ, mul_one]
    simp
  have hS_law :
      HasLaw (fun p : ℝ × ℝ ↦ p.2) (gaussianReal νBar (tempVarianceNNReal k₀ k_B T))
        (canonicalPolymerChainMeasure νBar k₀ k_B T) :=
    ⟨hS_meas.aemeasurable, by simp [canonicalPolymerChainMeasure]⟩
  exact ⟨hprob, hK_meas, hS_meas, hindep, hK_pos, hK_neg, hS_law⟩

/-! ### Stiff-Chain and Soft-Chain Asymptotic Limits -/

/-- **Low-temperature / stiff-chain limit below the Fermi level (`ε < μ`)**:
as `T → 0⁺` (`k_B > 0`), `fermiDiracDist ε μ k_B T → 1`. -/
theorem tendsto_fermiDiracDist_zeroTemp_below {ε μ k_B : ℝ} (hkB : 0 < k_B) (hε : ε < μ) :
    Tendsto (fun T : ℝ ↦ fermiDiracDist ε μ k_B T) (𝓝[>] 0) (𝓝 1) := by
  simp_rw [fermiDiracDist_def, one_div]
  have hinv : Tendsto (fun T : ℝ ↦ T⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun T : ℝ ↦ ((ε - μ) / k_B) * T⁻¹) (𝓝[>] 0) atBot :=
    Tendsto.const_mul_atTop_of_neg (div_neg_of_neg_of_pos (by linarith) hkB) hinv
  have hexp : Tendsto (fun T : ℝ ↦ Real.exp ((ε - μ) / (k_B * T))) (𝓝[>] 0) (𝓝 0) := by
    have hrew : (fun T : ℝ ↦ Real.exp ((ε - μ) / (k_B * T))) =
        fun T : ℝ ↦ Real.exp (((ε - μ) / k_B) * T⁻¹) := by
      ext T; congr 1; field_simp
    rw [hrew]
    exact Real.tendsto_exp_atBot.comp hmul
  have hden : Tendsto (fun T : ℝ ↦ Real.exp ((ε - μ) / (k_B * T)) + 1) (𝓝[>] 0) (𝓝 1) := by
    simpa using hexp.add tendsto_const_nhds
  simpa using hden.inv₀ one_ne_zero

/-- **Low-temperature / stiff-chain limit above the Fermi level (`μ < ε`)**:
as `T → 0⁺` (`k_B > 0`), `fermiDiracDist ε μ k_B T → 0`. -/
theorem tendsto_fermiDiracDist_zeroTemp_above {ε μ k_B : ℝ} (hkB : 0 < k_B) (hε : μ < ε) :
    Tendsto (fun T : ℝ ↦ fermiDiracDist ε μ k_B T) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [fermiDiracDist_def]
  have hinv : Tendsto (fun T : ℝ ↦ T⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  have hmul : Tendsto (fun T : ℝ ↦ ((ε - μ) / k_B) * T⁻¹) (𝓝[>] 0) atTop :=
    Tendsto.const_mul_atTop (div_pos (by linarith) hkB) hinv
  have hexp : Tendsto (fun T : ℝ ↦ Real.exp ((ε - μ) / (k_B * T))) (𝓝[>] 0) atTop := by
    have hrew : (fun T : ℝ ↦ Real.exp ((ε - μ) / (k_B * T))) =
        fun T : ℝ ↦ Real.exp (((ε - μ) / k_B) * T⁻¹) := by
      ext T; congr 1; field_simp
    rw [hrew]
    exact Real.tendsto_exp_atTop.comp hmul
  have hden : Tendsto (fun T : ℝ ↦ Real.exp ((ε - μ) / (k_B * T)) + 1) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right (𝓝[>] 0) 1 hexp
  exact tendsto_const_nhds.div_atTop hden

/-- **General super-stiff chain limit (`k₀ → +∞` for arbitrary `νBar < y`)**:
whenever the observed total length `y` exceeds the average chain length `νBar`, as chain
stiffness `k₀ → +∞` (`k_B > 0`, `T > 0`), `fermiDiracHoleDist (k₀ * y) (k₀ * νBar) k_B T → 1`. -/
theorem tendsto_fermiDiracHoleDist_stiffLimit_of_lt {y νBar k_B T : ℝ} (hν : νBar < y)
    (hkB : 0 < k_B) (hT : 0 < T) :
    Tendsto (fun k₀ : ℝ ↦ fermiDiracHoleDist (k₀ * y) (k₀ * νBar) k_B T)
      atTop (𝓝 1) := by
  simp_rw [fermiDiracHoleDist_def, one_div]
  have hneg : -(y - νBar) / (k_B * T) < 0 :=
    div_neg_of_neg_of_pos (by linarith) (by positivity)
  have hlin : Tendsto (fun k₀ : ℝ ↦ (-(y - νBar) / (k_B * T)) * k₀) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg hneg tendsto_id
  have hexp :
      Tendsto (fun k₀ : ℝ ↦ Real.exp (-(k₀ * y - k₀ * νBar) / (k_B * T)))
        atTop (𝓝 0) := by
    have hrew :
        (fun k₀ : ℝ ↦ Real.exp (-(k₀ * y - k₀ * νBar) / (k_B * T))) =
          fun k₀ : ℝ ↦ Real.exp ((-(y - νBar) / (k_B * T)) * k₀) := by
      ext k₀; congr 1; ring
    rw [hrew]
    exact Real.tendsto_exp_atBot.comp hlin
  have hden :
      Tendsto (fun k₀ : ℝ ↦ Real.exp (-(k₀ * y - k₀ * νBar) / (k_B * T)) + 1)
        atTop (𝓝 1) := by
    simpa using hexp.add tendsto_const_nhds
  simpa using hden.inv₀ one_ne_zero

/-- **Super-stiff chain limit (`k₀ → +∞` at `y = 10.5, νBar = 10`)**:
for a chain of length `νBar = 10` with measured total length `y = 10.5`, as chain stiffness
`k₀ → +∞` (`k_B > 0`, `T > 0`), the posterior probability `P(K = 1/2 | y = 10.5)` converges to
`1`. -/
theorem tendsto_fermiDiracHoleDist_stiffLimit {k_B T : ℝ} (hkB : 0 < k_B) (hT : 0 < T) :
    Tendsto (fun k₀ : ℝ ↦ fermiDiracHoleDist (k₀ * (10.5 : ℝ)) (k₀ * 10) k_B T)
      atTop (𝓝 1) :=
  tendsto_fermiDiracHoleDist_stiffLimit_of_lt (by norm_num) hkB hT

/-- **High-temperature / soft-chain limit (`T → +∞`)**:
as thermal energy `k_B * T → +∞` (`k_B > 0`), `fermiDiracDist ε μ k_B T → 1 / 2`. -/
theorem tendsto_fermiDiracDist_highTemp (ε μ : ℝ) {k_B : ℝ} (hkB : 0 < k_B) :
    Tendsto (fun T : ℝ ↦ fermiDiracDist ε μ k_B T) atTop (𝓝 (1 / 2 : ℝ)) := by
  simp_rw [fermiDiracDist_def]
  have hinv : Tendsto (fun T : ℝ ↦ T⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have harg : Tendsto (fun T : ℝ ↦ (ε - μ) / (k_B * T)) atTop (𝓝 0) := by
    have hrew : (fun T : ℝ ↦ (ε - μ) / (k_B * T)) = fun T : ℝ ↦ ((ε - μ) / k_B) * T⁻¹ := by
      ext T; field_simp
    rw [hrew]
    simpa using tendsto_const_nhds.mul hinv
  have hexp : Tendsto (fun T : ℝ ↦ Real.exp ((ε - μ) / (k_B * T))) atTop (𝓝 1) := by
    have h0 : Tendsto Real.exp (𝓝 0) (𝓝 1) := by
      simpa using Real.continuous_exp.tendsto 0
    exact h0.comp harg
  have hden : Tendsto (fun T : ℝ ↦ Real.exp ((ε - μ) / (k_B * T)) + 1) atTop (𝓝 2) := by
    have h := hexp.add (tendsto_const_nhds (x := (1 : ℝ)))
    norm_num at h
    exact h
  exact (tendsto_const_nhds (x := (1 : ℝ))).div hden (by norm_num)

end Papers.arxiv_2308_11482
