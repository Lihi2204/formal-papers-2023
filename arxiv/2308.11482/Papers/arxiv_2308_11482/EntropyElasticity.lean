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

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Sum

/-!
# Entropy Elasticity and Statistical Thermodynamics of Polymer Chains

Formalizes the Gaussian end-to-end chain densities, Boltzmann and Gibbs entropy formulas,
Helmholtz free-energy relations, and two-state chain macro-state multiplicities for
polymer statistical mechanics.

## Main declarations

* `Papers.«arxiv-2308.11482».gaussianChain1DPDF`: 1D Gaussian end-to-end probability density
  `G(x, N) = (3 / (2 * π * N * b ^ 2)) ^ (1 / 2) * exp (-3 * x ^ 2 / (2 * N * b ^ 2))`.
* `Papers.«arxiv-2308.11482».gaussianChain3DPDF`: 3D isotropic Gaussian end-to-end density
  `G(r, N)` with `r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2`.
* `Papers.«arxiv-2308.11482».boltzmannEntropy`, `Papers.«arxiv-2308.11482».helmholtzFreeEnergy`,
  `Papers.«arxiv-2308.11482».entropicHelmholtzFreeEnergy`: Boltzmann entropy `S = k_B * log Ω` and
  Helmholtz free energy `F = U - T * S`.
* `Papers.«arxiv-2308.11482».gibbsEntropy`, `Papers.«arxiv-2308.11482».canonicalPartitionFunction`,
  `Papers.«arxiv-2308.11482».canonicalBoltzmannProb`: Gibbs entropy and canonical ensemble bridge
  `F = U - T * S = -k_B * T * log Z`.
* `Papers.«arxiv-2308.11482».gauss1DReciprocalTypo_ne_gaussianChain1DPDF`: explicit counterexample
  for the reciprocal normalization prefactor typo in `shang_dft.tex`, paired with the corrected
  partition-normalized representation `gaussianChain1DPDF_eq_exp_div_normConst`.

## Source correspondence

* `shang_dft.tex` (`arXiv:2308.11482v1`), Section 1: Eqs. (1.1)–(1.6).
* `shang_dft.tex` (`arXiv:2308.11482v1`), Section 2: Eqs. (2.1)–(2.2), and the `N`-link
  two-state macro-state counting.
* `shang_dft.tex` (`arXiv:2308.11482v1`), Section 3: Eqs. (3.1)–(3.4).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal BigOperators

namespace Papers.arxiv_2308_11482

/-! ### 1D and 3D Gaussian End-to-End Chain Distributions -/

/-- One-dimensional Gaussian end-to-end probability density for a freely jointed polymer chain
with `N` Kuhn segments of Kuhn length `b` at projected displacement `x`. -/
@[expose] def gaussianChain1DPDF (N b x : ℝ) : ℝ :=
  Real.sqrt (3 / (2 * Real.pi * N * b ^ 2)) * Real.exp (-3 * x ^ 2 / (2 * N * b ^ 2))

theorem gaussianChain1DPDF_def (N b x : ℝ) :
    gaussianChain1DPDF N b x =
      Real.sqrt (3 / (2 * Real.pi * N * b ^ 2)) * Real.exp (-3 * x ^ 2 / (2 * N * b ^ 2)) :=
  rfl

/-- Helper converting the Kuhn variance `max (N * b ^ 2 / 3) 0` into `ℝ≥0`. -/
@[expose] def kuhnVarianceNNReal (N b : ℝ) : ℝ≥0 :=
  ⟨max (N * b ^ 2 / 3) 0, le_max_right _ _⟩

theorem kuhnVarianceNNReal_coe_of_pos {N b : ℝ} (hN : 0 < N) (hb : 0 < b) :
    (kuhnVarianceNNReal N b : ℝ) = N * b ^ 2 / 3 :=
  max_eq_left (by positivity)

lemma kuhnVarianceNNReal_ne_zero {N b : ℝ} (hN : 0 < N) (hb : 0 < b) :
    kuhnVarianceNNReal N b ≠ 0 := by
  intro h
  have hcoe : (kuhnVarianceNNReal N b : ℝ) = 0 := congrArg NNReal.toReal h
  rw [kuhnVarianceNNReal_coe_of_pos hN hb] at hcoe
  have hpos : 0 < N * b ^ 2 / 3 := by positivity
  linarith

/-- For `N > 0` and `b > 0`, `gaussianChain1DPDF N b` coincides pointwise with Mathlib's
centered Gaussian density `ProbabilityTheory.gaussianPDFReal 0 (kuhnVarianceNNReal N b)`. -/
theorem gaussianChain1DPDF_eq_gaussianPDFReal {N b : ℝ} (hN : 0 < N) (hb : 0 < b) (x : ℝ) :
    gaussianChain1DPDF N b x = ProbabilityTheory.gaussianPDFReal 0 (kuhnVarianceNNReal N b) x := by
  rw [gaussianChain1DPDF_def, ProbabilityTheory.gaussianPDFReal_def,
    kuhnVarianceNNReal_coe_of_pos hN hb]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt :
      Real.sqrt (3 / (2 * Real.pi * N * b ^ 2)) =
        (Real.sqrt (2 * Real.pi * (N * b ^ 2 / 3)))⁻¹ := by
    rw [← Real.sqrt_inv]
    congr 1
    field_simp
  have hexp :
      -3 * x ^ 2 / (2 * N * b ^ 2) = -(x - 0) ^ 2 / (2 * (N * b ^ 2 / 3)) := by
    rw [sub_zero]
    field_simp
  rw [hsqrt, hexp]

/-- Strict positivity of the 1D Gaussian chain density for `N > 0` and `b > 0`. -/
theorem gaussianChain1DPDF_pos {N b : ℝ} (hN : 0 < N) (hb : 0 < b) (x : ℝ) :
    0 < gaussianChain1DPDF N b x := by
  rw [gaussianChain1DPDF_eq_gaussianPDFReal hN hb]
  exact ProbabilityTheory.gaussianPDFReal_pos 0 _ x (kuhnVarianceNNReal_ne_zero hN hb)

/-- Unit total probability integral of the 1D Gaussian chain density for `N > 0`, `b > 0`. -/
theorem integral_gaussianChain1DPDF_eq_one {N b : ℝ} (hN : 0 < N) (hb : 0 < b) :
    ∫ x : ℝ, gaussianChain1DPDF N b x = 1 := by
  simp_rw [gaussianChain1DPDF_eq_gaussianPDFReal hN hb]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (kuhnVarianceNNReal_ne_zero hN hb)

/-- Three-dimensional isotropic Gaussian end-to-end probability density for a polymer chain
with `N` Kuhn segments of Kuhn length `b` at displacement vector `(x, y, z)`. -/
@[expose] def gaussianChain3DPDF (N b x y z : ℝ) : ℝ :=
  (3 / (2 * Real.pi * N * b ^ 2)) ^ ((3 : ℝ) / 2) *
    Real.exp (-3 * (x ^ 2 + y ^ 2 + z ^ 2) / (2 * N * b ^ 2))

theorem gaussianChain3DPDF_def (N b x y z : ℝ) :
    gaussianChain3DPDF N b x y z =
      (3 / (2 * Real.pi * N * b ^ 2)) ^ ((3 : ℝ) / 2) *
        Real.exp (-3 * (x ^ 2 + y ^ 2 + z ^ 2) / (2 * N * b ^ 2)) :=
  rfl

/-- Factorization of the 3D isotropic Gaussian chain density into the product of three
independent 1D Cartesian Gaussian chain densities (`r ^ 2 = x ^ 2 + y ^ 2 + z ^ 2`). -/
theorem gaussianChain3DPDF_eq_prod {N b : ℝ} (hN : 0 < N) (hb : 0 < b) (x y z : ℝ) :
    gaussianChain3DPDF N b x y z =
      gaussianChain1DPDF N b x * gaussianChain1DPDF N b y * gaussianChain1DPDF N b z := by
  rw [gaussianChain3DPDF_def, gaussianChain1DPDF_def, gaussianChain1DPDF_def,
    gaussianChain1DPDF_def]
  set c : ℝ := 3 / (2 * Real.pi * N * b ^ 2)
  have hc : 0 ≤ c := by positivity
  have hpow : c ^ ((3 : ℝ) / 2) = Real.sqrt c * Real.sqrt c * Real.sqrt c := by
    have h1 : ((3 : ℝ) / 2) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h1, Real.rpow_add_one (by positivity), Real.sqrt_eq_rpow]
    have hsq : c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) = c := by
      rw [← Real.sqrt_eq_rpow, Real.mul_self_sqrt hc]
    calc
      c ^ (1 / 2 : ℝ) * c = c ^ (1 / 2 : ℝ) * (c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)) := by
        rw [hsq]
      _ = c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ) := by ring
  have hexp :
      Real.exp (-3 * (x ^ 2 + y ^ 2 + z ^ 2) / (2 * N * b ^ 2)) =
        Real.exp (-3 * x ^ 2 / (2 * N * b ^ 2)) *
          Real.exp (-3 * y ^ 2 / (2 * N * b ^ 2)) *
          Real.exp (-3 * z ^ 2 / (2 * N * b ^ 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  rw [hpow, hexp]
  ring

/-- Unit 3D volume integral of the isotropic Gaussian end-to-end chain density. -/
theorem integral_gaussianChain3DPDF_eq_one {N b : ℝ} (hN : 0 < N) (hb : 0 < b) :
    ∫ x : ℝ, ∫ y : ℝ, ∫ z : ℝ, gaussianChain3DPDF N b x y z = 1 := by
  have h1 : ∀ x y : ℝ,
      (∫ z : ℝ, gaussianChain3DPDF N b x y z) =
        gaussianChain1DPDF N b x * gaussianChain1DPDF N b y := fun x y ↦ by
    simp_rw [gaussianChain3DPDF_eq_prod hN hb x y]
    rw [MeasureTheory.integral_const_mul, integral_gaussianChain1DPDF_eq_one hN hb, mul_one]
  have h2 : ∀ x : ℝ,
      (∫ y : ℝ, ∫ z : ℝ, gaussianChain3DPDF N b x y z) = gaussianChain1DPDF N b x := fun x ↦ by
    simp_rw [h1 x]
    rw [MeasureTheory.integral_const_mul, integral_gaussianChain1DPDF_eq_one hN hb, mul_one]
  simp_rw [h2]
  exact integral_gaussianChain1DPDF_eq_one hN hb

/-- Repaired normalization representation `G(x, N) = exp(-k * x ^ 2 / 2) / L` where
`k = 3 / (N * b ^ 2)` and `L = Real.sqrt (2 * π * N * b ^ 2 / 3) = Real.sqrt (2 * π / k)`. -/
theorem gaussianChain1DPDF_eq_exp_div_normConst {N b : ℝ} (hN : 0 < N) (hb : 0 < b) (x : ℝ) :
    gaussianChain1DPDF N b x =
      Real.exp (-(3 / (N * b ^ 2)) * x ^ 2 / 2) / Real.sqrt (2 * Real.pi * N * b ^ 2 / 3) := by
  rw [gaussianChain1DPDF_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsqrt :
      Real.sqrt (3 / (2 * Real.pi * N * b ^ 2)) =
        (Real.sqrt (2 * Real.pi * N * b ^ 2 / 3))⁻¹ := by
    rw [← Real.sqrt_inv]
    congr 1
    field_simp
  have hexp : -3 * x ^ 2 / (2 * N * b ^ 2) = -(3 / (N * b ^ 2)) * x ^ 2 / 2 := by
    field_simp
  rw [hsqrt, hexp, ← div_eq_inv_mul]

/-- Counterexample demonstrating that placing `L = Real.sqrt (3 / (2 * π * N * b ^ 2))` in the
denominator (`exp (-k * x ^ 2 / 2) / L`) disagrees with `gaussianChain1DPDF N b x` for
`N = 1, b = 1, x = 0`. -/
theorem gauss1DReciprocalTypo_ne_gaussianChain1DPDF :
    Real.exp (-(3 / ((1 : ℝ) * 1 ^ 2)) * 0 ^ 2 / 2) /
      Real.sqrt (3 / (2 * Real.pi * 1 * 1 ^ 2)) ≠
    gaussianChain1DPDF 1 1 0 := by
  rw [gaussianChain1DPDF_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < 3 / (2 * Real.pi) := by positivity
  have hlt : 3 / (2 * Real.pi) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith [Real.two_le_pi]
  have hne : Real.sqrt (3 / (2 * Real.pi)) ≠ 0 := Real.sqrt_ne_zero'.mpr hpos
  intro heq
  have hsimpl :
      (Real.sqrt (3 / (2 * Real.pi)))⁻¹ = Real.sqrt (3 / (2 * Real.pi)) := by
    convert heq using 1 <;> ring_nf <;> simp
  have hsq : Real.sqrt (3 / (2 * Real.pi)) ^ 2 = 1 := by
    calc
      Real.sqrt (3 / (2 * Real.pi)) ^ 2
          = Real.sqrt (3 / (2 * Real.pi)) * Real.sqrt (3 / (2 * Real.pi)) := sq _
      _ = Real.sqrt (3 / (2 * Real.pi)) * (Real.sqrt (3 / (2 * Real.pi)))⁻¹ := by
          rw [hsimpl]
      _ = 1 := mul_inv_cancel₀ hne
  rw [Real.sq_sqrt hpos.le] at hsq
  linarith

/-! ### Boltzmann Entropy, Gibbs Entropy, and Helmholtz Free Energy -/

/-- Boltzmann's entropy formula `S = k_B * log Ω` for multiplicity `Ω` and Boltzmann
constant `k_B`. -/
@[expose] def boltzmannEntropy (k_B Ω_states : ℝ) : ℝ :=
  k_B * Real.log Ω_states

theorem boltzmannEntropy_def (k_B Ω_states : ℝ) :
    boltzmannEntropy k_B Ω_states = k_B * Real.log Ω_states :=
  rfl

/-- Thermodynamic Helmholtz free energy `F = U - T * S`. -/
@[expose] def helmholtzFreeEnergy (U T S : ℝ) : ℝ :=
  U - T * S

theorem helmholtzFreeEnergy_def (U T S : ℝ) :
    helmholtzFreeEnergy U T S = U - T * S :=
  rfl

/-- Purely entropic Helmholtz free energy `F = -T * S` when internal energy `U = 0`. -/
@[expose] def entropicHelmholtzFreeEnergy (T S : ℝ) : ℝ :=
  -T * S

theorem entropicHelmholtzFreeEnergy_def (T S : ℝ) :
    entropicHelmholtzFreeEnergy T S = -T * S :=
  rfl

/-- When internal energy `U = 0`, Helmholtz free energy reduces to `-T * S`. -/
theorem helmholtzFreeEnergy_zero_internalEnergy (T S : ℝ) :
    helmholtzFreeEnergy 0 T S = entropicHelmholtzFreeEnergy T S := by
  rw [helmholtzFreeEnergy_def, entropicHelmholtzFreeEnergy_def, zero_sub, neg_mul]

/-- Statistical Helmholtz free energy `F = -k_B * T * log Ω` from Boltzmann entropy. -/
theorem entropicHelmholtzFreeEnergy_boltzmann (k_B T Ω_states : ℝ) :
    entropicHelmholtzFreeEnergy T (boltzmannEntropy k_B Ω_states) =
      -k_B * T * Real.log Ω_states := by
  rw [entropicHelmholtzFreeEnergy_def, boltzmannEntropy_def]
  ring

/-- Gibbs statistical entropy `S = -k_B * ∑ i ∈ s, P i * log (P i)` over a finite macro-state
index set `s`. -/
@[expose] def gibbsEntropy {ι : Type*} (s : Finset ι) (k_B : ℝ) (P : ι → ℝ) : ℝ :=
  -k_B * ∑ i ∈ s, P i * Real.log (P i)

theorem gibbsEntropy_def {ι : Type*} (s : Finset ι) (k_B : ℝ) (P : ι → ℝ) :
    gibbsEntropy s k_B P = -k_B * ∑ i ∈ s, P i * Real.log (P i) :=
  rfl

/-- Non-negativity of Gibbs entropy when `k_B ≥ 0` and `0 ≤ P i ≤ 1` for all `i ∈ s`. -/
theorem gibbsEntropy_nonneg {ι : Type*} (s : Finset ι) {k_B : ℝ} (hk : 0 ≤ k_B) {P : ι → ℝ}
    (h0 : ∀ i ∈ s, 0 ≤ P i) (h1 : ∀ i ∈ s, P i ≤ 1) :
    0 ≤ gibbsEntropy s k_B P := by
  rw [gibbsEntropy_def]
  have hsum : ∑ i ∈ s, P i * Real.log (P i) ≤ 0 := by
    refine Finset.sum_nonpos fun i hi ↦ ?_
    exact mul_nonpos_of_nonneg_of_nonpos (h0 i hi) (Real.log_nonpos (h0 i hi) (h1 i hi))
  nlinarith

/-- Canonical partition function `Z = ∑ i ∈ s, exp (-E i / (k_B * T))`. -/
@[expose] def canonicalPartitionFunction {ι : Type*} (s : Finset ι) (E : ι → ℝ) (k_B T : ℝ) : ℝ :=
  ∑ i ∈ s, Real.exp (-E i / (k_B * T))

theorem canonicalPartitionFunction_def {ι : Type*} (s : Finset ι) (E : ι → ℝ) (k_B T : ℝ) :
    canonicalPartitionFunction s E k_B T = ∑ i ∈ s, Real.exp (-E i / (k_B * T)) :=
  rfl

/-- Positivity of the canonical partition function on any nonempty finite state set. -/
theorem canonicalPartitionFunction_pos {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (E : ι → ℝ) (k_B T : ℝ) :
    0 < canonicalPartitionFunction s E k_B T := by
  rw [canonicalPartitionFunction_def]
  exact Finset.sum_pos (fun i _ ↦ Real.exp_pos _) hs

/-- Canonical Boltzmann macro-state probability `P_i = exp (-E_i / (k_B * T)) / Z`. -/
@[expose] def canonicalBoltzmannProb {ι : Type*} (s : Finset ι) (E : ι → ℝ) (k_B T : ℝ)
    (i : ι) : ℝ :=
  Real.exp (-E i / (k_B * T)) / canonicalPartitionFunction s E k_B T

theorem canonicalBoltzmannProb_def {ι : Type*} (s : Finset ι) (E : ι → ℝ) (k_B T : ℝ) (i : ι) :
    canonicalBoltzmannProb s E k_B T i =
      Real.exp (-E i / (k_B * T)) / canonicalPartitionFunction s E k_B T :=
  rfl

/-- Canonical Boltzmann probabilities sum to `1` over any nonempty finite set `s`. -/
theorem sum_canonicalBoltzmannProb_eq_one {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (E : ι → ℝ) (k_B T : ℝ) :
    ∑ i ∈ s, canonicalBoltzmannProb s E k_B T i = 1 := by
  simp_rw [canonicalBoltzmannProb_def, ← Finset.sum_div, ← canonicalPartitionFunction_def]
  exact div_self (canonicalPartitionFunction_pos hs E k_B T).ne'

/-- Exact thermodynamic bridge between Gibbs entropy and partition-function Helmholtz free
energy: for the canonical Boltzmann distribution `P_i = exp (-E_i / (k_B * T)) / Z` with
mean energy `U = ∑ i ∈ s, P_i * E_i`, `U - T * S = -k_B * T * log Z`. -/
theorem helmholtzFreeEnergy_canonical_eq_neg_mul_log_partitionFunction {ι : Type*}
    {s : Finset ι} (hs : s.Nonempty) (E : ι → ℝ) {k_B T : ℝ} (hk : k_B ≠ 0) (hT : T ≠ 0) :
    helmholtzFreeEnergy (∑ i ∈ s, canonicalBoltzmannProb s E k_B T i * E i) T
      (gibbsEntropy s k_B (canonicalBoltzmannProb s E k_B T)) =
      -k_B * T * Real.log (canonicalPartitionFunction s E k_B T) := by
  set Z : ℝ := canonicalPartitionFunction s E k_B T
  have hZ : 0 < Z := canonicalPartitionFunction_pos hs E k_B T
  have hsumP : ∑ i ∈ s, canonicalBoltzmannProb s E k_B T i = 1 :=
    sum_canonicalBoltzmannProb_eq_one hs E k_B T
  have hlog :
      ∑ i ∈ s, canonicalBoltzmannProb s E k_B T i *
          Real.log (canonicalBoltzmannProb s E k_B T i) =
        -(∑ i ∈ s, canonicalBoltzmannProb s E k_B T i * E i) / (k_B * T) - Real.log Z := by
    have hterm : ∀ i ∈ s,
        canonicalBoltzmannProb s E k_B T i * Real.log (canonicalBoltzmannProb s E k_B T i) =
          -(canonicalBoltzmannProb s E k_B T i * E i) / (k_B * T) -
            canonicalBoltzmannProb s E k_B T i * Real.log Z := fun i _ ↦ by
      rw [canonicalBoltzmannProb_def, Real.log_div (Real.exp_ne_zero _) hZ.ne', Real.log_exp]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, ← Finset.sum_div,
      ← Finset.sum_neg_distrib, ← Finset.sum_mul, hsumP, one_mul]
  rw [helmholtzFreeEnergy_def, gibbsEntropy_def, hlog]
  field_simp [hk, hT]
  ring

/-- Two-state `N`-segment polymer chain micro-state count: summing the macro-state
multiplicities `Nat.choose N k` over the `N + 1` macro-states `k ∈ {0, ..., N}` yields `2 ^ N`,
and uniform micro-state Boltzmann entropy equals `N * k_B * log 2`. -/
theorem twoStateChain_macroState_sum_and_entropy (N : ℕ) (k_B : ℝ) :
    (∑ k ∈ Finset.range (N + 1), Nat.choose N k) = 2 ^ N ∧
      boltzmannEntropy k_B ((2 ^ N : ℕ) : ℝ) = (N : ℝ) * k_B * Real.log 2 := by
  refine ⟨Nat.sum_range_choose N, ?_⟩
  rw [boltzmannEntropy_def, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  ring

end Papers.arxiv_2308_11482
