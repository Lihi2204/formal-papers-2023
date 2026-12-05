module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuanchen Zhao, Dong E. Liu, "Extracting
   Error Thresholds through the Framework of Approximate Quantum Error Correction Condition",
   arXiv:2312.16991 (v1), https://arxiv.org/abs/2312.16991, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.043258. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_16991/README.md.
-/

public import Papers.arxiv_2312_16991.StabilizerReplica

import PaperLib.Analysis.Complex.Carlson
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Carlson Analytic Continuation and Replica-Limit Derivation of SI Eq. (S45)

Formalizes the complex analytic continuation of the stabilizer replica traces `Tr(Λ^z)` and
`Tr((Λ + B)^z)` from integers `R ≥ 1` to the closed right half-plane `{z : ℂ | 1 ≤ z.re}` via
Carlson's uniqueness theorem, and extracts the `R → 1` derivative formula for the AQEC relative
entropy `S(Λ + B ‖ Λ)` of a prime-dimension qudit stabilizer code under stochastic Weyl noise:

1. **Spectral complex power trace (`spectralTracePow`)**: defines `Tr(ρ^z) = ∑_{λ_j > 0} λ_j^z`
   for any Hermitian matrix `ρ`, proves differentiability on `ℂ`, integer matching `(ρ ^ R).trace`
   for `1 ≤ R`, uniform bound `‖spectralTracePow ρ hρ z‖ ≤ 1` on `{z : ℂ | 1 ≤ z.re}`, and the
   derivative `-(ρ.vonNeumannEntropy : ℂ)` at `z = 1` for density matrices.
2. **Analytic replica continuations (`lambdaReplicaAnalytic`, `totalReplicaAnalytic`)**: defines the
   entire continuations of `Tr(Λ^z)` and `Tr((Λ + B)^z)` with unconditional zero-probability
   guards, proves boundedness by `1` on `{z : ℂ | 1 ≤ z.re}`, and matches `StabilizerReplica`
   integer replica trace formulas for all `1 ≤ R`.
3. **Carlson uniqueness**: applies `Complex.eqOn_of_polyGrowth_halfPlane_of_eq_shift` to prove
   equality throughout `{z : ℂ | 1 ≤ z.re}`, real-line agreement on `Set.Ici 1`, and the real
   Rényi continuation identities for `1 < R`.
4. **Derivative extraction and SI Eq. (S45)**: differentiates along `Set.Ici (1 : ℝ)` at `R = 1`
   to compute `S(Λ)` and `S(Λ + B)`, proving
   `S(Λ + B ‖ Λ) = ∑ η, Pr(η) * log (Z⊥(η) / Z(η))` and its Rényi limit representation.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_16991.spectralTracePow`,
  `Papers.arxiv_2312_16991.spectralTracePow_natCast`,
  `Papers.arxiv_2312_16991.norm_spectralTracePow_le_one`,
  `Papers.arxiv_2312_16991.hasDerivAt_spectralTracePow_one`
- `Papers.arxiv_2312_16991.StabilizerQECSystem.lambdaReplicaAnalytic`,
  `Papers.arxiv_2312_16991.StabilizerQECSystem.totalReplicaAnalytic`,
  `Papers.arxiv_2312_16991.StabilizerQECSystem.lambdaReplicaAnalytic_natCast`,
  `Papers.arxiv_2312_16991.StabilizerQECSystem.totalReplicaAnalytic_natCast`
- `Papers.arxiv_2312_16991.StabilizerQECSystem.spectralTracePow_aqecLambdaMatrix_eq`,
  `Papers.arxiv_2312_16991.StabilizerQECSystem.spectralTracePow_aqecTotalMatrix_eq`
- `Papers.arxiv_2312_16991.StabilizerQECSystem.vonNeumannEntropy_aqecLambdaMatrix_eq`,
  `Papers.arxiv_2312_16991.StabilizerQECSystem.vonNeumannEntropy_aqecTotalMatrix_eq`,
  `Papers.arxiv_2312_16991.StabilizerQECSystem.aqecRelativeEntropy_eq_sum_prob_mul_log_div`,
  `Papers.arxiv_2312_16991.StabilizerQECSystem.aqecRelativeEntropy_eq_sum_prob_mul_log_sub`,
  `Papers.arxiv_2312_16991.StabilizerQECSystem.aqecRelativeEntropy_eq_renyi_limit`

## Source correspondence

Corresponds to Yuanchen Zhao and Dong E. Liu, *"Extracting Error Thresholds through the Framework
of Approximate Quantum Error Correction Condition"*, `arXiv:2312.16991v1`, Main Text Eq. (14) and
Supplemental Information Sec. SII.B (Eqs. S33–S36, S40–S45).
-/

public section

noncomputable section

open scoped ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_16991

/-! ### Section 1: General Density-Matrix Spectral Complex Power -/

/-- Spectral complex power trace `Tr(ρ^z) = ∑_{λ_j > 0} exp(z * log λ_j)` of a Hermitian matrix
`ρ`. -/
def spectralTracePow {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℂ) (hρ : ρ.IsHermitian) (z : ℂ) : ℂ :=
  ∑ j : m, if 0 < hρ.eigenvalues j then Complex.exp (z * (Real.log (hρ.eigenvalues j) : ℂ)) else 0

/-- Definitional expansion of `spectralTracePow`. -/
theorem spectralTracePow_def {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℂ) (hρ : ρ.IsHermitian) :
    spectralTracePow ρ hρ = fun z : ℂ ↦
      ∑ j : m,
        if 0 < hρ.eigenvalues j then
          Complex.exp (z * (Real.log (hρ.eigenvalues j) : ℂ))
        else 0 := by
  rfl

/-- Evaluation of `spectralTracePow` at `z : ℂ`. -/
@[simp, grind =]
theorem spectralTracePow_apply {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℂ) (hρ : ρ.IsHermitian) (z : ℂ) :
    spectralTracePow ρ hρ z =
      ∑ j : m,
        if 0 < hρ.eigenvalues j then
          Complex.exp (z * (Real.log (hρ.eigenvalues j) : ℂ))
        else 0 := by
  rfl

/-- Every eigenvalue of a density matrix is nonnegative. -/
theorem eigenvalue_nonneg_of_isDensityMatrix {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (j : m) :
    0 ≤ hρ.isHermitian.eigenvalues j :=
  Matrix.PosSemidef.eigenvalues_nonneg hρ.posSemidef j

/-- The eigenvalues of a density matrix sum to `1`. -/
theorem sum_eigenvalues_of_isDensityMatrix {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    ∑ j : m, hρ.isHermitian.eigenvalues j = 1 := by
  have htr := hρ.isHermitian.trace_pow_eq_sum_eigenvalues_pow 1
  simp only [pow_one, hρ.trace] at htr
  have hre := congrArg Complex.re htr
  simpa using hre.symm

/-- Every eigenvalue of a density matrix is at most `1`. -/
theorem eigenvalue_le_one_of_isDensityMatrix {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) (j : m) :
    hρ.isHermitian.eigenvalues j ≤ 1 := by
  rw [← sum_eigenvalues_of_isDensityMatrix hρ]
  exact Finset.single_le_sum (fun i _ ↦ eigenvalue_nonneg_of_isDensityMatrix hρ i)
    (Finset.mem_univ j)

/-- For every integer `R ≥ 1` and density matrix `ρ`, `spectralTracePow ρ hρ (R : ℂ)` equals
`Tr(ρ ^ R)`. -/
theorem spectralTracePow_natCast {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) {R : ℕ} (hR : 1 ≤ R) :
    spectralTracePow ρ hρ.isHermitian (R : ℂ) = (ρ ^ R).trace := by
  rw [spectralTracePow_apply, hρ.isHermitian.trace_pow_eq_sum_eigenvalues_pow R]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : 0 < hρ.isHermitian.eigenvalues j
  · simp only [hj, ↓reduceIte]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      Real.exp_nat_mul, Real.exp_log hj, Complex.ofReal_pow]
    rfl
  · simp only [hj, ↓reduceIte]
    have hj0 : hρ.isHermitian.eigenvalues j = 0 :=
      le_antisymm (not_lt.mp hj) (eigenvalue_nonneg_of_isDensityMatrix hρ j)
    simp only [hj0]
    exact (zero_pow (Nat.ne_of_gt hR)).symm

/-- At `z = 1`, `spectralTracePow ρ hρ 1 = 1` for every density matrix `ρ`. -/
theorem spectralTracePow_one {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    spectralTracePow ρ hρ.isHermitian 1 = 1 := by
  have h1 := spectralTracePow_natCast hρ (R := 1) le_rfl
  simpa [pow_one, hρ.trace] using h1

/-- Evaluation of `spectralTracePow` at a real exponent `R : ℝ`. -/
theorem spectralTracePow_ofReal {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℂ) (hρ : ρ.IsHermitian) (R : ℝ) :
    spectralTracePow ρ hρ (R : ℂ) =
      ((∑ j : m, if 0 < hρ.eigenvalues j then hρ.eigenvalues j ^ R else 0 : ℝ) : ℂ) := by
  rw [spectralTracePow_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : 0 < hρ.eigenvalues j
  · simp only [hj, ↓reduceIte]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_exp, mul_comm R (Real.log _),
      ← Real.rpow_def_of_pos hj]
  · simp only [hj, ↓reduceIte, Complex.ofReal_zero]

/-- `spectralTracePow ρ hρ` is entire (`Differentiable ℂ`) for every Hermitian matrix `ρ`. -/
theorem differentiable_spectralTracePow {m : Type*} [Fintype m] [DecidableEq m]
    (ρ : Matrix m m ℂ) (hρ : ρ.IsHermitian) :
    Differentiable ℂ (spectralTracePow ρ hρ) := by
  rw [spectralTracePow_def]
  refine Differentiable.fun_sum fun j _ ↦ ?_
  by_cases hj : 0 < hρ.eigenvalues j
  · simp only [hj, ↓reduceIte]
    exact Complex.differentiable_exp.comp (differentiable_id.mul_const _)
  · simp only [hj, ↓reduceIte]
    exact differentiable_const 0

/-- Uniform bound `‖spectralTracePow ρ hρ z‖ ≤ 1` on `{z : ℂ | 1 ≤ z.re}` for every density
matrix `ρ`. -/
theorem norm_spectralTracePow_le_one {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) {z : ℂ} (hz : 1 ≤ z.re) :
    ‖spectralTracePow ρ hρ.isHermitian z‖ ≤ 1 := by
  rw [spectralTracePow_apply]
  refine (norm_sum_le _ _).trans ?_
  rw [← sum_eigenvalues_of_isDensityMatrix hρ]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  by_cases hj : 0 < hρ.isHermitian.eigenvalues j
  · simp only [hj, ↓reduceIte, Complex.norm_exp]
    have hlog_nonpos : Real.log (hρ.isHermitian.eigenvalues j) ≤ 0 :=
      Real.log_nonpos (eigenvalue_nonneg_of_isDensityMatrix hρ j)
        (eigenvalue_le_one_of_isDensityMatrix hρ j)
    have hre : (z * (Real.log (hρ.isHermitian.eigenvalues j) : ℂ)).re =
        z.re * Real.log (hρ.isHermitian.eigenvalues j) := by
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [hre]
    calc
      Real.exp (z.re * Real.log (hρ.isHermitian.eigenvalues j))
          ≤ Real.exp (1 * Real.log (hρ.isHermitian.eigenvalues j)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_right hz hlog_nonpos)
      _ = hρ.isHermitian.eigenvalues j := by rw [one_mul, Real.exp_log hj]
  · simp only [hj, ↓reduceIte, norm_zero]
    exact eigenvalue_nonneg_of_isDensityMatrix hρ j

/-- Complex derivative of `spectralTracePow ρ hρ` at `z = 1` equals `-S(ρ)`. -/
theorem hasDerivAt_spectralTracePow_one {m : Type*} [Fintype m] [DecidableEq m]
    {ρ : Matrix m m ℂ} (hρ : ρ.IsDensityMatrix) :
    HasDerivAt (spectralTracePow ρ hρ.isHermitian) (-(ρ.vonNeumannEntropy : ℂ)) 1 := by
  rw [spectralTracePow_def, hρ.isHermitian.vonNeumannEntropy_eq_sum_negMulLog,
    Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  refine HasDerivAt.fun_sum fun j _ ↦ ?_
  by_cases hj : 0 < hρ.isHermitian.eigenvalues j
  · simp only [hj, ↓reduceIte]
    have hmul : HasDerivAt (fun z : ℂ ↦ z * (Real.log (hρ.isHermitian.eigenvalues j) : ℂ))
        (Real.log (hρ.isHermitian.eigenvalues j) : ℂ) 1 := by
      simpa using (hasDerivAt_id (1 : ℂ)).mul_const (Real.log (hρ.isHermitian.eigenvalues j) : ℂ)
    have hexp := (Complex.hasDerivAt_exp (1 * (Real.log (hρ.isHermitian.eigenvalues j) : ℂ))).comp
      1 hmul
    have hval : Complex.exp (1 * (Real.log (hρ.isHermitian.eigenvalues j) : ℂ)) *
        (Real.log (hρ.isHermitian.eigenvalues j) : ℂ) =
        -(Real.negMulLog (hρ.isHermitian.eigenvalues j) : ℂ) := by
      rw [one_mul, ← Complex.ofReal_exp, Real.exp_log hj, ← Complex.ofReal_mul]
      simp only [Real.negMulLog_def, Complex.ofReal_neg, Complex.ofReal_mul]
      ring
    rwa [hval] at hexp
  · simp only [hj, ↓reduceIte]
    have hj0 : hρ.isHermitian.eigenvalues j = 0 :=
      le_antisymm (not_lt.mp hj) (eigenvalue_nonneg_of_isDensityMatrix hρ j)
    rw [hj0, Real.negMulLog_zero, Complex.ofReal_zero, neg_zero]
    exact hasDerivAt_const (1 : ℂ) (0 : ℂ)

/-! ### Section 2: Analytic Replica Continuations on Stabilizer QEC Systems -/

namespace StabilizerQECSystem

section

variable {d n : ℕ} [Fact d.Prime] (S : StabilizerQECSystem d n)

/-- Entire analytic continuation of `Tr(Λ^z)` for a prime-qudit stabilizer code under stochastic
Weyl noise: `d^{-k(z-1)} ∑_{η : Z(η) > 0} Pr(η) exp((z - 1) log Z(η))` (SI Eq. S41). -/
def lambdaReplicaAnalytic (z : ℂ) : ℂ :=
  Complex.exp (-((S.logicalQudits : ℂ) * (z - 1) * (Real.log d : ℂ))) *
    ∑ η : PhaseSpace d n, (S.prob η : ℂ) *
      if 0 < S.partitionZ η then Complex.exp ((z - 1) * (Real.log (S.partitionZ η) : ℂ)) else 0

/-- Definitional expansion of `StabilizerQECSystem.lambdaReplicaAnalytic`. -/
theorem lambdaReplicaAnalytic_def :
    S.lambdaReplicaAnalytic = fun z : ℂ ↦
      Complex.exp (-((S.logicalQudits : ℂ) * (z - 1) * (Real.log d : ℂ))) *
        ∑ η : PhaseSpace d n, (S.prob η : ℂ) *
          if 0 < S.partitionZ η then
            Complex.exp ((z - 1) * (Real.log (S.partitionZ η) : ℂ))
          else 0 := by
  rfl

/-- Evaluation of `StabilizerQECSystem.lambdaReplicaAnalytic` at `z : ℂ`. -/
@[simp, grind =]
theorem lambdaReplicaAnalytic_apply (z : ℂ) :
    S.lambdaReplicaAnalytic z =
      Complex.exp (-((S.logicalQudits : ℂ) * (z - 1) * (Real.log d : ℂ))) *
        ∑ η : PhaseSpace d n, (S.prob η : ℂ) *
          if 0 < S.partitionZ η then
            Complex.exp ((z - 1) * (Real.log (S.partitionZ η) : ℂ))
          else 0 := by
  rfl

/-- Entire analytic continuation of `Tr((Λ + B)^z)` for a prime-qudit stabilizer code under
stochastic Weyl noise: `d^{-k(z-1)} ∑_{η : Z⊥(η) > 0} Pr(η) exp((z - 1) log Z⊥(η))`. -/
def totalReplicaAnalytic (z : ℂ) : ℂ :=
  Complex.exp (-((S.logicalQudits : ℂ) * (z - 1) * (Real.log d : ℂ))) *
    ∑ η : PhaseSpace d n, (S.prob η : ℂ) *
      if 0 < S.syndromeProbZ η then
        Complex.exp ((z - 1) * (Real.log (S.syndromeProbZ η) : ℂ))
      else 0

/-- Definitional expansion of `StabilizerQECSystem.totalReplicaAnalytic`. -/
theorem totalReplicaAnalytic_def :
    S.totalReplicaAnalytic = fun z : ℂ ↦
      Complex.exp (-((S.logicalQudits : ℂ) * (z - 1) * (Real.log d : ℂ))) *
        ∑ η : PhaseSpace d n, (S.prob η : ℂ) *
          if 0 < S.syndromeProbZ η then
            Complex.exp ((z - 1) * (Real.log (S.syndromeProbZ η) : ℂ))
          else 0 := by
  rfl

/-- Evaluation of `StabilizerQECSystem.totalReplicaAnalytic` at `z : ℂ`. -/
@[simp, grind =]
theorem totalReplicaAnalytic_apply (z : ℂ) :
    S.totalReplicaAnalytic z =
      Complex.exp (-((S.logicalQudits : ℂ) * (z - 1) * (Real.log d : ℂ))) *
        ∑ η : PhaseSpace d n, (S.prob η : ℂ) *
          if 0 < S.syndromeProbZ η then
            Complex.exp ((z - 1) * (Real.log (S.syndromeProbZ η) : ℂ))
          else 0 := by
  rfl

private lemma prob_eq_zero_of_not_partitionZ_pos {η : PhaseSpace d n}
    (hη : ¬ 0 < S.partitionZ η) : S.prob η = 0 :=
  le_antisymm ((S.prob_le_partitionZ η).trans (not_lt.mp hη)) (S.prob_nonneg η)

private lemma prob_eq_zero_of_not_syndromeProbZ_pos {η : PhaseSpace d n}
    (hη : ¬ 0 < S.syndromeProbZ η) : S.prob η = 0 :=
  le_antisymm
    ((S.prob_le_partitionZ η).trans ((S.partitionZ_le_syndromeProbZ η).trans (not_lt.mp hη)))
    (S.prob_nonneg η)

private lemma differentiable_replicaCore (q : PhaseSpace d n → ℝ) :
    Differentiable ℂ (fun z : ℂ ↦
      Complex.exp (-((S.logicalQudits : ℂ) * (z - 1) * (Real.log d : ℂ))) *
        ∑ η : PhaseSpace d n, (S.prob η : ℂ) *
          if 0 < q η then Complex.exp ((z - 1) * (Real.log (q η) : ℂ)) else 0) := by
  have hpre : Differentiable ℂ (fun z : ℂ ↦
      Complex.exp (-((S.logicalQudits : ℂ) * (z - 1) * (Real.log d : ℂ)))) :=
    Complex.differentiable_exp.comp
      ((((differentiable_id.sub_const 1).const_mul _).mul_const _).neg)
  have hsum : Differentiable ℂ (fun z : ℂ ↦
      ∑ η : PhaseSpace d n, (S.prob η : ℂ) *
        if 0 < q η then Complex.exp ((z - 1) * (Real.log (q η) : ℂ)) else 0) := by
    refine Differentiable.fun_sum fun η _ ↦ Differentiable.const_mul ?_ (S.prob η : ℂ)
    by_cases hq : 0 < q η
    · simp only [hq, ↓reduceIte]
      exact Complex.differentiable_exp.comp ((differentiable_id.sub_const 1).mul_const _)
    · simp only [hq, ↓reduceIte]
      exact differentiable_const 0
  exact hpre.mul hsum

/-- `S.lambdaReplicaAnalytic` is entire (`Differentiable ℂ`). -/
theorem differentiable_lambdaReplicaAnalytic : Differentiable ℂ S.lambdaReplicaAnalytic :=
  S.differentiable_replicaCore S.partitionZ

/-- `S.totalReplicaAnalytic` is entire (`Differentiable ℂ`). -/
theorem differentiable_totalReplicaAnalytic : Differentiable ℂ S.totalReplicaAnalytic :=
  S.differentiable_replicaCore S.syndromeProbZ

private lemma norm_replicaCore_le_one (q : PhaseSpace d n → ℝ)
    (hq0 : ∀ η, 0 ≤ q η) (hq1 : ∀ η, q η ≤ 1) {z : ℂ} (hz : 1 ≤ z.re) :
    ‖Complex.exp (-((S.logicalQudits : ℂ) * (z - 1) * (Real.log d : ℂ))) *
      ∑ η : PhaseSpace d n, (S.prob η : ℂ) *
        if 0 < q η then Complex.exp ((z - 1) * (Real.log (q η) : ℂ)) else 0‖ ≤ 1 := by
  have hd_one : (1 : ℝ) ≤ (d : ℝ) := by
    have hp : 1 < d := (Fact.out : d.Prime).one_lt
    exact_mod_cast hp.le
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg hd_one
  have hz1 : 0 ≤ z.re - 1 := sub_nonneg.mpr hz
  have hpre : ‖Complex.exp (-((S.logicalQudits : ℂ) * (z - 1) * (Real.log d : ℂ)))‖ ≤ 1 := by
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have hre : (-((S.logicalQudits : ℂ) * (z - 1) * (Real.log d : ℂ))).re =
        -((S.logicalQudits : ℝ) * (z.re - 1) * Real.log d) := by
      simp only [Complex.neg_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
        Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, mul_zero]
    rw [hre, neg_nonpos]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hz1) hlogd
  have hsum : ‖∑ η : PhaseSpace d n, (S.prob η : ℂ) *
      if 0 < q η then Complex.exp ((z - 1) * (Real.log (q η) : ℂ)) else 0‖ ≤ 1 := by
    refine (norm_sum_le _ _).trans ?_
    rw [← S.sum_prob]
    refine Finset.sum_le_sum fun η _ ↦ ?_
    rw [norm_mul, Complex.norm_of_nonneg (S.prob_nonneg η)]
    by_cases hq : 0 < q η
    · simp only [hq, ↓reduceIte, Complex.norm_exp]
      have hlogq : Real.log (q η) ≤ 0 := Real.log_nonpos (hq0 η) (hq1 η)
      have hre : ((z - 1) * (Real.log (q η) : ℂ)).re = (z.re - 1) * Real.log (q η) := by
        simp only [Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
          Complex.ofReal_im, mul_zero, sub_zero]
      have hexp : Real.exp ((z.re - 1) * Real.log (q η)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hz1 hlogq)
      rw [hre]
      exact mul_le_of_le_one_right (S.prob_nonneg η) hexp
    · simp only [hq, ↓reduceIte, norm_zero, mul_zero]
      exact S.prob_nonneg η
  rw [norm_mul]
  calc
    ‖Complex.exp (-((S.logicalQudits : ℂ) * (z - 1) * (Real.log d : ℂ)))‖ *
        ‖∑ η : PhaseSpace d n, (S.prob η : ℂ) *
          if 0 < q η then Complex.exp ((z - 1) * (Real.log (q η) : ℂ)) else 0‖
        ≤ 1 * 1 := mul_le_mul hpre hsum (norm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- On `{z : ℂ | 1 ≤ z.re}`, `‖S.lambdaReplicaAnalytic z‖ ≤ 1` (SI Eq. S44). -/
theorem norm_lambdaReplicaAnalytic_le_one {z : ℂ} (hz : 1 ≤ z.re) :
    ‖S.lambdaReplicaAnalytic z‖ ≤ 1 :=
  S.norm_replicaCore_le_one S.partitionZ S.partitionZ_nonneg S.partitionZ_le_one hz

/-- On `{z : ℂ | 1 ≤ z.re}`, `‖S.totalReplicaAnalytic z‖ ≤ 1`. -/
theorem norm_totalReplicaAnalytic_le_one {z : ℂ} (hz : 1 ≤ z.re) :
    ‖S.totalReplicaAnalytic z‖ ≤ 1 :=
  S.norm_replicaCore_le_one S.syndromeProbZ S.syndromeProbZ_nonneg S.syndromeProbZ_le_one hz

private lemma replicaCore_natCast (q : PhaseSpace d n → ℝ)
    (hq_zero : ∀ η, ¬ 0 < q η → S.prob η = 0) {R : ℕ} (hR : 1 ≤ R) :
    Complex.exp (-((S.logicalQudits : ℂ) * ((R : ℂ) - 1) * (Real.log d : ℂ))) *
        ∑ η : PhaseSpace d n, (S.prob η : ℂ) *
          (if 0 < q η then Complex.exp (((R : ℂ) - 1) * (Real.log (q η) : ℂ)) else 0) =
      (((d : ℝ) ^ (S.logicalQudits * (R - 1)))⁻¹ : ℂ) *
        ∑ η : PhaseSpace d n, ((S.prob η * q η ^ (R - 1) : ℝ) : ℂ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Fact.out : d.Prime).pos
  have hR_sub : (R : ℂ) - 1 = ((R - 1 : ℕ) : ℂ) := by
    rw [Nat.cast_sub hR, Nat.cast_one]
  have hpre : Complex.exp (-((S.logicalQudits : ℂ) * ((R : ℂ) - 1) * (Real.log d : ℂ))) =
      (((d : ℝ) ^ (S.logicalQudits * (R - 1)))⁻¹ : ℂ) := by
    rw [hR_sub, ← Nat.cast_mul,
      ← Complex.ofReal_natCast (S.logicalQudits * (R - 1)), ← Complex.ofReal_mul,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log hd_pos, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_natCast]
  rw [hpre]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  by_cases hq : 0 < q η
  · simp only [hq, ↓reduceIte]
    rw [hR_sub, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      Real.exp_nat_mul, Real.exp_log hq, ← Complex.ofReal_mul]
  · simp only [hq, ↓reduceIte, hq_zero η hq, Complex.ofReal_zero, zero_mul]

/-- For every integer `R ≥ 1`, `S.lambdaReplicaAnalytic (R : ℂ) = Tr(Λ ^ R)` (SI Eq. S36). -/
theorem lambdaReplicaAnalytic_natCast {R : ℕ} (hR : 1 ≤ R) :
    S.lambdaReplicaAnalytic (R : ℂ) = (S.toQECSystem.aqecLambdaMatrix ^ R).trace := by
  rw [lambdaReplicaAnalytic_apply,
    S.replicaCore_natCast S.partitionZ (fun _ h ↦ S.prob_eq_zero_of_not_partitionZ_pos h) hR,
    ← S.trace_aqecLambdaMatrix_pow hR]

/-- For every integer `R ≥ 1`, `S.totalReplicaAnalytic (R : ℂ) = Tr((Λ + B) ^ R)` (SI Eq. S40). -/
theorem totalReplicaAnalytic_natCast {R : ℕ} (hR : 1 ≤ R) :
    S.totalReplicaAnalytic (R : ℂ) = (S.toQECSystem.aqecTotalMatrix ^ R).trace := by
  rw [totalReplicaAnalytic_apply,
    S.replicaCore_natCast S.syndromeProbZ (fun _ h ↦ S.prob_eq_zero_of_not_syndromeProbZ_pos h) hR,
    ← S.trace_aqecTotalMatrix_pow hR]

/-- Value `S.lambdaReplicaAnalytic 1 = 1`. -/
theorem lambdaReplicaAnalytic_one : S.lambdaReplicaAnalytic 1 = 1 := by
  have h1 := S.lambdaReplicaAnalytic_natCast (R := 1) le_rfl
  simpa [pow_one, S.toQECSystem.isDensityMatrix_aqecLambdaMatrix.trace] using h1

/-- Value `S.totalReplicaAnalytic 1 = 1`. -/
theorem totalReplicaAnalytic_one : S.totalReplicaAnalytic 1 = 1 := by
  have h1 := S.totalReplicaAnalytic_natCast (R := 1) le_rfl
  simpa [pow_one, S.toQECSystem.isDensityMatrix_aqecTotalMatrix.trace] using h1

private lemma replicaCore_ofReal (q : PhaseSpace d n → ℝ)
    (hq_zero : ∀ η, ¬ 0 < q η → S.prob η = 0) (R : ℝ) :
    Complex.exp (-((S.logicalQudits : ℂ) * ((R : ℂ) - 1) * (Real.log d : ℂ))) *
        ∑ η : PhaseSpace d n, (S.prob η : ℂ) *
          (if 0 < q η then Complex.exp (((R : ℂ) - 1) * (Real.log (q η) : ℂ)) else 0) =
      ((((d : ℝ) ^ ((S.logicalQudits : ℝ) * (R - 1)))⁻¹ *
        ∑ η : PhaseSpace d n, S.prob η * q η ^ (R - 1) : ℝ) : ℂ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Fact.out : d.Prime).pos
  have hR_sub : (R : ℂ) - 1 = ((R - 1 : ℝ) : ℂ) := by push_cast; rfl
  have hpre : Complex.exp (-((S.logicalQudits : ℂ) * ((R : ℂ) - 1) * (Real.log d : ℂ))) =
      ((((d : ℝ) ^ ((S.logicalQudits : ℝ) * (R - 1)))⁻¹ : ℝ) : ℂ) := by
    rw [hR_sub, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, Real.exp_neg, Real.rpow_def_of_pos hd_pos,
      mul_comm ((S.logicalQudits : ℝ) * (R - 1)) (Real.log d), Complex.ofReal_inv]
  rw [hpre, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  by_cases hq : 0 < q η
  · simp only [hq, ↓reduceIte]
    rw [hR_sub, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      Real.rpow_def_of_pos hq, mul_comm (R - 1) (Real.log (q η)), ← Complex.ofReal_mul]
  · simp only [hq, ↓reduceIte, hq_zero η hq, Complex.ofReal_zero, zero_mul]

/-- Real-argument evaluation of `S.lambdaReplicaAnalytic` for all `R : ℝ`. -/
theorem lambdaReplicaAnalytic_ofReal (R : ℝ) :
    S.lambdaReplicaAnalytic (R : ℂ) =
      ((((d : ℝ) ^ ((S.logicalQudits : ℝ) * (R - 1)))⁻¹ *
        ∑ η : PhaseSpace d n, S.prob η * S.partitionZ η ^ (R - 1) : ℝ) : ℂ) := by
  rw [lambdaReplicaAnalytic_apply]
  exact S.replicaCore_ofReal S.partitionZ (fun _ h ↦ S.prob_eq_zero_of_not_partitionZ_pos h) R

/-- Real-argument evaluation of `S.totalReplicaAnalytic` for all `R : ℝ`. -/
theorem totalReplicaAnalytic_ofReal (R : ℝ) :
    S.totalReplicaAnalytic (R : ℂ) =
      ((((d : ℝ) ^ ((S.logicalQudits : ℝ) * (R - 1)))⁻¹ *
        ∑ η : PhaseSpace d n, S.prob η * S.syndromeProbZ η ^ (R - 1) : ℝ) : ℂ) := by
  rw [totalReplicaAnalytic_apply]
  exact S.replicaCore_ofReal S.syndromeProbZ
    (fun _ h ↦ S.prob_eq_zero_of_not_syndromeProbZ_pos h) R

private lemma replicaSum_ofReal_pos {q : PhaseSpace d n → ℝ}
    (hq_prob : ∀ η, S.prob η ≤ q η) (R : ℝ) :
    0 < ∑ η : PhaseSpace d n, S.prob η * q η ^ (R - 1) := by
  have hex : ∃ η₀ : PhaseSpace d n, 0 < S.prob η₀ := by
    by_contra h
    push Not at h
    have hsum0 : ∑ η : PhaseSpace d n, S.prob η = 0 :=
      Finset.sum_eq_zero fun η _ ↦ le_antisymm (h η) (S.prob_nonneg η)
    linarith [S.sum_prob]
  obtain ⟨η₀, hη₀⟩ := hex
  have hq_pos : 0 < q η₀ := lt_of_lt_of_le hη₀ (hq_prob η₀)
  refine Finset.sum_pos' (fun η _ ↦ ?_) ⟨η₀, Finset.mem_univ _, ?_⟩
  · exact mul_nonneg (S.prob_nonneg η)
      (Real.rpow_nonneg ((S.prob_nonneg η).trans (hq_prob η)) _)
  · exact mul_pos hη₀ (Real.rpow_pos_of_pos hq_pos _)

private lemma replicaPrefactor_mul_sum_pos {q : PhaseSpace d n → ℝ}
    (hq_prob : ∀ η, S.prob η ≤ q η) (R : ℝ) :
    0 < ((d : ℝ) ^ ((S.logicalQudits : ℝ) * (R - 1)))⁻¹ *
      ∑ η : PhaseSpace d n, S.prob η * q η ^ (R - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Fact.out : d.Prime).pos
  exact mul_pos (inv_pos.mpr (Real.rpow_pos_of_pos hd_pos _)) (S.replicaSum_ofReal_pos hq_prob R)

/-- Strict positivity `0 < (S.lambdaReplicaAnalytic R).re` for every real `R : ℝ`. -/
theorem lambdaReplicaAnalytic_ofReal_re_pos (R : ℝ) :
    0 < (S.lambdaReplicaAnalytic (R : ℂ)).re := by
  rw [S.lambdaReplicaAnalytic_ofReal R, Complex.ofReal_re]
  exact S.replicaPrefactor_mul_sum_pos S.prob_le_partitionZ R

/-- Strict positivity `0 < (S.totalReplicaAnalytic R).re` for every real `R : ℝ`. -/
theorem totalReplicaAnalytic_ofReal_re_pos (R : ℝ) :
    0 < (S.totalReplicaAnalytic (R : ℂ)).re := by
  rw [S.totalReplicaAnalytic_ofReal R, Complex.ofReal_re]
  exact S.replicaPrefactor_mul_sum_pos
    (fun η ↦ (S.prob_le_partitionZ η).trans (S.partitionZ_le_syndromeProbZ η)) R

/-! ### Section 3: Carlson Analytic Continuation to `{z : ℂ | 1 ≤ z.re}` -/

/-- **Carlson continuation for `Λ^z`**: `spectralTracePow Λ z = S.lambdaReplicaAnalytic z` on
`{z : ℂ | 1 ≤ z.re}` (SI Eqs. S36, S41–S44). -/
theorem spectralTracePow_aqecLambdaMatrix_eq :
    ∀ z : ℂ, 1 ≤ z.re →
      spectralTracePow S.toQECSystem.aqecLambdaMatrix
        S.toQECSystem.isDensityMatrix_aqecLambdaMatrix.isHermitian z =
        S.lambdaReplicaAnalytic z := by
  have hlam := S.toQECSystem.isDensityMatrix_aqecLambdaMatrix
  refine Complex.eqOn_of_polyGrowth_halfPlane_of_eq_shift (x₀ := 1) (N₀ := 0)
    (differentiable_spectralTracePow _ hlam.isHermitian).continuous.continuousOn
    (differentiable_spectralTracePow _ hlam.isHermitian).differentiableOn
    ⟨1, 0, fun z hz ↦ by simpa using norm_spectralTracePow_le_one hlam hz⟩
    S.differentiable_lambdaReplicaAnalytic.continuous.continuousOn
    S.differentiable_lambdaReplicaAnalytic.differentiableOn
    ⟨1, 0, fun z hz ↦ by simpa using S.norm_lambdaReplicaAnalytic_le_one hz⟩ ?_
  intro k _
  have hcast : ((1 : ℝ) : ℂ) + (k : ℂ) = ((1 + k : ℕ) : ℂ) := by push_cast; rfl
  rw [hcast, spectralTracePow_natCast hlam (by omega), S.lambdaReplicaAnalytic_natCast (by omega)]

/-- **Carlson continuation for `(Λ + B)^z`**:
`spectralTracePow (Λ + B) z = S.totalReplicaAnalytic z` on `{z : ℂ | 1 ≤ z.re}` (SI Eq. S40). -/
theorem spectralTracePow_aqecTotalMatrix_eq :
    ∀ z : ℂ, 1 ≤ z.re →
      spectralTracePow S.toQECSystem.aqecTotalMatrix
        S.toQECSystem.isDensityMatrix_aqecTotalMatrix.isHermitian z =
        S.totalReplicaAnalytic z := by
  have htot := S.toQECSystem.isDensityMatrix_aqecTotalMatrix
  refine Complex.eqOn_of_polyGrowth_halfPlane_of_eq_shift (x₀ := 1) (N₀ := 0)
    (differentiable_spectralTracePow _ htot.isHermitian).continuous.continuousOn
    (differentiable_spectralTracePow _ htot.isHermitian).differentiableOn
    ⟨1, 0, fun z hz ↦ by simpa using norm_spectralTracePow_le_one htot hz⟩
    S.differentiable_totalReplicaAnalytic.continuous.continuousOn
    S.differentiable_totalReplicaAnalytic.differentiableOn
    ⟨1, 0, fun z hz ↦ by simpa using S.norm_totalReplicaAnalytic_le_one hz⟩ ?_
  intro k _
  have hcast : ((1 : ℝ) : ℂ) + (k : ℂ) = ((1 + k : ℕ) : ℂ) := by push_cast; rfl
  rw [hcast, spectralTracePow_natCast htot (by omega), S.totalReplicaAnalytic_natCast (by omega)]

/-- Real-line agreement of `spectralTracePow Λ` and `S.lambdaReplicaAnalytic` on `Set.Ici 1`. -/
theorem eqOn_Ici_spectralTracePow_aqecLambdaMatrix :
    Set.EqOn
      (fun R : ℝ ↦ spectralTracePow S.toQECSystem.aqecLambdaMatrix
        S.toQECSystem.isDensityMatrix_aqecLambdaMatrix.isHermitian (R : ℂ))
      (fun R : ℝ ↦ S.lambdaReplicaAnalytic (R : ℂ)) (Set.Ici 1) :=
  fun R hR ↦ S.spectralTracePow_aqecLambdaMatrix_eq (R : ℂ) (by simpa using hR)

/-- Real-line agreement of `spectralTracePow (Λ + B)` and `S.totalReplicaAnalytic` on
`Set.Ici 1`. -/
theorem eqOn_Ici_spectralTracePow_aqecTotalMatrix :
    Set.EqOn
      (fun R : ℝ ↦ spectralTracePow S.toQECSystem.aqecTotalMatrix
        S.toQECSystem.isDensityMatrix_aqecTotalMatrix.isHermitian (R : ℂ))
      (fun R : ℝ ↦ S.totalReplicaAnalytic (R : ℂ)) (Set.Ici 1) :=
  fun R hR ↦ S.spectralTracePow_aqecTotalMatrix_eq (R : ℂ) (by simpa using hR)

/-- Real replica trace continuation for `Tr(Λ^R)` when `1 ≤ R`. -/
theorem spectralTracePow_aqecLambdaMatrix_ofReal {R : ℝ} (hR : 1 ≤ R) :
    (spectralTracePow S.toQECSystem.aqecLambdaMatrix
      S.toQECSystem.isDensityMatrix_aqecLambdaMatrix.isHermitian (R : ℂ)).re =
      ((d : ℝ) ^ ((S.logicalQudits : ℝ) * (R - 1)))⁻¹ *
        ∑ η : PhaseSpace d n, S.prob η * S.partitionZ η ^ (R - 1) := by
  rw [S.spectralTracePow_aqecLambdaMatrix_eq (R : ℂ) (by simpa using hR),
    S.lambdaReplicaAnalytic_ofReal R, Complex.ofReal_re]

/-- Real replica trace continuation for `Tr((Λ + B)^R)` when `1 ≤ R`. -/
theorem spectralTracePow_aqecTotalMatrix_ofReal {R : ℝ} (hR : 1 ≤ R) :
    (spectralTracePow S.toQECSystem.aqecTotalMatrix
      S.toQECSystem.isDensityMatrix_aqecTotalMatrix.isHermitian (R : ℂ)).re =
      ((d : ℝ) ^ ((S.logicalQudits : ℝ) * (R - 1)))⁻¹ *
        ∑ η : PhaseSpace d n, S.prob η * S.syndromeProbZ η ^ (R - 1) := by
  rw [S.spectralTracePow_aqecTotalMatrix_eq (R : ℂ) (by simpa using hR),
    S.totalReplicaAnalytic_ofReal R, Complex.ofReal_re]

/-- Real Rényi AQEC relative entropy continuation identity for `1 < R` (SI Eq. S34, S41–S44). -/
theorem renyi_aqecRelativeEntropy_eq_log_div_of_one_lt {R : ℝ} (hR : 1 < R) :
    (1 - R)⁻¹ * Real.log (spectralTracePow S.toQECSystem.aqecLambdaMatrix
        S.toQECSystem.isDensityMatrix_aqecLambdaMatrix.isHermitian (R : ℂ)).re -
      (1 - R)⁻¹ * Real.log (spectralTracePow S.toQECSystem.aqecTotalMatrix
        S.toQECSystem.isDensityMatrix_aqecTotalMatrix.isHermitian (R : ℂ)).re =
      (R - 1)⁻¹ * Real.log
        ((∑ η : PhaseSpace d n, S.prob η * S.syndromeProbZ η ^ (R - 1)) /
          (∑ η : PhaseSpace d n, S.prob η * S.partitionZ η ^ (R - 1))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Fact.out : d.Prime).pos
  have hc_pos : 0 < ((d : ℝ) ^ ((S.logicalQudits : ℝ) * (R - 1)))⁻¹ :=
    inv_pos.mpr (Real.rpow_pos_of_pos hd_pos _)
  have hlam_sum_pos : 0 < ∑ η : PhaseSpace d n, S.prob η * S.partitionZ η ^ (R - 1) :=
    S.replicaSum_ofReal_pos S.prob_le_partitionZ R
  have htot_sum_pos : 0 < ∑ η : PhaseSpace d n, S.prob η * S.syndromeProbZ η ^ (R - 1) :=
    S.replicaSum_ofReal_pos
      (fun η ↦ (S.prob_le_partitionZ η).trans (S.partitionZ_le_syndromeProbZ η)) R
  have hdiv :
      (((d : ℝ) ^ ((S.logicalQudits : ℝ) * (R - 1)))⁻¹ *
          ∑ η : PhaseSpace d n, S.prob η * S.syndromeProbZ η ^ (R - 1)) /
        (((d : ℝ) ^ ((S.logicalQudits : ℝ) * (R - 1)))⁻¹ *
          ∑ η : PhaseSpace d n, S.prob η * S.partitionZ η ^ (R - 1)) =
        (∑ η : PhaseSpace d n, S.prob η * S.syndromeProbZ η ^ (R - 1)) /
          (∑ η : PhaseSpace d n, S.prob η * S.partitionZ η ^ (R - 1)) := by
    field_simp [hc_pos.ne']
  rw [S.spectralTracePow_aqecLambdaMatrix_ofReal hR.le,
    S.spectralTracePow_aqecTotalMatrix_ofReal hR.le,
    ← mul_sub, show (1 - R) = -(R - 1) by ring, inv_neg, neg_mul, ← mul_neg, neg_sub,
    ← Real.log_div (mul_pos hc_pos htot_sum_pos).ne' (mul_pos hc_pos hlam_sum_pos).ne', hdiv]

/-! ### Section 4: Derivative Extraction at `R = 1` and SI Eq. (S45) -/

private lemma hasDerivAt_replicaCore_one (q : PhaseSpace d n → ℝ)
    (hq_zero : ∀ η, ¬ 0 < q η → S.prob η = 0) :
    HasDerivAt
      (fun z : ℂ ↦
        Complex.exp (-((S.logicalQudits : ℂ) * (z - 1) * (Real.log d : ℂ))) *
          ∑ η : PhaseSpace d n, (S.prob η : ℂ) *
            if 0 < q η then Complex.exp ((z - 1) * (Real.log (q η) : ℂ)) else 0)
      (-((S.logicalQudits : ℝ) * Real.log d : ℂ) +
        ∑ η : PhaseSpace d n, (S.prob η * Real.log (q η) : ℂ)) 1 := by
  let a : ℂ → ℂ := fun z ↦ Complex.exp (-((S.logicalQudits : ℂ) * (z - 1) * (Real.log d : ℂ)))
  let b : ℂ → ℂ := fun z ↦ ∑ η : PhaseSpace d n, (S.prob η : ℂ) *
    if 0 < q η then Complex.exp ((z - 1) * (Real.log (q η) : ℂ)) else 0
  have ha1 : a 1 = 1 := by simp [a]
  have hb1 : b 1 = 1 := by
    have hsum : ∑ η : PhaseSpace d n, (S.prob η : ℂ) *
        (if 0 < q η then (1 : ℂ) else 0) = ∑ η : PhaseSpace d n, (S.prob η : ℂ) := by
      refine Finset.sum_congr rfl fun η _ ↦ ?_
      by_cases hq : 0 < q η
      · simp [hq]
      · simp [hq, hq_zero η hq]
    simp only [b, sub_self, zero_mul, Complex.exp_zero, hsum, ← Complex.ofReal_sum, S.sum_prob,
      Complex.ofReal_one]
  have ha' : HasDerivAt a (-((S.logicalQudits : ℝ) * Real.log d : ℂ)) 1 := by
    have harg : HasDerivAt (fun z : ℂ ↦ -((S.logicalQudits : ℂ) * (z - 1) * (Real.log d : ℂ)))
        (-((S.logicalQudits : ℂ) * (Real.log d : ℂ))) 1 := by
      have hid : HasDerivAt (fun z : ℂ ↦ (S.logicalQudits : ℂ) * (z - 1))
          (S.logicalQudits : ℂ) 1 := by
        simpa using ((hasDerivAt_id (1 : ℂ)).sub_const 1).const_mul (S.logicalQudits : ℂ)
      have hneg := (hid.mul_const (Real.log d : ℂ)).neg
      exact hneg
    have hexp :=
      (Complex.hasDerivAt_exp (-((S.logicalQudits : ℂ) * (1 - 1) * (Real.log d : ℂ)))).comp
        1 harg
    have hval : Complex.exp (-((S.logicalQudits : ℂ) * (1 - 1) * (Real.log d : ℂ))) *
        (-((S.logicalQudits : ℂ) * (Real.log d : ℂ))) =
        -((S.logicalQudits : ℝ) * Real.log d : ℂ) := by
      simp
    rwa [hval] at hexp
  have hb' : HasDerivAt b (∑ η : PhaseSpace d n, (S.prob η * Real.log (q η) : ℂ)) 1 := by
    refine HasDerivAt.fun_sum fun η _ ↦ ?_
    by_cases hq : 0 < q η
    · simp only [hq, ↓reduceIte]
      have harg : HasDerivAt (fun z : ℂ ↦ (z - 1) * (Real.log (q η) : ℂ))
          (Real.log (q η) : ℂ) 1 := by
        simpa using ((hasDerivAt_id (1 : ℂ)).sub_const 1).mul_const (Real.log (q η) : ℂ)
      have hexp := (Complex.hasDerivAt_exp ((1 - 1) * (Real.log (q η) : ℂ))).comp 1 harg
      have hconst := hexp.const_mul (S.prob η : ℂ)
      have hval : (S.prob η : ℂ) * (Complex.exp ((1 - 1) * (Real.log (q η) : ℂ)) *
          (Real.log (q η) : ℂ)) = (S.prob η * Real.log (q η) : ℂ) := by
        simp
      rwa [hval] at hconst
    · simp only [hq, ↓reduceIte, mul_zero, hq_zero η hq, zero_mul, Complex.ofReal_zero]
      exact hasDerivAt_const (1 : ℂ) (0 : ℂ)
  have hmul := ha'.mul hb'
  rw [hb1, mul_one, ha1, one_mul] at hmul
  exact hmul

/-- Complex derivative of `S.lambdaReplicaAnalytic` at `z = 1`. -/
theorem hasDerivAt_lambdaReplicaAnalytic_one :
    HasDerivAt S.lambdaReplicaAnalytic
      (-((S.logicalQudits : ℝ) * Real.log d : ℂ) +
        ∑ η : PhaseSpace d n, (S.prob η * Real.log (S.partitionZ η) : ℂ)) 1 := by
  rw [lambdaReplicaAnalytic_def]
  exact S.hasDerivAt_replicaCore_one S.partitionZ
    (fun _ h ↦ S.prob_eq_zero_of_not_partitionZ_pos h)

/-- Complex derivative of `S.totalReplicaAnalytic` at `z = 1`. -/
theorem hasDerivAt_totalReplicaAnalytic_one :
    HasDerivAt S.totalReplicaAnalytic
      (-((S.logicalQudits : ℝ) * Real.log d : ℂ) +
        ∑ η : PhaseSpace d n, (S.prob η * Real.log (S.syndromeProbZ η) : ℂ)) 1 := by
  rw [totalReplicaAnalytic_def]
  exact S.hasDerivAt_replicaCore_one S.syndromeProbZ
    (fun _ h ↦ S.prob_eq_zero_of_not_syndromeProbZ_pos h)

private lemma deriv_eq_of_eqOn_Ici {f g : ℂ → ℂ} {df dg : ℂ}
    (hf : HasDerivAt f df 1) (hg : HasDerivAt g dg 1)
    (heq : Set.EqOn (fun t : ℝ ↦ f (t : ℂ)) (fun t : ℝ ↦ g (t : ℂ)) (Set.Ici 1)) :
    df = dg := by
  have hfR : HasDerivWithinAt (fun t : ℝ ↦ f (t : ℂ)) df (Set.Ici 1) 1 :=
    hf.comp_ofReal.hasDerivWithinAt
  have hgR : HasDerivWithinAt (fun t : ℝ ↦ f (t : ℂ)) dg (Set.Ici 1) 1 :=
    (hg.comp_ofReal.hasDerivWithinAt).congr (fun t ht ↦ heq ht) (heq le_rfl)
  exact (uniqueDiffWithinAt_Ici (1 : ℝ)).eq_deriv (Set.Ici 1) hfR hgR

/-- Von Neumann entropy of `Λ` computed by Carlson analytic continuation and `R = 1`
differentiation: `S(Λ) = k log d - ∑ η, Pr(η) log Z(η)`. -/
theorem vonNeumannEntropy_aqecLambdaMatrix_eq :
    S.toQECSystem.aqecLambdaMatrix.vonNeumannEntropy =
      (S.logicalQudits : ℝ) * Real.log d -
        ∑ η : PhaseSpace d n, S.prob η * Real.log (S.partitionZ η) := by
  have hdeq := deriv_eq_of_eqOn_Ici
    (hasDerivAt_spectralTracePow_one S.toQECSystem.isDensityMatrix_aqecLambdaMatrix)
    S.hasDerivAt_lambdaReplicaAnalytic_one
    S.eqOn_Ici_spectralTracePow_aqecLambdaMatrix
  have hre := congrArg Complex.re hdeq
  simp only [Complex.neg_re, Complex.add_re, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  linarith

/-- Von Neumann entropy of `Λ + B` computed by Carlson analytic continuation and `R = 1`
differentiation: `S(Λ + B) = k log d - ∑ η, Pr(η) log Z⊥(η)`. -/
theorem vonNeumannEntropy_aqecTotalMatrix_eq :
    S.toQECSystem.aqecTotalMatrix.vonNeumannEntropy =
      (S.logicalQudits : ℝ) * Real.log d -
        ∑ η : PhaseSpace d n, S.prob η * Real.log (S.syndromeProbZ η) := by
  have hdeq := deriv_eq_of_eqOn_Ici
    (hasDerivAt_spectralTracePow_one S.toQECSystem.isDensityMatrix_aqecTotalMatrix)
    S.hasDerivAt_totalReplicaAnalytic_one
    S.eqOn_Ici_spectralTracePow_aqecTotalMatrix
  have hre := congrArg Complex.re hdeq
  simp only [Complex.neg_re, Complex.add_re, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
  linarith

/-- Separated-logarithm form of SI Eq. (S45):
`S(Λ + B ‖ Λ) = ∑ η, Pr(η) * (log Z⊥(η) - log Z(η))`. -/
theorem aqecRelativeEntropy_eq_sum_prob_mul_log_sub :
    S.toQECSystem.aqecRelativeEntropy =
      ∑ η : PhaseSpace d n,
        S.prob η * (Real.log (S.syndromeProbZ η) - Real.log (S.partitionZ η)) := by
  rw [QECSystem.aqecRelativeEntropy_eq_vonNeumannEntropy_sub,
    S.vonNeumannEntropy_aqecLambdaMatrix_eq, S.vonNeumannEntropy_aqecTotalMatrix_eq,
    sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  ring

/-- **SI Eq. (S45)**: AQEC relative entropy of a prime-qudit stabilizer code under stochastic Weyl
noise equals `∑ η, Pr(η) * log (Z⊥(η) / Z(η))`. -/
theorem aqecRelativeEntropy_eq_sum_prob_mul_log_div :
    S.toQECSystem.aqecRelativeEntropy =
      ∑ η : PhaseSpace d n, S.prob η * Real.log (S.syndromeProbZ η / S.partitionZ η) := by
  rw [S.aqecRelativeEntropy_eq_sum_prob_mul_log_sub]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  by_cases hp : S.prob η = 0
  · simp [hp]
  · have hp_pos : 0 < S.prob η := lt_of_le_of_ne (S.prob_nonneg η) (Ne.symm hp)
    have hZ_pos : 0 < S.partitionZ η := lt_of_lt_of_le hp_pos (S.prob_le_partitionZ η)
    have hZp_pos : 0 < S.syndromeProbZ η :=
      lt_of_lt_of_le hZ_pos (S.partitionZ_le_syndromeProbZ η)
    rw [Real.log_div hZp_pos.ne' hZ_pos.ne']

/-- Right-hand replica limit `R → 1⁺` extracting `S(Λ + B ‖ Λ)` from the analytic continuations
`S.totalReplicaAnalytic` and `S.lambdaReplicaAnalytic` (Main Text Eq. 14, SI Eqs. S34–S35, S45). -/
theorem aqecRelativeEntropy_eq_renyi_limit :
    Filter.Tendsto
      (fun R : ℝ ↦
        (R - 1)⁻¹ *
          (Real.log (S.totalReplicaAnalytic (R : ℂ)).re -
            Real.log (S.lambdaReplicaAnalytic (R : ℂ)).re))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds S.toQECSystem.aqecRelativeEntropy) := by
  have hre_tot : HasDerivAt (fun R : ℝ ↦ (S.totalReplicaAnalytic (R : ℂ)).re)
      (-S.toQECSystem.aqecTotalMatrix.vonNeumannEntropy) 1 := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 1
      S.hasDerivAt_totalReplicaAnalytic_one.comp_ofReal
    have hd_val : Complex.reCLM
        (-((S.logicalQudits : ℝ) * Real.log d : ℂ) +
          ∑ η : PhaseSpace d n, (S.prob η * Real.log (S.syndromeProbZ η) : ℂ)) =
        -S.toQECSystem.aqecTotalMatrix.vonNeumannEntropy := by
      rw [S.vonNeumannEntropy_aqecTotalMatrix_eq]
      change (-((S.logicalQudits : ℝ) * Real.log d : ℂ) +
          ∑ η : PhaseSpace d n, (S.prob η * Real.log (S.syndromeProbZ η) : ℂ)).re = _
      simp only [Complex.neg_re, Complex.add_re, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    rwa [hd_val] at h
  have hre_lam : HasDerivAt (fun R : ℝ ↦ (S.lambdaReplicaAnalytic (R : ℂ)).re)
      (-S.toQECSystem.aqecLambdaMatrix.vonNeumannEntropy) 1 := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt 1
      S.hasDerivAt_lambdaReplicaAnalytic_one.comp_ofReal
    have hd_val : Complex.reCLM
        (-((S.logicalQudits : ℝ) * Real.log d : ℂ) +
          ∑ η : PhaseSpace d n, (S.prob η * Real.log (S.partitionZ η) : ℂ)) =
        -S.toQECSystem.aqecLambdaMatrix.vonNeumannEntropy := by
      rw [S.vonNeumannEntropy_aqecLambdaMatrix_eq]
      change (-((S.logicalQudits : ℝ) * Real.log d : ℂ) +
          ∑ η : PhaseSpace d n, (S.prob η * Real.log (S.partitionZ η) : ℂ)).re = _
      simp only [Complex.neg_re, Complex.add_re, Complex.re_sum, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    rwa [hd_val] at h
  have htot1 : (S.totalReplicaAnalytic ((1 : ℝ) : ℂ)).re = 1 := by
    rw [Complex.ofReal_one, S.totalReplicaAnalytic_one, Complex.one_re]
  have hlam1 : (S.lambdaReplicaAnalytic ((1 : ℝ) : ℂ)).re = 1 := by
    rw [Complex.ofReal_one, S.lambdaReplicaAnalytic_one, Complex.one_re]
  have hlog_tot : HasDerivAt (fun R : ℝ ↦ Real.log (S.totalReplicaAnalytic (R : ℂ)).re)
      (-S.toQECSystem.aqecTotalMatrix.vonNeumannEntropy) 1 := by
    have h := (Real.hasDerivAt_log (by rw [htot1]; exact one_ne_zero)).comp 1 hre_tot
    simpa only [Function.comp_def, htot1, inv_one, one_mul] using h
  have hlog_lam : HasDerivAt (fun R : ℝ ↦ Real.log (S.lambdaReplicaAnalytic (R : ℂ)).re)
      (-S.toQECSystem.aqecLambdaMatrix.vonNeumannEntropy) 1 := by
    have h := (Real.hasDerivAt_log (by rw [hlam1]; exact one_ne_zero)).comp 1 hre_lam
    simpa only [Function.comp_def, hlam1, inv_one, one_mul] using h
  let φ : ℝ → ℝ := fun R ↦
    Real.log (S.totalReplicaAnalytic (R : ℂ)).re - Real.log (S.lambdaReplicaAnalytic (R : ℂ)).re
  have hφ : HasDerivAt φ S.toQECSystem.aqecRelativeEntropy 1 := by
    have hsub := hlog_tot.sub hlog_lam
    rwa [show -S.toQECSystem.aqecTotalMatrix.vonNeumannEntropy -
        -S.toQECSystem.aqecLambdaMatrix.vonNeumannEntropy =
        S.toQECSystem.aqecRelativeEntropy by
      rw [QECSystem.aqecRelativeEntropy_eq_vonNeumannEntropy_sub]; ring] at hsub
  have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp hφ).2
  refine hlim.congr fun R ↦ ?_
  simp only [φ, slope, htot1, hlam1, Real.log_one, sub_zero, vsub_eq_sub, smul_eq_mul]

/-- Signed Rényi difference form `lim_{R → 1⁺} (S^{(R)}(Λ) - S^{(R)}(Λ + B)) = S(Λ + B ‖ Λ)`
(SI Eqs. S34–S35). -/
theorem aqecRelativeEntropy_eq_renyi_limit_sub :
    Filter.Tendsto
      (fun R : ℝ ↦
        (1 - R)⁻¹ *
          (Real.log (S.lambdaReplicaAnalytic (R : ℂ)).re -
            Real.log (S.totalReplicaAnalytic (R : ℂ)).re))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds S.toQECSystem.aqecRelativeEntropy) := by
  refine S.aqecRelativeEntropy_eq_renyi_limit.congr fun R ↦ ?_
  rw [show (1 - R) = -(R - 1) by ring, inv_neg, neg_mul, ← mul_neg, neg_sub]

/-- Spectral Rényi replica limit `R → 1⁺` expressed directly via `spectralTracePow` on `1 < R`. -/
theorem aqecRelativeEntropy_eq_spectralTracePow_renyi_limit :
    Filter.Tendsto
      (fun R : ℝ ↦
        (R - 1)⁻¹ *
          (Real.log (spectralTracePow S.toQECSystem.aqecTotalMatrix
              S.toQECSystem.isDensityMatrix_aqecTotalMatrix.isHermitian (R : ℂ)).re -
            Real.log (spectralTracePow S.toQECSystem.aqecLambdaMatrix
              S.toQECSystem.isDensityMatrix_aqecLambdaMatrix.isHermitian (R : ℂ)).re))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds S.toQECSystem.aqecRelativeEntropy) := by
  refine S.aqecRelativeEntropy_eq_renyi_limit.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with R hR
  have hR1 : (1 : ℝ) ≤ (R : ℂ).re := by simpa using le_of_lt hR
  rw [S.spectralTracePow_aqecTotalMatrix_eq (R : ℂ) hR1,
    S.spectralTracePow_aqecLambdaMatrix_eq (R : ℂ) hR1]

end

end StabilizerQECSystem

end Papers.arxiv_2312_16991
