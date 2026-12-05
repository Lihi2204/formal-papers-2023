module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaerdan Shataer, Amos S. Lawless, Nancy K.
   Nichols, "The Conditioning of Hybrid Variational Data Assimilation", arXiv:2306.11869,
   https://arxiv.org/abs/2306.11869. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11869.UnpreconditionedBounds
public import Papers.arxiv_2306_11869.PreconditionedBounds
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import PaperLib.Statistics.SampleCovariance.Basic
public import TauCeti.Analysis.Matrix.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Experimental Covariance Matrices, Observation Operators, and Instantiation

Concrete background error covariance matrices, ensemble sample covariance matrices, isotropic
observation error covariances, and four observation operators from Section 4.1 of Shaerdan
Shataer, Amos S. Lawless,
and Nancy K. Nichols, *"The Conditioning of Hybrid Variational Data Assimilation"*
(`arXiv:2306.11869v1`), together with a non-degenerate joint intended-domain instantiation of the
main unpreconditioned and preconditioned conditioning theorems.

## Main declarations

* `chordAngle`, `circlePoint`, `soarCorrelation`, `soarPaperCorrelation`, `soarBackgroundCov`,
  `soarEnsemblePriorCov`: Second-Order Auto-Regressive (SOAR) correlation and covariance matrices
  on a uniform circular grid (`\label{soar}`, `\label{B_{1}}`), identified with
  `RadialBasis.maternC2Kernel` at `circlePoint` nodes and proved symmetric positive definite
  (`PosDef`) for `0 < r, 0 < L` via `RadialBasis.isStrictlyPosDefKernel_maternC2Kernel`.
* `ensembleAnomalyMatrix`, `ensembleAnomalyMatrix_mul_transpose`,
  `ensembleAnomalyMatrix_mulVec_one`, `besselSampleCov_rank_lt`,
  `besselSampleCov_minEigenvalue_eq_zero`, `hybridCov_at_one_not_posDef`: normalized ensemble
  anomaly matrix `X_f` (`X_f X_fᵀ = ProbabilityTheory.besselSampleCov X` using
  `TauCeti.finiteMean`) with `rank(P_f) < n`, `λₙ(P_f) = 0`, and non-SPD limit at `β = 1`
  whenever `1 ≤ m ≤ n`.
* `isotropicObsCov`, `isotropicObsCov_posDef`, `isotropicObsCov_inv`: isotropic observation error
  covariance `R = σ_{R₀}² I_p`.
* `obsOpFirst`, `obsOpStrided`, `obsOpInjective`, `obsOpFivePoint`: the four observation
  operators `H^{(1)}, H^{(2)}, H^{(4)}, H^{(3)}`, showing that
  `H^{(1)}, H^{(2)}, H^{(4)}` satisfy `IsRowSelectionOp` (and Corollary 1) while `H^{(3)}` does
  not satisfy `IsRowSelectionOp` (`5 ≤ n`) and satisfies `λ₁(H^{(3)ᵀ} R⁻¹ H^{(3)}) ≤ (σ_{R₀}²)⁻¹`.
* `exampleEnsemble`, `exampleB₀`, `joint_intended_domain_instantiation`: concrete non-degenerate
  Hybrid 3D/4D-Var instantiation (`n = 4, p = 2, m = 2, β = 1/2`) using SOAR `B₀`,
  `ProbabilityTheory.besselSampleCov`, and `CFC.sqrt`, simultaneously verifying all hypotheses
  and bounds of Theorems 4, 5, and 6 and Corollary 1.

## Source correspondence

* Section 4.1, Eq. `(\ref{soar})`: `chordAngle`, `circlePoint`, `soarCorrelation`,
  `soarPaperCorrelation`, `soarCorrelation_eq_maternC2Kernel`, `soarCorrelation_posDef`,
  `soarCorrelation_posSemidef`, `soarBackgroundCov`, `soarBackgroundCov_posDef`.
* Eq. `(\ref{B_{1}})`: `soarEnsemblePriorCov`, `soarEnsemblePriorCov_posDef`,
  `ensembleAnomalyMatrix`, `ensembleAnomalyMatrix_mul_transpose`,
  `ensembleAnomalyMatrix_mulVec_one`, `besselSampleCov_rank_lt`,
  `besselSampleCov_minEigenvalue_eq_zero`, `hybridCov_at_one_not_posDef`.
* Eq. `(\ref{R matrix})`: `isotropicObsCov`, `isotropicObsCov_posDef`, `isotropicObsCov_inv`.
* Eq. `(\ref{H choice})`: `obsOpFirst` (`H^{(1)}`), `obsOpStrided` (`H^{(2)}`),
  `obsOpFivePoint` (`H^{(3)}`), `obsOpInjective` (`H^{(4)}`), `obsOpFivePoint_not_isRowSelectionOp`,
  `obsOpFivePoint_maxEigenvalue_le`, and `unpreconditioned_3dvar_obsOpFirst_cond_bounds`.

## Formalization notes

In Eq. `(\ref{soar})` of `arXiv:2306.11869v1`, the exponential factor in the SOAR correlation
formula is printed as `\exp[1 + 2 r L⁻¹ \sin(\theta_{i,j}/2)]` rather than
`\exp[-2 r L⁻¹ \sin(\theta_{i,j}/2)]`, giving diagonal entries equal to `e` instead of `1`.
`soarCorrelation` formalizes the standard unit-diagonal SOAR correlation via
`RadialBasis.maternC2Profile` (matching `RadialBasis.maternC2Kernel` on the circle of radius `r`),
while `soarPaperCorrelation` preserves the literal printed expression for completeness.
-/

public section

namespace Papers.arxiv_2306_11869

open Matrix
open scoped MatrixOrder

section SoarCovariance

/-- Angular separation `θ_{i,j} = 2π |i - j| / n` between grid points `i, j ∈ Fin n` on a uniform
circular discretization. -/
noncomputable def chordAngle (n : ℕ) (i j : Fin n) : ℝ :=
  2 * Real.pi * ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) / (n : ℝ))

/-- Zero angular separation on the diagonal: `θ_{i,i} = 0`. -/
@[simp]
theorem chordAngle_self (n : ℕ) (i : Fin n) : chordAngle n i i = 0 := by
  simp [chordAngle]

/-- Symmetry of angular separation: `θ_{i,j} = θ_{j,i}`. -/
theorem chordAngle_comm (n : ℕ) (i j : Fin n) : chordAngle n i j = chordAngle n j i := by
  simp only [chordAngle]
  congr 3
  rw [← Int.natAbs_neg, neg_sub]

/-- Uniform circular grid point `(r cos(2π i / n), r sin(2π i / n))` on `∂B²(0, r)`
(`EuclideanSpace ℝ (Fin 2)`). -/
noncomputable def circlePoint (n : ℕ) (r : ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * Real.cos (2 * Real.pi * (i : ℝ) / n), r * Real.sin (2 * Real.pi * (i : ℝ) / n)]

@[simp]
private lemma circlePoint_zero (n : ℕ) (r : ℝ) (i : Fin n) :
    circlePoint n r i 0 = r * Real.cos (2 * Real.pi * (i : ℝ) / n) := rfl

@[simp]
private lemma circlePoint_one (n : ℕ) (r : ℝ) (i : Fin n) :
    circlePoint n r i 1 = r * Real.sin (2 * Real.pi * (i : ℝ) / n) := rfl

private lemma chordAngle_half_bounds {n : ℕ} (i j : Fin n) :
    0 ≤ chordAngle n i j / 2 ∧ chordAngle n i j / 2 < Real.pi := by
  have hn : 0 < n := Nat.pos_of_ne_zero (Fin.pos i).ne'
  have habs : Int.natAbs ((i : ℤ) - (j : ℤ)) < n := by
    have hi : i.1 < n := i.2
    have hj : j.1 < n := j.2
    omega
  have hrat_nn : 0 ≤ (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) / (n : ℝ) := by positivity
  have hrat_lt : (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) / (n : ℝ) < 1 := by
    rw [div_lt_one (by exact_mod_cast hn)]
    exact_mod_cast habs
  have hhalf : chordAngle n i j / 2 =
      Real.pi * ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) / (n : ℝ)) := by
    simp only [chordAngle]; ring
  rw [hhalf]
  exact ⟨mul_nonneg Real.pi_pos.le hrat_nn, by nlinarith [Real.pi_pos]⟩

private lemma norm_circlePoint_sub {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (i j : Fin n) :
    ‖circlePoint n r i - circlePoint n r j‖ = 2 * r * Real.sin (chordAngle n i j / 2) := by
  let a : ℝ := 2 * Real.pi * (i : ℝ) / n
  let b : ℝ := 2 * Real.pi * (j : ℝ) / n
  have hsq : ‖circlePoint n r i - circlePoint n r j‖ ^ 2 =
      (2 * r * Real.sin (chordAngle n i j / 2)) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.sub_apply, circlePoint_zero, circlePoint_one]
    change (r * Real.cos a - r * Real.cos b) ^ 2 + (r * Real.sin a - r * Real.sin b) ^ 2 =
      (2 * r * Real.sin (chordAngle n i j / 2)) ^ 2
    have htrig : (r * Real.cos a - r * Real.cos b) ^ 2 + (r * Real.sin a - r * Real.sin b) ^ 2 =
        r ^ 2 * ((Real.cos a ^ 2 + Real.sin a ^ 2) + (Real.cos b ^ 2 + Real.sin b ^ 2) -
          2 * (Real.cos a * Real.cos b + Real.sin a * Real.sin b)) := by ring
    rw [htrig, Real.cos_sq_add_sin_sq, Real.cos_sq_add_sin_sq, ← Real.cos_sub]
    have hcos : Real.cos (a - b) = 1 - 2 * Real.sin ((a - b) / 2) ^ 2 := by
      have h := Real.cos_two_mul ((a - b) / 2)
      rw [show 2 * ((a - b) / 2) = a - b by ring, Real.cos_sq'] at h
      linarith
    have hsin_sq : Real.sin ((a - b) / 2) ^ 2 = Real.sin (chordAngle n i j / 2) ^ 2 := by
      have habs : |(a - b) / 2| = chordAngle n i j / 2 := by
        have hn0 : (n : ℝ) ≠ 0 := by
          exact_mod_cast (Nat.pos_of_ne_zero (Fin.pos i).ne').ne'
        have hdiff : (a - b) / 2 = Real.pi * (((i : ℝ) - (j : ℝ)) / n) := by
          simp only [a, b]; field_simp [hn0]
        have hcast : |(i : ℝ) - (j : ℝ)| = (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) := by
          rcases le_total i.1 j.1 with h | h
          · have hZ : Int.natAbs ((i : ℤ) - (j : ℤ)) = j.1 - i.1 := by omega
            have hR : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast h
            rw [hZ, abs_of_nonpos (sub_nonpos.mpr hR), Nat.cast_sub h]
            ring
          · have hZ : Int.natAbs ((i : ℤ) - (j : ℤ)) = i.1 - j.1 := by omega
            have hR : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast h
            rw [hZ, abs_of_nonneg (sub_nonneg.mpr hR), Nat.cast_sub h]
        rw [hdiff, abs_mul, abs_div, abs_of_pos Real.pi_pos,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), hcast, chordAngle]
        ring
      rw [← habs]
      rcases le_total 0 ((a - b) / 2) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, Real.sin_neg, neg_sq]
    rw [hcos, hsin_sq]
    ring
  have hbounds := chordAngle_half_bounds i j
  have hsin_nn : 0 ≤ Real.sin (chordAngle n i j / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi hbounds.1 hbounds.2.le
  have hrhs_nn : 0 ≤ 2 * r * Real.sin (chordAngle n i j / 2) := by positivity
  exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nn).mp hsq

/-- Standard Second-Order Auto-Regressive (SOAR) correlation matrix on `Fin n` with radius `r` and
correlation length scale `L`, expressed via `RadialBasis.maternC2Profile`:
`D_L(i, j) = (1 + 2 r L⁻¹ sin(θ_{i,j}/2)) exp(-2 r L⁻¹ sin(θ_{i,j}/2))`. -/
@[expose] noncomputable def soarCorrelation (n : ℕ) (r L : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ RadialBasis.maternC2Profile L⁻¹ (2 * r * Real.sin (chordAngle n i j / 2))

/-- Unfolding lemma for `soarCorrelation`. -/
theorem soarCorrelation_def (n : ℕ) (r L : ℝ) :
    soarCorrelation n r L = Matrix.of fun i j ↦
      RadialBasis.maternC2Profile L⁻¹ (2 * r * Real.sin (chordAngle n i j / 2)) := rfl

/-- The SOAR correlation formula as literally printed in Eq. `(\ref{soar})` of `arXiv:2306.11869v1`:
`D_L^{paper}(i, j) = (1 + 2 r L⁻¹ sin(θ_{i,j}/2)) exp(1 + 2 r L⁻¹ sin(θ_{i,j}/2))`. -/
noncomputable def soarPaperCorrelation (n : ℕ) (r L : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (1 + 2 * r * L⁻¹ * Real.sin (chordAngle n i j / 2)) *
      Real.exp (1 + 2 * r * L⁻¹ * Real.sin (chordAngle n i j / 2))

/-- The standard SOAR correlation matrix is real symmetric (`IsHermitian`). -/
theorem soarCorrelation_isHermitian (n : ℕ) (r L : ℝ) : (soarCorrelation n r L).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp only [Matrix.transpose_apply, soarCorrelation, Matrix.of_apply, chordAngle_comm n j i]

/-- Every diagonal entry of the standard SOAR correlation matrix equals `1`. -/
@[simp]
theorem soarCorrelation_diag (n : ℕ) (r L : ℝ) (i : Fin n) : soarCorrelation n r L i i = 1 := by
  simp [soarCorrelation]

/-- The printed SOAR correlation matrix in Eq. `(\ref{soar})` is real symmetric (`IsHermitian`). -/
theorem soarPaperCorrelation_isHermitian (n : ℕ) (r L : ℝ) :
    (soarPaperCorrelation n r L).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm]
  ext i j
  simp only [Matrix.transpose_apply, soarPaperCorrelation, Matrix.of_apply, chordAngle_comm n j i]

/-- Every diagonal entry of `soarPaperCorrelation` equals `Real.exp 1`. -/
@[simp]
theorem soarPaperCorrelation_diag (n : ℕ) (r L : ℝ) (i : Fin n) :
    soarPaperCorrelation n r L i i = Real.exp 1 := by
  simp [soarPaperCorrelation]

/-- For `0 ≤ r`, the SOAR correlation matrix coincides entrywise with the Matérn-$C^2$ kernel
`RadialBasis.maternC2Kernel L⁻¹` evaluated at the uniform circular grid points
`circlePoint n r`. -/
theorem soarCorrelation_eq_maternC2Kernel {n : ℕ} {r : ℝ} (hr : 0 ≤ r) (L : ℝ) (i j : Fin n) :
    soarCorrelation n r L i j =
      RadialBasis.maternC2Kernel L⁻¹ (circlePoint n r i) (circlePoint n r j) := by
  rw [soarCorrelation, Matrix.of_apply, RadialBasis.maternC2Kernel_def,
    norm_circlePoint_sub hr i j]

/-- For `0 < r`, the uniform circular grid map `circlePoint n r : Fin n → EuclideanSpace ℝ (Fin 2)`
is injective. -/
theorem circlePoint_injective {n : ℕ} {r : ℝ} (hr : 0 < r) :
    Function.Injective (circlePoint n r) := by
  intro i j hij
  have hnorm : ‖circlePoint n r i - circlePoint n r j‖ = 0 := by rw [hij, sub_self, norm_zero]
  rw [norm_circlePoint_sub hr.le i j] at hnorm
  have hsin : Real.sin (chordAngle n i j / 2) = 0 := by
    have h2r : (2 * r) ≠ 0 := by linarith
    exact (mul_eq_zero.mp hnorm).resolve_left h2r
  have hbounds := chordAngle_half_bounds i j
  have hzero : chordAngle n i j / 2 = 0 := by
    by_contra hne
    have hpos : 0 < chordAngle n i j / 2 := lt_of_le_of_ne hbounds.1 (Ne.symm hne)
    exact (Real.sin_pos_of_pos_of_lt_pi hpos hbounds.2).ne' hsin
  have hn : (n : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_ne_zero (Fin.pos i).ne').ne'
  have hcast : (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) = 0 := by
    simp only [chordAngle] at hzero
    have hdiv : (Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) / (n : ℝ) = 0 := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      nlinarith
    exact (div_eq_zero_iff.mp hdiv).resolve_right hn
  have hnat : Int.natAbs ((i : ℤ) - (j : ℤ)) = 0 := by exact_mod_cast hcast
  exact Fin.ext (by omega)

/-- For `0 < r` and `0 < L`, the SOAR correlation matrix is strictly positive definite (`PosDef`),
via `RadialBasis.isStrictlyPosDefKernel_maternC2Kernel`. -/
theorem soarCorrelation_posDef {n : ℕ} {r L : ℝ} (hr : 0 < r) (hL : 0 < L) :
    (soarCorrelation n r L).PosDef := by
  have hk := RadialBasis.isStrictlyPosDefKernel_maternC2Kernel
    (V := EuclideanSpace ℝ (Fin 2)) (inv_pos.mpr hL)
  have hpd := hk.posDef_of_injective (circlePoint_injective (n := n) hr)
  have heq : (Matrix.of fun i j ↦
      RadialBasis.maternC2Kernel L⁻¹ (circlePoint n r i) (circlePoint n r j)) =
      soarCorrelation n r L := by
    ext i j; exact (soarCorrelation_eq_maternC2Kernel hr.le L i j).symm
  rwa [heq] at hpd

/-- For `0 ≤ r` and `0 ≤ L⁻¹`, the SOAR correlation matrix is positive semidefinite (`PosSemidef`),
via `RadialBasis.posSemidef_maternC2Kernel`. -/
theorem soarCorrelation_posSemidef {n : ℕ} {r L : ℝ} (hr : 0 ≤ r) (hLinv : 0 ≤ L⁻¹) :
    (soarCorrelation n r L).PosSemidef := by
  have hpsd := (RadialBasis.posSemidef_maternC2Kernel
    (V := EuclideanSpace ℝ (Fin 2)) hLinv).submatrix (circlePoint n r)
  have heq : (Matrix.submatrix (RadialBasis.maternC2Kernel L⁻¹ :
      Matrix (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) ℝ)
      (circlePoint n r) (circlePoint n r)) = soarCorrelation n r L := by
    ext i j; exact (soarCorrelation_eq_maternC2Kernel hr L i j).symm
  rwa [heq] at hpsd

/-- Climatological background error covariance matrix `B₀ = σ_{B₀}² D_{L₀}` generated from the
SOAR correlation matrix. -/
noncomputable def soarBackgroundCov (n : ℕ) (r L₀ σB₀ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (σB₀ ^ 2) • soarCorrelation n r L₀

/-- Ensemble prior covariance matrix `B₁ = σ_{P_f}² D_{L_{ens}}` from which ensemble members are
drawn (`\label{B_{1}}`). -/
noncomputable def soarEnsemblePriorCov (n : ℕ) (r Lens σPf : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (σPf ^ 2) • soarCorrelation n r Lens

/-- The SOAR climatological background error covariance matrix `B₀` is symmetric. -/
theorem soarBackgroundCov_isHermitian (n : ℕ) (r L₀ σB₀ : ℝ) :
    (soarBackgroundCov n r L₀ σB₀).IsHermitian :=
  IsSelfAdjoint.smul (star_trivial (σB₀ ^ 2)) (soarCorrelation_isHermitian n r L₀)

/-- The SOAR ensemble prior covariance matrix `B₁` is symmetric. -/
theorem soarEnsemblePriorCov_isHermitian (n : ℕ) (r Lens σPf : ℝ) :
    (soarEnsemblePriorCov n r Lens σPf).IsHermitian :=
  IsSelfAdjoint.smul (star_trivial (σPf ^ 2)) (soarCorrelation_isHermitian n r Lens)

/-- Diagonal entries of `soarBackgroundCov` equal `σ_{B₀}²`. -/
@[simp]
theorem soarBackgroundCov_diag (n : ℕ) (r L₀ σB₀ : ℝ) (i : Fin n) :
    soarBackgroundCov n r L₀ σB₀ i i = σB₀ ^ 2 := by
  simp [soarBackgroundCov]

/-- Diagonal entries of `soarEnsemblePriorCov` equal `σ_{P_f}²`. -/
@[simp]
theorem soarEnsemblePriorCov_diag (n : ℕ) (r Lens σPf : ℝ) (i : Fin n) :
    soarEnsemblePriorCov n r Lens σPf i i = σPf ^ 2 := by
  simp [soarEnsemblePriorCov]

/-- For `0 < r`, `0 < L₀`, and `σB₀ ≠ 0`, `soarBackgroundCov n r L₀ σB₀` is strictly positive
definite (`PosDef`). -/
theorem soarBackgroundCov_posDef {n : ℕ} {r L₀ σB₀ : ℝ} (hr : 0 < r) (hL₀ : 0 < L₀)
    (hσ : σB₀ ≠ 0) : (soarBackgroundCov n r L₀ σB₀).PosDef :=
  (soarCorrelation_posDef hr hL₀).smul (sq_pos_of_ne_zero hσ)

/-- For `0 < r`, `0 < Lens`, and `σPf ≠ 0`, `soarEnsemblePriorCov n r Lens σPf` is strictly positive
definite (`PosDef`). -/
theorem soarEnsemblePriorCov_posDef {n : ℕ} {r Lens σPf : ℝ} (hr : 0 < r) (hLens : 0 < Lens)
    (hσ : σPf ≠ 0) : (soarEnsemblePriorCov n r Lens σPf).PosDef :=
  (soarCorrelation_posDef hr hLens).smul (sq_pos_of_ne_zero hσ)

end SoarCovariance

section EnsembleSampleCovariance

/-- Normalized ensemble anomaly (perturbation) matrix `X_f ∈ ℝ^{n × m}` with entries
`(X_f)_{k,j} = (m - 1)^{-1/2} (X_{j,k} - (TauCeti.finiteMean ℝ X)_k)` (`\label{B_{1}}`). -/
noncomputable def ensembleAnomalyMatrix {n m : ℕ} (X : Fin m → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun k j ↦ ((m - 1 : ℝ) ^ (-(1 / 2 : ℝ))) * (X j k - TauCeti.finiteMean ℝ X k)

/-- The outer product `X_f X_fᵀ` of the normalized ensemble anomaly matrix equals the canonical
Bessel-corrected sample covariance `ProbabilityTheory.besselSampleCov X` (`\label{B_{1}}`). -/
theorem ensembleAnomalyMatrix_mul_transpose {n m : ℕ}
    (X : Fin m → EuclideanSpace ℝ (Fin n)) :
    ensembleAnomalyMatrix X * (ensembleAnomalyMatrix X)ᵀ =
      ProbabilityTheory.besselSampleCov X := by
  rcases le_or_gt m 1 with hm | hm
  · rw [ProbabilityTheory.besselSampleCov_of_card_le_one X (by simpa using hm)]
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ensembleAnomalyMatrix, Matrix.of_apply,
      Matrix.zero_apply]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · simp
    · simp
  · have hm_pos : 0 < (m : ℝ) - 1 := by
      have : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      linarith
    have hpow : ((m : ℝ) - 1) ^ (-(1 / 2 : ℝ)) * ((m : ℝ) - 1) ^ (-(1 / 2 : ℝ)) =
        ((m : ℝ) - 1)⁻¹ := by
      rw [← Real.rpow_add hm_pos, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
    ext j k
    simp only [Matrix.mul_apply, Matrix.transpose_apply, ensembleAnomalyMatrix, Matrix.of_apply,
      ProbabilityTheory.besselSampleCov_apply, Fintype.card_fin, PiLp.sub_apply]
    calc ∑ i : Fin m,
          (((m : ℝ) - 1) ^ (-(1 / 2 : ℝ)) * (X i j - TauCeti.finiteMean ℝ X j)) *
            (((m : ℝ) - 1) ^ (-(1 / 2 : ℝ)) * (X i k - TauCeti.finiteMean ℝ X k))
        = ∑ i : Fin m,
            (((m : ℝ) - 1) ^ (-(1 / 2 : ℝ)) * ((m : ℝ) - 1) ^ (-(1 / 2 : ℝ))) *
              ((X i j - TauCeti.finiteMean ℝ X j) * (X i k - TauCeti.finiteMean ℝ X k)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
      _ = ((m : ℝ) - 1)⁻¹ *
            ∑ i : Fin m,
              (X i j - TauCeti.finiteMean ℝ X j) * (X i k - TauCeti.finiteMean ℝ X k) := by
          rw [← Finset.mul_sum, hpow]

/-- Because centered ensemble perturbations sum to zero across members (`1 ≤ m`), the all-ones
vector lies in the right kernel of `X_f`: `X_f 1 = 0`. -/
theorem ensembleAnomalyMatrix_mulVec_one {n m : ℕ} (hm : 1 ≤ m)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) :
    ensembleAnomalyMatrix X *ᵥ (fun _ ↦ 1) = 0 := by
  have _ := hm
  ext k
  simp only [mulVec, dotProduct, ensembleAnomalyMatrix, Matrix.of_apply, mul_one,
    ← Finset.mul_sum, Pi.zero_apply]
  have hsum : ∑ j : Fin m, (X j k - TauCeti.finiteMean ℝ X k) = 0 := by
    have hvec := TauCeti.sum_sub_finiteMean (R := ℝ) X
    simpa [PiLp.zero_apply] using congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v k) hvec
  rw [hsum, mul_zero]

/-- Whenever `1 ≤ m` and `m ≤ n`, the Bessel-corrected sample covariance matrix has
`rank(P_f) < n` (`\label{B_{1}}`). -/
theorem besselSampleCov_rank_lt {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) :
    (ProbabilityTheory.besselSampleCov X).rank < n := by
  have hle := ProbabilityTheory.rank_besselSampleCov_le X (by simpa using hm)
  rw [Fintype.card_fin] at hle
  omega

/-- Whenever `1 ≤ m ≤ n` and `[NeZero n]`, the smallest eigenvalue of the Bessel-corrected sample
covariance vanishes: `λₙ(P_f) = 0`. -/
theorem besselSampleCov_minEigenvalue_eq_zero {n m : ℕ} [NeZero n] (hm : 1 ≤ m) (hmn : m ≤ n)
    (X : Fin m → EuclideanSpace ℝ (Fin n)) :
    (ProbabilityTheory.isHermitian_besselSampleCov X).minEigenvalue = 0 :=
  (ProbabilityTheory.posSemidef_besselSampleCov X).minEigenvalue_eq_zero_of_rank_lt
    (by simpa using besselSampleCov_rank_lt hm hmn X)

/-- Whenever `1 ≤ m ≤ n` and `[NeZero n]`, the hybrid covariance at `β = 1` reduces to `P_f`
and fails to be positive definite. -/
theorem hybridCov_at_one_not_posDef {n m : ℕ} [NeZero n] (hm : 1 ≤ m) (hmn : m ≤ n)
    (B₀ : Matrix (Fin n) (Fin n) ℝ) (X : Fin m → EuclideanSpace ℝ (Fin n)) :
    ¬ (hybridCov B₀ (ProbabilityTheory.besselSampleCov X) 1).PosDef := by
  have _ := hm
  rw [hybridCov_one]
  exact ProbabilityTheory.not_posDef_besselSampleCov_of_card_le X
    (by rw [Fintype.card_fin]; exact Nat.one_le_iff_ne_zero.mpr (NeZero.ne n))
    (by simpa using hmn)

end EnsembleSampleCovariance

section ObservationOperators

/-- Isotropic observation error covariance matrix `R = σ_{R₀}² I_p`. -/
def isotropicObsCov (p : ℕ) (σR : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  (σR ^ 2) • (1 : Matrix (Fin p) (Fin p) ℝ)

/-- For `σ_{R₀} ≠ 0`, `R = σ_{R₀}² I_p` is positive definite. -/
theorem isotropicObsCov_posDef (p : ℕ) {σR : ℝ} (hσ : σR ≠ 0) :
    (isotropicObsCov p σR).PosDef :=
  Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ)

/-- For `σ_{R₀} ≠ 0`, the inverse of `R = σ_{R₀}² I_p` is `(σ_{R₀}²)⁻¹ I_p`. -/
theorem isotropicObsCov_inv (p : ℕ) {σR : ℝ} (hσ : σR ≠ 0) :
    (isotropicObsCov p σR)⁻¹ = (σR ^ 2)⁻¹ • (1 : Matrix (Fin p) (Fin p) ℝ) :=
  Matrix.inv_eq_right_inv
    (by rw [isotropicObsCov, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
      mul_inv_cancel₀ (pow_ne_zero 2 hσ), one_smul])

/-- Observation operator `H^{(1)}`, selecting the first `p` grid points. -/
def obsOpFirst (p n : ℕ) (hp : p ≤ n) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j = ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩ then 1 else 0

/-- Observation operator `H^{(2)}`, selecting strided grid points
`i * (n / p)` across `Fin n`. -/
def obsOpStrided (p n : ℕ) (hp : p * (n / p) ≤ n) (hdiv : 0 < n / p) :
    Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if j = ⟨i.1 * (n / p), Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right i.2 hdiv) hp⟩ then
      1
    else 0

/-- Observation operator `H^{(4)}`, selecting `p` grid points via `idx`. -/
def obsOpInjective {p n : ℕ} (idx : Fin p → Fin n) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun i j ↦ if j = idx i then 1 else 0

/-- Observation operator `H^{(3)}`, forming an equally weighted 5-point
periodic moving average `(1/5) ∑_{offset=0}^4 x_{(i*(n/p) + offset) mod n}` (`n > 0`). -/
noncomputable def obsOpFivePoint (p n : ℕ) (hn : 0 < n) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (1 / 5 : ℝ) *
      (Finset.univ.filter fun offset : Fin 5 ↦
        (⟨(i.1 * (n / p) + offset.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = j).card

/-- `H^{(1)}` is a unit row-selection observation operator. -/
theorem obsOpFirst_isRowSelectionOp (p n : ℕ) (hp : p ≤ n) :
    IsRowSelectionOp (obsOpFirst p n hp) :=
  ⟨fun i ↦ ⟨i.1, Nat.lt_of_lt_of_le i.2 hp⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h), rfl⟩

/-- `H^{(2)}` is a unit row-selection observation operator. -/
theorem obsOpStrided_isRowSelectionOp (p n : ℕ) (hp : p * (n / p) ≤ n) (hdiv : 0 < n / p) :
    IsRowSelectionOp (obsOpStrided p n hp hdiv) :=
  ⟨fun i ↦ ⟨i.1 * (n / p), Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right i.2 hdiv) hp⟩,
    fun _ _ h ↦ Fin.ext (Nat.eq_of_mul_eq_mul_right hdiv (Fin.mk.inj h)), rfl⟩

/-- `H^{(4)}` is a unit row-selection observation operator whenever `idx` is injective. -/
theorem obsOpInjective_isRowSelectionOp {p n : ℕ} {idx : Fin p → Fin n}
    (hidx : Function.Injective idx) : IsRowSelectionOp (obsOpInjective idx) :=
  ⟨idx, hidx, rfl⟩

/-- `H^{(3)}` does not satisfy `IsRowSelectionOp` whenever `0 < p` and `5 ≤ n`:
its entries in row `0` equal `1/5` rather than `0` or `1`. -/
theorem obsOpFivePoint_not_isRowSelectionOp {p n : ℕ} (hp : 0 < p) (hn5 : 5 ≤ n) :
    ¬ IsRowSelectionOp (obsOpFivePoint p n (by omega)) := by
  rintro ⟨idx, _, heq⟩
  let i₀ : Fin p := ⟨0, hp⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  have hval := congrFun (congrFun heq i₀) j₀
  have hfilter : (Finset.univ.filter fun offset : Fin 5 ↦
      (⟨(i₀.1 * (n / p) + offset.1) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = j₀) = {0} := by
    ext offset
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, i₀, j₀,
      zero_mul, zero_add, Fin.ext_iff, Fin.val_zero,
      Nat.mod_eq_of_lt (lt_of_lt_of_le offset.2 hn5)]
  simp only [obsOpFivePoint, Matrix.of_apply, hfilter, Finset.card_singleton, Nat.cast_one,
    mul_one] at hval
  split_ifs at hval <;> norm_num at hval

/-- Corollary 1 specialized directly to `H^{(1)}` and `R₀ = σ_{R₀}² I_p`. -/
theorem unpreconditioned_3dvar_obsOpFirst_cond_bounds {p n : ℕ} [NeZero p] [NeZero n]
    (hp_lt : p < n) {B₀ Pf : Matrix (Fin n) (Fin n) ℝ} (hB₀ : B₀.PosDef) (hPf : Pf.PosSemidef)
    (hPf_rank : Pf.rank < n) {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) {σR : ℝ} (hσ : σR ≠ 0) :
    let H₀ := obsOpFirst p n hp_lt.le
    let R₀ := isotropicObsCov p σR
    max (1 / upperCondB hB₀ hPf β + ((1 - β) * hB₀.isHermitian.minEigenvalue) / σR ^ 2)
        ((1 / lowerCondB hB₀ hPf β + upperMinEigenvalueB hB₀ hPf β / σR ^ 2)⁻¹) ≤
      (hessian3D B₀ Pf β H₀ R₀).l2CondNumber ∧
    (hessian3D B₀ Pf β H₀ R₀).l2CondNumber ≤
      upperCondB hB₀ hPf β +
        ((1 - β) * hB₀.isHermitian.maxEigenvalue + β * hPf.isHermitian.maxEigenvalue) / σR ^ 2 :=
  unpreconditioned_3dvar_sparse_obs_cond_bounds hp_lt hB₀ hPf hPf_rank hβ₀ hβ₁
    (obsOpFirst_isRowSelectionOp p n hp_lt.le) hσ rfl (isotropicObsCov_posDef p hσ)

private lemma fivePointShift_injective {p n : ℕ} (hp : 0 < p) (hp_le : p ≤ n)
    (offset : Fin 5) :
    Function.Injective fun i : Fin p ↦
      (⟨(i.1 * (n / p) + offset.1) % n, Nat.mod_lt _ (lt_of_lt_of_le hp hp_le)⟩ : Fin n) := by
  have hd : 0 < n / p := Nat.div_pos hp_le hp
  have hpd : p * (n / p) ≤ n := Nat.mul_div_le n p
  suffices hmono : ∀ i₁ i₂ : Fin p, i₁.1 ≤ i₂.1 →
      (i₁.1 * (n / p) + offset.1) % n = (i₂.1 * (n / p) + offset.1) % n → i₁ = i₂ by
    intro i₁ i₂ heq
    have hmod := Fin.mk.inj heq
    rcases le_total i₁.1 i₂.1 with hle | hle
    · exact hmono i₁ i₂ hle hmod
    · exact (hmono i₂ i₁ hle hmod.symm).symm
  intro i₁ i₂ hle hmod
  let d := n / p
  let a := i₁.1 * d + offset.1
  let b := (i₂.1 - i₁.1) * d
  have hab : i₂.1 * d + offset.1 = a + b := by
    have := Nat.sub_mul i₂.1 i₁.1 d
    have := Nat.mul_le_mul_right d hle
    omega
  have hb_lt : b < n := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega) hd) hpd
  have hdiv1 := Nat.div_add_mod a n
  have hdiv2 := Nat.div_add_mod (a + b) n
  have hmod' : (a + b) % n = a % n := by rw [← hab, hmod]
  rw [hmod'] at hdiv2
  have hb_zero : b = 0 := by
    have hq : n * ((a + b) / n) = n * (a / n) + b := by omega
    have hq_le : a / n ≤ (a + b) / n := Nat.div_le_div_right (Nat.le_add_right a b)
    have hdiff : n * ((a + b) / n - a / n) = b := by rw [Nat.mul_sub_left_distrib]; omega
    rcases Nat.eq_zero_or_pos ((a + b) / n - a / n) with hz | hpos
    · rw [hz, mul_zero] at hdiff; exact hdiff.symm
    · have := Nat.le_mul_of_pos_right n hpos; omega
  have hsub_zero : i₂.1 - i₁.1 = 0 := (Nat.mul_eq_zero.mp hb_zero).resolve_right hd.ne'
  exact Fin.ext (by omega)

private lemma obsOpFivePoint_mulVec_normSq_le {p n : ℕ} (hp : 0 < p) (hp_le : p ≤ n)
    (v : Fin n → ℝ) :
    let hn := lt_of_lt_of_le hp hp_le
    (obsOpFivePoint p n hn *ᵥ v) ⬝ᵥ (obsOpFivePoint p n hn *ᵥ v) ≤ v ⬝ᵥ v := by
  intro hn
  let shift : Fin p → Fin 5 → Fin n := fun i o ↦
    ⟨(i.1 * (n / p) + o.1) % n, Nat.mod_lt _ hn⟩
  have hrow : ∀ i : Fin p,
      (obsOpFivePoint p n hn *ᵥ v) i = (1 / 5 : ℝ) * ∑ o : Fin 5, v (shift i o) := by
    intro i
    simp only [mulVec, dotProduct, obsOpFivePoint, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
    congr 1
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.univ)
      (g := shift i) (fun _ _ ↦ Finset.mem_univ _) (fun o ↦ v (shift i o))
    rw [← hfib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_congr rfl (fun o ho ↦ by rw [(Finset.mem_filter.mp ho).2]),
      Finset.sum_const, nsmul_eq_mul]
  have hcs : ∀ i : Fin p,
      ((obsOpFivePoint p n hn *ᵥ v) i) ^ 2 ≤ (1 / 5 : ℝ) * ∑ o : Fin 5, v (shift i o) ^ 2 := by
    intro i
    rw [hrow i, mul_pow]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 5))
      (fun _ ↦ (1 : ℝ)) (fun o ↦ v (shift i o))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hsq
    norm_num at hsq ⊢
    linarith
  have hsum_rows : (obsOpFivePoint p n hn *ᵥ v) ⬝ᵥ (obsOpFivePoint p n hn *ᵥ v) ≤
      (1 / 5 : ℝ) * ∑ o : Fin 5, ∑ i : Fin p, v (shift i o) ^ 2 := by
    simp only [dotProduct, ← sq]
    calc ∑ i : Fin p, ((obsOpFivePoint p n hn *ᵥ v) i) ^ 2
        ≤ ∑ i : Fin p, (1 / 5 : ℝ) * ∑ o : Fin 5, v (shift i o) ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ hcs i
      _ = (1 / 5 : ℝ) * ∑ i : Fin p, ∑ o : Fin 5, v (shift i o) ^ 2 := by rw [← Finset.mul_sum]
      _ = (1 / 5 : ℝ) * ∑ o : Fin 5, ∑ i : Fin p, v (shift i o) ^ 2 := by rw [Finset.sum_comm]
  have hcol : ∀ o : Fin 5, ∑ i : Fin p, v (shift i o) ^ 2 ≤ v ⬝ᵥ v := by
    intro o
    let g : Fin p → Fin n := fun i ↦ shift i o
    have hinj : Function.Injective g := fivePointShift_injective hp hp_le o
    have himg : ∑ i : Fin p, v (g i) ^ 2 = ∑ j ∈ Finset.univ.image g, v j ^ 2 := by
      rw [Finset.sum_image fun i₁ _ i₂ _ h ↦ hinj h]
    rw [show (∑ i : Fin p, v (shift i o) ^ 2) = ∑ i : Fin p, v (g i) ^ 2 from rfl,
      himg, dotProduct]
    simp only [← sq]
    exact Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (v j)
  calc (obsOpFivePoint p n hn *ᵥ v) ⬝ᵥ (obsOpFivePoint p n hn *ᵥ v)
      ≤ (1 / 5 : ℝ) * ∑ o : Fin 5, ∑ i : Fin p, v (shift i o) ^ 2 := hsum_rows
    _ ≤ (1 / 5 : ℝ) * ∑ _o : Fin 5, (v ⬝ᵥ v) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun o _ ↦ hcol o) (by norm_num)
    _ = v ⬝ᵥ v := by simp

/-- Spectral bound for the 5-point moving-average observation operator `H^{(3)}`
(`\label{H choice}`, Section 4.2): for `0 < p ≤ n` and `R₀ = σ_{R₀}² I_p` (`σ_{R₀} ≠ 0`),
`λ₁(H^{(3)ᵀ} R₀⁻¹ H^{(3)}) ≤ (σ_{R₀}²)⁻¹`. -/
theorem obsOpFivePoint_maxEigenvalue_le {p n : ℕ} [NeZero n] (hp : 0 < p) (hp_le : p ≤ n)
    {σR : ℝ} (hσR : σR ≠ 0) :
    let hn := lt_of_lt_of_le hp hp_le
    ((isotropicObsCov_posDef p hσR).inv.posSemidef.conjTranspose_mul_mul_same
      (obsOpFivePoint p n hn)).isHermitian.maxEigenvalue ≤ (σR ^ 2)⁻¹ := by
  intro hn
  refine maxEigenvalue_le_of_forall _ fun v ↦ ?_
  have hinv := isotropicObsCov_inv p hσR
  have hquad :
      v ⬝ᵥ (((obsOpFivePoint p n hn)ᴴ * (isotropicObsCov p σR)⁻¹ * obsOpFivePoint p n hn) *ᵥ v) =
      (σR ^ 2)⁻¹ * ((obsOpFivePoint p n hn *ᵥ v) ⬝ᵥ (obsOpFivePoint p n hn *ᵥ v)) := by
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, dotProduct_mulVec,
      Matrix.conjTranspose_eq_transpose_of_trivial, vecMul_transpose]
  rw [hquad]
  exact mul_le_mul_of_nonneg_left (obsOpFivePoint_mulVec_normSq_le hp hp_le v)
    (inv_nonneg.mpr (sq_nonneg σR))

end ObservationOperators

section JointIntendedDomainInstantiation

/-- Concrete 2-member ensemble in `EuclideanSpace ℝ (Fin 4)` with rank-1 Bessel-corrected sample
covariance `ProbabilityTheory.besselSampleCov exampleEnsemble`. -/
def exampleEnsemble : Fin 2 → EuclideanSpace ℝ (Fin 4) :=
  fun j ↦ if j.1 = 0 then !₂[2, 1, 0, 0] else !₂[0, 0, 0, 0]

/-- Concrete SOAR climatological background covariance matrix `B₀ = σ_{B₀}² D_{L₀}` on `Fin 4`
with `r = 1`, `L₀ = 1/2`, and `σ_{B₀} = 1`. -/
noncomputable def exampleB₀ : Matrix (Fin 4) (Fin 4) ℝ :=
  soarBackgroundCov 4 1 (1 / 2) 1

/-- `exampleB₀` is symmetric positive definite (`exampleB₀.PosDef`) via `soarBackgroundCov_posDef`.
-/
theorem exampleB₀_posDef : exampleB₀.PosDef :=
  soarBackgroundCov_posDef one_pos (by norm_num) one_ne_zero

/-- The Bessel sample covariance `ProbabilityTheory.besselSampleCov exampleEnsemble` is nonzero
(`(P_f)_{0,0} = 2`). -/
theorem exampleEnsemble_besselSampleCov_ne_zero :
    ProbabilityTheory.besselSampleCov exampleEnsemble ≠ 0 := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  have hmean0 : TauCeti.finiteMean ℝ exampleEnsemble 0 = 1 := by
    simp only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, PiLp.smul_apply,
      Fin.sum_univ_two, PiLp.add_apply, exampleEnsemble, smul_eq_mul]
    norm_num
  simp only [ProbabilityTheory.besselSampleCov_apply, Fintype.card_fin, PiLp.sub_apply,
    hmean0, Fin.sum_univ_two, exampleEnsemble, Matrix.zero_apply] at h00
  norm_num at h00

/-- The largest eigenvalue of `ProbabilityTheory.besselSampleCov exampleEnsemble` is strictly
positive (`λ₁(P_f) ≥ 2`). -/
theorem exampleEnsemble_besselSampleCov_maxEigenvalue_pos :
    0 < (ProbabilityTheory.isHermitian_besselSampleCov exampleEnsemble).maxEigenvalue := by
  have hray := dotProduct_mulVec_le_maxEigenvalue
    (ProbabilityTheory.isHermitian_besselSampleCov exampleEnsemble) (Pi.single 0 1)
  have hv1 : (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by
    simp [dotProduct, Fin.sum_univ_four]
  have hmean0 : TauCeti.finiteMean ℝ exampleEnsemble 0 = 1 := by
    simp only [TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_fin, PiLp.smul_apply,
      Fin.sum_univ_two, PiLp.add_apply, exampleEnsemble, smul_eq_mul]
    norm_num
  have hq : (Pi.single 0 (1 : ℝ) : Fin 4 → ℝ) ⬝ᵥ
      (ProbabilityTheory.besselSampleCov exampleEnsemble *ᵥ Pi.single 0 1) = 2 := by
    simp only [dotProduct, mulVec, ProbabilityTheory.besselSampleCov_apply, Fintype.card_fin,
      PiLp.sub_apply, hmean0, Fin.sum_univ_two, Fin.sum_univ_four, exampleEnsemble,
      Pi.single_apply]
    norm_num
  rw [hv1, hq, mul_one] at hray
  linarith

/-- Joint intended-domain instantiation on a concrete non-degenerate Hybrid 3D/4D-Var system
(`n = 4, p = 2, m = 2, β = 1/2`): `B₀ = exampleB₀ = soarBackgroundCov 4 1 (1/2) 1` (genuine SOAR
SPD covariance), `P_f = ProbabilityTheory.besselSampleCov exampleEnsemble` (nonzero rank-deficient
sample covariance with `rank(P_f) < 4`, `λ₄(P_f) = 0`, and `λ₁(P_f) > 0`), `U = CFC.sqrt B₀`
(`U Uᵀ = B₀`), `X_f = ensembleAnomalyMatrix exampleEnsemble` (`X_f X_fᵀ = P_f`),
`R₀ = isotropicObsCov 2 1`, and `H₀ = obsOpFirst 2 4 (by decide)` simultaneously satisfy all
hypotheses and bounds of Theorem 4, Corollary 1, Theorem 5, and Theorem 6. -/
theorem joint_intended_domain_instantiation :
    let B₀ := exampleB₀
    let hB₀ := exampleB₀_posDef
    let Xf := ensembleAnomalyMatrix exampleEnsemble
    let Pf := ProbabilityTheory.besselSampleCov exampleEnsemble
    let hPf := ProbabilityTheory.posSemidef_besselSampleCov exampleEnsemble
    let U := CFC.sqrt B₀
    let R₀ := isotropicObsCov 2 1
    let H₀ := obsOpFirst 2 4 (by decide : 2 ≤ 4)
    let H4d : Fin 1 → Matrix (Fin 2) (Fin 4) ℝ := fun _ ↦ H₀
    let M04d : Fin 1 → Matrix (Fin 4) (Fin 4) ℝ := fun _ ↦ 1
    let hR₀ := isotropicObsCov_posDef 2 one_ne_zero
    let K := (stackedObsOp H4d M04d)ᵀ * (blockDiagObsCov (fun _ ↦ R₀))⁻¹ *
      stackedObsOp H4d M04d
    let hK := obsGramian_posSemidef H4d M04d (fun _ ↦ hR₀)
    let β : ℝ := 1 / 2
    B₀.PosDef ∧ Pf ≠ 0 ∧ Pf.PosSemidef ∧
    (ProbabilityTheory.isHermitian_besselSampleCov exampleEnsemble).minEigenvalue = 0 ∧
    0 < (ProbabilityTheory.isHermitian_besselSampleCov exampleEnsemble).maxEigenvalue ∧
    R₀.PosDef ∧ IsRowSelectionOp H₀ ∧
    ((hessian4D B₀ Pf β H4d M04d (fun _ ↦ R₀)).l2CondNumber ≤
      upperCondB hB₀ hPf β +
        ((1 - β) * hB₀.isHermitian.maxEigenvalue + β * hPf.isHermitian.maxEigenvalue) *
          hK.isHermitian.maxEigenvalue) ∧
    (max (1 / upperCondB hB₀ hPf β +
          (1 - β) * hB₀.isHermitian.minEigenvalue * hK.isHermitian.maxEigenvalue)
        (max ((1 / lowerCondB hB₀ hPf β +
                upperMinEigenvalueB hB₀ hPf β * hK.isHermitian.maxEigenvalue)⁻¹) 1) ≤
      (hessian4D B₀ Pf β H4d M04d (fun _ ↦ R₀)).l2CondNumber) ∧
    (max (1 / upperCondB hB₀ hPf β +
          ((1 - β) * hB₀.isHermitian.minEigenvalue) / (1 : ℝ) ^ 2)
        ((1 / lowerCondB hB₀ hPf β +
          upperMinEigenvalueB hB₀ hPf β / (1 : ℝ) ^ 2)⁻¹) ≤
      (hessian3D B₀ Pf β H₀ R₀).l2CondNumber ∧
    (hessian3D B₀ Pf β H₀ R₀).l2CondNumber ≤
      upperCondB hB₀ hPf β +
        ((1 - β) * hB₀.isHermitian.maxEigenvalue + β * hPf.isHermitian.maxEigenvalue) /
          (1 : ℝ) ^ 2) ∧
    ((hessianP4D U Xf β K).l2CondNumber ≤
      1 + Real.sqrt ((β - β ^ 2) * hB₀.isHermitian.maxEigenvalue *
          hPf.isHermitian.maxEigenvalue * (hK.pow 2).isHermitian.maxEigenvalue) +
        max ((1 - β) * hB₀.isHermitian.maxEigenvalue * hK.isHermitian.maxEigenvalue)
          (β * hPf.isHermitian.maxEigenvalue * hK.isHermitian.maxEigenvalue)) ∧
    (1 + max ((1 - β) * hK.isHermitian.maxEigenvalue * hB₀.isHermitian.minEigenvalue)
        (Real.sqrt ((β - β ^ 2) * hB₀.isHermitian.minEigenvalue *
          hPf.isHermitian.minEigenvalue * (hK.pow 2).isHermitian.maxEigenvalue)) ≤
      (hessianP4D U Xf β K).l2CondNumber) ∧
    (1 ≤ (hessianP4D U Xf β K).l2CondNumber ∧
      (hessianP4D U Xf β K).l2CondNumber ≤
        1 + ((1 - β) * hB₀.isHermitian.maxEigenvalue + β * hPf.isHermitian.maxEigenvalue) *
          hK.isHermitian.maxEigenvalue) := by
  intro B₀ hB₀ Xf Pf hPf U R₀ H₀ H4d M04d hR₀ K hK β
  have hβ₀ : 0 ≤ β := by norm_num
  have hβ₁ : β < 1 := by norm_num
  have hPf_rank : Pf.rank < 4 :=
    besselSampleCov_rank_lt (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) exampleEnsemble
  have hPf_min : (ProbabilityTheory.isHermitian_besselSampleCov exampleEnsemble).minEigenvalue =
      0 :=
    besselSampleCov_minEigenvalue_eq_zero (by decide : 1 ≤ 2) (by decide : 2 ≤ 4) exampleEnsemble
  have hU : U * Uᵀ = B₀ := hB₀.posSemidef.sqrt_mul_transpose_sqrt
  have hXf : Xf * Xfᵀ = Pf := ensembleAnomalyMatrix_mul_transpose exampleEnsemble
  exact ⟨hB₀, exampleEnsemble_besselSampleCov_ne_zero, hPf, hPf_min,
    exampleEnsemble_besselSampleCov_maxEigenvalue_pos, hR₀,
    obsOpFirst_isRowSelectionOp 2 4 (by decide),
    unpreconditioned_4dvar_cond_le hB₀ hPf hPf_rank hβ₀ hβ₁ H4d M04d (fun _ ↦ hR₀),
    unpreconditioned_4dvar_cond_ge_of_obs_lt_state (by decide : 2 * (0 + 1) < 4)
      hB₀ hPf hPf_rank hβ₀ hβ₁ H4d M04d (fun _ ↦ hR₀),
    unpreconditioned_3dvar_sparse_obs_cond_bounds (by decide : 2 < 4)
      hB₀ hPf hPf_rank hβ₀ hβ₁ (obsOpFirst_isRowSelectionOp 2 4 (by decide)) one_ne_zero rfl hR₀,
    preconditioned_4dvar_cond_upper hB₀ hPf hK hU hXf hβ₀ hβ₁.le,
    preconditioned_4dvar_cond_lower hB₀ hPf hK hU hXf hβ₀ hβ₁.le,
    preconditioned_4dvar_direct_cond_bounds hB₀ hPf hK hU hXf hβ₀ hβ₁.le⟩

end JointIntendedDomainInstantiation

end Papers.arxiv_2306_11869
