module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harvey Klyne, Rajen D. Shah, "Average
   partial effect estimation using double machine learning", arXiv:2308.09207,
   https://arxiv.org/abs/2308.09207, DOI: https://doi.org/10.1214/25-aos2563. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2308_09207.IntegrationByParts
public import Papers.arxiv_2308_09207.UniformLimitTheorems

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Independence.Integration

/-!
# Cross-Fitted Average Partial Effect Core Definitions and Fold-Remainder Bounds

Core definitions and foldwise conditional Markov / integration-by-parts remainder lemmas for the
cross-fitted doubly-robust average partial effect estimator (`\eqref{eqn:est}`), the plug-in
covariance matrix estimator (`\eqref{eq:Sigma_est}`), and Theorem 2 from
Harvey Klyne and Rajen D. Shah, *Average partial effect estimation using double machine learning*
(`main_aos.tex`, Section 2.1 and Appendix A).

## Main declarations

- **Cross-fitted estimators & nuisance error functionals**:
  - `crossFittedApe`, `crossFittedApe_def`, `crossFittedCov`, `crossFittedCov_def`,
    `isSymm_crossFittedCov`, `posSemidef_crossFittedCov`.
  - `condResidualVar`, `apeErrorA_f`, `apeErrorA_rho`, `apeErrorE_f`, `apeErrorE_rho`,
    `apeErrorE_rho_obs`, `apeErrorE_rho_eq_obs`.
- **Foldwise conditional Markov & regularity helpers**:
  - `aemeasurable_coordDeriv`, `aemeasurable_condScore`, `integral_sub_mul_eq_zero_of_condExp_eq`,
    `indepFun_markov_on_goodEvent`, `indepFun_prod_measureReal_le`, `lintegral_sum_sq_infold_le`,
    `lintegral_sum_infold_nonneg_le`.
-/

public section

namespace Papers.arxiv_2308_09207

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Matrix MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace Topology

/-! ### 1. Cross-Fitted Estimator, Plug-In Covariance, and Nuisance Error Functionals -/

section Definitions

variable {Ω ι 𝒵 : Type*}

/-- Cross-fitted doubly-robust average partial effect estimator (`\eqref{eqn:est}`):
`\hat\theta^{(n)} = n⁻¹ ∑_k ∑_{i ∈ I^{(n,k)}} [∇ \hat f^{(n,k)}(x_i, z_i) -`
`\hat\rho^{(n,k)}(x_i, z_i) (y_i - \hat f^{(n,k)}(x_i, z_i))]`. -/
noncomputable def crossFittedApe (K : ℕ) (I : ℕ → Fin K → Finset ℕ)
    (obs : ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵)
    (fHat : ℕ → Fin K → Ω → EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (rhoHat : ℕ → Fin K → Ω → EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι)
    (n : ℕ) (ω : Ω) : EuclideanSpace ℝ ι :=
  (n : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ I n k,
    (condGrad (fHat n k ω) (obs i ω).2.1 (obs i ω).2.2 -
      ((obs i ω).1 - fHat n k ω (obs i ω).2.1 (obs i ω).2.2) •
        rhoHat n k ω (obs i ω).2.1 (obs i ω).2.2)

/-- Definitional unfolding of `crossFittedApe`. -/
theorem crossFittedApe_def (K : ℕ) (I : ℕ → Fin K → Finset ℕ)
    (obs : ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵)
    (fHat : ℕ → Fin K → Ω → EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (rhoHat : ℕ → Fin K → Ω → EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι)
    (n : ℕ) (ω : Ω) :
    crossFittedApe K I obs fHat rhoHat n ω =
      (n : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ I n k,
        (condGrad (fHat n k ω) (obs i ω).2.1 (obs i ω).2.2 -
          ((obs i ω).1 - fHat n k ω (obs i ω).2.1 (obs i ω).2.2) •
            rhoHat n k ω (obs i ω).2.1 (obs i ω).2.2) := by
  rfl

/-- Cross-fitted plug-in variance-covariance matrix estimator (`\eqref{eq:Sigma_est}`). -/
noncomputable def crossFittedCov (K : ℕ) (I : ℕ → Fin K → Finset ℕ)
    (obs : ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵)
    (fHat : ℕ → Fin K → Ω → EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (rhoHat : ℕ → Fin K → Ω → EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι)
    (n : ℕ) (ω : Ω) : Matrix ι ι ℝ :=
  let θ := crossFittedApe K I obs fHat rhoHat n ω
  (n : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ I n k,
    Matrix.of fun l m : ι ↦
      let ψ := condGrad (fHat n k ω) (obs i ω).2.1 (obs i ω).2.2 -
        ((obs i ω).1 - fHat n k ω (obs i ω).2.1 (obs i ω).2.2) •
          rhoHat n k ω (obs i ω).2.1 (obs i ω).2.2 - θ
      ψ l * ψ m

/-- Definitional unfolding of `crossFittedCov`. -/
theorem crossFittedCov_def (K : ℕ) (I : ℕ → Fin K → Finset ℕ)
    (obs : ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵)
    (fHat : ℕ → Fin K → Ω → EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (rhoHat : ℕ → Fin K → Ω → EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι)
    (n : ℕ) (ω : Ω) :
    crossFittedCov K I obs fHat rhoHat n ω =
      let θ := crossFittedApe K I obs fHat rhoHat n ω
      (n : ℝ)⁻¹ • ∑ k : Fin K, ∑ i ∈ I n k,
        Matrix.of fun l m : ι ↦
          let ψ := condGrad (fHat n k ω) (obs i ω).2.1 (obs i ω).2.2 -
            ((obs i ω).1 - fHat n k ω (obs i ω).2.1 (obs i ω).2.2) •
              rhoHat n k ω (obs i ω).2.1 (obs i ω).2.2 - θ
          ψ l * ψ m := by
  rfl

/-- Symmetry of the plug-in covariance estimator `crossFittedCov`. -/
theorem isSymm_crossFittedCov (K : ℕ) (I : ℕ → Fin K → Finset ℕ)
    (obs : ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵)
    (fHat : ℕ → Fin K → Ω → EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (rhoHat : ℕ → Fin K → Ω → EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι)
    (n : ℕ) (ω : Ω) :
    (crossFittedCov K I obs fHat rhoHat n ω).IsSymm := by
  ext l m
  simp only [Matrix.transpose_apply, crossFittedCov_def, Matrix.smul_apply,
    Matrix.sum_apply, Matrix.of_apply, smul_eq_mul]
  refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_)
  exact mul_comm _ _

/-- Positive semidefiniteness of the plug-in covariance estimator `crossFittedCov`. -/
theorem posSemidef_crossFittedCov [Finite ι] (K : ℕ) (I : ℕ → Fin K → Finset ℕ)
    (obs : ℕ → Ω → ℝ × EuclideanSpace ℝ ι × 𝒵)
    (fHat : ℕ → Fin K → Ω → EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (rhoHat : ℕ → Fin K → Ω → EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι)
    (n : ℕ) (ω : Ω) :
    (crossFittedCov K I obs fHat rhoHat n ω).PosSemidef := by
  let : Fintype ι := Fintype.ofFinite ι
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_crossFittedCov K I obs fHat rhoHat n ω))
    fun v ↦ ?_
  let θ := crossFittedApe K I obs fHat rhoHat n ω
  let ψ : Fin K → ℕ → EuclideanSpace ℝ ι := fun k i ↦
    condGrad (fHat n k ω) (obs i ω).2.1 (obs i ω).2.2 -
      ((obs i ω).1 - fHat n k ω (obs i ω).2.1 (obs i ω).2.2) •
        rhoHat n k ω (obs i ω).2.1 (obs i ω).2.2 - θ
  have hsum : star v ⬝ᵥ (crossFittedCov K I obs fHat rhoHat n ω) *ᵥ v =
      (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ I n k, (∑ l : ι, v l * ψ k i l) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, crossFittedCov_def, Matrix.smul_apply,
      Matrix.sum_apply, Matrix.of_apply, smul_eq_mul, θ, ψ]
    have hexp (k : Fin K) (i : ℕ) :
        (∑ l : ι, v l * (∑ m : ι, ψ k i l * ψ k i m * v m)) =
          (∑ l : ι, v l * ψ k i l) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    calc ∑ l : ι, v l * ∑ m : ι,
          ((n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ I n k, ψ k i l * ψ k i m) * v m
        = ∑ l : ι, ∑ m : ι,
            (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ I n k, v l * (ψ k i l * ψ k i m * v m) := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [mul_assoc ((n : ℝ)⁻¹) _ (v m), mul_left_comm (v l) (n : ℝ)⁻¹, Finset.sum_mul,
            Finset.mul_sum]
          refine congrArg ((n : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
          rw [Finset.sum_mul, Finset.mul_sum]
      _ = (n : ℝ)⁻¹ * ∑ l : ι, ∑ m : ι,
            ∑ k : Fin K, ∑ i ∈ I n k, v l * (ψ k i l * ψ k i m * v m) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
      _ = (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ I n k,
            ∑ l : ι, v l * ∑ m : ι, ψ k i l * ψ k i m * v m := by
          congr 1
          have h1 : (∑ l : ι, ∑ m : ι, ∑ k : Fin K, ∑ i ∈ I n k,
                v l * (ψ k i l * ψ k i m * v m)) =
              ∑ l : ι, ∑ k : Fin K, ∑ m : ι, ∑ i ∈ I n k,
                v l * (ψ k i l * ψ k i m * v m) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          have h2 : (∑ l : ι, ∑ k : Fin K, ∑ m : ι, ∑ i ∈ I n k,
                v l * (ψ k i l * ψ k i m * v m)) =
              ∑ k : Fin K, ∑ l : ι, ∑ m : ι, ∑ i ∈ I n k,
                v l * (ψ k i l * ψ k i m * v m) := Finset.sum_comm
          have h3 : (∑ k : Fin K, ∑ l : ι, ∑ m : ι, ∑ i ∈ I n k,
                v l * (ψ k i l * ψ k i m * v m)) =
              ∑ k : Fin K, ∑ l : ι, ∑ i ∈ I n k, ∑ m : ι,
                v l * (ψ k i l * ψ k i m * v m) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          have h4 : (∑ k : Fin K, ∑ l : ι, ∑ i ∈ I n k, ∑ m : ι,
                v l * (ψ k i l * ψ k i m * v m)) =
              ∑ k : Fin K, ∑ i ∈ I n k, ∑ l : ι, ∑ m : ι,
                v l * (ψ k i l * ψ k i m * v m) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          rw [h1, h2, h3, h4]
          refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
            Finset.sum_congr rfl fun l _ ↦ ?_
          rw [← Finset.mul_sum]
      _ = (n : ℝ)⁻¹ * ∑ k : Fin K, ∑ i ∈ I n k, (∑ l : ι, v l * ψ k i l) ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ hexp k i
  rw [hsum]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Conditional residual variance `Var_P(Y | X, Z) = E_P[(Y - f_P(X, Z))^2 | X, Z]`
on the observation space `ℝ × EuclideanSpace ℝ ι × 𝒵`. -/
noncomputable def condResidualVar [MeasurableSpace 𝒵]
    (P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵))
    (f_P : EuclideanSpace ℝ ι → 𝒵 → ℝ) :
    ℝ × EuclideanSpace ℝ ι × 𝒵 → ℝ :=
  P_obs[fun yxz ↦ (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2 |
    MeasurableSpace.comap Prod.snd inferInstance]

/-- Definitional unfolding of `condResidualVar`. -/
theorem condResidualVar_def [MeasurableSpace 𝒵]
    (P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵))
    (f_P : EuclideanSpace ℝ ι → 𝒵 → ℝ) :
    condResidualVar P_obs f_P =
      P_obs[fun yxz ↦ (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2 |
        MeasurableSpace.comap Prod.snd inferInstance] := by rfl

/-- Conditional regression `L²` error `A_f = ∫⁻ (f_P(X, Z) - fHat(X, Z))² dP_obs`. -/
noncomputable def apeErrorA_f [MeasurableSpace 𝒵]
    (P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵))
    (f_P fHat : EuclideanSpace ℝ ι → 𝒵 → ℝ) : ℝ≥0∞ :=
  ∫⁻ yxz, ENNReal.ofReal ((f_P yxz.2.1 yxz.2.2 - fHat yxz.2.1 yxz.2.2) ^ 2) ∂P_obs

/-- Definitional unfolding of `apeErrorA_f`. -/
theorem apeErrorA_f_def [MeasurableSpace 𝒵]
    (P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵))
    (f_P fHat : EuclideanSpace ℝ ι → 𝒵 → ℝ) :
    apeErrorA_f P_obs f_P fHat =
      ∫⁻ yxz, ENNReal.ofReal ((f_P yxz.2.1 yxz.2.2 - fHat yxz.2.1 yxz.2.2) ^ 2) ∂P_obs := by rfl

/-- Conditional score `L²` error `A_ρ = max_j ∫⁻ (ρ_{P,j}(X, Z) - rhoHat_j(X, Z))² dP_obs`. -/
noncomputable def apeErrorA_rho [Fintype ι] [MeasurableSpace 𝒵]
    (P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵))
    (ρ_P ρHat : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  Finset.univ.sup fun j : ι ↦
    ∫⁻ yxz, ENNReal.ofReal ((ρ_P yxz.2.1 yxz.2.2 j - ρHat yxz.2.1 yxz.2.2 j) ^ 2) ∂P_obs

/-- Definitional unfolding of `apeErrorA_rho`. -/
theorem apeErrorA_rho_def [Fintype ι] [MeasurableSpace 𝒵]
    (P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵))
    (ρ_P ρHat : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι) :
    apeErrorA_rho P_obs ρ_P ρHat =
      Finset.univ.sup fun j : ι ↦
        ∫⁻ yxz, ENNReal.ofReal ((ρ_P yxz.2.1 yxz.2.2 j - ρHat yxz.2.1 yxz.2.2 j) ^ 2) ∂P_obs := by
  rfl

/-- Conditional score-weighted gradient error
`E_f = max_j ∫⁻ (∇_j f_P - ∇_j fHat + ρ_{P,j} (f_P - fHat))² dP_obs`. -/
noncomputable def apeErrorE_f [Fintype ι] [MeasurableSpace 𝒵]
    (P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵))
    (f_P fHat : EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (ρ_P : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  Finset.univ.sup fun j : ι ↦
    ∫⁻ yxz, ENNReal.ofReal ((condGrad f_P yxz.2.1 yxz.2.2 j -
      condGrad fHat yxz.2.1 yxz.2.2 j +
      ρ_P yxz.2.1 yxz.2.2 j * (f_P yxz.2.1 yxz.2.2 - fHat yxz.2.1 yxz.2.2)) ^ 2) ∂P_obs

/-- Definitional unfolding of `apeErrorE_f`. -/
theorem apeErrorE_f_def [Fintype ι] [MeasurableSpace 𝒵]
    (P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵))
    (f_P fHat : EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (ρ_P : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι) :
    apeErrorE_f P_obs f_P fHat ρ_P =
      Finset.univ.sup fun j : ι ↦
        ∫⁻ yxz, ENNReal.ofReal ((condGrad f_P yxz.2.1 yxz.2.2 j -
          condGrad fHat yxz.2.1 yxz.2.2 j +
          ρ_P yxz.2.1 yxz.2.2 j * (f_P yxz.2.1 yxz.2.2 - fHat yxz.2.1 yxz.2.2)) ^ 2) ∂P_obs := by
  rfl

/-- Conditional variance-weighted score error
`E_ρ = max_j ∫⁻ (ρ_{P,j}(X, Z) - rhoHat_j(X, Z))² Var_P(Y | X, Z) dP_obs`. -/
noncomputable def apeErrorE_rho [Fintype ι] [MeasurableSpace 𝒵]
    (P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵))
    (f_P : EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (ρ_P ρHat : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  Finset.univ.sup fun j : ι ↦
    ∫⁻ yxz, ENNReal.ofReal
      ((ρ_P yxz.2.1 yxz.2.2 j - ρHat yxz.2.1 yxz.2.2 j) ^ 2 *
        condResidualVar P_obs f_P yxz) ∂P_obs

/-- Definitional unfolding of `apeErrorE_rho`. -/
theorem apeErrorE_rho_def [Fintype ι] [MeasurableSpace 𝒵]
    (P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵))
    (f_P : EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (ρ_P ρHat : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι) :
    apeErrorE_rho P_obs f_P ρ_P ρHat =
      Finset.univ.sup fun j : ι ↦
        ∫⁻ yxz, ENNReal.ofReal
          ((ρ_P yxz.2.1 yxz.2.2 j - ρHat yxz.2.1 yxz.2.2 j) ^ 2 *
            condResidualVar P_obs f_P yxz) ∂P_obs := by
  rfl

/-- Residual-square form of `E_ρ`:
`max_j ∫⁻ (ρ_{P,j}(X, Z) - rhoHat_j(X, Z))² (Y - f_P(X, Z))² dP_obs`. -/
noncomputable def apeErrorE_rho_obs [Fintype ι] [MeasurableSpace 𝒵]
    (P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵))
    (f_P : EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (ρ_P ρHat : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  Finset.univ.sup fun j : ι ↦
    ∫⁻ yxz, ENNReal.ofReal
      ((ρ_P yxz.2.1 yxz.2.2 j - ρHat yxz.2.1 yxz.2.2 j) ^ 2 *
        (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2) ∂P_obs

/-- Definitional unfolding of `apeErrorE_rho_obs`. -/
theorem apeErrorE_rho_obs_def [Fintype ι] [MeasurableSpace 𝒵]
    (P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵))
    (f_P : EuclideanSpace ℝ ι → 𝒵 → ℝ)
    (ρ_P ρHat : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι) :
    apeErrorE_rho_obs P_obs f_P ρ_P ρHat =
      Finset.univ.sup fun j : ι ↦
        ∫⁻ yxz, ENNReal.ofReal
          ((ρ_P yxz.2.1 yxz.2.2 j - ρHat yxz.2.1 yxz.2.2 j) ^ 2 *
            (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2) ∂P_obs := by
  rfl

/-- Monotone-truncation identity showing `apeErrorE_rho = apeErrorE_rho_obs` whenever
`(Y - f_P(X, Z))²` is `P_obs`-integrable and `ρ_P - rhoHat` is `(P_obs.map Prod.snd)`-measurable,
without requiring global integrability of `(ρ_{P,j} - rhoHat_j)² (Y - f_P)²`. -/
theorem apeErrorE_rho_eq_obs [Fintype ι] [MeasurableSpace 𝒵]
    {P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)} [IsFiniteMeasure P_obs]
    {f_P : EuclideanSpace ℝ ι → 𝒵 → ℝ}
    {ρ_P ρHat : EuclideanSpace ℝ ι → 𝒵 → EuclideanSpace ℝ ι}
    (hxi_sq : Integrable (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦
      (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2) P_obs)
    (hdiff_aem : ∀ j, AEMeasurable
      (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ ρ_P xz.1 xz.2 j - ρHat xz.1 xz.2 j)
      (P_obs.map Prod.snd)) :
    apeErrorE_rho P_obs f_P ρ_P ρHat = apeErrorE_rho_obs P_obs f_P ρ_P ρHat := by
  classical
  dsimp only [apeErrorE_rho, apeErrorE_rho_obs]
  refine Finset.sup_congr rfl fun j _ ↦ ?_
  let g0 : EuclideanSpace ℝ ι × 𝒵 → ℝ := fun xz ↦ (ρ_P xz.1 xz.2 j - ρHat xz.1 xz.2 j) ^ 2
  have hg0_aem : AEMeasurable g0 (P_obs.map Prod.snd) := (hdiff_aem j).pow_const 2
  let g_m : EuclideanSpace ℝ ι × 𝒵 → ℝ := hg0_aem.mk g0
  have hg_m_meas : Measurable g_m := hg0_aem.measurable_mk
  have hg_ae : (fun yxz : ℝ × EuclideanSpace ℝ ι × 𝒵 ↦ g0 yxz.2) =ᵐ[P_obs]
      fun yxz ↦ g_m yxz.2 := ae_of_ae_map measurable_snd.aemeasurable hg0_aem.ae_eq_mk
  let h : ℕ → ℝ × EuclideanSpace ℝ ι × 𝒵 → ℝ := fun k yxz ↦ min (max (g_m yxz.2) 0) (k : ℝ)
  have hh_meas (k : ℕ) :
      Measurable[MeasurableSpace.comap
          (Prod.snd : ℝ × EuclideanSpace ℝ ι × 𝒵 → EuclideanSpace ℝ ι × 𝒵) inferInstance]
        (h k) :=
    ((hg_m_meas.max measurable_const).min measurable_const).comp (comap_measurable Prod.snd)
  have hh_bdd (k : ℕ) (yxz : ℝ × EuclideanSpace ℝ ι × 𝒵) : 0 ≤ h k yxz ∧ h k yxz ≤ k :=
    ⟨le_min (le_max_right _ _) (Nat.cast_nonneg k), min_le_right _ _⟩
  have hvar_nn : 0 ≤ᵐ[P_obs] condResidualVar P_obs f_P :=
    condExp_nonneg (.of_forall fun _ ↦ sq_nonneg _)
  have hvar_int : Integrable (condResidualVar P_obs f_P) P_obs := integrable_condExp
  have heq_k (k : ℕ) :
      ∫⁻ yxz, ENNReal.ofReal (h k yxz * condResidualVar P_obs f_P yxz) ∂P_obs =
        ∫⁻ yxz, ENNReal.ofReal (h k yxz * (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2) ∂P_obs := by
    have hL_int : Integrable (fun yxz ↦ h k yxz * condResidualVar P_obs f_P yxz) P_obs := by
      refine hvar_int.bdd_mul (c := (k : ℝ))
        ((hh_meas k).mono measurable_snd.comap_le le_rfl).aestronglyMeasurable
        (.of_forall fun yxz ↦ ?_)
      rw [Real.norm_of_nonneg (hh_bdd k yxz).1]
      exact (hh_bdd k yxz).2
    have hR_int : Integrable (fun yxz ↦ h k yxz * (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2) P_obs := by
      refine hxi_sq.bdd_mul (c := (k : ℝ))
        ((hh_meas k).mono measurable_snd.comap_le le_rfl).aestronglyMeasurable
        (.of_forall fun yxz ↦ ?_)
      rw [Real.norm_of_nonneg (hh_bdd k yxz).1]
      exact (hh_bdd k yxz).2
    have hL_eq : ∫⁻ yxz, ENNReal.ofReal (h k yxz * condResidualVar P_obs f_P yxz) ∂P_obs =
        ENNReal.ofReal (∫ yxz, h k yxz * condResidualVar P_obs f_P yxz ∂P_obs) := by
      have hnn : 0 ≤ᵐ[P_obs] fun yxz ↦ h k yxz * condResidualVar P_obs f_P yxz :=
        hvar_nn.mono fun yxz hyxz ↦ mul_nonneg (hh_bdd k yxz).1 hyxz
      exact (ofReal_integral_eq_lintegral_ofReal hL_int hnn).symm
    have hR_eq : ∫⁻ yxz, ENNReal.ofReal (h k yxz * (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2) ∂P_obs =
        ENNReal.ofReal (∫ yxz, h k yxz * (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2 ∂P_obs) :=
      (ofReal_integral_eq_lintegral_ofReal hR_int
        (.of_forall fun yxz ↦ mul_nonneg (hh_bdd k yxz).1 (sq_nonneg _))).symm
    rw [hL_eq, hR_eq]
    congr 1
    have hpull := condExp_mul_of_stronglyMeasurable_left
      ((hh_meas k).stronglyMeasurable) (hR_int.congr (.of_forall fun _ ↦ rfl)) hxi_sq
    have hpull' : (fun yxz ↦ h k yxz * condResidualVar P_obs f_P yxz) =ᵐ[P_obs]
        P_obs[fun y ↦ h k y * (y.1 - f_P y.2.1 y.2.2) ^ 2 |
          MeasurableSpace.comap Prod.snd inferInstance] := by
      filter_upwards [hpull] with yxz hyxz
      exact hyxz.symm
    calc ∫ yxz, h k yxz * condResidualVar P_obs f_P yxz ∂P_obs
        = ∫ yxz, P_obs[fun y ↦ h k y * (y.1 - f_P y.2.1 y.2.2) ^ 2 |
            MeasurableSpace.comap Prod.snd inferInstance] yxz ∂P_obs :=
          integral_congr_ae hpull'
      _ = ∫ yxz, h k yxz * (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2 ∂P_obs :=
          integral_condExp measurable_snd.comap_le
  have hsupL :
      ⨆ k : ℕ, (fun yxz ↦ ENNReal.ofReal (h k yxz * condResidualVar P_obs f_P yxz)) =ᵐ[P_obs]
      fun yxz ↦ ENNReal.ofReal (g0 yxz.2 * condResidualVar P_obs f_P yxz) := by
    filter_upwards [hg_ae, hvar_nn] with yxz hgy hyxz
    have hg0_nn : 0 ≤ g0 yxz.2 := sq_nonneg _
    have hgm_eq : max (g_m yxz.2) 0 = g0 yxz.2 := by rw [← hgy]; exact max_eq_left hg0_nn
    obtain ⟨K, hK⟩ := exists_nat_ge (g0 yxz.2)
    have hi : ∀ k ≥ K, h k yxz = g0 yxz.2 := fun k hk ↦ by
      dsimp only [h]; rw [hgm_eq]; exact min_eq_left (hK.trans (Nat.cast_le.mpr hk))
    have hmon : ∀ k : ℕ, ENNReal.ofReal (h k yxz * condResidualVar P_obs f_P yxz) ≤
        ENNReal.ofReal (g0 yxz.2 * condResidualVar P_obs f_P yxz) := fun k ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (by dsimp only [h]; rw [hgm_eq]; exact min_le_left _ _) hyxz)
    simp only [iSup_apply]
    exact le_antisymm (iSup_le hmon) (le_iSup_of_le K (by rw [hi K le_rfl]))
  have hsupR :
      ⨆ k : ℕ, (fun yxz ↦ ENNReal.ofReal (h k yxz * (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2)) =ᵐ[P_obs]
      fun yxz ↦ ENNReal.ofReal (g0 yxz.2 * (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2) := by
    filter_upwards [hg_ae] with yxz hgy
    have hg0_nn : 0 ≤ g0 yxz.2 := sq_nonneg _
    have hgm_eq : max (g_m yxz.2) 0 = g0 yxz.2 := by rw [← hgy]; exact max_eq_left hg0_nn
    obtain ⟨K, hK⟩ := exists_nat_ge (g0 yxz.2)
    have hi : ∀ k ≥ K, h k yxz = g0 yxz.2 := fun k hk ↦ by
      dsimp only [h]; rw [hgm_eq]; exact min_eq_left (hK.trans (Nat.cast_le.mpr hk))
    have hmon : ∀ k : ℕ, ENNReal.ofReal (h k yxz * (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2) ≤
        ENNReal.ofReal (g0 yxz.2 * (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2) := fun k ↦
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (by dsimp only [h]; rw [hgm_eq]; exact min_le_left _ _) (sq_nonneg _))
    simp only [iSup_apply]
    exact le_antisymm (iSup_le hmon) (le_iSup_of_le K (by rw [hi K le_rfl]))
  have hmonoL : Monotone fun k yxz ↦ ENNReal.ofReal (h k yxz * condResidualVar P_obs f_P yxz) := by
    intro a b hab yxz
    by_cases hy : 0 ≤ condResidualVar P_obs f_P yxz
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hy)
      exact min_le_min_left _ (Nat.cast_le.mpr hab)
    · have hle : condResidualVar P_obs f_P yxz ≤ 0 := (not_le.mp hy).le
      dsimp only
      rw [ENNReal.ofReal_eq_zero.mpr (mul_nonpos_of_nonneg_of_nonpos (hh_bdd a yxz).1 hle)]
      exact zero_le
  have hmonoR : Monotone fun k yxz ↦
      ENNReal.ofReal (h k yxz * (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2) := fun a b hab yxz ↦
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (min_le_min_left _ (Nat.cast_le.mpr hab)) (sq_nonneg _))
  have haeL (k : ℕ) : AEMeasurable
      (fun yxz ↦ ENNReal.ofReal (h k yxz * condResidualVar P_obs f_P yxz)) P_obs :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hh_meas k).mono measurable_snd.comap_le le_rfl).aemeasurable.mul hvar_int.aemeasurable)
  have haeR (k : ℕ) : AEMeasurable
      (fun yxz ↦ ENNReal.ofReal (h k yxz * (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2)) P_obs :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((hh_meas k).mono measurable_snd.comap_le le_rfl).aemeasurable.mul
        hxi_sq.aemeasurable)
  calc ∫⁻ yxz, ENNReal.ofReal (g0 yxz.2 * condResidualVar P_obs f_P yxz) ∂P_obs
      = ∫⁻ yxz, ⨆ k : ℕ, ENNReal.ofReal (h k yxz * condResidualVar P_obs f_P yxz) ∂P_obs := by
          refine lintegral_congr_ae ?_
          filter_upwards [hsupL] with yxz hyxz
          simpa only [iSup_apply] using hyxz.symm
    _ = ⨆ k : ℕ, ∫⁻ yxz, ENNReal.ofReal (h k yxz * condResidualVar P_obs f_P yxz) ∂P_obs :=
          lintegral_iSup' haeL (.of_forall fun yxz a b hab ↦ hmonoL hab yxz)
    _ = ⨆ k : ℕ, ∫⁻ yxz, ENNReal.ofReal (h k yxz * (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2) ∂P_obs :=
          iSup_congr heq_k
    _ = ∫⁻ yxz, ⨆ k : ℕ, ENNReal.ofReal (h k yxz * (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2) ∂P_obs :=
          (lintegral_iSup' haeR (.of_forall fun yxz a b hab ↦ hmonoR hab yxz)).symm
    _ = ∫⁻ yxz, ENNReal.ofReal (g0 yxz.2 * (yxz.1 - f_P yxz.2.1 yxz.2.2) ^ 2) ∂P_obs := by
          refine lintegral_congr_ae ?_
          filter_upwards [hsupR] with yxz hyxz
          simpa only [iSup_apply] using hyxz

end Definitions

/-! ### 2. Independent-Split Markov and Conditional Second-Moment Helpers -/

section ConditionalMarkovHelpers

/-- Single-step product Markov tail bound for independent components `U : Ω → α` and `V : Ω → β`
without requiring `α, β` to be independent of `n`. -/
private lemma indepFun_markov_lintegral_bound {Ω α β : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → α} {V : Ω → β}
    (hU : AEMeasurable U μ) (hV : AEMeasurable V μ) (hIndep : IndepFun U V μ)
    {F : α × β → ℝ} (hF : AEMeasurable F ((μ.map U).prod (μ.map V)))
    {q ε η : ℝ} (hq : 0 < q) (hε : 0 < ε) (hη : 0 < η) :
    μ.real {ω | ε < |F (U ω, V ω)|} ≤
      (ε ^ q)⁻¹ * η +
        μ.real {ω | ENNReal.ofReal η < ∫⁻ v, ENNReal.ofReal (|F (U ω, v)| ^ q) ∂(μ.map V)} := by
  let PU : Measure α := μ.map U
  let PV : Measure β := μ.map V
  have hmap_prod : μ.map (fun ω ↦ (U ω, V ω)) = PU.prod PV :=
    hIndep.map_prod_eq_prod_map_map hU hV
  let C : ℝ≥0∞ := ENNReal.ofReal (ε ^ q)
  have hεq_pos : 0 < ε ^ q := Real.rpow_pos_of_pos hε q
  let f : α × β → ℝ≥0∞ := fun z ↦ min (ENNReal.ofReal (|F z| ^ q)) C
  have hf_meas : AEMeasurable f (PU.prod PV) :=
    ((ENNReal.measurable_ofReal.comp
      ((continuous_abs.rpow_const (fun _ ↦ Or.inr hq.le)).measurable)).comp_aemeasurable hF).min
      aemeasurable_const
  let L : α → ℝ≥0∞ := fun u ↦ ∫⁻ v, ENNReal.ofReal (|F (u, v)| ^ q) ∂PV
  let L_m : α → ℝ≥0∞ := fun u ↦ ∫⁻ v, ENNReal.ofReal (|(hF.mk F) (u, v)| ^ q) ∂PV
  have hL_ae : L =ᵐ[PU] L_m := by
    have hae_prod : (fun z : α × β ↦ ENNReal.ofReal (|F z| ^ q)) =ᵐ[PU.prod PV]
        fun z ↦ ENNReal.ofReal (|(hF.mk F) z| ^ q) :=
      hF.ae_eq_mk.mono fun z hz ↦ by dsimp; rw [hz]
    filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with u hu
    exact lintegral_congr_ae hu
  have hLm_meas : Measurable L_m :=
    show Measurable (fun u ↦ ∫⁻ v, ENNReal.ofReal (|(hF.mk F) (u, v)| ^ q) ∂PV) from
      Measurable.lintegral_prod_right' <|
        ENNReal.measurable_ofReal.comp
          (((continuous_abs.rpow_const (fun _ ↦ Or.inr hq.le)).measurable).comp hF.measurable_mk)
  let T : Set α := {u | ENNReal.ofReal η < L_m u}
  have hT_meas : MeasurableSet T := measurableSet_lt measurable_const hLm_meas
  let g_pow : α × β → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (|(hF.mk F) z| ^ q)
  have hg_pow_meas : Measurable g_pow :=
    ENNReal.measurable_ofReal.comp
      (((continuous_abs.rpow_const (fun _ ↦ Or.inr hq.le)).measurable).comp hF.measurable_mk)
  let fm_g : α × β → ℝ≥0∞ := fun z ↦ min (g_pow z) C
  have hfm_g_meas : Measurable fm_g := hg_pow_meas.min measurable_const
  have hsub_m : {z : α × β | ε < |(hF.mk F) z|} ⊆ {z : α × β | C ≤ fm_g z} := fun z hz ↦
    le_min (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hε.le (le_of_lt hz) hq.le)) le_rfl
  have hmarkov : C * (PU.prod PV) {z | ε < |(hF.mk F) z|} ≤ ∫⁻ z, fm_g z ∂(PU.prod PV) :=
    (mul_le_mul_right (measure_mono hsub_m) C).trans
      (mul_meas_ge_le_lintegral₀ hfm_g_meas.aemeasurable C)
  have htonelli : ∫⁻ z, fm_g z ∂(PU.prod PV) = ∫⁻ u, (∫⁻ v, fm_g (u, v) ∂PV) ∂PU :=
    lintegral_prod fm_g hfm_g_meas.aemeasurable
  have hinner (u : α) : ∫⁻ v, fm_g (u, v) ∂PV ≤ min (L_m u) C :=
    le_min (lintegral_mono fun _ ↦ min_le_left _ _)
      ((lintegral_mono fun _ ↦ min_le_right _ _).trans_eq (by simp))
  have hsplit : ∫⁻ u, min (L_m u) C ∂PU ≤ ENNReal.ofReal η + C * PU T := by
    have hpt (u : α) : min (L_m u) C ≤ ENNReal.ofReal η + T.indicator (fun _ ↦ C) u := by
      by_cases hu : u ∈ T
      · rw [Set.indicator_of_mem hu]; exact (min_le_right _ _).trans le_add_self
      · rw [Set.indicator_of_notMem hu, add_zero]; exact (min_le_left _ _).trans (not_lt.mp hu)
    calc ∫⁻ u, min (L_m u) C ∂PU
        ≤ ∫⁻ u, (ENNReal.ofReal η + T.indicator (fun _ ↦ C) u) ∂PU := lintegral_mono hpt
      _ = (∫⁻ _ : α, ENNReal.ofReal η ∂PU) + ∫⁻ u, T.indicator (fun _ ↦ C) u ∂PU :=
          lintegral_add_left measurable_const _
      _ ≤ ENNReal.ofReal η + C * PU T := by
          simp only [lintegral_const, measure_univ, mul_one]
          gcongr
          exact lintegral_indicator_const_le T C
  have henn : C * (PU.prod PV) {z | ε < |(hF.mk F) z|} ≤ ENNReal.ofReal η + C * PU T :=
    hmarkov.trans (htonelli ▸ (lintegral_mono hinner).trans hsplit)
  have hreal := ENNReal.toReal_mono (by finiteness) henn
  rw [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.ofReal_ne_top (by finiteness),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal hεq_pos.le, ENNReal.toReal_ofReal hη.le] at hreal
  change ε ^ q * (PU.prod PV).real {z | ε < |(hF.mk F) z|} ≤ η + ε ^ q * PU.real T at hreal
  have hlhs_eq : μ.real {ω | ε < |F (U ω, V ω)|} =
      (PU.prod PV).real {z | ε < |(hF.mk F) z|} := by
    have hm1 : MeasurableSet {z : α × β | ε < |(hF.mk F) z|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp hF.measurable_mk)
    have hae_ω : (fun ω ↦ F (U ω, V ω)) =ᵐ[μ] fun ω ↦ (hF.mk F) (U ω, V ω) :=
      ae_of_ae_map (hU.prodMk hV)
        (show F =ᵐ[μ.map (fun ω ↦ (U ω, V ω))] hF.mk F from by rw [hmap_prod]; exact hF.ae_eq_mk)
    have hpre : {ω | ε < |F (U ω, V ω)|} =ᵐ[μ]
        (fun ω ↦ (U ω, V ω)) ⁻¹' {z | ε < |(hF.mk F) z|} := by
      filter_upwards [hae_ω] with ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, hω]
    rw [measureReal_congr hpre, measureReal_def,
      ← Measure.map_apply_of_aemeasurable (hU.prodMk hV) hm1, hmap_prod, ← measureReal_def]
  have hrhs_eq : PU.real T =
      μ.real {ω | ENNReal.ofReal η < ∫⁻ v, ENNReal.ofReal (|F (U ω, v)| ^ q) ∂PV} := by
    have hpre : U ⁻¹' T =ᵐ[μ]
        {ω | ENNReal.ofReal η < ∫⁻ v, ENNReal.ofReal (|F (U ω, v)| ^ q) ∂PV} := by
      filter_upwards [ae_of_ae_map hU hL_ae] with ω hω
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, L_m, L] at hω ⊢
      rw [hω]
    rw [← measureReal_congr hpre, measureReal_def, Measure.map_apply_of_aemeasurable hU hT_meas,
      ← measureReal_def]
  rw [← hlhs_eq, hrhs_eq] at hreal
  calc μ.real {ω | ε < |F (U ω, V ω)|}
      = (ε ^ q)⁻¹ * (ε ^ q * μ.real {ω | ε < |F (U ω, V ω)|}) := by
        rw [← mul_assoc, inv_mul_cancel₀ hεq_pos.ne', one_mul]
    _ ≤ (ε ^ q)⁻¹ * (η + ε ^ q * μ.real
          {ω | ENNReal.ofReal η < ∫⁻ v, ENNReal.ofReal (|F (U ω, v)| ^ q) ∂PV}) :=
        mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = (ε ^ q)⁻¹ * η +
          μ.real {ω | ENNReal.ofReal η < ∫⁻ v, ENNReal.ofReal (|F (U ω, v)| ^ q) ∂PV} := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hεq_pos.ne', one_mul]

/-- A real `IsLittleOUniform` conclusion follows from an `IsLittleOUniformENNReal` conditional
`q`-th moment bound under any independent fold split `(U p n, V p n)` (no global integrability
assumed outside the conditional moment). -/
private lemma isLittleOUniform_of_indep_lintegral_rpow {κ Ω : Type*} {α β : ℕ → Type*}
    [MeasurableSpace Ω] [∀ n, MeasurableSpace (α n)] [∀ n, MeasurableSpace (β n)]
    {P : κ → Measure Ω} [∀ p, IsProbabilityMeasure (P p)]
    {U : ∀ n, Ω → α n} {V : ∀ n, Ω → β n}
    (hU : ∀ p n, AEMeasurable (U n) (P p)) (hV : ∀ p n, AEMeasurable (V n) (P p))
    (hIndep : ∀ p n, IndepFun (U n) (V n) (P p))
    {F : κ → ∀ n, α n × β n → ℝ}
    (hF : ∀ p n, AEMeasurable (F p n) (((P p).map (U n)).prod ((P p).map (V n))))
    {q : ℝ} (hq : 0 < q)
    (hcond : IsLittleOUniformENNReal P
      (fun p n ω ↦ ∫⁻ v, ENNReal.ofReal (|F p n (U n ω, v)| ^ q) ∂((P p).map (V n)))) :
    IsLittleOUniform P (fun p n ω ↦ F p n (U n ω, V n ω)) := by
  rw [isLittleOUniformENNReal_iff] at hcond
  rw [isLittleOUniform_iff]
  intro ε hε δ hδ
  let η : ℝ := δ * ε ^ q / 2
  have hη_pos : 0 < η := by positivity
  obtain ⟨N, hN⟩ := hcond η hη_pos (δ / 2) (half_pos hδ)
  refine ⟨N, fun n hn p ↦ ?_⟩
  have hbound := indepFun_markov_lintegral_bound (hU p n) (hV p n) (hIndep p n)
    (hF p n) hq hε hη_pos
  have hεq_pos : 0 < ε ^ q := Real.rpow_pos_of_pos hε q
  have hhalf : (ε ^ q)⁻¹ * η = δ / 2 := by dsimp only [η]; field_simp [hεq_pos.ne']
  have hlt := hN n hn p
  simp only [Real.norm_eq_abs]
  linarith

private lemma memLp_finset_sum_real {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} {p : ℝ≥0∞}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_finset_sum_real {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset κ) {f : κ → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      have hint_s : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
        integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
        ext ω; exact Finset.sum_insert ha
      rw [heq, integral_add (hf a (Finset.mem_insert_self a s)) hint_s, Finset.sum_insert ha,
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Variance of a sum over an in-fold set `S ⊆ Finset.range n` of i.i.d. mean-zero terms
evaluated at an out-of-fold realization `d`. -/
theorem lintegral_sum_sq_infold_le {Ω ι_obs : Type*}
    [MeasurableSpace Ω] [MeasurableSpace ι_obs]
    {μ : Measure Ω}
    {obs : ℕ → Ω → ι_obs} {S : Finset ℕ}
    (hIndep : iIndepFun obs μ)
    (hIdent : ∀ i, IdentDistrib (obs i) (obs 0) μ μ)
    (hobs_meas : ∀ i, Measurable (obs i))
    {g : ι_obs → ℝ}
    (hg_aem : AEMeasurable g (μ.map (obs 0)))
    (hg_sq : Integrable (fun x ↦ g x ^ 2) (μ.map (obs 0)))
    (hg_mean : ∫ x, g x ∂(μ.map (obs 0)) = 0)
    (n : ℕ) (hn : S.card ≤ n) :
    ∫⁻ v : (↥S → ι_obs), ENNReal.ofReal (((Real.sqrt (n : ℝ))⁻¹ * ∑ i : ↥S, g (v i)) ^ 2)
        ∂(μ.map (fun ω (i : ↥S) ↦ obs i.1 ω)) ≤
      ENNReal.ofReal (∫ x, g x ^ 2 ∂(μ.map (obs 0))) := by
  let P₀ : Measure ι_obs := μ.map (obs 0)
  let V : Ω → (↥S → ι_obs) := fun ω i ↦ obs i.1 ω
  have hV_meas : Measurable V := Measurable.of_eval fun i ↦ hobs_meas i.1
  have hg_aem_i (i : ℕ) : AEMeasurable g (μ.map (obs i)) := by
    rw [(hIdent i).map_eq]; exact hg_aem
  have hg_aesm_i (i : ℕ) : AEStronglyMeasurable g (μ.map (obs i)) :=
    (hg_aem_i i).aestronglyMeasurable
  have hg_obs_sq (i : ℕ) : Integrable (fun ω ↦ g (obs i ω) ^ 2) μ := by
    have hm1 : Integrable (fun x ↦ g x ^ 2) (μ.map (obs i)) := by
      rw [(hIdent i).map_eq]; exact hg_sq
    exact (integrable_map_measure hm1.aestronglyMeasurable (hobs_meas i).aemeasurable).mp hm1
  have hg_obs_mean (i : ℕ) : ∫ ω, g (obs i ω) ∂μ = 0 := by
    calc ∫ ω, g (obs i ω) ∂μ = ∫ x, g x ∂(μ.map (obs i)) :=
          (integral_map (hobs_meas i).aemeasurable (hg_aesm_i i)).symm
      _ = ∫ x, g x ∂P₀ := by rw [(hIdent i).map_eq]
      _ = 0 := hg_mean
  have hF_aem : AEMeasurable (fun v : ↥S → ι_obs ↦
      ((Real.sqrt (n : ℝ))⁻¹ * ∑ i : ↥S, g (v i)) ^ 2) (μ.map V) := by
    have hcoord (i : ↥S) : AEMeasurable (fun v : ↥S → ι_obs ↦ g (v i)) (μ.map V) := by
      have heq : (μ.map V).map (fun v : ↥S → ι_obs ↦ v i) = P₀ := by
        rw [Measure.map_map (measurable_pi_apply i) hV_meas]
        exact (hIdent i.1).map_eq
      have hqmp : QuasiMeasurePreserving (fun v : ↥S → ι_obs ↦ v i) (μ.map V) P₀ :=
        ⟨(measurable_pi_apply i).aemeasurable, heq ▸ Measure.AbsolutelyContinuous.rfl⟩
      exact hg_aem.comp_quasiMeasurePreserving hqmp
    have hsum := Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hcoord i
    exact (hsum.const_mul _).pow_const 2
  have hF_sq : Integrable (fun v : ↥S → ι_obs ↦
      ((Real.sqrt (n : ℝ))⁻¹ * ∑ i : ↥S, g (v i)) ^ 2) (μ.map V) := by
    rw [integrable_map_measure hF_aem.aestronglyMeasurable hV_meas.aemeasurable]
    have hsum_lp : MemLp (fun ω ↦ ∑ i : ↥S, g (obs i.1 ω)) 2 μ :=
      memLp_finset_sum_real Finset.univ fun i _ ↦
        (memLp_two_iff_integrable_sq
          ((hg_aesm_i i.1).comp_measurable (hobs_meas i.1))).mpr (hg_obs_sq i.1)
    have hscaled : MemLp (fun ω ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ i : ↥S, g (obs i.1 ω)) 2 μ :=
      hsum_lp.const_mul _
    exact (memLp_two_iff_integrable_sq hscaled.aestronglyMeasurable).mp hscaled
  have hint_eq : ∫ v : (↥S → ι_obs),
        ((Real.sqrt (n : ℝ))⁻¹ * ∑ i : ↥S, g (v i)) ^ 2 ∂(μ.map V) =
      ((S.card : ℝ) / n) * ∫ x, g x ^ 2 ∂P₀ := by
    by_cases hn0 : n = 0
    · subst hn0
      have hS0 : S.card = 0 := Nat.le_zero.mp hn
      have hS_empty : S = ∅ := Finset.card_eq_zero.mp hS0
      subst hS_empty
      simp [div_zero]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rw [integral_map hV_meas.aemeasurable hF_sq.aestronglyMeasurable]
    have hsq_exp : (fun ω ↦ ((Real.sqrt (n : ℝ))⁻¹ * ∑ i : ↥S, g (obs i.1 ω)) ^ 2) =
        fun ω ↦ (n : ℝ)⁻¹ * ∑ i : ↥S, ∑ j : ↥S, g (obs i.1 ω) * g (obs j.1 ω) := by
      ext ω
      rw [mul_pow, inv_pow, Real.sq_sqrt hn_pos.le, sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    rw [hsq_exp, integral_const_mul]
    have hprod_int (i j : ↥S) : Integrable (fun ω ↦ g (obs i.1 ω) * g (obs j.1 ω)) μ := by
      have hi : MemLp (fun ω ↦ g (obs i.1 ω)) 2 μ :=
        (memLp_two_iff_integrable_sq ((hg_aesm_i i.1).comp_measurable (hobs_meas i.1))).mpr
          (hg_obs_sq i.1)
      have hj : MemLp (fun ω ↦ g (obs j.1 ω)) 2 μ :=
        (memLp_two_iff_integrable_sq ((hg_aesm_i j.1).comp_measurable (hobs_meas j.1))).mpr
          (hg_obs_sq j.1)
      exact hi.integrable_mul hj
    have hint_row (i : ↥S) : Integrable (fun ω ↦ ∑ j : ↥S, g (obs i.1 ω) * g (obs j.1 ω)) μ :=
      integrable_finset_sum_real Finset.univ fun j _ ↦ hprod_int i j
    rw [integral_finset_sum_real Finset.univ fun i _ ↦ hint_row i]
    have hdiag (i : ↥S) : ∑ j : ↥S, ∫ ω, g (obs i.1 ω) * g (obs j.1 ω) ∂μ = ∫ x, g x ^ 2 ∂P₀ := by
      rw [Finset.sum_eq_single i]
      · simp_rw [← sq]
        rw [← integral_map (hobs_meas i.1).aemeasurable
          (f := fun x ↦ g x ^ 2) (by rw [(hIdent i.1).map_eq]; exact hg_sq.aestronglyMeasurable),
          (hIdent i.1).map_eq]
      · intro j _ hji
        have hne : i.1 ≠ j.1 := fun h ↦ hji (Subtype.ext h.symm)
        have hind : IndepFun (obs i.1) (obs j.1) μ := hIndep.indepFun hne
        have hsplit := hind.integral_fun_comp_mul_comp (hobs_meas i.1).aemeasurable
          (hobs_meas j.1).aemeasurable (hg_aesm_i i.1) (hg_aesm_i j.1)
        have heq_m1 : ∫ ω, g (obs i.1 ω) ∂μ = 0 := hg_obs_mean i.1
        rw [hsplit, heq_m1, zero_mul]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hsum_d : (∑ i : ↥S, ∫ ω, ∑ j : ↥S, g (obs i.1 ω) * g (obs j.1 ω) ∂μ) =
        (S.card : ℝ) * ∫ x, g x ^ 2 ∂P₀ := by
      have hinner : ∀ i : ↥S,
          (∫ ω, ∑ j : ↥S, g (obs i.1 ω) * g (obs j.1 ω) ∂μ) = ∫ x, g x ^ 2 ∂P₀ := fun i ↦ by
        rw [integral_finset_sum_real Finset.univ fun j _ ↦ hprod_int i j]
        exact hdiag i
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [hsum_d, div_eq_mul_inv]; ring
  rw [← ofReal_integral_eq_lintegral_ofReal hF_sq (.of_forall fun _ ↦ sq_nonneg _), hint_eq]
  refine ENNReal.ofReal_le_ofReal ?_
  have hfrac : (S.card : ℝ) / n ≤ 1 := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))]
      exact_mod_cast hn
  exact mul_le_of_le_one_left (integral_nonneg fun _ ↦ sq_nonneg _) hfrac

end ConditionalMarkovHelpers

/-! ### 3. Measurability, Good-Event Markov, and Fold-Remainder Bounds -/

section FoldRemainders

/-- Joint `(volume.prod P_Z)`-`AEMeasurable` regularity of `coordDeriv j (fun u ↦ h u z) x`
when `h` is `AEMeasurable` and coordinate-differentiable along `j` for `P_Z`-a.e. `z`. -/
theorem aemeasurable_coordDeriv {ι 𝒵 : Type*} [Fintype ι]
    [MeasurableSpace 𝒵] {P_Z : Measure 𝒵} [SFinite P_Z]
    {h : EuclideanSpace ℝ ι → 𝒵 → ℝ} (j : ι)
    (hh_aem : AEMeasurable (Function.uncurry h) (volume.prod P_Z))
    (hh_cond : ∀ᵐ z ∂P_Z,
      ∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ h (coordUpdate x j t) z)) :
    AEMeasurable (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ coordDeriv j (fun u ↦ h u xz.2) xz.1)
      (volume.prod P_Z) := by
  classical
  have hae :=
    (Measure.quasiMeasurePreserving_snd
      (μ := (volume : Measure (EuclideanSpace ℝ ι))) (ν := P_Z)).ae hh_cond
  let e_j : EuclideanSpace ℝ ι := EuclideanSpace.single j 1
  let dq : ℕ → EuclideanSpace ℝ ι × 𝒵 → ℝ := fun n xz ↦
    ((n : ℝ) + 1) * (h (xz.1 + (1 / ((n : ℝ) + 1)) • e_j) xz.2 - h xz.1 xz.2)
  have hdq_aem : ∀ n : ℕ, AEMeasurable (dq n) (volume.prod P_Z) := fun n ↦ by
    have hshift : MeasurePreserving
        (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ (xz.1 + (1 / ((n : ℝ) + 1)) • e_j, xz.2))
        (volume.prod P_Z) (volume.prod P_Z) :=
      (measurePreserving_add_right volume ((1 / ((n : ℝ) + 1)) • e_j)).prod
        (MeasurePreserving.id P_Z)
    exact ((hh_aem.comp_quasiMeasurePreserving hshift.quasiMeasurePreserving).sub
      hh_aem).const_mul _
  have hdp_tendsto : ∀ᵐ xz : EuclideanSpace ℝ ι × 𝒵 ∂(volume.prod P_Z),
      Tendsto (fun n ↦ dq n xz) atTop (𝓝 (coordDeriv j (fun u ↦ h u xz.2) xz.1)) := by
    filter_upwards [hae] with xz hxz
    have hslice : HasDerivAt (fun s : ℝ ↦ h (xz.1 + s • e_j) xz.2)
        (coordDeriv j (fun u ↦ h u xz.2) xz.1) 0 := by
      have heq : (fun s : ℝ ↦ h (xz.1 + s • e_j) xz.2) =
          fun s ↦ h (coordUpdate xz.1 j (xz.1 j + s)) xz.2 := by
        ext s; rw [coordUpdate_eq_add_smul]; simp [e_j]
      rw [heq]
      have h1 : HasDerivAt (fun t : ℝ ↦ h (coordUpdate xz.1 j t) xz.2)
          (coordDeriv j (fun u ↦ h u xz.2) xz.1) (xz.1 j + 0) := by
        rw [add_zero, coordDeriv_apply]; exact (hxz xz.1 (xz.1 j)).hasDerivAt
      have h2 : HasDerivAt (fun s : ℝ ↦ xz.1 j + s) 1 0 := (hasDerivAt_id 0).const_add (xz.1 j)
      simpa only [mul_one] using
        show HasDerivAt (fun s : ℝ ↦ h (coordUpdate xz.1 j (xz.1 j + s)) xz.2)
          (coordDeriv j (fun u ↦ h u xz.2) xz.1 * 1) 0 from h1.comp 0 h2
    have hstep : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n ↦ one_div_ne_zero (by positivity)⟩
    refine ((hslice.tendsto_slope_zero).comp hstep).congr fun n ↦ ?_
    simp only [Function.comp_apply, smul_eq_mul, one_div, inv_inv, zero_smul, add_zero, zero_add,
      dq]
  exact aemeasurable_of_tendsto_metrizable_ae' (β := ℝ) hdq_aem hdp_tendsto

/-- Joint `(volume.prod P_Z)`-`AEMeasurable` regularity of `condScore p · · j` when `p` is
`AEMeasurable`, positive, and coordinate-differentiable along `j` for `P_Z`-a.e. `z`. -/
theorem aemeasurable_condScore {ι 𝒵 : Type*} [Fintype ι]
    [MeasurableSpace 𝒵] {P_Z : Measure 𝒵} [SFinite P_Z]
    {p : EuclideanSpace ℝ ι → 𝒵 → ℝ} (j : ι)
    (hp_aem : AEMeasurable (Function.uncurry p) (volume.prod P_Z))
    (hp_cond : ∀ᵐ z ∂P_Z,
      (∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ p (coordUpdate x j t) z)) ∧
        ∀ x : EuclideanSpace ℝ ι, 0 < p x z) :
    AEMeasurable (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ condScore p xz.1 xz.2 j)
      (volume.prod P_Z) := by
  have hdp := aemeasurable_coordDeriv j hp_aem (hp_cond.mono fun _ h ↦ h.1)
  have heq : (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ condScore p xz.1 xz.2 j) =
      fun xz ↦ coordDeriv j (fun u ↦ p u xz.2) xz.1 / p xz.1 xz.2 := by
    ext xz; simp [condScore_apply]
  rw [heq]
  exact hdp.div hp_aem

private lemma aestronglyMeasurable_comap_snd_clt {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure (ℝ × α × β)} {h : α × β → ℝ}
    (hh : AEMeasurable h (P.map Prod.snd)) :
    AEStronglyMeasurable[MeasurableSpace.comap Prod.snd inferInstance]
      (fun ω : ℝ × α × β ↦ h ω.2) P := by
  let mXZ : MeasurableSpace (ℝ × α × β) := MeasurableSpace.comap Prod.snd inferInstance
  have hmeas_snd : Measurable[mXZ] (Prod.snd : ℝ × α × β → α × β) := fun _ hs ↦ ⟨_, hs, rfl⟩
  refine (hh.measurable_mk.comp hmeas_snd).stronglyMeasurable.aestronglyMeasurable.congr ?_
  exact (ae_of_ae_map measurable_snd.aemeasurable hh.ae_eq_mk).mono fun _ hω ↦ hω.symm

/-- Orthogonality of residual `Y - f_P(X, Z)` against any `h(X, Z)` whenever
`P[Y | X, Z] = f_P(X, Z)` a.e. and `(Y - f_P(X, Z)) * h(X, Z)` is `P`-integrable. -/
theorem integral_sub_mul_eq_zero_of_condExp_eq {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure (ℝ × α × β)} [IsFiniteMeasure P] {f : α → β → ℝ}
    {h : α × β → ℝ}
    (hY_int : Integrable (fun ω : ℝ × α × β ↦ ω.1) P)
    (hf_aem : AEMeasurable (Function.uncurry f) (P.map Prod.snd))
    (hf_ce : P[fun ω : ℝ × α × β ↦ ω.1 | MeasurableSpace.comap Prod.snd inferInstance] =ᵐ[P]
      fun ω ↦ f ω.2.1 ω.2.2)
    (hh_aem : AEMeasurable h (P.map Prod.snd))
    (hint : Integrable (fun ω : ℝ × α × β ↦ (ω.1 - f ω.2.1 ω.2.2) * h ω.2) P) :
    ∫ ω : ℝ × α × β, (ω.1 - f ω.2.1 ω.2.2) * h ω.2 ∂P = 0 := by
  let mXZ : MeasurableSpace (ℝ × α × β) := MeasurableSpace.comap Prod.snd inferInstance
  have hξ_int : Integrable (fun ω : ℝ × α × β ↦ ω.1 - f ω.2.1 ω.2.2) P :=
    hY_int.sub (integrable_condExp.congr hf_ce)
  have hf_int : Integrable (fun ω : ℝ × α × β ↦ f ω.2.1 ω.2.2) P :=
    integrable_condExp.congr hf_ce
  have hce_zero : P[fun ω : ℝ × α × β ↦ ω.1 - f ω.2.1 ω.2.2 | mXZ] =ᵐ[P] 0 := by
    have hsub := condExp_sub (m := mXZ) hY_int hf_int
    have hf_eq : (fun ω : ℝ × α × β ↦ Function.uncurry f ω.2) = fun ω ↦ f ω.2.1 ω.2.2 := rfl
    have hself := condExp_of_aestronglyMeasurable' measurable_snd.comap_le
      (hf_eq ▸ aestronglyMeasurable_comap_snd_clt hf_aem) hf_int
    have hfn : (fun ω : ℝ × α × β ↦ ω.1 - f ω.2.1 ω.2.2) =
        (fun ω ↦ ω.1) - fun ω ↦ f ω.2.1 ω.2.2 := rfl
    filter_upwards [hsub, hf_ce, hself] with ω h1 h2 h3
    change (P[fun ω' ↦ ω'.1 - f ω'.2.1 ω'.2.2 | mXZ]) ω = 0
    rw [hfn, h1, Pi.sub_apply, h2, h3, sub_self]
  have hfn : (fun ω : ℝ × α × β ↦ (ω.1 - f ω.2.1 ω.2.2) * h ω.2) =
      (fun ω ↦ ω.1 - f ω.2.1 ω.2.2) * fun ω ↦ h ω.2 := rfl
  have hpull := condExp_mul_of_aestronglyMeasurable_right
    (aestronglyMeasurable_comap_snd_clt hh_aem) (hfn ▸ hint) hξ_int
  rw [← integral_condExp measurable_snd.comap_le]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hpull, hce_zero] with ω h1 h2
  change (P[fun ω' ↦ (ω'.1 - f ω'.2.1 ω'.2.2) * h ω'.2 | mXZ]) ω = 0
  rw [hfn, h1, Pi.mul_apply, h2, Pi.zero_apply, zero_mul]

/-- Extract a measurable `ℝ≥0∞`-valued conditional integral version outside a `P_D`-null set. -/
theorem exists_measurable_lintegral_version {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {P_D : Measure α} {P_XZ : Measure β} [SFinite P_XZ]
    {g : α → β → ℝ} (hg : AEMeasurable (Function.uncurry g) (P_D.prod P_XZ)) :
    ∃ (L_m : α → ℝ≥0∞) (N₀ : Set α),
      Measurable L_m ∧ MeasurableSet N₀ ∧ P_D N₀ = 0 ∧
      ∀ d ∉ N₀, ∫⁻ xz, ENNReal.ofReal (g d xz) ∂P_XZ = L_m d := by
  let g_m : α × β → ℝ := hg.mk (Function.uncurry g)
  let L_m : α → ℝ≥0∞ := fun d ↦ ∫⁻ xz, ENNReal.ofReal (g_m (d, xz)) ∂P_XZ
  have hLm_meas : Measurable L_m :=
    Measurable.lintegral_prod_right' (ENNReal.measurable_ofReal.comp hg.measurable_mk)
  have hae_d : ∀ᵐ d ∂P_D, ∫⁻ xz, ENNReal.ofReal (g d xz) ∂P_XZ = L_m d := by
    have hae_prod : (fun p : α × β ↦ ENNReal.ofReal (g p.1 p.2)) =ᵐ[P_D.prod P_XZ]
        fun p ↦ ENNReal.ofReal (g_m p) :=
      hg.ae_eq_mk.mono fun p hp ↦ show ENNReal.ofReal (g p.1 p.2) = ENNReal.ofReal (g_m p) by
        rw [← Function.uncurry_apply_pair g p.1 p.2, hp]
    filter_upwards [Measure.ae_ae_of_ae_prod hae_prod] with d hd
    exact lintegral_congr_ae hd
  have hnull : P_D {d | ∫⁻ xz, ENNReal.ofReal (g d xz) ∂P_XZ ≠ L_m d} = 0 := ae_iff.mp hae_d
  obtain ⟨N₀, hsub, hN₀_meas, hN₀_zero⟩ := exists_measurable_superset_of_null hnull
  refine ⟨L_m, N₀, hLm_meas, hN₀_meas, hN₀_zero, fun d hd ↦ ?_⟩
  by_contra hne
  exact hd (hsub hne)

/-- Extract a measurable slice version equal `P_XZ`-a.e. for all `d` outside a `P_D`-null set. -/
theorem exists_measurable_slice_null_set {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {P_D : Measure α} {P_XZ : Measure β} [SFinite P_XZ]
    {g : α × β → ℝ} (hg : AEMeasurable g (P_D.prod P_XZ)) :
    ∃ (g_m : α × β → ℝ) (N₀ : Set α),
      Measurable g_m ∧ MeasurableSet N₀ ∧ P_D N₀ = 0 ∧
      ∀ d ∉ N₀, (fun xz ↦ g (d, xz)) =ᵐ[P_XZ] fun xz ↦ g_m (d, xz) := by
  let g_m := hg.mk g
  have hae_d : ∀ᵐ d ∂P_D, (fun xz ↦ g (d, xz)) =ᵐ[P_XZ] fun xz ↦ g_m (d, xz) :=
    Measure.ae_ae_of_ae_prod hg.ae_eq_mk
  obtain ⟨N₀, hsub, hN₀_meas, hN₀_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hae_d)
  refine ⟨g_m, N₀, hg.measurable_mk, hN₀_meas, hN₀_zero, fun d hd ↦ ?_⟩
  by_contra hnot
  exact hd (hsub hnot)

/-- Absolute continuity of `volume.prod P_Z` with respect to the positive density measure. -/
theorem prod_volume_ac_withDensity {ι 𝒵 : Type*} [Fintype ι] [MeasurableSpace 𝒵]
    {P_Z : Measure 𝒵} {p : EuclideanSpace ℝ ι → 𝒵 → ℝ}
    (hp_aem : AEMeasurable (Function.uncurry p) (volume.prod P_Z))
    (hp_pos : ∀ᵐ xz ∂(volume.prod P_Z), 0 < p xz.1 xz.2) :
    volume.prod P_Z ≪
      (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p xz.1 xz.2)) := by
  refine Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_
  have hfn : (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ ENNReal.ofReal (p xz.1 xz.2)) =
      ENNReal.ofReal ∘ Function.uncurry p := rfl
  rw [hfn, withDensity_apply _ hs, lintegral_eq_zero_iff'
    (ENNReal.measurable_ofReal.comp_aemeasurable hp_aem).restrict] at hs0
  change ∀ᵐ xz ∂((volume.prod P_Z).restrict s),
    ENNReal.ofReal (p xz.1 xz.2) = 0 at hs0
  rw [ae_restrict_iff' hs] at hs0
  rw [show s = {xz | ¬ (xz ∉ s)} from by ext; simp, ← ae_iff]
  filter_upwards [hs0, hp_pos] with xz hxz hpos hmem
  exact (ENNReal.ofReal_pos.mpr hpos).ne' (hxz hmem)

/-- Conditional Markov bound over an independent good event `G` on `U`. -/
theorem indepFun_markov_on_goodEvent {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → α} {V : Ω → β} (hU : AEMeasurable U μ) (hV : AEMeasurable V μ)
    (hIndep : IndepFun U V μ) {F : α × β → ℝ}
    (hF : AEMeasurable F ((μ.map U).prod (μ.map V)))
    {G : Set α} (hG : MeasurableSet G) {q ε η : ℝ} (hq : 0 < q) (hε : 0 < ε) (hη : 0 < η)
    (hbound : ∀ u ∈ G, ∫⁻ v, ENNReal.ofReal (|F (u, v)| ^ q) ∂(μ.map V) ≤ ENNReal.ofReal η) :
    μ.real {ω | ε < |F (U ω, V ω)|} ≤ (ε ^ q)⁻¹ * η + μ.real {ω | U ω ∉ G} := by
  let F_G : α × β → ℝ := Set.indicator (G ×ˢ Set.univ) F
  have hFG_meas : AEMeasurable F_G ((μ.map U).prod (μ.map V)) :=
    hF.indicator (hG.prod MeasurableSet.univ)
  have hsub : {ω | ε < |F (U ω, V ω)|} ⊆
      {ω | ε < |F_G (U ω, V ω)|} ∪ {ω | U ω ∉ G} := fun ω (hω : ε < |F (U ω, V ω)|) ↦ by
    by_cases hωG : U ω ∈ G
    · refine Or.inl ?_
      have heq : F_G (U ω, V ω) = F (U ω, V ω) := by
        simp [F_G, Set.indicator_of_mem (Set.mk_mem_prod hωG (Set.mem_univ _))]
      simpa only [Set.mem_ofPred_eq, heq] using hω
    · exact Or.inr hωG
  have hmarkov := indepFun_markov_lintegral_bound hU hV hIndep hFG_meas hq hε hη
  have hempty : {ω | ENNReal.ofReal η <
      ∫⁻ v, ENNReal.ofReal (|F_G (U ω, v)| ^ q) ∂(μ.map V)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    by_cases hωG : U ω ∈ G
    · have heq : (fun v ↦ ENNReal.ofReal (|F_G (U ω, v)| ^ q)) =
          fun v ↦ ENNReal.ofReal (|F (U ω, v)| ^ q) := by
        ext v; simp [F_G, Set.indicator_of_mem (Set.mk_mem_prod hωG (Set.mem_univ _))]
      rw [heq]
      exact hbound (U ω) hωG
    · have heq : (fun v ↦ ENNReal.ofReal (|F_G (U ω, v)| ^ q)) = fun _ ↦ 0 := by
        ext v
        have hnot : (U ω, v) ∉ G ×ˢ Set.univ := fun hm ↦ hωG hm.1
        simp [F_G, Set.indicator_of_notMem hnot, Real.zero_rpow hq.ne']
      rw [heq, lintegral_zero]
      exact zero_le
  rw [hempty, measureReal_empty, add_zero] at hmarkov
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (by linarith)

/-- Joint `AEMeasurable` pullback along an in-fold observation coordinate `i`. -/
theorem aemeasurable_prod_eval_infold {Ω α ι_obs β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace ι_obs] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {U : Ω → α} {obs : ℕ → Ω → ι_obs}
    (_hU : Measurable U) (hobs : ∀ i, Measurable (obs i))
    (hIdent : ∀ i, IdentDistrib (obs i) (obs 0) μ μ)
    {proj : ι_obs → β} (hproj : Measurable proj) (S : Finset ℕ) (i : ↥S)
    {g : α × β → ℝ} (hg : AEMeasurable g ((μ.map U).prod ((μ.map (obs 0)).map proj))) :
    AEMeasurable (fun p : α × (↥S → ι_obs) ↦ g (p.1, proj (p.2 i)))
      ((μ.map U).prod (μ.map (fun ω (j : ↥S) ↦ obs j.1 ω))) := by
  let V : Ω → (↥S → ι_obs) := fun ω j ↦ obs j.1 ω
  have hV : Measurable V := Measurable.of_eval fun j ↦ hobs j.1
  let π_i : (↥S → ι_obs) → β := fun v ↦ proj (v i)
  have hπ_i : Measurable π_i := hproj.comp (measurable_pi_apply i)
  have hmap_i : (μ.map V).map π_i = (μ.map (obs 0)).map proj := by
    rw [Measure.map_map hπ_i hV]
    change μ.map (proj ∘ obs i.1) = (μ.map (obs 0)).map proj
    rw [← Measure.map_map hproj (hobs i.1), (hIdent i.1).map_eq]
  have hqmp_i : QuasiMeasurePreserving π_i (μ.map V) ((μ.map (obs 0)).map proj) :=
    ⟨hπ_i.aemeasurable, hmap_i ▸ Measure.AbsolutelyContinuous.rfl⟩
  have hqmp_prod : QuasiMeasurePreserving (Prod.map id π_i)
      ((μ.map U).prod (μ.map V)) ((μ.map U).prod ((μ.map (obs 0)).map proj)) :=
    (QuasiMeasurePreserving.id _).prodMap hqmp_i
  exact hg.comp_quasiMeasurePreserving hqmp_prod

/-- Upgrade a finite `ℝ≥0∞` second-moment bound to `MemLp f 2 μ` and real integral bounds. -/
theorem integrable_of_lintegral_ofReal_sq_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf_aem : AEMeasurable f μ)
    {M : ℝ} (hM : 0 ≤ M) (hle : ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂μ ≤ ENNReal.ofReal M) :
    MemLp f 2 μ ∧ Integrable (fun x ↦ f x ^ 2) μ ∧ Integrable f μ ∧ ∫ x, f x ^ 2 ∂μ ≤ M := by
  have hfin : ∫⁻ x, ‖f x ^ 2‖ₑ ∂μ < ⊤ := by
    have heq : (fun x ↦ ‖f x ^ 2‖ₑ) = fun x ↦ ENNReal.ofReal (f x ^ 2) := by
      ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    rw [heq]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hsq_int : Integrable (fun x ↦ f x ^ 2) μ := ⟨(hf_aem.pow_const 2).aestronglyMeasurable, hfin⟩
  have hlp : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf_aem.aestronglyMeasurable).mpr hsq_int
  have hint : Integrable f μ := hlp.integrable one_le_two
  have hint_le : ∫ x, f x ^ 2 ∂μ ≤ M := by
    rw [← ofReal_integral_eq_lintegral_ofReal hsq_int (.of_forall fun _ ↦ sq_nonneg _)] at hle
    exact (ENNReal.ofReal_le_ofReal_iff hM).mp hle
  exact ⟨hlp, hsq_int, hint, hint_le⟩

/-- Pull back an `AEMeasurable` function along a single in-fold coordinate. -/
theorem aemeasurable_eval_infold {Ω ι_obs : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι_obs] {μ : Measure Ω} {obs : ℕ → Ω → ι_obs}
    (hobs : ∀ i, Measurable (obs i)) (hIdent : ∀ i, IdentDistrib (obs i) (obs 0) μ μ)
    (S : Finset ℕ) (i : ↥S) {h : ι_obs → ℝ} (hh : AEMeasurable h (μ.map (obs 0))) :
    AEMeasurable (fun v : ↥S → ι_obs ↦ h (v i)) (μ.map (fun ω (j : ↥S) ↦ obs j.1 ω)) := by
  let V : Ω → (↥S → ι_obs) := fun ω j ↦ obs j.1 ω
  have hV : Measurable V := Measurable.of_eval fun j ↦ hobs j.1
  have hmap : (μ.map V).map (fun v : ↥S → ι_obs ↦ v i) = μ.map (obs 0) := by
    rw [Measure.map_map (measurable_pi_apply i) hV]
    exact (hIdent i.1).map_eq
  exact hh.comp_quasiMeasurePreserving
    ⟨(measurable_pi_apply i).aemeasurable, hmap ▸ Measure.AbsolutelyContinuous.rfl⟩

/-- Expectation bound for the normalized sum of nonnegative i.i.d. terms over an in-fold set `S`. -/
theorem lintegral_sum_infold_nonneg_le {Ω ι_obs : Type*} [MeasurableSpace Ω]
    [MeasurableSpace ι_obs] {μ : Measure Ω} {obs : ℕ → Ω → ι_obs}
    (hobs : ∀ i, Measurable (obs i)) (hIdent : ∀ i, IdentDistrib (obs i) (obs 0) μ μ)
    (S : Finset ℕ) {h : ι_obs → ℝ} (hh : AEMeasurable h (μ.map (obs 0)))
    (hh_nn : ∀ x, 0 ≤ h x) (n : ℕ) (hn : S.card ≤ n) :
    ∫⁻ v : (↥S → ι_obs), ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i : ↥S, h (v i))
        ∂(μ.map (fun ω (j : ↥S) ↦ obs j.1 ω)) ≤
      ∫⁻ x, ENNReal.ofReal (h x) ∂(μ.map (obs 0)) := by
  by_cases hn0 : n = 0
  · subst hn0
    have hS0 : S.card = 0 := Nat.le_zero.mp hn
    have hS_empty : S = ∅ := Finset.card_eq_zero.mp hS0
    subst hS_empty
    simp
  let V : Ω → (↥S → ι_obs) := fun ω j ↦ obs j.1 ω
  have hV : Measurable V := Measurable.of_eval fun j ↦ hobs j.1
  have hsum_ofReal (v : ↥S → ι_obs) (s : Finset (↥S)) :
      ENNReal.ofReal (∑ i ∈ s, h (v i)) = ∑ i ∈ s, ENNReal.ofReal (h (v i)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s' ha ih =>
        rw [Finset.sum_insert ha,
          ENNReal.ofReal_add (hh_nn _) (Finset.sum_nonneg fun _ _ ↦ hh_nn _),
          Finset.sum_insert ha, ih]
  have heq : (fun v : ↥S → ι_obs ↦ ENNReal.ofReal ((n : ℝ)⁻¹ * ∑ i : ↥S, h (v i))) =
      fun v ↦ ENNReal.ofReal ((n : ℝ)⁻¹) * ∑ i : ↥S, ENNReal.ofReal (h (v i)) := by
    ext v
    rw [ENNReal.ofReal_mul (by positivity), hsum_ofReal v Finset.univ]
  have hae (i : ↥S) : AEMeasurable (fun v : ↥S → ι_obs ↦ ENNReal.ofReal (h (v i))) (μ.map V) :=
    ENNReal.measurable_ofReal.comp_aemeasurable (aemeasurable_eval_infold hobs hIdent S i hh)
  have hsum_lint (s : Finset (↥S)) :
      AEMeasurable (fun v : ↥S → ι_obs ↦ ∑ i ∈ s, ENNReal.ofReal (h (v i))) (μ.map V) ∧
        ∫⁻ v : ↥S → ι_obs, ∑ i ∈ s, ENNReal.ofReal (h (v i)) ∂(μ.map V) =
          ∑ i ∈ s, ∫⁻ v : ↥S → ι_obs, ENNReal.ofReal (h (v i)) ∂(μ.map V) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨aemeasurable_const, by simp⟩
    | @insert a s' ha ih =>
        have hsum_eq : (fun v : ↥S → ι_obs ↦ ∑ i ∈ insert a s', ENNReal.ofReal (h (v i))) =
            fun v ↦ ENNReal.ofReal (h (v a)) + ∑ i ∈ s', ENNReal.ofReal (h (v i)) := by
          ext v; exact Finset.sum_insert ha
        refine ⟨hsum_eq ▸ (hae a).add ih.1, ?_⟩
        rw [hsum_eq, lintegral_add_left' (hae a), Finset.sum_insert ha, ih.2]
  have hi_eq (i : ↥S) :
      ∫⁻ v : ↥S → ι_obs, ENNReal.ofReal (h (v i)) ∂(μ.map V) =
        ∫⁻ x, ENNReal.ofReal (h x) ∂(μ.map (obs 0)) := by
    have hmap : (μ.map V).map (fun v : ↥S → ι_obs ↦ v i) = μ.map (obs 0) := by
      rw [Measure.map_map (measurable_pi_apply i) hV]
      exact (hIdent i.1).map_eq
    have hh' : AEMeasurable (fun x ↦ ENNReal.ofReal (h x))
        ((μ.map V).map (fun v : ↥S → ι_obs ↦ v i)) := by
      rw [hmap]; exact ENNReal.measurable_ofReal.comp_aemeasurable hh
    rw [← hmap, lintegral_map' hh' (measurable_pi_apply i).aemeasurable]
  rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, (hsum_lint Finset.univ).2]
  simp_rw [hi_eq, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, ← mul_assoc]
  have hcoef : ENNReal.ofReal (n : ℝ)⁻¹ * (S.card : ℝ≥0∞) ≤ 1 := by
    rw [← ENNReal.ofReal_natCast S.card, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rw [inv_mul_le_one₀ hn_pos]
    exact_mod_cast hn
  exact mul_le_of_le_one_left' hcoef

/-- Cauchy–Schwarz bound for `∫⁻ |a| * |b|` in terms of `L²` upper bounds. -/
theorem lintegral_abs_mul_le_sqrt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {a b : α → ℝ} (ha : AEMeasurable a μ) (hb : AEMeasurable b μ)
    {M_a M_b : ℝ} (hMa : 0 ≤ M_a) (hMb : 0 ≤ M_b)
    (hla : ∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂μ ≤ ENNReal.ofReal M_a)
    (hlb : ∫⁻ x, ENNReal.ofReal (b x ^ 2) ∂μ ≤ ENNReal.ofReal M_b) :
    ∫⁻ x, ENNReal.ofReal (|a x| * |b x|) ∂μ ≤ ENNReal.ofReal (Real.sqrt (M_a * M_b)) := by
  obtain ⟨ha_lp, -, -, ha_le⟩ := integrable_of_lintegral_ofReal_sq_le ha hMa hla
  obtain ⟨hb_lp, -, -, hb_le⟩ := integrable_of_lintegral_ofReal_sq_le hb hMb hlb
  have ha_lp' : MemLp a (ENNReal.ofReal 2) μ := by simpa using ha_lp
  have hb_lp' : MemLp b (ENNReal.ofReal 2) μ := by simpa using hb_lp
  have hab_int : Integrable (fun x ↦ |a x| * |b x|) μ := by
    simpa only [Pi.mul_apply, ← abs_mul] using (ha_lp.integrable_mul hb_lp).abs
  rw [← ofReal_integral_eq_lintegral_ofReal hab_int
    (.of_forall fun x ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcs := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two ha_lp' hb_lp'
  have h1 : (∫ x, ‖a x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ x, a x ^ 2 ∂μ) := by
    rw [Real.sqrt_eq_rpow]
    congr 1; exact integral_congr_ae (.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  have h2 : (∫ x, ‖b x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = Real.sqrt (∫ x, b x ^ 2 ∂μ) := by
    rw [Real.sqrt_eq_rpow]
    congr 1; exact integral_congr_ae (.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  have hlhs : ∫ x, |a x| * |b x| ∂μ = ∫ x, ‖a x‖ * ‖b x‖ ∂μ :=
    integral_congr_ae (.of_forall fun x ↦ by simp [Real.norm_eq_abs])
  rw [hlhs]
  refine hcs.trans ?_
  rw [h1, h2, ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt (mul_le_mul ha_le hb_le (integral_nonneg fun _ ↦ sq_nonneg _) hMa)

/-- If `∫⁻ a^2 = 0`, then `∫⁻ |a| * |b| = 0` without assuming integrability of `b`. -/
theorem lintegral_mul_eq_zero_of_sq_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a b : α → ℝ} (ha : AEMeasurable a μ)
    (hzero : ∫⁻ x, ENNReal.ofReal (a x ^ 2) ∂μ = 0) :
    ∫⁻ x, ENNReal.ofReal (|a x| * |b x|) ∂μ = 0 := by
  have hae : (fun x ↦ ENNReal.ofReal (a x ^ 2)) =ᵐ[μ] 0 :=
    (lintegral_eq_zero_iff' (ENNReal.measurable_ofReal.comp_aemeasurable (ha.pow_const 2))).mp hzero
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  filter_upwards [hae] with x hx
  have ha2 : a x ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
  have ha0 : a x = 0 := sq_eq_zero_iff.mp (le_antisymm ha2 (sq_nonneg _))
  simp [ha0]

/-- Product-event probability bound conditional on an independent good event `G` on `U`. -/
theorem indepFun_prod_measureReal_le {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {U : Ω → α} {V : Ω → β} (hU : AEMeasurable U μ) (hV : AEMeasurable V μ)
    (hIndep : IndepFun U V μ) {E : Set (α × β)} (hE : MeasurableSet E)
    {G : Set α} (hG : MeasurableSet G) {η : ℝ} (hη : 0 ≤ η)
    (hbound : ∀ u ∈ G, (μ.map V).real {v | (u, v) ∈ E} ≤ η) :
    μ.real {ω | (U ω, V ω) ∈ E} ≤ η + μ.real {ω | U ω ∉ G} := by
  let PU : Measure α := μ.map U
  let PV : Measure β := μ.map V
  have hPU_prob : IsProbabilityMeasure PU :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hU .univ, Set.preimage_univ, measure_univ]⟩
  have hPV_prob : IsProbabilityMeasure PV :=
    ⟨by rw [Measure.map_apply_of_aemeasurable hV .univ, Set.preimage_univ, measure_univ]⟩
  have hsub : {ω | (U ω, V ω) ∈ E} ⊆
      (fun ω ↦ (U ω, V ω)) ⁻¹' ((G ×ˢ Set.univ) ∩ E) ∪ {ω | U ω ∉ G} := fun ω hω ↦ by
    by_cases hωG : U ω ∈ G
    · exact Or.inl ⟨⟨hωG, Set.mem_univ _⟩, hω⟩
    · exact Or.inr hωG
  have hm : MeasurableSet ((G ×ˢ Set.univ) ∩ E) := (hG.prod MeasurableSet.univ).inter hE
  have hprod_eq : μ.real ((fun ω ↦ (U ω, V ω)) ⁻¹' ((G ×ˢ Set.univ) ∩ E)) =
      (PU.prod PV).real ((G ×ˢ Set.univ) ∩ E) := by
    rw [measureReal_def, ← Measure.map_apply_of_aemeasurable (hU.prodMk hV) hm,
      hIndep.map_prod_eq_prod_map_map hU hV, ← measureReal_def]
  have hslice_le (u : α) : PV (Prod.mk u ⁻¹' ((G ×ˢ Set.univ) ∩ E)) ≤ ENNReal.ofReal η := by
    by_cases hu : u ∈ G
    · have hpre : Prod.mk u ⁻¹' ((G ×ˢ Set.univ) ∩ E) = {v | (u, v) ∈ E} := by
        ext v; simp [hu]
      rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top PV _)]
      exact ENNReal.ofReal_le_ofReal (hbound u hu)
    · have hpre : Prod.mk u ⁻¹' ((G ×ˢ Set.univ) ∩ E) = ∅ := by
        ext v; simp [hu]
      rw [hpre, measure_empty]; exact zero_le
  have hprod_le : (PU.prod PV).real ((G ×ˢ Set.univ) ∩ E) ≤ η := by
    refine ENNReal.toReal_le_of_le_ofReal hη ?_
    rw [Measure.prod_apply hm]
    calc ∫⁻ u, PV (Prod.mk u ⁻¹' ((G ×ˢ Set.univ) ∩ E)) ∂PU
        ≤ ∫⁻ _ : α, ENNReal.ofReal η ∂PU := lintegral_mono hslice_le
      _ = ENNReal.ofReal η := by simp
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    (by linarith [hprod_eq, hprod_le])

/-- `(P_obs.map Prod.snd)`-`AEMeasurable` regularity of `condGrad f · · j`. -/
theorem aemeasurable_condGrad_of_diff {ι 𝒵 : Type*} [Fintype ι]
    [MeasurableSpace 𝒵] {P_obs : Measure (ℝ × EuclideanSpace ℝ ι × 𝒵)}
    {P_Z : Measure 𝒵} [SFinite P_Z] {p_P f : EuclideanSpace ℝ ι → 𝒵 → ℝ} (j : ι)
    (hXZ : P_obs.map Prod.snd =
      (volume.prod P_Z).withDensity (fun xz ↦ ENNReal.ofReal (p_P xz.1 xz.2)))
    (hf_aem : AEMeasurable (Function.uncurry f) (volume.prod P_Z))
    (hf_diff : ∀ᵐ z ∂P_Z,
      ∀ x : EuclideanSpace ℝ ι, Differentiable ℝ (fun t : ℝ ↦ f (coordUpdate x j t) z)) :
    AEMeasurable (fun xz : EuclideanSpace ℝ ι × 𝒵 ↦ condGrad f xz.1 xz.2 j)
      (P_obs.map Prod.snd) := by
  classical
  rw [hXZ]
  simpa only [condGrad_apply] using
    (aemeasurable_coordDeriv j hf_aem hf_diff).mono_ac (withDensity_absolutelyContinuous _ _)

/-- Reduction of `μ.real {ω | D ω ∉ G}` across a `μ.map D`-null exceptional set `N`. -/
theorem mem_goodEvent_measureReal_sub {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} [IsFiniteMeasure μ] {D : Ω → α} (hD : Measurable D)
    {G : Set α} {B : Ω → Prop} {N : Set α} (hN_meas : MeasurableSet N)
    (hN_zero : (μ.map D) N = 0)
    (hsub : ∀ ω, D ω ∉ G → D ω ∈ N ∨ B ω) :
    μ.real {ω | D ω ∉ G} ≤ μ.real {ω | B ω} := by
  have hpre : {ω | D ω ∉ G} ⊆ D ⁻¹' N ∪ {ω | B ω} := fun ω hω ↦ hsub ω hω
  have hDN : μ.real (D ⁻¹' N) = 0 := by
    rw [measureReal_def, ← Measure.map_apply hD hN_meas, hN_zero, ENNReal.toReal_zero]
  exact ((measureReal_mono hpre).trans (measureReal_union_le _ _)).trans (by linarith)

end FoldRemainders

end Papers.arxiv_2308_09207
