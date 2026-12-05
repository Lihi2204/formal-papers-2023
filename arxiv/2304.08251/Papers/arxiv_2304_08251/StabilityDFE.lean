module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nouar Chorfi, Salem Abdelmalek, Samir
   Bendoukha, "Stability analysis and optimal control of an HIV/AIDS epidemic model",
   arXiv:2304.08251, https://arxiv.org/abs/2304.08251. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import PaperLib.Analysis.ODE.PlanarEquilibrium
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Papers.arxiv_2304_08251.Defs

/-!
# Local Asymptotic Stability of the Disease-Free Equilibrium $E_0$ When $R_0 < 1$

This module formalizes Section 5.1 (Theorem 4) and the Table 1 numerical
stability verification of `arXiv:2304.08251v1` (*Stability analysis and optimal control of an
HIV/AIDS epidemic model* by Nouar Chorfi, Salem Abdelmalek, and Samir Bendoukha):

* The $4 \times 4$ Jacobian matrix $J(E_0)$ at the disease-free equilibrium
  $E_0 = (Q_0 / \mu, 0, 0, 0)$ (equation (2.19)), its Fréchet derivative realization
  `jacobianDFECLM` for `hivVectorField`, and the $3 \times 3$ reduced Jacobian matrix
  $J_{\mathrm{red}}(E_0) = F(E_0) - V(E_0)$ (equation (2.20)) together with the characteristic
  polynomial factorization
  $\det(\lambda I - J(E_0)) = (\lambda + \mu)\det(\lambda I - J_{\mathrm{red}}(E_0))$.
* The cubic characteristic polynomial $\lambda^3 + a_1 \lambda^2 + a_2 \lambda + a_3$ of
  $J_{\mathrm{red}}(E_0)$ (equation (2.21)), the seven-term algebraic identity for $a_1 a_2 - a_3$,
  and the Routh–Hurwitz positivity inequalities $a_1 > 0$, $a_2 > 0$, $a_3 > 0$, and
  $a_1 a_2 - a_3 > 0$ when $R_0 < 1$ (equation (2.22)).
* Theorem 4 (`dfe_locallyAsymptoticallyStable_of_R0_lt_one`): Hurwitz stability of
  $J_{\mathrm{red}}(E_0)$ and $J(E_0)$, Poincaré–Lyapunov local exponential decay, and local
  asymptotic stability `ODE.IsLocallyAsymptoticallyStable` of $E_0$ whenever $R_0 < 1$.
* Table 1 (`table1_dfe_locallyAsymptoticallyStable`): analytical verification of
  $E_0 = (10000, 0, 0, 0)$, $R_0 < 1$, and local asymptotic stability of $E_0$ for all control
  values $u_1 \in [0, 1]$.

## Main declarations

* `Papers.arxiv_2304_08251.jacobianDFE`, `Papers.arxiv_2304_08251.jacobianDFECLM`,
  `Papers.arxiv_2304_08251.reducedJacobianDFE`
* `Papers.arxiv_2304_08251.hasFDerivAt_hivVectorField_diseaseFreeEq`
* `Papers.arxiv_2304_08251.reducedJacobianDFE_eq_nextGenF_sub_nextGenV`,
  `Papers.arxiv_2304_08251.jacobianDFE_charpoly_eq`,
  `Papers.arxiv_2304_08251.eval_neg_mu_jacobianDFE_charpoly`
* `Papers.arxiv_2304_08251.dfeCharCoeffA1`, `Papers.arxiv_2304_08251.dfeCharCoeffA2`,
  `Papers.arxiv_2304_08251.dfeCharCoeffA3`,
  `Papers.arxiv_2304_08251.reducedJacobianDFE_charpoly_eq`,
  `Papers.arxiv_2304_08251.dfeCharCoeff_a1_mul_a2_sub_a3_eq`
* `Papers.arxiv_2304_08251.dfeCharCoeffA1_pos`, `Papers.arxiv_2304_08251.dfeCharCoeffA2_pos`,
  `Papers.arxiv_2304_08251.dfeCharCoeffA3_pos`,
  `Papers.arxiv_2304_08251.dfeCharCoeff_a1_mul_a2_sub_a3_pos`
* `Papers.arxiv_2304_08251.isHurwitzStable_reducedJacobianDFE_of_R0_lt_one`,
  `Papers.arxiv_2304_08251.isHurwitzStable_jacobianDFE_of_R0_lt_one`,
  `Papers.arxiv_2304_08251.dfe_exists_ball_localExpDecay_of_R0_lt_one`,
  `Papers.arxiv_2304_08251.dfe_locallyAsymptoticallyStable_of_R0_lt_one`
* `Papers.arxiv_2304_08251.table1_dfe_locallyAsymptoticallyStable`

## Source correspondence

* `Corr_paper_ODE.tex` (`arXiv:2304.08251v1`):
  - Section 5.1, Theorem 4 (`\label{theo 3}`, L419–422) and proof (L424–510):
    - `\label{2.19}` (L428–446): `jacobianDFE`, `jacobianDFECLM`,
      `hasFDerivAt_hivVectorField_diseaseFreeEq`.
    - `\label{2.20}` (L448–459): `reducedJacobianDFE`,
      `reducedJacobianDFE_eq_nextGenF_sub_nextGenV`, `jacobianDFE_charpoly_eq`,
      `eval_neg_mu_jacobianDFE_charpoly`.
    - `\label{2.21}` (L465–480): `dfeCharCoeffA1`, `dfeCharCoeffA2`, `dfeCharCoeffA3`,
      `reducedJacobianDFE_charpoly_eq`.
    - `\label{2.22}` and 7-term expansion (L482–509): `dfeCharCoeff_a1_mul_a2_sub_a3_eq`,
      `dfeCharCoeffA1_pos`, `dfeCharCoeffA2_pos`, `dfeCharCoeffA3_pos`,
      `dfeCharCoeff_a1_mul_a2_sub_a3_pos`, `isHurwitzStable_reducedJacobianDFE_of_R0_lt_one`,
      `isHurwitzStable_jacobianDFE_of_R0_lt_one`, `dfe_exists_ball_localExpDecay_of_R0_lt_one`,
      `dfe_locallyAsymptoticallyStable_of_R0_lt_one`.
  - Section 9, Table 1 (`\label{Table1}`, L880–919): `table1_dfe_locallyAsymptoticallyStable`.
-/

public section

open Filter Matrix MeasureTheory Polynomial Set Topology

namespace Papers.arxiv_2304_08251

/-! ### 1. Jacobian Matrix at the Disease-Free Equilibrium $E_0$ -/

/-- Full $4 \times 4$ Jacobian matrix $J(E_0)$ of the HIV/AIDS system (2.02) evaluated at the
disease-free equilibrium $E_0 = (Q_0 / \mu, 0, 0, 0)$ (equation (2.19),
`Corr_paper_ODE.tex:428-436`). -/
def jacobianDFE (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let Λ₁ := (1 - u₁) * β₁ * c₁
  let Λ₂ := (1 - u₁) * β₂ * c₂
  let Λ₃ := (1 - u₁) * β₃ * c₃
  Matrix.of ![![-μ, -Λ₁, -Λ₂, -Λ₃],
              ![0, Λ₁ - (θ + δ + μ), Λ₂, Λ₃],
              ![0, θ, -(δ + μ + π), 0],
              ![0, δ, δ + π, -(α + μ)]]

theorem jacobianDFE_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      Matrix.of ![![-μ, -((1 - u₁) * β₁ * c₁), -((1 - u₁) * β₂ * c₂), -((1 - u₁) * β₃ * c₃)],
                  ![0, (1 - u₁) * β₁ * c₁ - (θ + δ + μ), (1 - u₁) * β₂ * c₂,
                    (1 - u₁) * β₃ * c₃],
                  ![0, θ, -(δ + μ + π), 0],
                  ![0, δ, δ + π, -(α + μ)]] := by rfl

@[simp]
theorem jacobianDFE_apply (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) (i j : Fin 4) :
    jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ i j =
      ![![-μ, -((1 - u₁) * β₁ * c₁), -((1 - u₁) * β₂ * c₂), -((1 - u₁) * β₃ * c₃)],
        ![0, (1 - u₁) * β₁ * c₁ - (θ + δ + μ), (1 - u₁) * β₂ * c₂, (1 - u₁) * β₃ * c₃],
        ![0, θ, -(δ + μ + π), 0],
        ![0, δ, δ + π, -(α + μ)]] i j := by rfl

/-- Reduced $3 \times 3$ Jacobian matrix $J_{\mathrm{red}}(E_0)$ on the infected compartments
$(I_1, I_2, A)$ obtained by removing the first row and first column of $J(E_0)$ (equation (2.20),
`Corr_paper_ODE.tex:451-458`). -/
def reducedJacobianDFE (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  let Λ₁ := (1 - u₁) * β₁ * c₁
  let Λ₂ := (1 - u₁) * β₂ * c₂
  let Λ₃ := (1 - u₁) * β₃ * c₃
  Matrix.of ![![Λ₁ - (θ + δ + μ), Λ₂, Λ₃],
              ![θ, -(δ + μ + π), 0],
              ![δ, δ + π, -(α + μ)]]

theorem reducedJacobianDFE_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    reducedJacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      Matrix.of ![![(1 - u₁) * β₁ * c₁ - (θ + δ + μ), (1 - u₁) * β₂ * c₂, (1 - u₁) * β₃ * c₃],
                  ![θ, -(δ + μ + π), 0],
                  ![δ, δ + π, -(α + μ)]] := by rfl

@[simp]
theorem reducedJacobianDFE_apply (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) (i j : Fin 3) :
    reducedJacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ i j =
      ![![(1 - u₁) * β₁ * c₁ - (θ + δ + μ), (1 - u₁) * β₂ * c₂, (1 - u₁) * β₃ * c₃],
        ![θ, -(δ + μ + π), 0],
        ![δ, δ + π, -(α + μ)]] i j := by rfl

/-- Next-generation decomposition $J_{\mathrm{red}}(E_0) = F(E_0) - V(E_0)$ relating the reduced
Jacobian (2.20) to the next-generation matrices (2.10)–(2.11). -/
theorem reducedJacobianDFE_eq_nextGenF_sub_nextGenV (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    reducedJacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      nextGenF β₁ β₂ β₃ c₁ c₂ c₃ u₁ - nextGenV θ π δ α μ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nextGenF_def, nextGenV_def]

/-- Continuous linear operator on `EuclideanSpace ℝ (Fin 4)` induced by `jacobianDFE`. -/
noncomputable def jacobianDFECLM (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
  ((EuclideanSpace.equiv (Fin 4) ℝ).symm : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
    ((LinearMap.toContinuousLinearMap
      (jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).mulVecLin).comp
        ((EuclideanSpace.equiv (Fin 4) ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ)))

theorem jacobianDFECLM_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    jacobianDFECLM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      ((EuclideanSpace.equiv (Fin 4) ℝ).symm : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 4)).comp
        ((LinearMap.toContinuousLinearMap
          (jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).mulVecLin).comp
            ((EuclideanSpace.equiv (Fin 4) ℝ) :
              EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ))) := by rfl

@[simp]
theorem jacobianDFECLM_apply_zero (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    jacobianDFECLM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ v 0 =
      -μ * v 0 - (1 - u₁) * β₁ * c₁ * v 1 - (1 - u₁) * β₂ * c₂ * v 2 -
        (1 - u₁) * β₃ * c₃ * v 3 := by
  simp [jacobianDFECLM_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

@[simp]
theorem jacobianDFECLM_apply_one (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    jacobianDFECLM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ v 1 =
      ((1 - u₁) * β₁ * c₁ - (θ + δ + μ)) * v 1 + (1 - u₁) * β₂ * c₂ * v 2 +
        (1 - u₁) * β₃ * c₃ * v 3 := by
  simp [jacobianDFECLM_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]

@[simp]
theorem jacobianDFECLM_apply_two (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    jacobianDFECLM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ v 2 =
      θ * v 1 - (δ + μ + π) * v 2 := by
  simp [jacobianDFECLM_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

@[simp]
theorem jacobianDFECLM_apply_three (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (v : EuclideanSpace ℝ (Fin 4)) :
    jacobianDFECLM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ v 3 =
      δ * v 1 + (δ + π) * v 2 - (α + μ) * v 3 := by
  simp [jacobianDFECLM_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

private theorem hivVectorField_diseaseFreeEq {Q₀ μ : ℝ} (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α u₁ : ℝ)
    (hμ : μ ≠ 0) :
    hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (diseaseFreeEq Q₀ μ) = 0 := by
  ext i
  fin_cases i <;> simp [hivVectorField_def, diseaseFreeEq_def, mul_div_cancel₀ _ hμ]

private noncomputable def coordCLM (i : Fin 4) : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    ((EuclideanSpace.equiv (Fin 4) ℝ) : EuclideanSpace ℝ (Fin 4) →L[ℝ] (Fin 4 → ℝ))

private lemma coordCLM_apply (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    coordCLM i x = x i := rfl

private lemma hasFDerivAt_coord (i : Fin 4) (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 4) ↦ y i) (coordCLM i) x :=
  (coordCLM i).hasFDerivAt

private lemma hasFDerivAt_totalPop (x : EuclideanSpace ℝ (Fin 4)) :
    HasFDerivAt totalPop (coordCLM 0 + coordCLM 1 + coordCLM 2 + coordCLM 3) x := by
  have h : totalPop = fun y : EuclideanSpace ℝ (Fin 4) ↦ y 0 + y 1 + y 2 + y 3 := by
    ext y; exact totalPop_def y
  rw [h]
  exact (((hasFDerivAt_coord 0 x).add (hasFDerivAt_coord 1 x)).add
    (hasFDerivAt_coord 2 x)).add (hasFDerivAt_coord 3 x)

private lemma hasFDerivAt_infectionForce_mul_zero {Q₀ μ : ℝ}
    (β₁ β₂ β₃ c₁ c₂ c₃ u₁ : ℝ) (hQ₀ : Q₀ ≠ 0) (hμ : μ ≠ 0) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ (Fin 4) ↦ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x * x 0)
      (((1 - u₁) * β₁ * c₁) • coordCLM 1 + ((1 - u₁) * β₂ * c₂) • coordCLM 2 +
        ((1 - u₁) * β₃ * c₃) • coordCLM 3)
      (diseaseFreeEq Q₀ μ) := by
  let x₀ := diseaseFreeEq Q₀ μ
  let L : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    ((1 - u₁) * β₁ * c₁) • coordCLM 1 + ((1 - u₁) * β₂ * c₂) • coordCLM 2 +
      ((1 - u₁) * β₃ * c₃) • coordCLM 3
  have hL : HasFDerivAt L L x₀ := L.hasFDerivAt
  have hLx₀ : L x₀ = 0 := by simp [L, x₀, coordCLM_apply]
  have hN₀ : totalPop x₀ ≠ 0 := by
    rw [totalPop_diseaseFreeEq]; exact div_ne_zero hQ₀ hμ
  have hinv := (hasDerivAt_inv hN₀).comp_hasFDerivAt x₀ (hasFDerivAt_totalPop x₀)
  have hdiv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 4) ↦ x 0 * (totalPop x)⁻¹)
      (x₀ 0 • (-(totalPop x₀ ^ 2)⁻¹ • (coordCLM 0 + coordCLM 1 + coordCLM 2 + coordCLM 3)) +
        (totalPop x₀)⁻¹ • coordCLM 0) x₀ :=
    (hasFDerivAt_coord 0 x₀).mul hinv
  have hdiv_x₀ : x₀ 0 * (totalPop x₀)⁻¹ = 1 := by
    rw [show x₀ 0 = totalPop x₀ by simp [x₀], mul_inv_cancel₀ hN₀]
  have hmul := hL.mul hdiv
  have heq_fn :
      ((L : EuclideanSpace ℝ (Fin 4) → ℝ) * fun x ↦ x 0 * (totalPop x)⁻¹) =
        fun x : EuclideanSpace ℝ (Fin 4) ↦ infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ x * x 0 := by
    ext x
    simp [L, coordCLM_apply, div_eq_mul_inv]
    ring
  rw [heq_fn, hLx₀, hdiv_x₀, zero_smul, one_smul, zero_add] at hmul
  exact hmul

private lemma hivState_decomp (S I₁ I₂ A : ℝ) :
    hivState S I₁ I₂ A =
      S • hivState 1 0 0 0 + I₁ • hivState 0 1 0 0 +
        I₂ • hivState 0 0 1 0 + A • hivState 0 0 0 1 := by
  ext i; fin_cases i <;> simp

/-- The matrix `jacobianDFE` (via `jacobianDFECLM`) is the exact Fréchet derivative of
`hivVectorField` at the disease-free equilibrium $E_0 = (Q_0 / \mu, 0, 0, 0)$ (equation (2.19),
`Corr_paper_ODE.tex:425-446`). -/
theorem hasFDerivAt_hivVectorField_diseaseFreeEq {Q₀ μ : ℝ}
    (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α u₁ : ℝ) (hQ₀ : Q₀ ≠ 0) (hμ : μ ≠ 0) :
    HasFDerivAt (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁)
      (jacobianDFECLM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) (diseaseFreeEq Q₀ μ) := by
  let x₀ := diseaseFreeEq Q₀ μ
  have hinf := hasFDerivAt_infectionForce_mul_zero β₁ β₂ β₃ c₁ c₂ c₃ u₁ hQ₀ hμ
  have h0 := (((hasFDerivAt_const Q₀ x₀).sub hinf).sub
    ((hasFDerivAt_coord 0 x₀).const_mul μ)).smul_const (hivState 1 0 0 0)
  have h1 := (hinf.sub ((hasFDerivAt_coord 1 x₀).const_mul (θ + μ + δ))).smul_const
    (hivState 0 1 0 0)
  have h2 := (((hasFDerivAt_coord 1 x₀).const_mul θ).sub
    ((hasFDerivAt_coord 2 x₀).const_mul (δ + μ + π))).smul_const (hivState 0 0 1 0)
  have h3 := (((((hasFDerivAt_coord 1 x₀).const_mul δ).add
    ((hasFDerivAt_coord 2 x₀).const_mul δ)).add
    ((hasFDerivAt_coord 2 x₀).const_mul π)).sub
    ((hasFDerivAt_coord 3 x₀).const_mul (α + μ))).smul_const (hivState 0 0 0 1)
  have hsum : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        (Q₀ - infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ y * y 0 - μ * y 0) • hivState 1 0 0 0 +
          (infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ y * y 0 - (θ + μ + δ) * y 1) • hivState 0 1 0 0 +
          (θ * y 1 - (δ + μ + π) * y 2) • hivState 0 0 1 0 +
          (δ * y 1 + δ * y 2 + π * y 2 - (α + μ) * y 3) • hivState 0 0 0 1)
      ((0 - (((1 - u₁) * β₁ * c₁) • coordCLM 1 + ((1 - u₁) * β₂ * c₂) • coordCLM 2 +
          ((1 - u₁) * β₃ * c₃) • coordCLM 3) - μ • coordCLM 0).smulRight (hivState 1 0 0 0) +
        ((((1 - u₁) * β₁ * c₁) • coordCLM 1 + ((1 - u₁) * β₂ * c₂) • coordCLM 2 +
          ((1 - u₁) * β₃ * c₃) • coordCLM 3) -
          (θ + μ + δ) • coordCLM 1).smulRight (hivState 0 1 0 0) +
        (θ • coordCLM 1 - (δ + μ + π) • coordCLM 2).smulRight (hivState 0 0 1 0) +
        (δ • coordCLM 1 + δ • coordCLM 2 + π • coordCLM 2 -
          (α + μ) • coordCLM 3).smulRight (hivState 0 0 0 1)) x₀ :=
    ((h0.add h1).add h2).add h3
  have hfn :
      (fun y : EuclideanSpace ℝ (Fin 4) ↦
        (Q₀ - infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ y * y 0 - μ * y 0) • hivState 1 0 0 0 +
          (infectionForce β₁ β₂ β₃ c₁ c₂ c₃ u₁ y * y 0 - (θ + μ + δ) * y 1) • hivState 0 1 0 0 +
          (θ * y 1 - (δ + μ + π) * y 2) • hivState 0 0 1 0 +
          (δ * y 1 + δ * y 2 + π * y 2 - (α + μ) * y 3) • hivState 0 0 0 1) =
      hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ :=
    funext fun y ↦ (hivState_decomp _ _ _ _).symm.trans
      (hivVectorField_def Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ y).symm
  rw [hfn] at hsum
  refine hsum.congr_fderiv ?_
  ext v i
  fin_cases i <;> simp [coordCLM_apply] <;> ring

/-- Block upper-triangular factorization of the characteristic polynomial of $J(E_0)$ into
$(X + \mu)$ times the characteristic polynomial of the $3 \times 3$ reduced Jacobian
$J_{\mathrm{red}}(E_0)$ (`Corr_paper_ODE.tex:448-460`). -/
theorem jacobianDFE_charpoly_eq (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    (jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).charpoly =
      (X + C μ) * (reducedJacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).charpoly := by
  rw [Matrix.charpoly, Matrix.charpoly,
    Matrix.det_succ_column_zero (Matrix.charmatrix (jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁)),
    Fin.sum_univ_four]
  have h1 : Matrix.charmatrix (jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) 1 0 = 0 := by
    simp [Matrix.charmatrix, jacobianDFE_def]
  have h2 : Matrix.charmatrix (jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) 2 0 = 0 := by
    simp [Matrix.charmatrix, jacobianDFE_def]
  have h3 : Matrix.charmatrix (jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) 3 0 = 0 := by
    simp [Matrix.charmatrix, jacobianDFE_def]
  have h0 : Matrix.charmatrix (jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) 0 0 = X + C μ := by
    simp [Matrix.charmatrix, jacobianDFE_def, sub_neg_eq_add]
  have hsub :
      (Matrix.charmatrix (jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁)).submatrix
        Fin.succ Fin.succ =
      Matrix.charmatrix (reducedJacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.charmatrix, Matrix.diagonal, jacobianDFE_def, reducedJacobianDFE_def]
  rw [h0, h1, h2, h3, Fin.succAbove_zero, hsub]
  simp

/-- $-\mu$ is an eigenvalue (characteristic root) of $J(E_0)$ (`Corr_paper_ODE.tex:448`). -/
theorem eval_neg_mu_jacobianDFE_charpoly (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    (jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).charpoly.eval (-μ) = 0 := by
  rw [jacobianDFE_charpoly_eq]; simp

/-! ### 2. Characteristic Polynomial Coefficients $a_1, a_2, a_3$ and Routh–Hurwitz Identity -/

/-- Quadratic coefficient
$a_1 = (\alpha + \mu) + (\delta + \mu + \pi) + (\theta + \delta + \mu)(1 - \zeta_1)$
of the characteristic polynomial (2.21) (`Corr_paper_ODE.tex:470-471`). -/
noncomputable def dfeCharCoeffA1 (β₁ c₁ θ π δ α μ u₁ : ℝ) : ℝ :=
  (α + μ) + (δ + μ + π) + (θ + δ + μ) * (1 - reprodZeta1 β₁ c₁ θ δ μ u₁)

theorem dfeCharCoeffA1_def (β₁ c₁ θ π δ α μ u₁ : ℝ) :
    dfeCharCoeffA1 β₁ c₁ θ π δ α μ u₁ =
      (α + μ) + (δ + μ + π) + (θ + δ + μ) * (1 - reprodZeta1 β₁ c₁ θ δ μ u₁) := by rfl

@[simp]
theorem dfeCharCoeffA1_apply (β₁ c₁ θ π δ α μ u₁ : ℝ) :
    dfeCharCoeffA1 β₁ c₁ θ π δ α μ u₁ =
      (α + μ) + (δ + μ + π) + (θ + δ + μ) * (1 - reprodZeta1 β₁ c₁ θ δ μ u₁) := by rfl

/-- Linear coefficient
$a_2 = (\alpha + \mu)(\delta + \mu + \pi) +
(\delta + \mu + \pi)(\theta + \delta + \mu)(1 - \zeta_1 - \zeta_2) +
(\alpha + \mu)(\theta + \delta + \mu)(1 - \zeta_1 - \zeta_4)$
of the characteristic polynomial (2.21) (`Corr_paper_ODE.tex:472-477`). -/
noncomputable def dfeCharCoeffA2 (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) : ℝ :=
  (α + μ) * (δ + μ + π) +
    (δ + μ + π) * (θ + δ + μ) *
      (1 - reprodZeta1 β₁ c₁ θ δ μ u₁ - reprodZeta2 β₂ c₂ θ π δ μ u₁) +
    (α + μ) * (θ + δ + μ) *
      (1 - reprodZeta1 β₁ c₁ θ δ μ u₁ - reprodZeta4 β₃ c₃ θ δ α μ u₁)

theorem dfeCharCoeffA2_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    dfeCharCoeffA2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      (α + μ) * (δ + μ + π) +
        (δ + μ + π) * (θ + δ + μ) *
          (1 - reprodZeta1 β₁ c₁ θ δ μ u₁ - reprodZeta2 β₂ c₂ θ π δ μ u₁) +
        (α + μ) * (θ + δ + μ) *
          (1 - reprodZeta1 β₁ c₁ θ δ μ u₁ - reprodZeta4 β₃ c₃ θ δ α μ u₁) := by rfl

@[simp]
theorem dfeCharCoeffA2_apply (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    dfeCharCoeffA2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      (α + μ) * (δ + μ + π) +
        (δ + μ + π) * (θ + δ + μ) *
          (1 - reprodZeta1 β₁ c₁ θ δ μ u₁ - reprodZeta2 β₂ c₂ θ π δ μ u₁) +
        (α + μ) * (θ + δ + μ) *
          (1 - reprodZeta1 β₁ c₁ θ δ μ u₁ - reprodZeta4 β₃ c₃ θ δ α μ u₁) := by rfl

/-- Constant coefficient
$a_3 = (\theta + \delta + \mu)(\delta + \mu + \pi)(\alpha + \mu)(1 - R_0)$
of the characteristic polynomial (2.21) (`Corr_paper_ODE.tex:478-479`). -/
noncomputable def dfeCharCoeffA3 (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) : ℝ :=
  (θ + δ + μ) * (δ + μ + π) * (α + μ) *
    (1 - basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁)

theorem dfeCharCoeffA3_def (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    dfeCharCoeffA3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      (θ + δ + μ) * (δ + μ + π) * (α + μ) *
        (1 - basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) := by rfl

@[simp]
theorem dfeCharCoeffA3_apply (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    dfeCharCoeffA3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
      (θ + δ + μ) * (δ + μ + π) * (α + μ) *
        (1 - basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) := by rfl

theorem neg_trace_reducedJacobianDFE_eq (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (hB : θ + δ + μ ≠ 0) :
    -(reducedJacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).trace =
      dfeCharCoeffA1 β₁ c₁ θ π δ α μ u₁ := by
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three]
  field_simp [hB]
  ring

theorem principalMinorSum_two_reducedJacobianDFE_eq (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0) :
    (reducedJacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).principalMinorSum 2 =
      dfeCharCoeffA2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
  rw [Matrix.principalMinorSum_two_fin_three]
  simp
  field_simp [hB, hC, hE]
  ring

theorem neg_det_reducedJacobianDFE_eq (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0) :
    -(reducedJacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).det =
      dfeCharCoeffA3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
  rw [Matrix.det_fin_three]
  simp [basicReprodNumber_def]
  field_simp [hB, hC, hE]
  ring

/-- Characteristic polynomial of the reduced $3 \times 3$ Jacobian $J_{\mathrm{red}}(E_0)$
in equation (2.21) (`Corr_paper_ODE.tex:465-480`). -/
theorem reducedJacobianDFE_charpoly_eq (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ)
    (hB : θ + δ + μ ≠ 0) (hC : δ + μ + π ≠ 0) (hE : α + μ ≠ 0) :
    (reducedJacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).charpoly =
      X ^ 3 + C (dfeCharCoeffA1 β₁ c₁ θ π δ α μ u₁) * X ^ 2 +
        C (dfeCharCoeffA2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) * X +
        C (dfeCharCoeffA3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) := by
  rw [Matrix.charpoly_fin_three,
    ← neg_trace_reducedJacobianDFE_eq β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ hB,
    ← principalMinorSum_two_reducedJacobianDFE_eq β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ hB hC hE,
    ← neg_det_reducedJacobianDFE_eq β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ hB hC hE]
  simp [sub_eq_add_neg]

/-- Seven-term algebraic identity for $a_1 a_2 - a_3$ in the proof of Theorem 4
(`Corr_paper_ODE.tex:491-504`). -/
theorem dfeCharCoeff_a1_mul_a2_sub_a3_eq (β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ) :
    dfeCharCoeffA1 β₁ c₁ θ π δ α μ u₁ *
        dfeCharCoeffA2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
      dfeCharCoeffA3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ =
    (α + μ) ^ 2 * (π + δ + μ) +
      (α + μ) ^ 2 * (θ + δ + μ) *
        (1 - reprodZeta1 β₁ c₁ θ δ μ u₁ - reprodZeta4 β₃ c₃ θ δ α μ u₁) +
      (δ + μ + π) ^ 2 * (α + μ) +
      (δ + μ + π) ^ 2 * (θ + δ + μ) *
        (1 - reprodZeta1 β₁ c₁ θ δ μ u₁ - reprodZeta2 β₂ c₂ θ π δ μ u₁) +
      (δ + μ + π) * (α + μ) * (θ + δ + μ) *
        (2 * (1 - reprodZeta1 β₁ c₁ θ δ μ u₁) + reprodZeta3 β₃ c₃ θ π δ α μ u₁) +
      (θ + δ + μ) ^ 2 * (δ + μ + π) *
        (1 - reprodZeta1 β₁ c₁ θ δ μ u₁) *
        (1 - reprodZeta1 β₁ c₁ θ δ μ u₁ - reprodZeta2 β₂ c₂ θ π δ μ u₁) +
      (θ + δ + μ) ^ 2 * (α + μ) *
        (1 - reprodZeta1 β₁ c₁ θ δ μ u₁ - reprodZeta4 β₃ c₃ θ δ α μ u₁) *
        (1 - reprodZeta1 β₁ c₁ θ δ μ u₁) := by
  simp only [dfeCharCoeffA1_def, dfeCharCoeffA2_def, dfeCharCoeffA3_def, basicReprodNumber_def]
  ring

/-! ### 3. Routh–Hurwitz Inequalities When $R_0 < 1$ -/

theorem reprodZeta1_nonneg {β₁ c₁ θ δ μ u₁ : ℝ}
    (hβ₁ : 0 ≤ β₁) (hc₁ : 0 ≤ c₁) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1) :
    0 ≤ reprodZeta1 β₁ c₁ θ δ μ u₁ := by
  rw [reprodZeta1_def]; have : 0 ≤ 1 - u₁ := sub_nonneg.mpr hu₁; positivity

theorem reprodZeta2_nonneg {β₂ c₂ θ π δ μ u₁ : ℝ}
    (hβ₂ : 0 ≤ β₂) (hc₂ : 0 ≤ c₂) (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hμ : 0 < μ)
    (hu₁ : u₁ ≤ 1) :
    0 ≤ reprodZeta2 β₂ c₂ θ π δ μ u₁ := by
  rw [reprodZeta2_def]; have : 0 ≤ 1 - u₁ := sub_nonneg.mpr hu₁; positivity

theorem reprodZeta3_nonneg {β₃ c₃ θ π δ α μ u₁ : ℝ}
    (hβ₃ : 0 ≤ β₃) (hc₃ : 0 ≤ c₃) (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hμ : 0 < μ) (hu₁ : u₁ ≤ 1) :
    0 ≤ reprodZeta3 β₃ c₃ θ π δ α μ u₁ := by
  rw [reprodZeta3_def]; have : 0 ≤ 1 - u₁ := sub_nonneg.mpr hu₁; positivity

theorem reprodZeta4_nonneg {β₃ c₃ θ δ α μ u₁ : ℝ}
    (hβ₃ : 0 ≤ β₃) (hc₃ : 0 ≤ c₃) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hu₁ : u₁ ≤ 1) :
    0 ≤ reprodZeta4 β₃ c₃ θ δ α μ u₁ := by
  rw [reprodZeta4_def]; have : 0 ≤ 1 - u₁ := sub_nonneg.mpr hu₁; positivity

theorem reprodZeta1_pos {β₁ c₁ θ δ μ u₁ : ℝ}
    (hβ₁ : 0 < β₁) (hc₁ : 0 < c₁) (hθ : 0 ≤ θ) (hδ : 0 ≤ δ) (hμ : 0 < μ) (hu₁ : u₁ < 1) :
    0 < reprodZeta1 β₁ c₁ θ δ μ u₁ := by
  rw [reprodZeta1_def]; have : 0 < 1 - u₁ := sub_pos.mpr hu₁; positivity

theorem reprodZeta1_le_basicReprodNumber (β₁ : ℝ) {β₂ β₃ : ℝ} (c₁ : ℝ) {c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1) :
    reprodZeta1 β₁ c₁ θ δ μ u₁ ≤
      basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
  rw [basicReprodNumber_def]
  linarith [reprodZeta2_nonneg hβ₂ hc₂ hθ hπ hδ hμ hu₁,
    reprodZeta3_nonneg hβ₃ hc₃ hθ hπ hδ hα hμ hu₁,
    reprodZeta4_nonneg hβ₃ hc₃ hθ hδ hα hμ hu₁]

theorem reprodZeta1_add_reprodZeta2_le_basicReprodNumber
    (β₁ β₂ : ℝ) {β₃ : ℝ} (c₁ c₂ : ℝ) {c₃ θ π δ α μ u₁ : ℝ}
    (hβ₃ : 0 ≤ β₃) (hc₃ : 0 ≤ c₃) (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α)
    (hμ : 0 < μ) (hu₁ : u₁ ≤ 1) :
    reprodZeta1 β₁ c₁ θ δ μ u₁ + reprodZeta2 β₂ c₂ θ π δ μ u₁ ≤
      basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
  rw [basicReprodNumber_def]
  linarith [reprodZeta3_nonneg hβ₃ hc₃ hθ hπ hδ hα hμ hu₁,
    reprodZeta4_nonneg hβ₃ hc₃ hθ hδ hα hμ hu₁]

theorem reprodZeta1_add_reprodZeta4_le_basicReprodNumber
    (β₁ : ℝ) {β₂ β₃ : ℝ} (c₁ : ℝ) {c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1) :
    reprodZeta1 β₁ c₁ θ δ μ u₁ + reprodZeta4 β₃ c₃ θ δ α μ u₁ ≤
      basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
  rw [basicReprodNumber_def]
  linarith [reprodZeta2_nonneg hβ₂ hc₂ hθ hπ hδ hμ hu₁,
    reprodZeta3_nonneg hβ₃ hc₃ hθ hπ hδ hα hμ hu₁]

/-- First Routh–Hurwitz condition $a_1 > 0$ when $R_0 < 1$ (equation (2.22),
`Corr_paper_ODE.tex:483-488`). -/
theorem dfeCharCoeffA1_pos {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1)
    (hR₀ : basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ < 1) :
    0 < dfeCharCoeffA1 β₁ c₁ θ π δ α μ u₁ := by
  rw [dfeCharCoeffA1_def]
  have hζ₁ : 0 < 1 - reprodZeta1 β₁ c₁ θ δ μ u₁ := by
    linarith [reprodZeta1_le_basicReprodNumber β₁ c₁ hβ₂ hβ₃ hc₂ hc₃ hθ hπ hδ hα hμ hu₁]
  positivity

/-- Positivity of $a_2 > 0$ when $R_0 < 1$ (`Corr_paper_ODE.tex:472-477`). -/
theorem dfeCharCoeffA2_pos {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1)
    (hR₀ : basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ < 1) :
    0 < dfeCharCoeffA2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
  rw [dfeCharCoeffA2_def]
  have h12 : 0 < 1 - reprodZeta1 β₁ c₁ θ δ μ u₁ - reprodZeta2 β₂ c₂ θ π δ μ u₁ := by
    linarith [reprodZeta1_add_reprodZeta2_le_basicReprodNumber β₁ β₂ c₁ c₂ hβ₃ hc₃ hθ hπ hδ hα hμ
      hu₁]
  have h14 : 0 < 1 - reprodZeta1 β₁ c₁ θ δ μ u₁ - reprodZeta4 β₃ c₃ θ δ α μ u₁ := by
    linarith [reprodZeta1_add_reprodZeta4_le_basicReprodNumber β₁ c₁ hβ₂ hβ₃ hc₂ hc₃ hθ hπ hδ hα
      hμ hu₁]
  positivity

/-- Second Routh–Hurwitz condition $a_3 > 0$ when $R_0 < 1$ (equation (2.22),
`Corr_paper_ODE.tex:483-485`). -/
theorem dfeCharCoeffA3_pos {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ)
    (hR₀ : basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ < 1) :
    0 < dfeCharCoeffA3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
  rw [dfeCharCoeffA3_def]
  have h1 : 0 < 1 - basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := sub_pos.mpr hR₀
  positivity

/-- Third Routh–Hurwitz condition $a_1 a_2 - a_3 > 0$ when $R_0 < 1$ (equation (2.22),
`Corr_paper_ODE.tex:483-507`). -/
theorem dfeCharCoeff_a1_mul_a2_sub_a3_pos {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1)
    (hR₀ : basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ < 1) :
    0 < dfeCharCoeffA1 β₁ c₁ θ π δ α μ u₁ *
          dfeCharCoeffA2 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ -
        dfeCharCoeffA3 β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ := by
  rw [dfeCharCoeff_a1_mul_a2_sub_a3_eq]
  have h1 : 0 < 1 - reprodZeta1 β₁ c₁ θ δ μ u₁ := by
    linarith [reprodZeta1_le_basicReprodNumber β₁ c₁ hβ₂ hβ₃ hc₂ hc₃ hθ hπ hδ hα hμ hu₁]
  have h12 : 0 < 1 - reprodZeta1 β₁ c₁ θ δ μ u₁ - reprodZeta2 β₂ c₂ θ π δ μ u₁ := by
    linarith [reprodZeta1_add_reprodZeta2_le_basicReprodNumber β₁ β₂ c₁ c₂ hβ₃ hc₃ hθ hπ hδ hα hμ
      hu₁]
  have h14 : 0 < 1 - reprodZeta1 β₁ c₁ θ δ μ u₁ - reprodZeta4 β₃ c₃ θ δ α μ u₁ := by
    linarith [reprodZeta1_add_reprodZeta4_le_basicReprodNumber β₁ c₁ hβ₂ hβ₃ hc₂ hc₃ hθ hπ hδ hα
      hμ hu₁]
  have h3 : 0 ≤ reprodZeta3 β₃ c₃ θ π δ α μ u₁ :=
    reprodZeta3_nonneg hβ₃ hc₃ hθ hπ hδ hα hμ hu₁
  positivity

/-! ### 4. Theorem 4: Hurwitz Stability and Local Asymptotic Stability of $E_0$ -/

/-- The reduced $3 \times 3$ Jacobian $J_{\mathrm{red}}(E_0)$ is Hurwitz stable whenever
$R_0 < 1$ (`Corr_paper_ODE.tex:481-509`). -/
theorem isHurwitzStable_reducedJacobianDFE_of_R0_lt_one
    {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1)
    (hR₀ : basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ < 1) :
    (reducedJacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).IsHurwitzStable := by
  have hB : θ + δ + μ ≠ 0 := by linarith
  have hC : δ + μ + π ≠ 0 := by linarith
  have hE : α + μ ≠ 0 := by linarith
  refine Matrix.isHurwitzStable_fin_three_of_routhHurwitz
    (reducedJacobianDFE_charpoly_eq β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ hB hC hE)
    (dfeCharCoeffA1_pos hβ₂ hβ₃ hc₂ hc₃ hθ hπ hδ hα hμ hu₁ hR₀)
    (dfeCharCoeffA2_pos hβ₂ hβ₃ hc₂ hc₃ hθ hπ hδ hα hμ hu₁ hR₀)
    (dfeCharCoeffA3_pos hθ hπ hδ hα hμ hR₀) ?_
  linarith [dfeCharCoeff_a1_mul_a2_sub_a3_pos hβ₂ hβ₃ hc₂ hc₃ hθ hπ hδ hα hμ hu₁ hR₀]

/-- The full $4 \times 4$ Jacobian $J(E_0)$ is Hurwitz stable whenever $R_0 < 1$
(`Corr_paper_ODE.tex:448-509`). -/
theorem isHurwitzStable_jacobianDFE_of_R0_lt_one
    {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1)
    (hR₀ : basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ < 1) :
    (jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).IsHurwitzStable := by
  have hred := isHurwitzStable_reducedJacobianDFE_of_R0_lt_one
    hβ₂ hβ₃ hc₂ hc₃ hθ hπ hδ hα hμ hu₁ hR₀
  rw [Matrix.isHurwitzStable_iff] at hred ⊢
  intro z hz
  rw [jacobianDFE_charpoly_eq, map_mul, mul_eq_zero] at hz
  rcases hz with hz1 | hz2
  · have hzeq : z + (μ : ℂ) = 0 := by simpa [aeval_X, aeval_C] using hz1
    have hre : z.re = -μ := by
      have := congrArg Complex.re hzeq; simp at this; linarith
    linarith
  · exact hred z hz2

/-- The Fréchet derivative operator `jacobianDFECLM` on `EuclideanSpace ℝ (Fin 4)` is Hurwitz
stable whenever $R_0 < 1$. -/
theorem isHurwitzStable_jacobianDFECLM_of_R0_lt_one
    {β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1)
    (hR₀ : basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ < 1) :
    (jacobianDFECLM β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).IsHurwitzStable := by
  rw [jacobianDFECLM_def]
  exact (ContinuousLinearMap.isHurwitzStable_conj_iff (EuclideanSpace.equiv (Fin 4) ℝ).symm
    (LinearMap.toContinuousLinearMap
      (jacobianDFE β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁).mulVecLin)).mpr
    ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff _).mpr
      (isHurwitzStable_jacobianDFE_of_R0_lt_one hβ₂ hβ₃ hc₂ hc₃ hθ hπ hδ hα hμ hu₁ hR₀))

/-- Local exponential stability of the disease-free equilibrium $E_0 = (Q_0 / \mu, 0, 0, 0)$
when $R_0 < 1$: for every prescribed radius $r > 0$, solutions starting sufficiently close to
$E_0$ remain in the $r$-ball around $E_0$ and decay exponentially to $E_0$
(Theorem 4, `Corr_paper_ODE.tex:419-422`). -/
theorem dfe_exists_ball_localExpDecay_of_R0_lt_one
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ r : ℝ}
    (hQ₀ : 0 < Q₀) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1)
    (hR₀ : basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ < 1) (hr : 0 < r) :
    ∃ δ₀ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
      ∀ x : ℝ → EuclideanSpace ℝ (Fin 4), ContinuousOn x (Ici 0) →
        (∀ t ∈ Ici (0 : ℝ),
          HasDerivWithinAt x
            (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ (x t)) (Ici 0) t) →
        ‖x 0 - diseaseFreeEq Q₀ μ‖ < δ₀ →
        ∀ t ≥ (0 : ℝ), ‖x t - diseaseFreeEq Q₀ μ‖ < r ∧
          ‖x t - diseaseFreeEq Q₀ μ‖ ≤ K * Real.exp (-γ * t) * ‖x 0 - diseaseFreeEq Q₀ μ‖ :=
  ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr
    (hivVectorField_diseaseFreeEq β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α u₁ hμ.ne')
    (hasFDerivAt_hivVectorField_diseaseFreeEq β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α u₁ hQ₀.ne' hμ.ne')
    (isHurwitzStable_jacobianDFECLM_of_R0_lt_one hβ₂ hβ₃ hc₂ hc₃ hθ hπ hδ hα hμ hu₁ hR₀)

private lemma lt_barrier_Icc_of_hasDerivWithinAt_nonpos {V V' : ℝ → ℝ} {T B : ℝ}
    (hV : ContinuousOn V (Icc 0 T)) (hVd : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s)
    (hV0 : V 0 < B) (hdec : ∀ s ∈ Ico 0 T, V s ≤ B → V' s ≤ 0) :
    ∀ t ∈ Icc 0 T, V t < B := fun t ht ↦ by
  by_contra hnot; push Not at hnot
  let S : Set ℝ := {s ∈ Icc 0 t | B ≤ V s}
  have hV_sub : ContinuousOn V (Icc 0 t) := hV.mono (Icc_subset_Icc_right ht.2)
  have hmem : sInf S ∈ S :=
    (hV_sub.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t, ⟨ht.1, le_rfl⟩, hnot⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hle := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV_sub.mono (Icc_subset_Icc_right hmem.1.2))
    (fun s hs ↦ hVd s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩)
    (fun s hs ↦ by
      have hlt : V s < B := by
        by_contra hge; push Not at hge
        exact not_le_of_gt hs.2
          (csInf_le ⟨0, fun _ hr ↦ hr.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, hge⟩)
      simpa using hdec s ⟨hs.1, hs.2.trans_le (hmem.1.2.trans ht.2)⟩ hlt.le)
    ⟨hmem.1.1, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hle; linarith [hmem.2]

private lemma isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {f : H → H} {x₀ : H} {B : H →L[ℝ] H}
    (hf0 : f x₀ = 0) (hfderiv : HasFDerivAt f B x₀) (hB : B.IsHurwitzStable) :
    ODE.IsLocallyAsymptoticallyStable f x₀ := by
  let c₁ : ℝ := 1 / (2 * (‖B‖ + 1))
  have hc₁ : 0 < c₁ := by positivity
  have hlow : ∀ u : H, c₁ * ‖u‖ ^ 2 ≤ B.lyapunovQuadratic u := hB.le_lyapunovQuadratic
  obtain ⟨c₂, hc₂, hub⟩ := hB.exists_abs_lyapunovBilinForm_le
  have hup : ∀ u : H, B.lyapunovQuadratic u ≤ c₂ * ‖u‖ ^ 2 := fun u ↦
    (le_abs_self _).trans ((hub u u).trans_eq (by ring))
  obtain ⟨ρ₁, hρ₁, hrem⟩ := Metric.eventually_nhds_iff.mp
    (Asymptotics.isLittleO_iff.mp hfderiv.isLittleO (by positivity : (0 : ℝ) < 1 / (4 * c₂)))
  refine ⟨⟨hf0, fun ε hε ↦ ?_⟩, ?_⟩
  · let ρ : ℝ := min ε ρ₁
    have hρ : 0 < ρ := lt_min hε hρ₁
    let Bbar : ℝ := c₁ * (ρ / 2) ^ 2
    have hBbar : 0 < Bbar := by positivity
    let δ : ℝ := Real.sqrt (Bbar / c₂)
    refine ⟨δ, Real.sqrt_pos.mpr (div_pos hBbar hc₂), fun T _ x hx hx0 t ht ↦ ?_⟩
    let V : ℝ → ℝ := fun s ↦ B.lyapunovQuadratic (x s - x₀)
    let V' : ℝ → ℝ := fun s ↦ 2 * B.lyapunovBilinForm (x s - x₀) (f (x s))
    have hV_cont : ContinuousOn V (Icc 0 T) :=
      hB.continuous_lyapunovQuadratic.comp_continuousOn (hx.continuousOn.sub continuousOn_const)
    have hV_deriv : ∀ s ∈ Ico 0 T, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
      hB.hasDerivWithinAt_lyapunovQuadratic_comp ((hx.hasDerivWithinAt_Ici hs).sub_const x₀)
    have hV0_lt : V 0 < Bbar := by
      have hsq : ‖x 0 - x₀‖ ^ 2 < Bbar / c₂ := by
        have := sq_lt_sq' (by linarith [norm_nonneg (x 0 - x₀), Real.sqrt_nonneg (Bbar / c₂)]) hx0
        rwa [Real.sq_sqrt (div_pos hBbar hc₂).le] at this
      calc V 0 ≤ c₂ * ‖x 0 - x₀‖ ^ 2 := hup _
        _ < c₂ * (Bbar / c₂) := mul_lt_mul_of_pos_left hsq hc₂
        _ = Bbar := mul_div_cancel₀ Bbar hc₂.ne'
    have hbelow_norm : ∀ u : H, B.lyapunovQuadratic u ≤ Bbar → ‖u‖ ≤ ρ / 2 := fun u hu ↦
      le_of_sq_le_sq (le_of_mul_le_mul_left ((hlow u).trans hu) hc₁) (by positivity)
    have hV_dec : ∀ s ∈ Ico 0 T, V s ≤ Bbar → V' s ≤ 0 := fun s _ hVs ↦ by
      set u : H := x s - x₀
      have hu_lt : dist (x s) x₀ < ρ₁ := by
        rw [dist_eq_norm]
        exact (hbelow_norm u hVs).trans_lt ((half_lt_self hρ).trans_le (min_le_right ε ρ₁))
      have hrem_s : ‖f (x s) - B u‖ ≤ (1 / (4 * c₂)) * ‖u‖ := by
        simpa only [hf0, sub_zero, u] using hrem hu_lt
      set w : H := f (x s) - B u
      have hV's : V' s = -(‖u‖ ^ 2) + 2 * B.lyapunovBilinForm u w := by
        dsimp only [V']
        rw [show f (x s) = B u + w by simp [w], hB.lyapunovBilinForm_add_right, mul_add,
          hB.two_mul_lyapunovBilinForm_apply]
      have h1 : B.lyapunovBilinForm u w ≤ c₂ * ‖u‖ * ‖w‖ := (le_abs_self _).trans (hub u w)
      have h2 : c₂ * ‖u‖ * ‖w‖ ≤ c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) :=
        mul_le_mul_of_nonneg_left hrem_s (by positivity)
      have h3 : c₂ * ‖u‖ * ((1 / (4 * c₂)) * ‖u‖) = (1 / 4 : ℝ) * ‖u‖ ^ 2 := by
        field_simp [hc₂.ne']
      linarith [sq_nonneg ‖u‖]
    have hVt := lt_barrier_Icc_of_hasDerivWithinAt_nonpos hV_cont hV_deriv hV0_lt hV_dec t ht
    exact (hbelow_norm (x t - x₀) hVt.le).trans_lt ((half_lt_self hρ).trans_le (min_le_left ε ρ₁))
  · obtain ⟨δ, hδ, K, _, α, hα, hdec⟩ :=
      ODE.exists_localExpDecay_of_hasFDerivAt_isHurwitzStable hf0 hfderiv hB
    refine ⟨δ, hδ, fun x hx hx0 ↦ ?_⟩
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (g := fun t : ℝ ↦ K * Real.exp (-α * t) * ‖x 0 - x₀‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact hdec x hx.continuousOn (fun s hs ↦ hx.hasDerivWithinAt hs) hx0 t ht
    · have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
      simpa [mul_zero, zero_mul] using (hexp.const_mul K).mul_const ‖x 0 - x₀‖

/-- **Theorem 4**: For the HIV/AIDS system (2.02), if $R_0 < 1$, the
disease-free equilibrium $E_0 = (Q_0 / \mu, 0, 0, 0)$ is locally asymptotically stable
(`Corr_paper_ODE.tex:419-422`). -/
theorem dfe_locallyAsymptoticallyStable_of_R0_lt_one
    {Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ : ℝ}
    (hQ₀ : 0 < Q₀) (hβ₂ : 0 ≤ β₂) (hβ₃ : 0 ≤ β₃) (hc₂ : 0 ≤ c₂) (hc₃ : 0 ≤ c₃)
    (hθ : 0 ≤ θ) (hπ : 0 ≤ π) (hδ : 0 ≤ δ) (hα : 0 ≤ α) (hμ : 0 < μ) (hu₁ : u₁ ≤ 1)
    (hR₀ : basicReprodNumber β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁ < 1) :
    ODE.IsLocallyAsymptoticallyStable
      (hivVectorField Q₀ β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α μ u₁) (diseaseFreeEq Q₀ μ) :=
  isLocallyAsymptoticallyStable_of_hasFDerivAt_isHurwitzStable
    (hivVectorField_diseaseFreeEq β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α u₁ hμ.ne')
    (hasFDerivAt_hivVectorField_diseaseFreeEq β₁ β₂ β₃ c₁ c₂ c₃ θ π δ α u₁ hQ₀.ne' hμ.ne')
    (isHurwitzStable_jacobianDFECLM_of_R0_lt_one hβ₂ hβ₃ hc₂ hc₃ hθ hπ hδ hα hμ hu₁ hR₀)

/-! ### 5. Table 1 Numerical Parameter Verification -/

/-- Analytical verification of Table 1 (`Corr_paper_ODE.tex:880-919`): for the parameter set
$Q_0 = 2000, \beta_1 = 0.20, \beta_2 = 0.15, \beta_3 = 0.12, c_1 = c_2 = c_3 = 1,
\theta = 0.015, \pi = 0.6, \delta = 0.1, \alpha = 1, \mu = 0.2$ and every control value
$u_1 \in [0, 1]$, the disease-free equilibrium is $E_0 = (10000, 0, 0, 0)$, the basic
reproduction number satisfies $R_0 < 1$, and $E_0$ is locally asymptotically stable. -/
theorem table1_dfe_locallyAsymptoticallyStable {u₁ : ℝ} (hu₁ : u₁ ∈ Icc (0 : ℝ) 1) :
    diseaseFreeEq 2000 (1 / 5) = hivState 10000 0 0 0 ∧
      basicReprodNumber (1 / 5) (3 / 20) (3 / 25) 1 1 1 (3 / 200) (3 / 5) (1 / 10) 1 (1 / 5) u₁ <
        1 ∧
      ODE.IsLocallyAsymptoticallyStable
        (hivVectorField 2000 (1 / 5) (3 / 20) (3 / 25) 1 1 1 (3 / 200) (3 / 5) (1 / 10) 1
          (1 / 5) u₁)
        (hivState 10000 0 0 0) := by
  have heq : diseaseFreeEq 2000 (1 / 5) = hivState 10000 0 0 0 := by
    rw [diseaseFreeEq_def]; congr 1; norm_num
  have hR₀ :
      basicReprodNumber (1 / 5) (3 / 20) (3 / 25) 1 1 1 (3 / 200) (3 / 5) (1 / 10) 1 (1 / 5) u₁ <
        1 := by
    simp only [basicReprodNumber_def, reprodZeta1_def, reprodZeta2_def, reprodZeta3_def,
      reprodZeta4_def]
    norm_num
    linarith [hu₁.1, hu₁.2]
  refine ⟨heq, hR₀, heq ▸ dfe_locallyAsymptoticallyStable_of_R0_lt_one
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hu₁.2 hR₀⟩

end Papers.arxiv_2304_08251
