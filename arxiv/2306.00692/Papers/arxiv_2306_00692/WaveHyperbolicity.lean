module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nanyondo Josephine, Henry Kasumba,
   "Analysis of Heterogeneous Vehicular Traffic: Using Proportional Densities",
   arXiv:2306.00692, https://arxiv.org/abs/2306.00692, DOI:
   https://doi.org/10.1016/j.physa.2023.129387. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteVolume.RoeSolver
public import Papers.arxiv_2306_00692.JacobianMatrix

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Characteristic Eigenstructure, Hyperbolicity, and Lax Wave Classification

Formalization of the characteristic eigenvalues, eigenvectors, hyperbolicity, and Lax wave
classification in Section 4.1.1 of Nanyondo
Josephine and Henry Kasumba, *Analysis of Heterogeneous Vehicular Traffic: Using Proportional
Densities* (`arXiv:2306.00692v1`, `Manu1ArXivSubmission.tex`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Characteristic eigenvalues and biorthogonal eigenvectors**: explicit characteristic speeds
   `arEigenvalue` ($\lambda_0 = v_m$, $\lambda_1 = v_m - \gamma_m p_m$, $\lambda_2 = v_c$,
   $\lambda_3 = v_c - \gamma_c p_c$), right eigenvectors `arRightEigenvector`, and biorthogonal
   left eigenvectors `arLeftEigenvector`.
2. **Characteristic polynomial, spectral factorization, and hyperbolicity**: characteristic
   polynomial factorization `charpoly_arExactJacobian`, right and left eigenpair identities
   `isRightEigenpair_arExactJacobian` and `isLeftEigenpair_arExactJacobian`, spectral
   factorization `arExactJacobian_eq_roeSpectralMatrix`, linear independence
   `linearIndependent_arRightEigenvector`, unconditional hyperbolicity
   `isHyperbolicMatrixAt_arExactJacobian`, permutation-ordered strict hyperbolicity
   `isStrictlyHyperbolicAt_arExactJacobian` via `arModeOrderPerm`, and a concrete
   `tableOneGeometry (1 / 5)` witness `isStrictlyHyperbolicAt_tableOne_fifth`.
3. **Lax wave classification**: linear degeneracy of the contact modes $0$ and $2$
   (`isLinearlyDegenerateField_arEigenvalue_zero`, `isLinearlyDegenerateField_arEigenvalue_two`)
   and genuine nonlinearity of the acoustic modes $1$ and $3$
   (`isGenuinelyNonlinearField_arEigenvalue_one`, `isGenuinelyNonlinearField_arEigenvalue_three`)
   on `{U : Fin 4 → ℝ | 0 < U 0 ∧ 0 < U 2}`.

## Main declarations

- `Papers.arxiv_2306_00692.arEigenvalue`,
  `Papers.arxiv_2306_00692.arRightEigenvector`,
  `Papers.arxiv_2306_00692.arLeftEigenvector`,
  `Papers.arxiv_2306_00692.charpoly_arExactJacobian`,
  `Papers.arxiv_2306_00692.isRightEigenpair_arExactJacobian`,
  `Papers.arxiv_2306_00692.arLeftEigenvector_dotProduct_arRightEigenvector`,
  `Papers.arxiv_2306_00692.arExactJacobian_eq_roeSpectralMatrix`,
  `Papers.arxiv_2306_00692.isLeftEigenpair_arExactJacobian`,
  `Papers.arxiv_2306_00692.linearIndependent_arRightEigenvector`,
  `Papers.arxiv_2306_00692.isHyperbolicMatrixAt_arExactJacobian`,
  `Papers.arxiv_2306_00692.isStrictlyHyperbolicAt_arExactJacobian`,
  `Papers.arxiv_2306_00692.arModeOrderPerm`,
  `Papers.arxiv_2306_00692.isStrictlyHyperbolicAt_tableOne_fifth`.
- `Papers.arxiv_2306_00692.isLinearlyDegenerateField_arEigenvalue_zero`,
  `Papers.arxiv_2306_00692.isGenuinelyNonlinearField_arEigenvalue_one`,
  `Papers.arxiv_2306_00692.isLinearlyDegenerateField_arEigenvalue_two`,
  `Papers.arxiv_2306_00692.isGenuinelyNonlinearField_arEigenvalue_three`.

## Source correspondence

- `Manu1ArXivSubmission.tex`: Section 4.1.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00692

open NumericalAnalysis.FiniteVolume PaperLib.Analysis.PDE.HyperbolicGTV

/-! ### 1. Characteristic Eigenvalues and Biorthogonal Eigenvectors -/

/-- Characteristic eigenvalues $(\lambda_0, \lambda_1, \lambda_2, \lambda_3) =
(v_m, v_m - \gamma_m p_m, v_c, v_c - \gamma_c p_c)$ of the two-class Aw–Rascle Jacobian. -/
noncomputable def arEigenvalue (cfg : TrafficGeometry) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let pm := motoPressure cfg (U 0)
  let pc := carPressure cfg (U 2)
  let vm := U 1 / U 0 - pm
  let vc := U 3 / U 2 - pc
  ![vm, vm - cfg.gammaMoto * pm, vc, vc - cfg.gammaCar * pc]

/-- Defining formula for `arEigenvalue`. -/
theorem arEigenvalue_def (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arEigenvalue cfg U =
      ![U 1 / U 0 - motoPressure cfg (U 0),
        U 1 / U 0 - motoPressure cfg (U 0) - cfg.gammaMoto * motoPressure cfg (U 0),
        U 3 / U 2 - carPressure cfg (U 2),
        U 3 / U 2 - carPressure cfg (U 2) - cfg.gammaCar * carPressure cfg (U 2)] := rfl

/-- Motorcycle contact eigenvalue $\lambda_0 = v_m$. -/
@[simp, grind =]
theorem arEigenvalue_zero (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arEigenvalue cfg U 0 = U 1 / U 0 - motoPressure cfg (U 0) := rfl

/-- Motorcycle acoustic eigenvalue $\lambda_1 = v_m - \gamma_m p_m$. -/
@[simp, grind =]
theorem arEigenvalue_one (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arEigenvalue cfg U 1 =
      U 1 / U 0 - motoPressure cfg (U 0) - cfg.gammaMoto * motoPressure cfg (U 0) := rfl

/-- Car contact eigenvalue $\lambda_2 = v_c$. -/
@[simp, grind =]
theorem arEigenvalue_two (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arEigenvalue cfg U 2 = U 3 / U 2 - carPressure cfg (U 2) := rfl

/-- Car acoustic eigenvalue $\lambda_3 = v_c - \gamma_c p_c$. -/
@[simp, grind =]
theorem arEigenvalue_three (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arEigenvalue cfg U 3 =
      U 3 / U 2 - carPressure cfg (U 2) - cfg.gammaCar * carPressure cfg (U 2) := rfl

/-- Right eigenvectors $(r_0, r_1, r_2, r_3)$ corresponding to `arEigenvalue`. -/
noncomputable def arRightEigenvector (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  let pm := motoPressure cfg (U 0)
  let pc := carPressure cfg (U 2)
  let vm := U 1 / U 0 - pm
  let vc := U 3 / U 2 - pc
  ![![1, (1 + cfg.gammaMoto) * pm + vm, 0, 0],
    ![1, vm + pm, 0, 0],
    ![0, 0, 1, (1 + cfg.gammaCar) * pc + vc],
    ![0, 0, 1, vc + pc]]

/-- Defining formula for `arRightEigenvector`. -/
theorem arRightEigenvector_def (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arRightEigenvector cfg U =
      ![![1, (1 + cfg.gammaMoto) * motoPressure cfg (U 0) + (U 1 / U 0 - motoPressure cfg (U 0)),
          0, 0],
        ![1, (U 1 / U 0 - motoPressure cfg (U 0)) + motoPressure cfg (U 0), 0, 0],
        ![0, 0, 1, (1 + cfg.gammaCar) * carPressure cfg (U 2) +
            (U 3 / U 2 - carPressure cfg (U 2))],
        ![0, 0, 1, (U 3 / U 2 - carPressure cfg (U 2)) + carPressure cfg (U 2)]] := rfl

/-- Right eigenvector $r_0$ for the motorcycle contact speed $\lambda_0 = v_m$. -/
@[simp, grind =]
theorem arRightEigenvector_zero (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arRightEigenvector cfg U 0 =
      ![1, (1 + cfg.gammaMoto) * motoPressure cfg (U 0) +
        (U 1 / U 0 - motoPressure cfg (U 0)), 0, 0] := rfl

/-- Right eigenvector $r_1$ for the motorcycle acoustic speed $\lambda_1 = v_m - \gamma_m p_m$. -/
@[simp, grind =]
theorem arRightEigenvector_one (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arRightEigenvector cfg U 1 =
      ![1, (U 1 / U 0 - motoPressure cfg (U 0)) + motoPressure cfg (U 0), 0, 0] := rfl

/-- Right eigenvector $r_2$ for the car contact speed $\lambda_2 = v_c$. -/
@[simp, grind =]
theorem arRightEigenvector_two (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arRightEigenvector cfg U 2 =
      ![0, 0, 1, (1 + cfg.gammaCar) * carPressure cfg (U 2) +
        (U 3 / U 2 - carPressure cfg (U 2))] := rfl

/-- Right eigenvector $r_3$ for the car acoustic speed $\lambda_3 = v_c - \gamma_c p_c$. -/
@[simp, grind =]
theorem arRightEigenvector_three (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arRightEigenvector cfg U 3 =
      ![0, 0, 1, (U 3 / U 2 - carPressure cfg (U 2)) + carPressure cfg (U 2)] := rfl

/-- Biorthogonal left eigenvectors $(l_0, l_1, l_2, l_3)$ dual to `arRightEigenvector`. -/
noncomputable def arLeftEigenvector (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    Fin 4 → Fin 4 → ℝ :=
  let pm := motoPressure cfg (U 0)
  let pc := carPressure cfg (U 2)
  let vm := U 1 / U 0 - pm
  let vc := U 3 / U 2 - pc
  ![![-(vm + pm) / (cfg.gammaMoto * pm), 1 / (cfg.gammaMoto * pm), 0, 0],
    ![((1 + cfg.gammaMoto) * pm + vm) / (cfg.gammaMoto * pm), -(1 / (cfg.gammaMoto * pm)), 0, 0],
    ![0, 0, -(vc + pc) / (cfg.gammaCar * pc), 1 / (cfg.gammaCar * pc)],
    ![0, 0, ((1 + cfg.gammaCar) * pc + vc) / (cfg.gammaCar * pc), -(1 / (cfg.gammaCar * pc))]]

/-- Defining formula for `arLeftEigenvector`. -/
theorem arLeftEigenvector_def (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arLeftEigenvector cfg U =
      ![![-((U 1 / U 0 - motoPressure cfg (U 0)) + motoPressure cfg (U 0)) /
            (cfg.gammaMoto * motoPressure cfg (U 0)),
          1 / (cfg.gammaMoto * motoPressure cfg (U 0)), 0, 0],
        ![((1 + cfg.gammaMoto) * motoPressure cfg (U 0) + (U 1 / U 0 - motoPressure cfg (U 0))) /
            (cfg.gammaMoto * motoPressure cfg (U 0)),
          -(1 / (cfg.gammaMoto * motoPressure cfg (U 0))), 0, 0],
        ![0, 0, -((U 3 / U 2 - carPressure cfg (U 2)) + carPressure cfg (U 2)) /
            (cfg.gammaCar * carPressure cfg (U 2)),
          1 / (cfg.gammaCar * carPressure cfg (U 2))],
        ![0, 0,
          ((1 + cfg.gammaCar) * carPressure cfg (U 2) + (U 3 / U 2 - carPressure cfg (U 2))) /
            (cfg.gammaCar * carPressure cfg (U 2)),
          -(1 / (cfg.gammaCar * carPressure cfg (U 2)))]] := rfl

/-- Left eigenvector $l_0$ dual to `arRightEigenvector cfg U 0`. -/
@[simp, grind =]
theorem arLeftEigenvector_zero (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arLeftEigenvector cfg U 0 =
      ![-((U 1 / U 0 - motoPressure cfg (U 0)) + motoPressure cfg (U 0)) /
          (cfg.gammaMoto * motoPressure cfg (U 0)),
        1 / (cfg.gammaMoto * motoPressure cfg (U 0)), 0, 0] := rfl

/-- Left eigenvector $l_1$ dual to `arRightEigenvector cfg U 1`. -/
@[simp, grind =]
theorem arLeftEigenvector_one (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arLeftEigenvector cfg U 1 =
      ![((1 + cfg.gammaMoto) * motoPressure cfg (U 0) + (U 1 / U 0 - motoPressure cfg (U 0))) /
          (cfg.gammaMoto * motoPressure cfg (U 0)),
        -(1 / (cfg.gammaMoto * motoPressure cfg (U 0))), 0, 0] := rfl

/-- Left eigenvector $l_2$ dual to `arRightEigenvector cfg U 2`. -/
@[simp, grind =]
theorem arLeftEigenvector_two (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arLeftEigenvector cfg U 2 =
      ![0, 0, -((U 3 / U 2 - carPressure cfg (U 2)) + carPressure cfg (U 2)) /
          (cfg.gammaCar * carPressure cfg (U 2)),
        1 / (cfg.gammaCar * carPressure cfg (U 2))] := rfl

/-- Left eigenvector $l_3$ dual to `arRightEigenvector cfg U 3`. -/
@[simp, grind =]
theorem arLeftEigenvector_three (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arLeftEigenvector cfg U 3 =
      ![0, 0,
        ((1 + cfg.gammaCar) * carPressure cfg (U 2) + (U 3 / U 2 - carPressure cfg (U 2))) /
          (cfg.gammaCar * carPressure cfg (U 2)),
        -(1 / (cfg.gammaCar * carPressure cfg (U 2)))] := rfl

/-! ### 2. Characteristic Polynomial, Eigenpairs, and Hyperbolicity -/

/-- Characteristic polynomial factorization of `arExactJacobian cfg U` via
`Matrix.det_blockDiagonal'` whenever `U 0 ≠ 0` and `U 2 ≠ 0`. -/
theorem charpoly_arExactJacobian {cfg : TrafficGeometry} {U : Fin 4 → ℝ}
    (hm : U 0 ≠ 0) (hc : U 2 ≠ 0) (lam : ℝ) :
    (lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - arExactJacobian cfg U).det =
      ∏ i : Fin 4, (lam - arEigenvalue cfg U i) := by
  rw [smul_one_sub_arExactJacobian_eq_reindex_blockDiagonal', Matrix.det_reindex_self,
    Matrix.det_blockDiagonal', Fin.prod_univ_two, arJacobianBlocks_zero, arJacobianBlocks_one,
    det_smul_one_sub_arClassJacobian lam _ _ _ _ hm,
    det_smul_one_sub_arClassJacobian lam _ _ _ _ hc, Fin.prod_univ_four]
  simp only [arEigenvalue_zero, arEigenvalue_one, arEigenvalue_two, arEigenvalue_three]
  ring

private lemma arClassJacobian_mulVec_zero (p γ ρ X : ℝ) (hρ : ρ ≠ 0) :
    let v := X / ρ - p
    (arClassJacobian p γ ρ X).mulVec ![1, (1 + γ) * p + v] = v • ![1, (1 + γ) * p + v] := by
  refine funext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      arClassJacobian_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      arClassJacobian_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hρ]
    ring

private lemma arClassJacobian_mulVec_one (p γ ρ X : ℝ) (hρ : ρ ≠ 0) :
    let v := X / ρ - p
    (arClassJacobian p γ ρ X).mulVec ![1, v + p] = (v - γ * p) • ![1, v + p] := by
  refine funext <| Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      arClassJacobian_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul,
      arClassJacobian_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hρ]
    ring

private lemma arExactJacobian_mulVec_left (cfg : TrafficGeometry) (U : Fin 4 → ℝ) (a b : ℝ) :
    (arExactJacobian cfg U).mulVec ![a, b, 0, 0] =
      ![(arJacobianBlocks cfg U 0).mulVec ![a, b] 0,
        (arJacobianBlocks cfg U 0).mulVec ![a, b] 1, 0, 0] := by
  ext k
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]

private lemma arExactJacobian_mulVec_right (cfg : TrafficGeometry) (U : Fin 4 → ℝ) (a b : ℝ) :
    (arExactJacobian cfg U).mulVec ![0, 0, a, b] =
      ![0, 0,
        (arJacobianBlocks cfg U 1).mulVec ![a, b] 0,
        (arJacobianBlocks cfg U 1).mulVec ![a, b] 1] := by
  ext k
  fin_cases k <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_four]

/-- Right eigenpair verification $B(U) r_i = \lambda_i(U) r_i$ for every state with
`U 0 ≠ 0` and `U 2 ≠ 0`. -/
theorem isRightEigenpair_arExactJacobian {cfg : TrafficGeometry} {U : Fin 4 → ℝ}
    (hm : U 0 ≠ 0) (hc : U 2 ≠ 0) (i : Fin 4) :
    IsRightEigenpair (arExactJacobian cfg U) (arEigenvalue cfg U i)
      (arRightEigenvector cfg U i) := by
  rw [isRightEigenpair_iff]
  match i with
  | 0 =>
    rw [arRightEigenvector_zero, arEigenvalue_zero, arExactJacobian_mulVec_left,
      arJacobianBlocks_zero, arClassJacobian_mulVec_zero _ _ _ _ hm]
    refine ⟨fun h ↦ by simpa using congrFun h 0, ?_⟩
    ext k; fin_cases k <;> simp
  | 1 =>
    rw [arRightEigenvector_one, arEigenvalue_one, arExactJacobian_mulVec_left,
      arJacobianBlocks_zero, arClassJacobian_mulVec_one _ _ _ _ hm]
    refine ⟨fun h ↦ by simpa using congrFun h 0, ?_⟩
    ext k; fin_cases k <;> simp
  | 2 =>
    rw [arRightEigenvector_two, arEigenvalue_two, arExactJacobian_mulVec_right,
      arJacobianBlocks_one, arClassJacobian_mulVec_zero _ _ _ _ hc]
    refine ⟨fun h ↦ by simpa using congrFun h 2, ?_⟩
    ext k; fin_cases k <;> simp
  | 3 =>
    rw [arRightEigenvector_three, arEigenvalue_three, arExactJacobian_mulVec_right,
      arJacobianBlocks_one, arClassJacobian_mulVec_one _ _ _ _ hc]
    refine ⟨fun h ↦ by simpa using congrFun h 2, ?_⟩
    ext k; fin_cases k <;> simp

/-- Exact biorthogonality $l_i \cdot r_j = \delta_{ij}$ for every physical configuration and
positive-density state. -/
theorem arLeftEigenvector_dotProduct_arRightEigenvector {cfg : TrafficGeometry}
    (hcfg : cfg.IsPhysical) {U : Fin 4 → ℝ} (hm : 0 < U 0) (hc : 0 < U 2) (i j : Fin 4) :
    arLeftEigenvector cfg U i ⬝ᵥ arRightEigenvector cfg U j = if i = j then 1 else 0 := by
  have hgm : cfg.gammaMoto ≠ 0 := hcfg.gammaMoto_pos.ne'
  have hpm : motoPressure cfg (U 0) ≠ 0 := (motoPressure_pos hcfg hm).ne'
  have hgc : cfg.gammaCar ≠ 0 := hcfg.gammaCar_pos.ne'
  have hpc : carPressure cfg (U 2) ≠ 0 := (carPressure_pos hcfg hc).ne'
  fin_cases i <;> fin_cases j <;>
    simp [dotProduct, Fin.sum_univ_four] <;>
    field_simp [hgm, hpm, hgc, hpc] <;>
    ring

/-- Spectral factorization $B(U) = R\,\mathrm{diag}(\lambda(U))\,L$ via
`NumericalAnalysis.FiniteVolume.roeSpectralMatrix`. -/
theorem arExactJacobian_eq_roeSpectralMatrix {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {U : Fin 4 → ℝ} (hm : 0 < U 0) (hc : 0 < U 2) :
    arExactJacobian cfg U =
      roeSpectralMatrix (arRightEigenvector cfg U) (arLeftEigenvector cfg U)
        (arEigenvalue cfg U) :=
  eq_roeSpectralMatrix_of_rightEigenpair
    (roeLeftMatrix_mul_roeEigenMatrix_eq_one
      (arLeftEigenvector_dotProduct_arRightEigenvector hcfg hm hc))
    (isRightEigenpair_arExactJacobian hm.ne' hc.ne')

/-- Left eigenpair verification $l_i^\top B(U) = \lambda_i(U) l_i^\top$ for every physical
configuration and positive-density state. -/
theorem isLeftEigenpair_arExactJacobian {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {U : Fin 4 → ℝ} (hm : 0 < U 0) (hc : 0 < U 2) (i : Fin 4) :
    IsLeftEigenpair (arExactJacobian cfg U) (arEigenvalue cfg U i)
      (arLeftEigenvector cfg U i) := by
  have hLR : roeLeftMatrix (arLeftEigenvector cfg U) *
      roeEigenMatrix (arRightEigenvector cfg U) = 1 :=
    roeLeftMatrix_mul_roeEigenMatrix_eq_one
      (arLeftEigenvector_dotProduct_arRightEigenvector hcfg hm hc)
  have hspec := arExactJacobian_eq_roeSpectralMatrix hcfg hm hc
  have hLM : roeLeftMatrix (arLeftEigenvector cfg U) * arExactJacobian cfg U =
      Matrix.diagonal (arEigenvalue cfg U) * roeLeftMatrix (arLeftEigenvector cfg U) := by
    rw [hspec, roeSpectralMatrix_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hLR, Matrix.one_mul]
  rw [isLeftEigenpair_iff]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h1 := arLeftEigenvector_dotProduct_arRightEigenvector hcfg hm hc i i
    simp [h] at h1
  · ext k
    have hik := congrFun (congrFun hLM i) k
    simpa [Matrix.mul_apply, Matrix.vecMul, dotProduct, roeLeftMatrix_apply,
      Matrix.diagonal_apply, mul_comm] using hik

/-- Linear independence of the four right eigenvectors `arRightEigenvector cfg U` for every
physical configuration and positive-density state. -/
theorem linearIndependent_arRightEigenvector {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {U : Fin 4 → ℝ} (hm : 0 < U 0) (hc : 0 < U 2) :
    LinearIndependent ℝ (arRightEigenvector cfg U) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum i
  have hdot :
      arLeftEigenvector cfg U i ⬝ᵥ (∑ j : Fin 4, c j • arRightEigenvector cfg U j) = 0 := by
    rw [hsum, dotProduct_zero]
  simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul,
    arLeftEigenvector_dotProduct_arRightEigenvector hcfg hm hc] at hdot
  simpa using hdot

/-- Unconditional hyperbolicity (real diagonalizability) of `arExactJacobian cfg U` in the sense
of `NumericalAnalysis.FiniteVolume.IsHyperbolicMatrixAt` for every physical configuration and
positive-density state. -/
theorem isHyperbolicMatrixAt_arExactJacobian {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {U : Fin 4 → ℝ} (hm : 0 < U 0) (hc : 0 < U 2) :
    IsHyperbolicMatrixAt (arExactJacobian cfg U) :=
  isHyperbolicMatrixAt_of_biorthogonal
    (arLeftEigenvector_dotProduct_arRightEigenvector hcfg hm hc)
    (isRightEigenpair_arExactJacobian hm.ne' hc.ne')

/-- Pointwise strict hyperbolicity of `arExactJacobian cfg U` along any permutation
$\sigma \in S_4$ placing the four characteristic speeds in strictly increasing order. -/
theorem isStrictlyHyperbolicAt_arExactJacobian {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {U : Fin 4 → ℝ} (hm : 0 < U 0) (hc : 0 < U 2) (σ : Equiv.Perm (Fin 4))
    (hmono : StrictMono (arEigenvalue cfg U ∘ σ)) :
    IsStrictlyHyperbolicAt (arExactJacobian cfg U)
      (arEigenvalue cfg U ∘ σ)
      (arLeftEigenvector cfg U ∘ σ)
      (arRightEigenvector cfg U ∘ σ) :=
  isStrictlyHyperbolicAt_iff.mpr
    ⟨hmono,
      fun i ↦ isLeftEigenpair_arExactJacobian hcfg hm hc (σ i),
      fun i ↦ isRightEigenpair_arExactJacobian hm.ne' hc.ne' (σ i),
      fun i ↦ by
        simpa using arLeftEigenvector_dotProduct_arRightEigenvector hcfg hm hc (σ i) (σ i)⟩

/-- Canonical mode permutation reordering $(v_m, v_m - \gamma_m p_m, v_c, v_c - \gamma_c p_c)$ to
$(v_m - \gamma_m p_m, v_m, v_c - \gamma_c p_c, v_c)$. -/
def arModeOrderPerm : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3

/-- Defining formula for `arModeOrderPerm`. -/
theorem arModeOrderPerm_def :
    arModeOrderPerm = Equiv.swap (0 : Fin 4) 1 * Equiv.swap (2 : Fin 4) 3 := rfl

/-- Evaluation of `arModeOrderPerm` at index `0`. -/
@[simp, grind =]
theorem arModeOrderPerm_zero : arModeOrderPerm 0 = 1 := by decide

/-- Evaluation of `arModeOrderPerm` at index `1`. -/
@[simp, grind =]
theorem arModeOrderPerm_one : arModeOrderPerm 1 = 0 := by decide

/-- Evaluation of `arModeOrderPerm` at index `2`. -/
@[simp, grind =]
theorem arModeOrderPerm_two : arModeOrderPerm 2 = 3 := by decide

/-- Evaluation of `arModeOrderPerm` at index `3`. -/
@[simp, grind =]
theorem arModeOrderPerm_three : arModeOrderPerm 3 = 2 := by decide

/-- Non-vacuity witness on `tableOneGeometry (1 / 5)`: at the positive state
$U = \mathrm{primToCons}\, (\mathrm{tableOneGeometry}\,(1/5))\,[75/332,\, 4,\, 75/83,\, 8]$
(with area occupancies $AO_m = 1/2 < 0.85$ and $AO_c = 1/2 < 0.74$), `arExactJacobian` is strictly
hyperbolic along `arModeOrderPerm`. -/
theorem isStrictlyHyperbolicAt_tableOne_fifth :
    let cfg := tableOneGeometry (1 / 5)
    let U := primToCons cfg ![(75 / 332 : ℝ), 4, 75 / 83, 8]
    IsStrictlyHyperbolicAt (arExactJacobian cfg U)
      (arEigenvalue cfg U ∘ arModeOrderPerm)
      (arLeftEigenvector cfg U ∘ arModeOrderPerm)
      (arRightEigenvector cfg U ∘ arModeOrderPerm) := by
  intro cfg U
  have hcfg : cfg.IsPhysical := isPhysical_tableOneGeometry_fifth
  have hU0 : U 0 = 75 / 332 := primToCons_zero cfg _
  have hU1 : U 1 = 75 / 332 * (4 + motoPressure cfg (75 / 332)) := by simp [U]
  have hU2 : U 2 = 75 / 83 := primToCons_two cfg _
  have hU3 : U 3 = 75 / 83 * (8 + carPressure cfg (75 / 83)) := by simp [U]
  have hm : 0 < U 0 := by rw [hU0]; norm_num
  have hc : 0 < U 2 := by rw [hU2]; norm_num
  refine isStrictlyHyperbolicAt_arExactJacobian hcfg hm hc arModeOrderPerm ?_
  have hpsi := psi_tableOne_fifth
  have hpm_arg : psiMoto cfg * (75 / 332 : ℝ) = 1 / 2 := by
    rw [hpsi.2]; norm_num
  have hpc_arg : psiCar cfg * (75 / 83 : ℝ) = 1 / 2 := by
    rw [hpsi.1]; norm_num
  have hgm : cfg.gammaMoto = 2.23 := tableOneGeometry_gammaMoto _
  have hgc : cfg.gammaCar = 2.12 := tableOneGeometry_gammaCar _
  have hpm_def : motoPressure cfg (U 0) = (1 / 2 : ℝ) ^ (2.23 : ℝ) := by
    rw [hU0, motoPressure_def, hpm_arg, hgm]
  have hpc_def : carPressure cfg (U 2) = (1 / 2 : ℝ) ^ (2.12 : ℝ) := by
    rw [hU2, carPressure_def, hpc_arg, hgc]
  have hpm_pos : 0 < motoPressure cfg (U 0) := motoPressure_pos hcfg hm
  have hpc_pos : 0 < carPressure cfg (U 2) := carPressure_pos hcfg hc
  have hpm_le : motoPressure cfg (U 0) ≤ 1 / 2 := by
    rw [hpm_def]
    simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (show (1 : ℝ) ≤ 2.23 by norm_num)
  have hpc_le : carPressure cfg (U 2) ≤ 1 / 2 := by
    rw [hpc_def]
    simpa using Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num)
      (show (1 : ℝ) ≤ 2.12 by norm_num)
  have hl0 : arEigenvalue cfg U 0 = 4 := by
    rw [arEigenvalue_zero, hU1, hU0, mul_div_cancel_left₀ _ (by norm_num)]
    ring
  have hl1 : arEigenvalue cfg U 1 = 4 - 2.23 * motoPressure cfg (U 0) := by
    rw [arEigenvalue_one, ← arEigenvalue_zero, hl0, hgm]
  have hl2 : arEigenvalue cfg U 2 = 8 := by
    rw [arEigenvalue_two, hU3, hU2, mul_div_cancel_left₀ _ (by norm_num)]
    ring
  have hl3 : arEigenvalue cfg U 3 = 8 - 2.12 * carPressure cfg (U 2) := by
    rw [arEigenvalue_three, ← arEigenvalue_two, hl2, hgc]
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i
  · change arEigenvalue cfg U (arModeOrderPerm 0) < arEigenvalue cfg U (arModeOrderPerm 1)
    rw [arModeOrderPerm_zero, arModeOrderPerm_one, hl1, hl0]
    linarith
  · change arEigenvalue cfg U (arModeOrderPerm 1) < arEigenvalue cfg U (arModeOrderPerm 2)
    rw [arModeOrderPerm_one, arModeOrderPerm_two, hl0, hl3]
    linarith
  · change arEigenvalue cfg U (arModeOrderPerm 2) < arEigenvalue cfg U (arModeOrderPerm 3)
    rw [arModeOrderPerm_two, arModeOrderPerm_three, hl3, hl2]
    linarith

/-! ### 3. Lax Wave Classification -/

private lemma hasFDerivAt_arVelocity {p : ℝ → ℝ} {γ : ℝ} (idxρ idxX : Fin 4) {U : Fin 4 → ℝ}
    (hρ : U idxρ ≠ 0) (hp : HasDerivAt p (γ * p (U idxρ) / U idxρ) (U idxρ)) :
    HasFDerivAt (fun V : Fin 4 → ℝ ↦ V idxX / V idxρ - p (V idxρ))
      ((-((1 + γ) * p (U idxρ) + (U idxX / U idxρ - p (U idxρ))) / U idxρ) •
          ContinuousLinearMap.proj (R := ℝ) idxρ +
        (1 / U idxρ) • ContinuousLinearMap.proj (R := ℝ) idxX) U := by
  have pρ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxρ).hasFDerivAt (x := U)
  have pX :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxX).hasFDerivAt (x := U)
  have hinv : HasFDerivAt (fun V : Fin 4 → ℝ ↦ (V idxρ)⁻¹)
      (-(U idxρ ^ 2)⁻¹ • ContinuousLinearMap.proj (R := ℝ) idxρ) U :=
    (hasDerivAt_inv hρ).comp_hasFDerivAt U pρ
  have hdiv : HasFDerivAt (fun V : Fin 4 → ℝ ↦ V idxX / V idxρ)
      (U idxX • (-(U idxρ ^ 2)⁻¹ • ContinuousLinearMap.proj (R := ℝ) idxρ) +
        (U idxρ)⁻¹ • ContinuousLinearMap.proj (R := ℝ) idxX) U := by
    simpa [div_eq_mul_inv] using pX.fun_mul hinv
  have hpcomp : HasFDerivAt (fun V : Fin 4 → ℝ ↦ p (V idxρ))
      ((γ * p (U idxρ) / U idxρ) • ContinuousLinearMap.proj (R := ℝ) idxρ) U :=
    hp.comp_hasFDerivAt U pρ
  refine (hdiv.sub hpcomp).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp [hρ]
  ring

private lemma hasFDerivAt_arAcousticEigenvalue {p : ℝ → ℝ} {γ : ℝ} (idxρ idxX : Fin 4)
    {U : Fin 4 → ℝ} (hρ : U idxρ ≠ 0) (hp : HasDerivAt p (γ * p (U idxρ) / U idxρ) (U idxρ)) :
    HasFDerivAt (fun V : Fin 4 → ℝ ↦ V idxX / V idxρ - p (V idxρ) - γ * p (V idxρ))
      (((-((1 + γ) * p (U idxρ) + (U idxX / U idxρ - p (U idxρ))) / U idxρ) -
          γ * (γ * p (U idxρ) / U idxρ)) •
          ContinuousLinearMap.proj (R := ℝ) idxρ +
        (1 / U idxρ) • ContinuousLinearMap.proj (R := ℝ) idxX) U := by
  have pρ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxρ).hasFDerivAt (x := U)
  have hvel := hasFDerivAt_arVelocity idxρ idxX hρ hp
  have hpcomp : HasFDerivAt (fun V : Fin 4 → ℝ ↦ γ * p (V idxρ))
      ((γ * (γ * p (U idxρ) / U idxρ)) • ContinuousLinearMap.proj (R := ℝ) idxρ) U := by
    simpa [smul_smul] using (hp.comp_hasFDerivAt U pρ).const_mul γ
  refine (hvel.sub hpcomp).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  ring

/-- Lax linear degeneracy of mode $0$ ($\lambda_0 = v_m$): on `{U | 0 < U 0 ∧ 0 < U 2}`,
$\lambda_0$ is Fréchet differentiable and $D\lambda_0(U)\, r_0(U) = 0$. -/
theorem isLinearlyDegenerateField_arEigenvalue_zero
    {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical) :
    IsLinearlyDegenerateField (fun U ↦ arEigenvalue cfg U 0) (fun U ↦ arRightEigenvector cfg U 0)
      {U : Fin 4 → ℝ | 0 < U 0 ∧ 0 < U 2} := by
  rw [isLinearlyDegenerateField_iff]
  intro U ⟨hm, _⟩
  have hpm : HasDerivAt (motoPressure cfg) (cfg.gammaMoto * motoPressure cfg (U 0) / U 0) (U 0) :=
    motoPressureDeriv_eq_gamma_mul_div hcfg hm ▸ hasDerivAt_motoPressure hcfg hm
  have hfd := (hasFDerivAt_arVelocity 0 1 hm.ne' hpm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun V ↦ arEigenvalue_zero cfg V)
  refine ⟨fun h ↦ by simpa [arRightEigenvector_zero] using congrFun h 0, hfd.differentiableAt, ?_⟩
  rw [hfd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    arRightEigenvector_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hm.ne']
  ring

/-- Lax genuine nonlinearity of mode $1$ ($\lambda_1 = v_m - \gamma_m p_m$): on
`{U | 0 < U 0 ∧ 0 < U 2}`, $\lambda_1$ is Fréchet differentiable and
$D\lambda_1(U)\, r_1(U) = -\gamma_m (1 + \gamma_m) p_m / \rho_m \neq 0$. -/
theorem isGenuinelyNonlinearField_arEigenvalue_one
    {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical) :
    IsGenuinelyNonlinearField (fun U ↦ arEigenvalue cfg U 1) (fun U ↦ arRightEigenvector cfg U 1)
      {U : Fin 4 → ℝ | 0 < U 0 ∧ 0 < U 2} := by
  rw [isGenuinelyNonlinearField_iff]
  intro U ⟨hm, _⟩
  have hpm : HasDerivAt (motoPressure cfg) (cfg.gammaMoto * motoPressure cfg (U 0) / U 0) (U 0) :=
    motoPressureDeriv_eq_gamma_mul_div hcfg hm ▸ hasDerivAt_motoPressure hcfg hm
  have hfd := (hasFDerivAt_arAcousticEigenvalue 0 1 hm.ne' hpm).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun V ↦ arEigenvalue_one cfg V)
  refine ⟨hfd.differentiableAt, ?_⟩
  rw [hfd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    arRightEigenvector_one, Matrix.cons_val_zero, Matrix.cons_val_one]
  have heq :
      (-((1 + cfg.gammaMoto) * motoPressure cfg (U 0) + (U 1 / U 0 - motoPressure cfg (U 0))) /
          U 0 - cfg.gammaMoto * (cfg.gammaMoto * motoPressure cfg (U 0) / U 0)) * 1 +
          1 / U 0 * (U 1 / U 0 - motoPressure cfg (U 0) + motoPressure cfg (U 0)) =
        -(cfg.gammaMoto * (1 + cfg.gammaMoto) * motoPressure cfg (U 0) / U 0) := by
    field_simp [hm.ne']
    ring
  rw [heq]
  have hpos : 0 < cfg.gammaMoto * (1 + cfg.gammaMoto) * motoPressure cfg (U 0) / U 0 :=
    div_pos (mul_pos (mul_pos hcfg.gammaMoto_pos (by linarith [hcfg.gammaMoto_pos]))
      (motoPressure_pos hcfg hm)) hm
  linarith

/-- Lax linear degeneracy of mode $2$ ($\lambda_2 = v_c$): on `{U | 0 < U 0 ∧ 0 < U 2}`,
$\lambda_2$ is Fréchet differentiable and $D\lambda_2(U)\, r_2(U) = 0$. -/
theorem isLinearlyDegenerateField_arEigenvalue_two
    {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical) :
    IsLinearlyDegenerateField (fun U ↦ arEigenvalue cfg U 2) (fun U ↦ arRightEigenvector cfg U 2)
      {U : Fin 4 → ℝ | 0 < U 0 ∧ 0 < U 2} := by
  rw [isLinearlyDegenerateField_iff]
  intro U ⟨_, hc⟩
  have hpc : HasDerivAt (carPressure cfg) (cfg.gammaCar * carPressure cfg (U 2) / U 2) (U 2) :=
    carPressureDeriv_eq_gamma_mul_div hcfg hc ▸ hasDerivAt_carPressure hcfg hc
  have hfd := (hasFDerivAt_arVelocity 2 3 hc.ne' hpc).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun V ↦ arEigenvalue_two cfg V)
  refine ⟨fun h ↦ by simpa [arRightEigenvector_two] using congrFun h 2, hfd.differentiableAt, ?_⟩
  rw [hfd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    arRightEigenvector_two, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  field_simp [hc.ne']
  ring

/-- Lax genuine nonlinearity of mode $3$ ($\lambda_3 = v_c - \gamma_c p_c$): on
`{U | 0 < U 0 ∧ 0 < U 2}`, $\lambda_3$ is Fréchet differentiable and
$D\lambda_3(U)\, r_3(U) = -\gamma_c (1 + \gamma_c) p_c / \rho_c \neq 0$. -/
theorem isGenuinelyNonlinearField_arEigenvalue_three {cfg : TrafficGeometry}
    (hcfg : cfg.IsPhysical) :
    IsGenuinelyNonlinearField (fun U ↦ arEigenvalue cfg U 3) (fun U ↦ arRightEigenvector cfg U 3)
      {U : Fin 4 → ℝ | 0 < U 0 ∧ 0 < U 2} := by
  rw [isGenuinelyNonlinearField_iff]
  intro U ⟨_, hc⟩
  have hpc : HasDerivAt (carPressure cfg) (cfg.gammaCar * carPressure cfg (U 2) / U 2) (U 2) :=
    carPressureDeriv_eq_gamma_mul_div hcfg hc ▸ hasDerivAt_carPressure hcfg hc
  have hfd := (hasFDerivAt_arAcousticEigenvalue 2 3 hc.ne' hpc).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun V ↦ arEigenvalue_three cfg V)
  refine ⟨hfd.differentiableAt, ?_⟩
  rw [hfd.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    arRightEigenvector_three, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons]
  have heq :
      (-((1 + cfg.gammaCar) * carPressure cfg (U 2) + (U 3 / U 2 - carPressure cfg (U 2))) /
          U 2 - cfg.gammaCar * (cfg.gammaCar * carPressure cfg (U 2) / U 2)) * 1 +
          1 / U 2 * (U 3 / U 2 - carPressure cfg (U 2) + carPressure cfg (U 2)) =
        -(cfg.gammaCar * (1 + cfg.gammaCar) * carPressure cfg (U 2) / U 2) := by
    field_simp [hc.ne']
    ring
  rw [heq]
  have hpos : 0 < cfg.gammaCar * (1 + cfg.gammaCar) * carPressure cfg (U 2) / U 2 :=
    div_pos (mul_pos (mul_pos hcfg.gammaCar_pos (by linarith [hcfg.gammaCar_pos]))
      (carPressure_pos hcfg hc)) hc
  linarith

end Papers.arxiv_2306_00692
