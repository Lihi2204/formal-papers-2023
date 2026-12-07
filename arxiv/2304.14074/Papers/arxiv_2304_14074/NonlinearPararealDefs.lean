module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Garai, Bankim C. Mandal, "Linear
   and Nonlinear Parareal Methods for the Cahn-Hilliard Equation", arXiv:2304.14074,
   https://arxiv.org/abs/2304.14074v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.PararealContraction
public import Papers.arxiv_2304_14074.DiscreteCahnHilliard

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear Parareal Methods (`NPA-I` and `NPA-II`): Operators, Newton Step, and Coarse Properties

Formalization of the nonlinear Parareal propagators, Newton-linearized coarse step
(Eqs. (3.17)–(3.19), `Parareal_for_CH.tex:506–516`), and coarse growth and Lipschitz bounds from
Section 3 (`Parareal_for_CH.tex:412–532`) of Gobinda Garai and Bankim C. Mandal, "Linear and
Nonlinear Parareal Methods for the Cahn-Hilliard Equation" (`arXiv:2304.14074v1`), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_14074.npaIFineOp`, `Papers.arxiv_2304_14074.npaICoarseOp`,
  `Papers.arxiv_2304_14074.npaIIter`, `Papers.arxiv_2304_14074.npaIExact`,
  `Papers.arxiv_2304_14074.npaIError`: `NPA-I` propagators, iterates, and errors.
* `Papers.arxiv_2304_14074.npaIIFineOp`, `Papers.arxiv_2304_14074.npaIINonlinearRes`,
  `Papers.arxiv_2304_14074.npaIINewtonMat`, `Papers.arxiv_2304_14074.npaIINewtonStep`,
  `Papers.arxiv_2304_14074.npaIICoarseOp`, `Papers.arxiv_2304_14074.npaIICoarseOpLit`,
  `Papers.arxiv_2304_14074.npaIIPureCoarseOp`, `Papers.arxiv_2304_14074.npaIIIter`,
  `Papers.arxiv_2304_14074.npaIIExact`, `Papers.arxiv_2304_14074.npaIIError`: `NPA-II`
  nonlinear residual (Eq. (3.17)), Newton update (Eq. (3.18)), linearized and unlinearized
  coarse propagators, and Parareal iterates.
* `Papers.arxiv_2304_14074.npaIGrowth`, `Papers.arxiv_2304_14074.npaILipschitz`,
  `Papers.arxiv_2304_14074.npaIIGrowth`, `Papers.arxiv_2304_14074.npaIILipschitz`,
  `Papers.arxiv_2304_14074.npaII_lip_m_zero_false`: coarse growth/Lipschitz contraction bounds
  and sharpness of `1 ≤ m` in Lemma 3.18 (`Parareal_for_CH.tex:525–532`).

## Source correspondence

* `Parareal_for_CH.tex` (`arXiv:2304.14074v1`, Section 3, `Parareal_for_CH.tex:412–532`):
  * Lemma 3.12 (`Parareal_for_CH.tex:413–419`): `npaIGrowth`, `npaIGrowth_strict`
  * Lemma 3.13 (`Parareal_for_CH.tex:421–428`): `npaILipschitz`
  * Eqs. (3.17)–(3.19) (`Parareal_for_CH.tex:505–517`): `npaIINonlinearRes`,
    `npaIINonlinearRes_eq_zero_iff`, `npaIINewtonMat`, `isUnit_npaIINewtonMat`,
    `npaIINewtonStep`, `npaIINewtonStep_spec`, `npaIINewtonStep_fixed_point_iff`,
    `npaIICoarseOp`, `npaIICoarseOpLit`
  * Lemma 3.17 (`Parareal_for_CH.tex:518–524`): `npaIIGrowth`, `npaIIGrowth_strict`,
    `npaIIGrowthLit`
  * Lemma 3.18 (`Parareal_for_CH.tex:525–532`): `npaIILipschitz`, `npaIILipschitzLit`,
    `npaII_lip_m_zero_false`

## Formalization Notes

* In Eq. (3.19) (`Parareal_for_CH.tex:515`), the factor `\varepsilon^2` on `\Delta T D_h^2` is
  omitted in print (`npaIICoarseOpLit`), whereas Eq. (3.18) (`Parareal_for_CH.tex:511`) and `P_3`
  retain `\varepsilon^2` (`npaIICoarseOp`).
* In Lemma 3.18 (`Parareal_for_CH.tex:525–532`), the bound `‖P_3^m‖ ≤ ‖P_3‖` requires `1 ≤ m`;
  at `m = 0`, `P_3^0 = I` violates `‖u₁ - u₂‖ ≤ ‖P_3‖ * ‖u₁ - u₂‖` (`npaII_lip_m_zero_false`).
-/

public section

open scoped Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2304_14074

/-! ### 1. `NPA-I` and `NPA-II` Propagators, Nonlinear Residual, and Newton Iteration -/

section Definitions

/-- Fine propagator for `NPA-I`: `J` steps of the nonlinear Eyre scheme with fine step
`ΔT / J`. -/
noncomputable def npaIFineOp (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  nonlinApprox1FineOp Nx h ΔT ε J u

/-- Definitional unfolding of `npaIFineOp`. -/
theorem npaIFineOp_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    npaIFineOp Nx h ΔT ε J u = nonlinApprox1FineOp Nx h ΔT ε J u := by rfl

/-- Linearized coarse propagator for `NPA-I`, acting by `P_1`. -/
noncomputable def npaICoarseOp (Nx : ℕ) (h ΔT ε : ℝ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  (coarseAmplification Nx h ΔT ε 1).toEuclideanLin u

/-- Definitional unfolding of `npaICoarseOp`. -/
theorem npaICoarseOp_def (Nx : ℕ) (h ΔT ε : ℝ) (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    npaICoarseOp Nx h ΔT ε u = (coarseAmplification Nx h ΔT ε 1).toEuclideanLin u := by rfl

/-- Discrete Parareal iterates `U_n^k` for `NPA-I`. -/
noncomputable def npaIIter (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  pararealIter (fun _ ↦ npaICoarseOp Nx h ΔT ε) (fun _ ↦ npaIFineOp Nx h ΔT ε J)
    u₀ (seqTraj (fun _ ↦ npaICoarseOp Nx h ΔT ε) u₀) k n

/-- Definitional unfolding of `npaIIter`. -/
theorem npaIIter_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) :
    npaIIter Nx h ΔT ε J u₀ k n = pararealIter
      (fun _ ↦ npaICoarseOp Nx h ΔT ε) (fun _ ↦ npaIFineOp Nx h ΔT ε J)
      u₀ (seqTraj (fun _ ↦ npaICoarseOp Nx h ΔT ε) u₀) k n := by rfl

/-- Exact sequential fine trajectory `U_n` for `NPA-I`. -/
noncomputable def npaIExact (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (n : ℕ) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  seqTraj (fun _ ↦ npaIFineOp Nx h ΔT ε J) u₀ n

/-- Definitional unfolding of `npaIExact`. -/
theorem npaIExact_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (n : ℕ) :
    npaIExact Nx h ΔT ε J u₀ n =
      seqTraj (fun _ ↦ npaIFineOp Nx h ΔT ε J) u₀ n := by rfl

/-- Parareal error `E_n^k = U_n - U_n^k` for `NPA-I`. -/
noncomputable def npaIError (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  NumericalAnalysis.Parareal.pararealError
    (fun _ ↦ npaICoarseOp Nx h ΔT ε) (fun _ ↦ npaIFineOp Nx h ΔT ε J) u₀ k n

/-- Definitional unfolding of `npaIError`. -/
theorem npaIError_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) :
    npaIError Nx h ΔT ε J u₀ k n = NumericalAnalysis.Parareal.pararealError
      (fun _ ↦ npaICoarseOp Nx h ΔT ε) (fun _ ↦ npaIFineOp Nx h ΔT ε J) u₀ k n := by rfl

/-- Evaluation of `npaIError` as `npaIExact - npaIIter`. -/
@[simp, grind =]
theorem npaIError_apply (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) :
    npaIError Nx h ΔT ε J u₀ k n =
      npaIExact Nx h ΔT ε J u₀ n - npaIIter Nx h ΔT ε J u₀ k n := by
  rw [npaIError_def, NumericalAnalysis.Parareal.pararealError_apply, npaIExact_def, npaIIter_def]

/-- Fine propagator for `NPA-II`: `J` steps of the nonlinear Eyre scheme with fine step
`ΔT / J`. -/
noncomputable def npaIIFineOp (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  nonlinApprox1FineOp Nx h ΔT ε J u

/-- Definitional unfolding of `npaIIFineOp`. -/
theorem npaIIFineOp_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    npaIIFineOp Nx h ΔT ε J u = nonlinApprox1FineOp Nx h ΔT ε J u := by rfl

/-- `npaIIFineOp` agrees pointwise with `npaIFineOp`. -/
theorem npaIIFineOp_eq_npaIFineOp (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    npaIIFineOp Nx h ΔT ε J u = npaIFineOp Nx h ΔT ε J u := by rfl

/-- Nonlinear residual `H(y) = y + ε² Δt D_h² y - Δt D_h y³ - (I - Δt D_h) u` whose zeros
define the nonlinear Eyre step in `NPA-II`. -/
noncomputable def npaIINonlinearRes (Nx : ℕ) (h Δt ε : ℝ)
    (u y : EuclideanSpace ℝ (Fin (Nx - 2))) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  y + (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2).toEuclideanLin y -
    Δt • (discreteLaplacian Nx h).toEuclideanLin (entryCube y) -
    (1 - Δt • discreteLaplacian Nx h).toEuclideanLin u

/-- Definitional unfolding of `npaIINonlinearRes`. -/
theorem npaIINonlinearRes_def (Nx : ℕ) (h Δt ε : ℝ)
    (u y : EuclideanSpace ℝ (Fin (Nx - 2))) :
    npaIINonlinearRes Nx h Δt ε u y =
      y + (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2).toEuclideanLin y -
        Δt • (discreteLaplacian Nx h).toEuclideanLin (entryCube y) -
        (1 - Δt • discreteLaplacian Nx h).toEuclideanLin u := by rfl

/-- Zeros of `npaIINonlinearRes Nx h Δt ε u` coincide with `nonlinApprox1Step Nx h Δt ε u`
whenever `h ≠ 0`, `0 < Δt`, and `0 < ε`. -/
theorem npaIINonlinearRes_eq_zero_iff (Nx : ℕ) {h Δt ε : ℝ} (hh : h ≠ 0) (hΔt : 0 < Δt)
    (hε : 0 < ε) (u y : EuclideanSpace ℝ (Fin (Nx - 2))) :
    npaIINonlinearRes Nx h Δt ε u y = 0 ↔ y = nonlinApprox1Step Nx h Δt ε u := by
  have hrhs : (1 - Δt • discreteLaplacian Nx h).toEuclideanLin u =
      u - Δt • (discreteLaplacian Nx h).toEuclideanLin u := by
    apply WithLp.ofLp_injective 2
    ext j
    simp [Matrix.toLpLin_apply]
  rw [npaIINonlinearRes_def, hrhs]
  constructor
  · intro hzero
    refine eq_nonlinApprox1Step_of_eq Nx hh hΔt hε (sub_eq_zero.mp ?_)
    rw [← hzero]
    module
  · intro hy
    subst hy
    have hspec := nonlinApprox1Step_spec Nx hh hΔt hε u
    rw [← sub_eq_zero] at hspec
    rw [← hspec]
    module

/-- Jacobian system matrix `I + ε² Δt D_h² - 3 Δt D_h diag(y^2)` for the Newton step in
`NPA-II`. -/
noncomputable def npaIINewtonMat (Nx : ℕ) (h Δt ε : ℝ) (y : Fin (Nx - 2) → ℝ) :
    Matrix (Fin (Nx - 2)) (Fin (Nx - 2)) ℝ :=
  1 + (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2) -
    (3 * Δt) • (discreteLaplacian Nx h * Matrix.diagonal (fun j ↦ (y j) ^ 2))

/-- Definitional unfolding of `npaIINewtonMat`. -/
theorem npaIINewtonMat_def (Nx : ℕ) (h Δt ε : ℝ) (y : Fin (Nx - 2) → ℝ) :
    npaIINewtonMat Nx h Δt ε y = 1 + (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2) -
      (3 * Δt) • (discreteLaplacian Nx h * Matrix.diagonal (fun j ↦ (y j) ^ 2)) := by rfl

/-- `npaIINewtonMat Nx h Δt ε y` is invertible whenever `h ≠ 0` and `0 < Δt`. -/
theorem isUnit_npaIINewtonMat (Nx : ℕ) {h Δt : ℝ} (hh : h ≠ 0) (hΔt : 0 < Δt)
    (ε : ℝ) (y : Fin (Nx - 2) → ℝ) : IsUnit (npaIINewtonMat Nx h Δt ε y) := by
  let L := Matrix.dirichletLaplacian1D (Nx - 2) h
  let D := Matrix.diagonal (fun j : Fin (Nx - 2) ↦ (y j) ^ 2)
  have hL_pd := Matrix.posDef_dirichletLaplacian1D (Nx - 2) hh
  have hL_mul_inv := Matrix.mul_nonsing_inv L ((Matrix.isUnit_iff_isUnit_det L).mp hL_pd.isUnit)
  have hA_pd : (L⁻¹ + (3 * Δt) • D + (ε ^ 2 * Δt) • L).PosDef :=
    (hL_pd.inv.add_posSemidef ((Matrix.PosSemidef.diagonal fun j ↦ sq_nonneg (y j)).smul
      (by positivity))).add_posSemidef (hL_pd.posSemidef.smul (by positivity))
  have hfac : L * (L⁻¹ + (3 * Δt) • D + (ε ^ 2 * Δt) • L) = npaIINewtonMat Nx h Δt ε y := by
    rw [Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, hL_mul_inv,
      npaIINewtonMat_def, discreteLaplacian_def]
    change 1 + (3 * Δt) • (L * D) + (ε ^ 2 * Δt) • (L * L) =
      1 + (ε ^ 2 * Δt) • ((-L) ^ 2) - (3 * Δt) • (-L * D)
    rw [Matrix.neg_mul, smul_neg, sub_neg_eq_add, neg_sq]; simp only [sq]; abel
  rw [← hfac]; exact hL_pd.isUnit.mul hA_pd.isUnit

/-- Single Newton update for the nonlinear coarse step of `NPA-II` starting from state `u` and
current Newton iterate `y`. -/
noncomputable def npaIINewtonStep (Nx : ℕ) (h Δt ε : ℝ)
    (u y : EuclideanSpace ℝ (Fin (Nx - 2))) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  (npaIINewtonMat Nx h Δt ε y.ofLp)⁻¹.toEuclideanLin
    ((1 - Δt • discreteLaplacian Nx h).toEuclideanLin u -
      (2 * Δt) • (discreteLaplacian Nx h).toEuclideanLin (entryCube y))

/-- Definitional unfolding of `npaIINewtonStep`. -/
theorem npaIINewtonStep_def (Nx : ℕ) (h Δt ε : ℝ) (u y : EuclideanSpace ℝ (Fin (Nx - 2))) :
    npaIINewtonStep Nx h Δt ε u y =
      (npaIINewtonMat Nx h Δt ε y.ofLp)⁻¹.toEuclideanLin
        ((1 - Δt • discreteLaplacian Nx h).toEuclideanLin u -
          (2 * Δt) • (discreteLaplacian Nx h).toEuclideanLin (entryCube y)) := by rfl

private lemma npaIINewtonMat_mul_self (Nx : ℕ) (h Δt ε : ℝ)
    (y : EuclideanSpace ℝ (Fin (Nx - 2))) :
    (npaIINewtonMat Nx h Δt ε y.ofLp).toEuclideanLin y =
      y + (ε ^ 2 * Δt) • (discreteLaplacian Nx h ^ 2).toEuclideanLin y -
        (3 * Δt) • (discreteLaplacian Nx h).toEuclideanLin (entryCube y) := by
  have hdiag : ∀ j,
      ((discreteLaplacian Nx h * Matrix.diagonal (fun k ↦ (y k) ^ 2)) *ᵥ y.ofLp) j =
        (discreteLaplacian Nx h *ᵥ (entryCube y).ofLp) j := fun j ↦ by
    rw [← Matrix.mulVec_mulVec]; congr 2; ext k
    simp [Matrix.mulVec_diagonal, entryCube_apply]; ring
  apply WithLp.ofLp_injective 2; ext j
  simp only [npaIINewtonMat_def, Matrix.toLpLin_apply, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, WithLp.ofLp_sub, WithLp.ofLp_add, WithLp.ofLp_smul,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hdiag j]

/-- Newton equation `DH(y) (y - y_{next}) = H(y)` identifying `npaIINewtonStep` as one exact
Newton iteration on `npaIINonlinearRes` whenever `h ≠ 0` and `0 < Δt`. -/
theorem npaIINewtonStep_spec (Nx : ℕ) {h Δt : ℝ} (hh : h ≠ 0) (hΔt : 0 < Δt) (ε : ℝ)
    (u y : EuclideanSpace ℝ (Fin (Nx - 2))) :
    (npaIINewtonMat Nx h Δt ε y.ofLp).toEuclideanLin (y - npaIINewtonStep Nx h Δt ε u y) =
      npaIINonlinearRes Nx h Δt ε u y := by
  have hdet : IsUnit (npaIINewtonMat Nx h Δt ε y.ofLp).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_npaIINewtonMat Nx hh hΔt ε y.ofLp)
  have hstep :
      (npaIINewtonMat Nx h Δt ε y.ofLp).toEuclideanLin (npaIINewtonStep Nx h Δt ε u y) =
        (1 - Δt • discreteLaplacian Nx h).toEuclideanLin u -
          (2 * Δt) • (discreteLaplacian Nx h).toEuclideanLin (entryCube y) := by
    rw [npaIINewtonStep_def]
    apply WithLp.ofLp_injective 2
    simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  rw [map_sub, npaIINewtonMat_mul_self, hstep, npaIINonlinearRes_def]
  have h3 : (3 * Δt) • (discreteLaplacian Nx h).toEuclideanLin (entryCube y) =
      Δt • (discreteLaplacian Nx h).toEuclideanLin (entryCube y) +
        (2 * Δt) • (discreteLaplacian Nx h).toEuclideanLin (entryCube y) := by
    rw [← add_smul]; ring_nf
  rw [h3]
  module

/-- Fixed points of the `NPA-II` Newton iteration coincide with the exact nonlinear Eyre step
`nonlinApprox1Step Nx h Δt ε u` whenever `h ≠ 0`, `0 < Δt`, and `0 < ε`. -/
theorem npaIINewtonStep_fixed_point_iff (Nx : ℕ) {h Δt ε : ℝ} (hh : h ≠ 0) (hΔt : 0 < Δt)
    (hε : 0 < ε) (u y : EuclideanSpace ℝ (Fin (Nx - 2))) :
    npaIINewtonStep Nx h Δt ε u y = y ↔ y = nonlinApprox1Step Nx h Δt ε u := by
  have hdet : IsUnit (npaIINewtonMat Nx h Δt ε y.ofLp).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_npaIINewtonMat Nx hh hΔt ε y.ofLp)
  have hinj : Function.Injective (npaIINewtonMat Nx h Δt ε y.ofLp).toEuclideanLin := by
    intro v w hvw
    have hv := congr_arg (npaIINewtonMat Nx h Δt ε y.ofLp)⁻¹.toEuclideanLin hvw
    apply WithLp.ofLp_injective 2
    have h1 := congr_arg WithLp.ofLp hv
    simpa only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] using h1
  have hres : npaIINewtonStep Nx h Δt ε u y = y ↔ npaIINonlinearRes Nx h Δt ε u y = 0 := by
    constructor
    · intro heq
      rw [← npaIINewtonStep_spec Nx hh hΔt ε u y, heq, sub_self, map_zero]
    · intro hzero
      have heq := npaIINewtonStep_spec Nx hh hΔt ε u y
      rw [hzero] at heq
      exact (sub_eq_zero.mp (hinj (by simpa using heq))).symm
  exact hres.trans (npaIINonlinearRes_eq_zero_iff Nx hh hΔt hε u y)

/-- Newton-linearized coarse propagator `P_3^m` for `NPA-II` retaining `ε²`. -/
noncomputable def npaIICoarseOp (Nx : ℕ) (h ΔT ε : ℝ) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  (coOpNpa2 Nx h ΔT ε m).toEuclideanLin u

/-- Definitional unfolding of `npaIICoarseOp`. -/
theorem npaIICoarseOp_def (Nx : ℕ) (h ΔT ε : ℝ) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    npaIICoarseOp Nx h ΔT ε m u = (coOpNpa2 Nx h ΔT ε m).toEuclideanLin u := by rfl

/-- Literal printed Newton-linearized coarse propagator for `NPA-II` (omitting `ε²`). -/
noncomputable def npaIICoarseOpLit (Nx : ℕ) (h ΔT : ℝ) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  (coOpNpa2Lit Nx h ΔT m).toEuclideanLin u

/-- Definitional unfolding of `npaIICoarseOpLit`. -/
theorem npaIICoarseOpLit_def (Nx : ℕ) (h ΔT : ℝ) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    npaIICoarseOpLit Nx h ΔT m u = (coOpNpa2Lit Nx h ΔT m).toEuclideanLin u := by rfl

/-- `npaIICoarseOpLit Nx h ΔT m` coincides with `npaIICoarseOp Nx h ΔT 1 m`. -/
theorem npaIICoarseOpLit_eq_npaIICoarseOp_one (Nx : ℕ) (h ΔT : ℝ) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    npaIICoarseOpLit Nx h ΔT m u = npaIICoarseOp Nx h ΔT 1 m u := by
  rw [npaIICoarseOpLit_def, npaIICoarseOp_def, coOpNpa2Lit_eq_coOpNpa2_one]

/-- Unlinearized nonlinear coarse step of the Eyre scheme with coarse step `ΔT`. -/
noncomputable def npaIIPureCoarseOp (Nx : ℕ) (h ΔT ε : ℝ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  nonlinApprox1Step Nx h ΔT ε u

/-- Definitional unfolding of `npaIIPureCoarseOp`. -/
theorem npaIIPureCoarseOp_def (Nx : ℕ) (h ΔT ε : ℝ) (u : EuclideanSpace ℝ (Fin (Nx - 2))) :
    npaIIPureCoarseOp Nx h ΔT ε u = nonlinApprox1Step Nx h ΔT ε u := by rfl

/-- Discrete Parareal iterates `U_n^k` for `NPA-II` using `npaIICoarseOp`. -/
noncomputable def npaIIIter (Nx : ℕ) (h ΔT ε : ℝ) (J m : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  pararealIter (fun _ ↦ npaIICoarseOp Nx h ΔT ε m) (fun _ ↦ npaIIFineOp Nx h ΔT ε J)
    u₀ (seqTraj (fun _ ↦ npaIICoarseOp Nx h ΔT ε m) u₀) k n

/-- Definitional unfolding of `npaIIIter`. -/
theorem npaIIIter_def (Nx : ℕ) (h ΔT ε : ℝ) (J m : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) :
    npaIIIter Nx h ΔT ε J m u₀ k n = pararealIter
      (fun _ ↦ npaIICoarseOp Nx h ΔT ε m) (fun _ ↦ npaIIFineOp Nx h ΔT ε J)
      u₀ (seqTraj (fun _ ↦ npaIICoarseOp Nx h ΔT ε m) u₀) k n := by rfl

/-- Exact sequential fine trajectory `U_n` for `NPA-II`. -/
noncomputable def npaIIExact (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (n : ℕ) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  seqTraj (fun _ ↦ npaIIFineOp Nx h ΔT ε J) u₀ n

/-- Definitional unfolding of `npaIIExact`. -/
theorem npaIIExact_def (Nx : ℕ) (h ΔT ε : ℝ) (J : ℕ) (u₀ : EuclideanSpace ℝ (Fin (Nx - 2)))
    (n : ℕ) :
    npaIIExact Nx h ΔT ε J u₀ n =
      seqTraj (fun _ ↦ npaIIFineOp Nx h ΔT ε J) u₀ n := by rfl

/-- Parareal error `E_n^k = U_n - U_n^k` for `NPA-II`. -/
noncomputable def npaIIError (Nx : ℕ) (h ΔT ε : ℝ) (J m : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) : EuclideanSpace ℝ (Fin (Nx - 2)) :=
  NumericalAnalysis.Parareal.pararealError
    (fun _ ↦ npaIICoarseOp Nx h ΔT ε m) (fun _ ↦ npaIIFineOp Nx h ΔT ε J) u₀ k n

/-- Definitional unfolding of `npaIIError`. -/
theorem npaIIError_def (Nx : ℕ) (h ΔT ε : ℝ) (J m : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) :
    npaIIError Nx h ΔT ε J m u₀ k n = NumericalAnalysis.Parareal.pararealError
      (fun _ ↦ npaIICoarseOp Nx h ΔT ε m) (fun _ ↦ npaIIFineOp Nx h ΔT ε J) u₀ k n := by rfl

/-- Evaluation of `npaIIError` as `npaIIExact - npaIIIter`. -/
@[simp, grind =]
theorem npaIIError_apply (Nx : ℕ) (h ΔT ε : ℝ) (J m : ℕ)
    (u₀ : EuclideanSpace ℝ (Fin (Nx - 2))) (k n : ℕ) :
    npaIIError Nx h ΔT ε J m u₀ k n =
      npaIIExact Nx h ΔT ε J u₀ n - npaIIIter Nx h ΔT ε J m u₀ k n := by
  rw [npaIIError_def, NumericalAnalysis.Parareal.pararealError_apply, npaIIExact_def, npaIIIter_def]

end Definitions

/-! ### 2. Coarse Growth and Lipschitz Properties -/

section CoarseProperties

/-- Coarse growth bound `‖npaICoarseOp u‖ ≤ ‖u‖` for `h ≠ 0`, `0 < ΔT`, and `0 < ε`. -/
theorem npaIGrowth (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT) (hε : 0 < ε)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) : ‖npaICoarseOp Nx h ΔT ε u‖ ≤ ‖u‖ := by
  rw [npaICoarseOp_def]
  exact (Matrix.l2_opNorm_mulVec (coarseAmplification Nx h ΔT ε 1) u).trans
    (mul_le_of_le_one_left (norm_nonneg u)
      (l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 1).le)

/-- Strict coarse contraction `‖npaICoarseOp u‖ < ‖u‖` for nonzero `u`, `h ≠ 0`, `0 < ΔT`,
and `0 < ε`. -/
theorem npaIGrowth_strict (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT) (hε : 0 < ε)
    {u : EuclideanSpace ℝ (Fin (Nx - 2))} (hu : u ≠ 0) : ‖npaICoarseOp Nx h ΔT ε u‖ < ‖u‖ := by
  rw [npaICoarseOp_def]
  exact (Matrix.l2_opNorm_mulVec (coarseAmplification Nx h ΔT ε 1) u).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr hu)
      (l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 1))

/-- Coarse Lipschitz bound `‖G u₁ - G u₂‖ ≤ ‖P_1‖ * ‖u₁ - u₂‖` for `NPA-I`. -/
theorem npaILipschitz (Nx : ℕ) (h ΔT ε : ℝ) (u₁ u₂ : EuclideanSpace ℝ (Fin (Nx - 2))) :
    ‖npaICoarseOp Nx h ΔT ε u₁ - npaICoarseOp Nx h ΔT ε u₂‖ ≤
      ‖coarseAmplification Nx h ΔT ε 1‖ * ‖u₁ - u₂‖ := by
  rw [npaICoarseOp_def, npaICoarseOp_def, ← map_sub]
  exact Matrix.l2_opNorm_mulVec (coarseAmplification Nx h ΔT ε 1) (u₁ - u₂)

/-- Coarse growth bound `‖npaIICoarseOp u‖ ≤ ‖u‖` for `h ≠ 0`, `0 < ΔT`, `0 < ε`,
and all `m`. -/
theorem npaIIGrowth (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT) (hε : 0 < ε) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) : ‖npaIICoarseOp Nx h ΔT ε m u‖ ≤ ‖u‖ := by
  rw [npaIICoarseOp_def]
  exact (Matrix.l2_opNorm_mulVec (coOpNpa2 Nx h ΔT ε m) u).trans
    (mul_le_of_le_one_left (norm_nonneg u) (l2_opNorm_coOpNpa2_le_one Nx hh hΔT hε m))

/-- Strict coarse contraction `‖npaIICoarseOp u‖ < ‖u‖` for nonzero `u` and `1 ≤ m`. -/
theorem npaIIGrowth_strict (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT) (hε : 0 < ε)
    {m : ℕ} (hm : 1 ≤ m) {u : EuclideanSpace ℝ (Fin (Nx - 2))} (hu : u ≠ 0) :
    ‖npaIICoarseOp Nx h ΔT ε m u‖ < ‖u‖ := by
  rw [npaIICoarseOp_def]
  exact (Matrix.l2_opNorm_mulVec (coOpNpa2 Nx h ΔT ε m) u).trans_lt
    (mul_lt_of_lt_one_left (norm_pos_iff.mpr hu) (l2_opNorm_coOpNpa2_lt_one Nx hh hΔT hε hm))

/-- Coarse growth bound `‖npaIICoarseOpLit u‖ ≤ ‖u‖` for the literal `NPA-II` coarse
operator. -/
theorem npaIIGrowthLit (Nx : ℕ) {h ΔT : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT) (m : ℕ)
    (u : EuclideanSpace ℝ (Fin (Nx - 2))) : ‖npaIICoarseOpLit Nx h ΔT m u‖ ≤ ‖u‖ := by
  rw [npaIICoarseOpLit_eq_npaIICoarseOp_one]; exact npaIIGrowth Nx hh hΔT one_pos m u

/-- Coarse Lipschitz bound `‖G u₁ - G u₂‖ ≤ ‖P_3‖ * ‖u₁ - u₂‖` for `NPA-II` when `1 ≤ m`. -/
theorem npaIILipschitz (Nx : ℕ) {h ΔT ε : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT) (hε : 0 < ε)
    {m : ℕ} (hm : 1 ≤ m) (u₁ u₂ : EuclideanSpace ℝ (Fin (Nx - 2))) :
    ‖npaIICoarseOp Nx h ΔT ε m u₁ - npaIICoarseOp Nx h ΔT ε m u₂‖ ≤
      ‖coarseAmplification Nx h ΔT ε 3‖ * ‖u₁ - u₂‖ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  rw [npaIICoarseOp_def, npaIICoarseOp_def, ← map_sub]
  have hk_le := l2_opNorm_coOpNpa2_le_one Nx hh hΔT hε k
  have hnorm_le : ‖coOpNpa2 Nx h ΔT ε (k + 1)‖ ≤ ‖coarseAmplification Nx h ΔT ε 3‖ := by
    rw [coOpNpa2_def, pow_succ]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul_of_nonneg_right (by simpa [coOpNpa2_def] using hk_le) (norm_nonneg _)).trans_eq
        (one_mul _))
  exact (Matrix.l2_opNorm_mulVec (coOpNpa2 Nx h ΔT ε (k + 1)) (u₁ - u₂)).trans
    (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _))

/-- Coarse Lipschitz bound for the literal `NPA-II` coarse operator when `1 ≤ m`. -/
theorem npaIILipschitzLit (Nx : ℕ) {h ΔT : ℝ} (hh : h ≠ 0) (hΔT : 0 < ΔT)
    {m : ℕ} (hm : 1 ≤ m) (u₁ u₂ : EuclideanSpace ℝ (Fin (Nx - 2))) :
    ‖npaIICoarseOpLit Nx h ΔT m u₁ - npaIICoarseOpLit Nx h ΔT m u₂‖ ≤
      ‖coarseAmplification Nx h ΔT 1 3‖ * ‖u₁ - u₂‖ := by
  rw [npaIICoarseOpLit_eq_npaIICoarseOp_one, npaIICoarseOpLit_eq_npaIICoarseOp_one]
  exact npaIILipschitz Nx hh hΔT one_pos hm u₁ u₂

/-- At `m = 0`, `npaIICoarseOp` reduces to the identity and does not satisfy the
`‖P_3‖`-Lipschitz bound whenever `3 ≤ Nx`, `h ≠ 0`, `0 < ΔT`, and `0 < ε`. -/
theorem npaII_lip_m_zero_false {Nx : ℕ} (hNx : 3 ≤ Nx) {h ΔT ε : ℝ} (hh : h ≠ 0)
    (hΔT : 0 < ΔT) (hε : 0 < ε) :
    ¬ (∀ u₁ u₂ : EuclideanSpace ℝ (Fin (Nx - 2)),
      ‖npaIICoarseOp Nx h ΔT ε 0 u₁ - npaIICoarseOp Nx h ΔT ε 0 u₂‖ ≤
        ‖coarseAmplification Nx h ΔT ε 3‖ * ‖u₁ - u₂‖) := by
  intro hlip
  let u₁ : EuclideanSpace ℝ (Fin (Nx - 2)) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
  have hspec := hlip u₁ 0
  rw [show npaIICoarseOp Nx h ΔT ε 0 u₁ - npaIICoarseOp Nx h ΔT ε 0 0 = u₁ by
    simp [npaIICoarseOp_def, coOpNpa2_def], sub_zero] at hspec
  have hu1_pos : 0 < ‖u₁‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hval := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, by omega⟩; norm_num [u₁] at hval
  nlinarith [l2_opNorm_coarseAmplification_lt_one Nx hh hΔT hε 3]

end CoarseProperties

end Papers.arxiv_2304_14074
