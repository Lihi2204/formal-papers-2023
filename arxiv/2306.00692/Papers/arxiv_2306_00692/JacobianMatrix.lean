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

public import PaperLib.Analysis.PDE.HyperbolicGTV.Basic
public import Papers.arxiv_2306_00692.ConservationSystems
public import TauCeti.LinearAlgebra.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Exact Flux Jacobian, Block Factorization, and Quasilinear Equivalence

Formalization of the quasi-linear reformulation and exact flux Jacobian in Section 4.1.1 of
Nanyondo Josephine and Henry Kasumba, *Analysis of Heterogeneous Vehicular Traffic: Using
Proportional Densities* (`arXiv:2306.00692v1`, `Manu1ArXivSubmission.tex`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Exact flux Jacobian and block-diagonal factorization**: per-class $2 \times 2$ Jacobian
   blocks `arClassJacobian`, the $4 \times 4$ Jacobian matrix `arExactJacobian`, block-diagonal
   factorizations `arExactJacobian_eq_reindex_blockDiagonal'`,
   `arExactJacobian_reindex_finSumFinEquiv`, and
   `smul_one_sub_arExactJacobian_eq_reindex_blockDiagonal'`, together with the $2 \times 2$
   characteristic determinant `det_smul_one_sub_arClassJacobian`.
2. **Fréchet differentiability and quasilinear equivalence**: exact Fréchet derivative
   `hasFDerivAt_arFlux`, equality with `TauCeti.PDE.HyperbolicGTV.jacobianMatrix`
   (`jacobianMatrix_arFlux_eq_arExactJacobian`), and rigorous equivalence between the homogeneous
   conservative balance-law system and the quasilinear system
   $\partial_t U + B(U)\,\partial_x U = 0$
   (`satisfiesBalanceLawSystem_zero_iff_fluxConservationSystem`,
   `satisfiesBalanceLawSystem_zero_iff_quasilinear`,
   `satisfiesBalanceLawSystem_zero_arFlux_iff_quasilinear`).

## Main declarations

- `Papers.arxiv_2306_00692.arClassJacobian`,
  `Papers.arxiv_2306_00692.arExactJacobian`,
  `Papers.arxiv_2306_00692.arJacobianBlocks`,
  `Papers.arxiv_2306_00692.sigmaFinTwoEquivSum`,
  `Papers.arxiv_2306_00692.arBlockEquiv`,
  `Papers.arxiv_2306_00692.arExactJacobian_eq_reindex_blockDiagonal'`,
  `Papers.arxiv_2306_00692.arExactJacobian_reindex_finSumFinEquiv`,
  `Papers.arxiv_2306_00692.smul_one_sub_arExactJacobian_eq_reindex_blockDiagonal'`,
  `Papers.arxiv_2306_00692.det_smul_one_sub_arClassJacobian`.
- `Papers.arxiv_2306_00692.hasFDerivAt_arFlux`,
  `Papers.arxiv_2306_00692.differentiableAt_arFlux`,
  `Papers.arxiv_2306_00692.jacobianMatrix_arFlux_eq_arExactJacobian`,
  `Papers.arxiv_2306_00692.satisfiesBalanceLawSystem_zero_iff_fluxConservationSystem`,
  `Papers.arxiv_2306_00692.satisfiesBalanceLawSystem_zero_iff_quasilinear`,
  `Papers.arxiv_2306_00692.satisfiesBalanceLawSystem_zero_arFlux_iff_quasilinear`.

## Source correspondence

- `Manu1ArXivSubmission.tex`: Section 4.1.1.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_00692

open PaperLib.Analysis.PDE.HyperbolicGTV

/-! ### 1. Exact Jacobian Matrix and Block-Diagonal Factorization -/

/-- Single-class $2 \times 2$ Aw–Rascle flux Jacobian block for anticipation pressure $p$,
pressure exponent $\gamma$, density $\rho$, and generalized momentum $X$:
`![ ![-(γ + 1) * p, 1], ![-(X ^ 2 / ρ ^ 2 + γ * p * X / ρ), 2 * X / ρ - p] ]`. -/
noncomputable def arClassJacobian (p γ ρ X : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of
    ![![-(γ + 1) * p, 1],
      ![-(X ^ 2 / ρ ^ 2 + γ * p * X / ρ), 2 * X / ρ - p]]

/-- Defining formula for `arClassJacobian`. -/
theorem arClassJacobian_def (p γ ρ X : ℝ) :
    arClassJacobian p γ ρ X =
      Matrix.of
        ![![-(γ + 1) * p, 1],
          ![-(X ^ 2 / ρ ^ 2 + γ * p * X / ρ), 2 * X / ρ - p]] := rfl

/-- Entrywise evaluation of `arClassJacobian`. -/
@[simp, grind =]
theorem arClassJacobian_apply (p γ ρ X : ℝ) (i j : Fin 2) :
    arClassJacobian p γ ρ X i j =
      ![![-(γ + 1) * p, 1],
        ![-(X ^ 2 / ρ ^ 2 + γ * p * X / ρ), 2 * X / ρ - p]] i j := rfl

/-- Exact $4 \times 4$ flux Jacobian $B(U) = \partial f / \partial U$ of the two-class Aw–Rascle
system at conservative state $U = (\rho_m, X_m, \rho_c, X_c)$. -/
noncomputable def arExactJacobian (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let pm := motoPressure cfg (U 0)
  let pc := carPressure cfg (U 2)
  Matrix.of
    ![![-(cfg.gammaMoto + 1) * pm, 1, 0, 0],
      ![-(U 1 ^ 2 / U 0 ^ 2 + cfg.gammaMoto * pm * U 1 / U 0), 2 * U 1 / U 0 - pm, 0, 0],
      ![0, 0, -(cfg.gammaCar + 1) * pc, 1],
      ![0, 0, -(U 3 ^ 2 / U 2 ^ 2 + cfg.gammaCar * pc * U 3 / U 2), 2 * U 3 / U 2 - pc]]

/-- Defining formula for `arExactJacobian`. -/
theorem arExactJacobian_def (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arExactJacobian cfg U =
      Matrix.of
        ![![-(cfg.gammaMoto + 1) * motoPressure cfg (U 0), 1, 0, 0],
          ![-(U 1 ^ 2 / U 0 ^ 2 + cfg.gammaMoto * motoPressure cfg (U 0) * U 1 / U 0),
            2 * U 1 / U 0 - motoPressure cfg (U 0), 0, 0],
          ![0, 0, -(cfg.gammaCar + 1) * carPressure cfg (U 2), 1],
          ![0, 0, -(U 3 ^ 2 / U 2 ^ 2 + cfg.gammaCar * carPressure cfg (U 2) * U 3 / U 2),
            2 * U 3 / U 2 - carPressure cfg (U 2)]] := rfl

/-- Entrywise evaluation of `arExactJacobian`. -/
@[simp, grind =]
theorem arExactJacobian_apply (cfg : TrafficGeometry) (U : Fin 4 → ℝ) (i j : Fin 4) :
    arExactJacobian cfg U i j =
      ![![-(cfg.gammaMoto + 1) * motoPressure cfg (U 0), 1, 0, 0],
        ![-(U 1 ^ 2 / U 0 ^ 2 + cfg.gammaMoto * motoPressure cfg (U 0) * U 1 / U 0),
          2 * U 1 / U 0 - motoPressure cfg (U 0), 0, 0],
        ![0, 0, -(cfg.gammaCar + 1) * carPressure cfg (U 2), 1],
        ![0, 0, -(U 3 ^ 2 / U 2 ^ 2 + cfg.gammaCar * carPressure cfg (U 2) * U 3 / U 2),
          2 * U 3 / U 2 - carPressure cfg (U 2)]] i j := rfl

/-- Pair of per-class $2 \times 2$ Jacobian blocks `(motorcycle, car)` indexed by `Fin 2`. -/
noncomputable def arJacobianBlocks (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    Fin 2 → Matrix (Fin 2) (Fin 2) ℝ :=
  ![arClassJacobian (motoPressure cfg (U 0)) cfg.gammaMoto (U 0) (U 1),
    arClassJacobian (carPressure cfg (U 2)) cfg.gammaCar (U 2) (U 3)]

/-- Defining formula for `arJacobianBlocks`. -/
theorem arJacobianBlocks_def (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arJacobianBlocks cfg U =
      ![arClassJacobian (motoPressure cfg (U 0)) cfg.gammaMoto (U 0) (U 1),
        arClassJacobian (carPressure cfg (U 2)) cfg.gammaCar (U 2) (U 3)] := rfl

/-- Motorcycle Jacobian block of `arJacobianBlocks`. -/
@[simp, grind =]
theorem arJacobianBlocks_zero (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arJacobianBlocks cfg U 0 =
      arClassJacobian (motoPressure cfg (U 0)) cfg.gammaMoto (U 0) (U 1) := rfl

/-- Car Jacobian block of `arJacobianBlocks`. -/
@[simp, grind =]
theorem arJacobianBlocks_one (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arJacobianBlocks cfg U 1 =
      arClassJacobian (carPressure cfg (U 2)) cfg.gammaCar (U 2) (U 3) := rfl

/-- Equivalence `(Σ _ : Fin 2, Fin 2) ≃ Fin 2 ⊕ Fin 2` splitting the two vehicle-class blocks. -/
def sigmaFinTwoEquivSum : (Σ _ : Fin 2, Fin 2) ≃ Fin 2 ⊕ Fin 2 where
  toFun p := if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
  invFun := Sum.elim (fun j ↦ ⟨0, j⟩) (fun j ↦ ⟨1, j⟩)
  left_inv p := by rcases p with ⟨k, j⟩; fin_cases k <;> rfl
  right_inv s := by cases s <;> rfl

/-- Equivalence `(Σ _ : Fin 2, Fin 2) ≃ Fin 4` factored through `finSumFinEquiv`. -/
def arBlockEquiv : (Σ _ : Fin 2, Fin 2) ≃ Fin 4 :=
  sigmaFinTwoEquivSum.trans finSumFinEquiv

/-- Forward evaluation of `arBlockEquiv` on the motorcycle block. -/
@[simp, grind =]
theorem arBlockEquiv_zero (j : Fin 2) :
    arBlockEquiv ⟨0, j⟩ = finSumFinEquiv (m := 2) (n := 2) (Sum.inl j) := rfl

/-- Forward evaluation of `arBlockEquiv` on the car block. -/
@[simp, grind =]
theorem arBlockEquiv_one (j : Fin 2) :
    arBlockEquiv ⟨1, j⟩ = finSumFinEquiv (m := 2) (n := 2) (Sum.inr j) := rfl

/-- Inverse evaluation of `arBlockEquiv` on `Fin.castAdd 2`. -/
@[simp, grind =]
theorem arBlockEquiv_symm_castAdd (j : Fin 2) :
    arBlockEquiv.symm (Fin.castAdd 2 j) = ⟨0, j⟩ :=
  (Equiv.symm_apply_eq arBlockEquiv).mpr rfl

/-- Inverse evaluation of `arBlockEquiv` on `Fin.natAdd 2`. -/
@[grind =]
theorem arBlockEquiv_symm_natAdd (j : Fin 2) :
    arBlockEquiv.symm (Fin.natAdd 2 j) = ⟨1, j⟩ :=
  (Equiv.symm_apply_eq arBlockEquiv).mpr rfl

/-- Left-sum inverse identity for `arBlockEquiv` along `finSumFinEquiv`. -/
theorem arBlockEquiv_symm_inl (j : Fin 2) :
    arBlockEquiv.symm (finSumFinEquiv (m := 2) (n := 2) (Sum.inl j)) = ⟨0, j⟩ :=
  arBlockEquiv_symm_castAdd j

/-- Right-sum inverse identity for `arBlockEquiv` along `finSumFinEquiv`. -/
theorem arBlockEquiv_symm_inr (j : Fin 2) :
    arBlockEquiv.symm (finSumFinEquiv (m := 2) (n := 2) (Sum.inr j)) = ⟨1, j⟩ :=
  arBlockEquiv_symm_natAdd j

/-- Block-diagonal factorization of `arExactJacobian` via `Matrix.blockDiagonal'` and
`arBlockEquiv`. -/
theorem arExactJacobian_eq_reindex_blockDiagonal' (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    arExactJacobian cfg U =
      Matrix.reindex arBlockEquiv arBlockEquiv
        (Matrix.blockDiagonal' (arJacobianBlocks cfg U)) := by
  have h0 : arBlockEquiv.symm 0 = ⟨0, 0⟩ := (Equiv.symm_apply_eq arBlockEquiv).mpr rfl
  have h1 : arBlockEquiv.symm 1 = ⟨0, 1⟩ := (Equiv.symm_apply_eq arBlockEquiv).mpr rfl
  have h2 : arBlockEquiv.symm 2 = ⟨1, 0⟩ := (Equiv.symm_apply_eq arBlockEquiv).mpr rfl
  have h3 : arBlockEquiv.symm 3 = ⟨1, 1⟩ := (Equiv.symm_apply_eq arBlockEquiv).mpr rfl
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.blockDiagonal'_apply,
      h0, h1, h2, h3]

/-- Sum-type $2 \times 2$ block representation of `arExactJacobian` along `finSumFinEquiv`. -/
theorem arExactJacobian_reindex_finSumFinEquiv (cfg : TrafficGeometry) (U : Fin 4 → ℝ) :
    (arExactJacobian cfg U).reindex finSumFinEquiv.symm finSumFinEquiv.symm =
      Matrix.fromBlocks (arJacobianBlocks cfg U 0) 0 0 (arJacobianBlocks cfg U 1) := by
  have hl0 : finSumFinEquiv (m := 2) (n := 2) (Sum.inl 0) = 0 := rfl
  have hl1 : finSumFinEquiv (m := 2) (n := 2) (Sum.inl 1) = 1 := rfl
  have hr0 : finSumFinEquiv (m := 2) (n := 2) (Sum.inr 0) = 2 := rfl
  have hr1 : finSumFinEquiv (m := 2) (n := 2) (Sum.inr 1) = 3 := rfl
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [hl0, hl1, hr0, hr1]

/-- Shifted characteristic matrix $\lambda I_4 - B(U)$ expressed as a reindexed `blockDiagonal'`.
-/
theorem smul_one_sub_arExactJacobian_eq_reindex_blockDiagonal' (cfg : TrafficGeometry)
    (U : Fin 4 → ℝ) (lam : ℝ) :
    lam • (1 : Matrix (Fin 4) (Fin 4) ℝ) - arExactJacobian cfg U =
      Matrix.reindex arBlockEquiv arBlockEquiv
        (Matrix.blockDiagonal'
          (fun k ↦ lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - arJacobianBlocks cfg U k)) := by
  rw [arExactJacobian_eq_reindex_blockDiagonal']
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.reindex_apply,
    Matrix.submatrix_apply, Matrix.one_apply]
  rcases h1 : arBlockEquiv.symm i with ⟨ki, ji⟩
  rcases h2 : arBlockEquiv.symm j with ⟨kj, jj⟩
  have heq : i = j ↔ (⟨ki, ji⟩ : Σ _ : Fin 2, Fin 2) = ⟨kj, jj⟩ := by
    rw [← h1, ← h2]
    exact arBlockEquiv.symm.injective.eq_iff.symm
  by_cases hk : ki = kj
  · subst hk
    simp [Matrix.blockDiagonal'_apply_eq, heq, Matrix.one_apply]
  · have hne : i ≠ j := fun h ↦ hk (congrArg Sigma.fst (heq.mp h))
    simp [Matrix.blockDiagonal'_apply_ne _ _ _ hk, hne]

/-- Exact $2 \times 2$ characteristic polynomial factorization for a single-class block. -/
theorem det_smul_one_sub_arClassJacobian (lam p γ ρ X : ℝ) (hρ : ρ ≠ 0) :
    (lam • (1 : Matrix (Fin 2) (Fin 2) ℝ) - arClassJacobian p γ ρ X).det =
      (lam - (X / ρ - p)) * (lam - (X / ρ - p - γ * p)) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    arClassJacobian_apply]
  norm_num
  field_simp [hρ]
  ring

/-! ### 2. Fréchet Derivative and Quasilinear Equivalence -/

private lemma hasDerivAt_mul_pressure {p : ℝ → ℝ} {γ ρ : ℝ} (hρ : ρ ≠ 0)
    (hp : HasDerivAt p (γ * p ρ / ρ) ρ) :
    HasDerivAt (fun r ↦ r * p r) ((γ + 1) * p ρ) ρ := by
  refine ((hasDerivAt_id' ρ).mul hp).congr_deriv ?_
  field_simp [hρ]
  ring

private lemma hasFDerivAt_arMassFlux {p : ℝ → ℝ} {γ : ℝ} (idxρ idxX : Fin 4) {U : Fin 4 → ℝ}
    (hρ : U idxρ ≠ 0) (hp : HasDerivAt p (γ * p (U idxρ) / U idxρ) (U idxρ)) :
    HasFDerivAt (fun V : Fin 4 → ℝ ↦ V idxX - V idxρ * p (V idxρ))
      (ContinuousLinearMap.proj (R := ℝ) idxX -
        ((γ + 1) * p (U idxρ)) • ContinuousLinearMap.proj (R := ℝ) idxρ) U := by
  have pρ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxρ).hasFDerivAt (x := U)
  have pX :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxX).hasFDerivAt (x := U)
  have hmul : HasFDerivAt (fun V : Fin 4 → ℝ ↦ V idxρ * p (V idxρ))
      (((γ + 1) * p (U idxρ)) • ContinuousLinearMap.proj (R := ℝ) idxρ) U := by
    simpa [Function.comp_def] using (hasDerivAt_mul_pressure hρ hp).comp_hasFDerivAt U pρ
  exact pX.sub hmul

private lemma hasFDerivAt_arMomFlux {p : ℝ → ℝ} {γ : ℝ} (idxρ idxX : Fin 4) {U : Fin 4 → ℝ}
    (hρ : U idxρ ≠ 0) (hp : HasDerivAt p (γ * p (U idxρ) / U idxρ) (U idxρ)) :
    HasFDerivAt (fun V : Fin 4 → ℝ ↦ V idxX ^ 2 / V idxρ - p (V idxρ) * V idxX)
      (-(U idxX ^ 2 / U idxρ ^ 2 + γ * p (U idxρ) * U idxX / U idxρ) •
          ContinuousLinearMap.proj (R := ℝ) idxρ +
        (2 * U idxX / U idxρ - p (U idxρ)) • ContinuousLinearMap.proj (R := ℝ) idxX) U := by
  have pρ : HasFDerivAt (fun V : Fin 4 → ℝ ↦ V idxρ)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxρ) U :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxρ).hasFDerivAt (x := U)
  have pX : HasFDerivAt (fun V : Fin 4 → ℝ ↦ V idxX)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxX) U :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idxX).hasFDerivAt (x := U)
  have hinv : HasFDerivAt (fun V : Fin 4 → ℝ ↦ (V idxρ)⁻¹)
      (-(U idxρ ^ 2)⁻¹ • ContinuousLinearMap.proj (R := ℝ) idxρ) U :=
    (hasDerivAt_inv hρ).comp_hasFDerivAt U pρ
  have hpcomp : HasFDerivAt (fun V : Fin 4 → ℝ ↦ p (V idxρ))
      ((γ * p (U idxρ) / U idxρ) • ContinuousLinearMap.proj (R := ℝ) idxρ) U :=
    hp.comp_hasFDerivAt U pρ
  have hfun : (fun V : Fin 4 → ℝ ↦ V idxX ^ 2 / V idxρ - p (V idxρ) * V idxX) =
      fun V ↦ (V idxX * V idxX) * (V idxρ)⁻¹ - p (V idxρ) * V idxX := by
    ext V; rw [sq, div_eq_mul_inv]
  rw [hfun]
  refine (((pX.fun_mul pX).fun_mul hinv).sub (hpcomp.fun_mul pX)).congr_fderiv ?_
  ext v
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  field_simp [hρ]
  ring

/-- Exact Fréchet derivative of the two-class Aw–Rascle flux `arFlux cfg` at every physical
positive-density state $U$ with $\rho_m = U_0 > 0$ and $\rho_c = U_2 > 0$. -/
theorem hasFDerivAt_arFlux {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {U : Fin 4 → ℝ} (hm : 0 < U 0) (hc : 0 < U 2) :
    HasFDerivAt (arFlux cfg) (arExactJacobian cfg U).mulVecLin.toContinuousLinearMap U := by
  have hpm :
      HasDerivAt (motoPressure cfg) (cfg.gammaMoto * motoPressure cfg (U 0) / U 0) (U 0) :=
    motoPressureDeriv_eq_gamma_mul_div hcfg hm ▸ hasDerivAt_motoPressure hcfg hm
  have hpc :
      HasDerivAt (carPressure cfg) (cfg.gammaCar * carPressure cfg (U 2) / U 2) (U 2) :=
    carPressureDeriv_eq_gamma_mul_div hcfg hc ▸ hasDerivAt_carPressure hcfg hc
  have hd0 := hasFDerivAt_arMassFlux 0 1 hm.ne' hpm
  have hd1 := hasFDerivAt_arMomFlux 0 1 hm.ne' hpm
  have hd2 := hasFDerivAt_arMassFlux 2 3 hc.ne' hpc
  have hd3 := hasFDerivAt_arMomFlux 2 3 hc.ne' hpc
  refine hasFDerivAt_pi'' fun i ↦ ?_
  fin_cases i
  · refine (hd0.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ (arFlux_zero cfg V).symm)).congr_fderiv ?_
    ext v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  · refine (hd1.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ (arFlux_one cfg V).symm)).congr_fderiv ?_
    ext v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  · refine (hd2.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ (arFlux_two cfg V).symm)).congr_fderiv ?_
    ext v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    ring
  · refine (hd3.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun V ↦ (arFlux_three cfg V).symm)).congr_fderiv ?_
    ext v
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Fréchet differentiability of `arFlux cfg` at every positive-density state. -/
theorem differentiableAt_arFlux {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {U : Fin 4 → ℝ} (hm : 0 < U 0) (hc : 0 < U 2) :
    DifferentiableAt ℝ (arFlux cfg) U :=
  (hasFDerivAt_arFlux hcfg hm hc).differentiableAt

/-- Agreement of `TauCeti.PDE.HyperbolicGTV.jacobianMatrix (arFlux cfg) U` with the explicit
matrix `arExactJacobian cfg U` for every positive-density state under physical configuration
parameters. -/
theorem jacobianMatrix_arFlux_eq_arExactJacobian {cfg : TrafficGeometry} (hcfg : cfg.IsPhysical)
    {U : Fin 4 → ℝ} (hm : 0 < U 0) (hc : 0 < U 2) :
    jacobianMatrix (arFlux cfg) U = arExactJacobian cfg U := by
  have hf := hasFDerivAt_arFlux hcfg hm hc
  ext h j
  rw [jacobianMatrix_apply]
  have hfderiv :
      HasFDerivAt (fun v : Fin 4 → ℝ ↦ arFlux cfg v h)
        ((ContinuousLinearMap.proj (R := ℝ) h).comp
          (arExactJacobian cfg U).mulVecLin.toContinuousLinearMap) U := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) h).hasFDerivAt.comp U hf
  rw [hfderiv.fderiv]
  simp [Matrix.mulVec_single]

/-- Equivalence between `SatisfiesBalanceLawSystem` with zero source and
`TauCeti.PDE.HyperbolicGTV.SatisfiesFluxConservationSystem`. -/
theorem satisfiesBalanceLawSystem_zero_iff_fluxConservationSystem
    (f : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (U : ℝ → ℝ → Fin 4 → ℝ) (Ω : Set (ℝ × ℝ)) :
    SatisfiesBalanceLawSystem f (fun _ ↦ 0) U Ω ↔
      SatisfiesFluxConservationSystem f U Ω := by
  rw [satisfiesBalanceLawSystem_iff, satisfiesFluxConservationSystem_iff]
  simp

/-- Equivalence between the homogeneous conservative two-class Aw–Rascle flux system and
the quasilinear system $\partial_t U + B(U)\,\partial_x U = 0$ on $\Omega$ for spatially
differentiable fields with strictly positive densities. -/
theorem satisfiesBalanceLawSystem_zero_iff_quasilinear {cfg : TrafficGeometry}
    (hcfg : cfg.IsPhysical) {U : ℝ → ℝ → Fin 4 → ℝ} {Ω : Set (ℝ × ℝ)}
    (hpos : ∀ p ∈ Ω, 0 < U p.1 p.2 0 ∧ 0 < U p.1 p.2 2)
    (hux : ∀ p ∈ Ω, ∀ j : Fin 4, DifferentiableAt ℝ (fun x ↦ U p.1 x j) p.2) :
    SatisfiesFluxConservationSystem (arFlux cfg) U Ω ↔
      SatisfiesQuasilinearSystem (arExactJacobian cfg) U Ω :=
  satisfiesFluxConservationSystem_iff_quasilinear hux
    (fun p hp ↦ differentiableAt_arFlux hcfg (hpos p hp).1 (hpos p hp).2)
    (fun p hp ↦
      (jacobianMatrix_arFlux_eq_arExactJacobian hcfg (hpos p hp).1 (hpos p hp).2).symm)

/-- Direct `SatisfiesBalanceLawSystem` form of the homogeneous-to-quasilinear PDE equivalence
for spatially differentiable positive-density fields. -/
theorem satisfiesBalanceLawSystem_zero_arFlux_iff_quasilinear {cfg : TrafficGeometry}
    (hcfg : cfg.IsPhysical) {U : ℝ → ℝ → Fin 4 → ℝ} {Ω : Set (ℝ × ℝ)}
    (hpos : ∀ p ∈ Ω, 0 < U p.1 p.2 0 ∧ 0 < U p.1 p.2 2)
    (hux : ∀ p ∈ Ω, ∀ j : Fin 4, DifferentiableAt ℝ (fun x ↦ U p.1 x j) p.2) :
    SatisfiesBalanceLawSystem (arFlux cfg) (fun _ ↦ 0) U Ω ↔
      SatisfiesQuasilinearSystem (arExactJacobian cfg) U Ω :=
  (satisfiesBalanceLawSystem_zero_iff_fluxConservationSystem (arFlux cfg) U Ω).trans
    (satisfiesBalanceLawSystem_zero_iff_quasilinear hcfg hpos hux)

end Papers.arxiv_2306_00692
