module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicole Aretz, Peng Chen, Denise Degen,
   Karen Veroy, "A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian
   Inverse Problems", arXiv:2301.12019, https://arxiv.org/abs/2301.12019. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import Papers.arxiv_2301_12019.GreedyAlgorithm
public import Papers.arxiv_2301_12019.PerthVariogram
public import Papers.arxiv_2301_12019.PerthWeakForm

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Conforming Finite-Element Galerkin Discretization and Perth Basin Sensor Selection

This module formalizes the conforming finite-element Galerkin discretization, reduced-basis
surrogate certification, point-evaluation observation functionals, and greedy sensor selection
instantiations of Section 5 (`640_results.tex`--`643_unrestricted.tex`) of
*A Greedy Sensor Selection Algorithm for Hyperparameterized Linear Bayesian Inverse Problems*
(`arXiv:2301.12019`):

1. **Conforming Galerkin finite-element subspaces inside `PerthH1State`**:
   `perthGalerkinStateMap W` for any complete conforming subspace `W ≤ PerthH1State`, weak
   Galerkin equations (`perthGalerkinStateMap_weak_form`), Céa's energy-norm quasi-optimality
   bound (`perthGalerkin_cea_bound`), uniform forward boundedness and sensitivity floor when
   `perthFEBasis` lies in `W`, and reduced-basis surrogate certification under relative accuracy
   `< 1e-4` (`\eqref{eq:Bayes:results:errorbound}`).
2. **Conforming 5-mode polynomial lifting subspace `PerthFEMSpace`**:
   `PerthFEMSpace := Submodule.span ℝ (Set.range perthFEBasis)`, linear independence and
   dimension `5` (`finrank_perthFEMSpace`), and
   `perthFEMStateMap := perthGalerkinStateMap PerthFEMSpace`.
3. **Point-evaluation sensors and intrinsic spherical variogram covariance**:
   `perthPointSensor x : StrongDual ℝ PerthFEMSpace`, exact point evaluation on linear
   combinations of `perthFEBasis`, intrinsic horizontal coordinate recovery `sensorHorizPoint`,
   and `perthSensorCov` matching `perthPointCov` (`noiseCov_perthSensorCov_eq_perthPointCov`).
4. **Concrete 5-borehole E-OED bound and `5 × 5` restricted library `greedyRun` instantiation**:
   `perthDefaultLoc` / `perthDefaultObs` with positive uniform observability floor and E-OED
   posterior eigenvalue bound (`perthDefault_eOedValue_postCov_uniform_le`), and the `25`-sensor
   restricted library `perthGrid5x5` (`perthRestricted_greedy8_properties`) instantiating
   `greedyRun` for `8` sensors.

## Main declarations

* `Papers.arxiv_2301_12019.perthGalerkinStateMap`,
  `Papers.arxiv_2301_12019.perthGalerkin_cea_bound`,
  `Papers.arxiv_2301_12019.perthGalerkin_isUniformlyBoundedForward`,
  `Papers.arxiv_2301_12019.perthGalerkin_stateSensitivityMin_pos`
* `Papers.arxiv_2301_12019.PerthFEMSpace`, `Papers.arxiv_2301_12019.finrank_perthFEMSpace`,
  `Papers.arxiv_2301_12019.perthFEMStateMap`
* `Papers.arxiv_2301_12019.perthPointSensor`, `Papers.arxiv_2301_12019.perthSensorCov`,
  `Papers.arxiv_2301_12019.noiseCov_perthSensorCov_eq_perthPointCov`
* `Papers.arxiv_2301_12019.perthDefaultLoc`, `Papers.arxiv_2301_12019.perthDefaultObs`,
  `Papers.arxiv_2301_12019.perthDefault_eOedValue_postCov_uniform_le`
* `Papers.arxiv_2301_12019.perthGrid5x5`, `Papers.arxiv_2301_12019.perthGrid5x5_posDef`,
  `Papers.arxiv_2301_12019.perthRestricted_greedy8_properties`

## Source correspondence

* Section 5.1 (, equation `\eqref{eq:Bayes:results:errorbound}`),
  Section 5.2, and Section 5.3.

## Formalization Notes

None in the Galerkin and sensor-selection results formalized in this file.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2301_12019

/-! ### 1. General Conforming Galerkin Discretization in `PerthH1State` -/

section GeneralGalerkin

/-- Conforming Galerkin finite-element state map `θ ↦ (u ↦ x_{W, θ}(u))` on any complete
conforming subspace `W ≤ PerthH1State`. -/
def perthGalerkinStateMap (W : Submodule ℝ PerthH1State) [CompleteSpace W]
    (θ : Fin 3 → ℝ) : (Fin 5 → ℝ) →L[ℝ] W :=
  if hθ : (0.453 ≤ θ 0 ∧ θ 0 ≤ 1.360) ∧ (0.448 ≤ θ 1 ∧ θ 1 ≤ 1.343) ∧
      (0.360 ≤ θ 2 ∧ θ 2 ≤ 1.081) then
    ((perthBilinForm_isCoercive ((mem_perthParamDomain_iff θ).mpr hθ)).galerkinSolution W).comp
      perthBasalLoad
  else
    0

theorem perthGalerkinStateMap_eq_of_mem (W : Submodule ℝ PerthH1State) [CompleteSpace W]
    {θ : Fin 3 → ℝ} (hθ : θ ∈ perthParamDomain) :
    perthGalerkinStateMap W θ =
      ((perthBilinForm_isCoercive hθ).galerkinSolution W).comp perthBasalLoad := by
  simp only [perthGalerkinStateMap, (mem_perthParamDomain_iff θ).mp hθ, and_self, ↓reduceDIte]

theorem perthGalerkinStateMap_weak_form (W : Submodule ℝ PerthH1State) [CompleteSpace W]
    {θ : Fin 3 → ℝ} (hθ : θ ∈ perthParamDomain) (u : Fin 5 → ℝ) {w : PerthH1State}
    (hw : w ∈ W) :
    perthBilinForm θ (perthGalerkinStateMap W θ u : PerthH1State) w = perthBasalLoad u w := by
  rw [perthGalerkinStateMap_eq_of_mem W hθ, ContinuousLinearMap.comp_apply]
  exact (perthBilinForm_isCoercive hθ).apply_galerkinSolution_eq W (perthBasalLoad u) hw

theorem norm_perthGalerkinStateMap_le (W : Submodule ℝ PerthH1State) [CompleteSpace W]
    {θ : Fin 3 → ℝ} (hθ : θ ∈ perthParamDomain) (u : Fin 5 → ℝ) :
    ‖perthGalerkinStateMap W θ u‖ ≤ (1 / 0.360) * ‖perthBasalLoad u‖ := by
  have hcoer := perthBilinForm_coercive_bound hθ (perthGalerkinStateMap W θ u : PerthH1State)
  rw [perthGalerkinStateMap_weak_form W hθ u (perthGalerkinStateMap W θ u).2,
    Submodule.norm_coe] at hcoer
  have hdual : perthBasalLoad u (perthGalerkinStateMap W θ u : PerthH1State) ≤
      ‖perthBasalLoad u‖ * ‖perthGalerkinStateMap W θ u‖ := by
    simpa [Submodule.norm_coe] using
      (Real.le_norm_self _).trans
        ((perthBasalLoad u).le_opNorm (perthGalerkinStateMap W θ u : PerthH1State))
  rcases eq_or_ne (perthGalerkinStateMap W θ u) 0 with hx | hx
  · rw [hx, norm_zero]; exact mul_nonneg (by norm_num) (norm_nonneg _)
  · have hxpos : 0 < ‖perthGalerkinStateMap W θ u‖ := norm_pos_iff.mpr hx
    have hmul : 0.360 * ‖perthGalerkinStateMap W θ u‖ ≤ ‖perthBasalLoad u‖ := by nlinarith
    linarith

/-- **Céa's quasi-optimality bound** for the conforming Galerkin approximation in `PerthH1State`:
`‖x_θ(u) - x_{W,θ}(u)‖_X ≤ √(1.360 / 0.360) * inf_{w ∈ W} ‖x_θ(u) - w‖_X`. -/
theorem perthGalerkin_cea_bound (W : Submodule ℝ PerthH1State) [CompleteSpace W]
    {θ : Fin 3 → ℝ} (hθ : θ ∈ perthParamDomain) (u : Fin 5 → ℝ) :
    ‖perthContinuousStateMap θ u - (perthGalerkinStateMap W θ u : PerthH1State)‖ ≤
      Real.sqrt (1.360 / 0.360) *
        Metric.infDist (perthContinuousStateMap θ u) (W : Set PerthH1State) := by
  have hproj :
      (perthGalerkinStateMap W θ u : PerthH1State) =
        (perthBilinForm_isCoercive hθ).galerkinProjector W (perthContinuousStateMap θ u) := by
    rw [perthGalerkinStateMap_eq_of_mem W hθ, ContinuousLinearMap.comp_apply,
      perthContinuousStateMap_eq_of_mem hθ, ContinuousLinearMap.comp_apply]
    exact (perthBilinForm_isCoercive hθ).coe_galerkinSolution_eq_galerkinProjector W
      (perthBasalLoad u)
  rw [hproj]
  exact (perthBilinForm_isCoercive hθ).norm_sub_galerkinProjector_le_sqrt_mul_infDist_of_bound
    W (perthBilinForm_symm θ) (by norm_num)
    (fun v ↦ by simpa only [mul_assoc, ← sq] using perthBilinForm_coercive_bound hθ v)
    (by norm_num) (fun x y ↦ by simpa [Real.norm_eq_abs] using norm_perthBilinForm_le hθ x y)
    (perthContinuousStateMap θ u)

/-- Uniform forward boundedness `IsUniformlyBoundedForward` for any complete conforming Galerkin
subspace `W ≤ PerthH1State`. -/
theorem perthGalerkin_isUniformlyBoundedForward (W : Submodule ℝ PerthH1State) [CompleteSpace W] :
    IsUniformlyBoundedForward perthPriorCov (perthGalerkinStateMap W) perthParamDomain := by
  let B : ℝ := ‖perthBasalLoad‖
  have hB_nonneg : 0 ≤ B := norm_nonneg _
  have hload_le : ∀ u : Fin 5 → ℝ, ‖perthBasalLoad u‖ ≤ B * ‖u‖ := fun u ↦
    perthBasalLoad.le_opNorm u
  have hdiag_val : perthPriorDiag 0 = 1 ∧ perthPriorDiag 1 = 1 / 10 ∧
      perthPriorDiag 2 = 1 / 10 ∧ perthPriorDiag 3 = 1 / 100 ∧
      perthPriorDiag 4 = 1 / 100 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hinv : perthPriorCov⁻¹ = Matrix.diagonal (fun j : Fin 5 ↦ (perthPriorDiag j)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [perthPriorCov_def, Matrix.mul_apply, Fin.sum_univ_five, hdiag_val]
  have hnorm_le_prior : ∀ u : Fin 5 → ℝ, ‖u‖ ≤ 10 * priorNorm perthPriorCov u := fun u ↦ by
    have h10nn : 0 ≤ 10 * priorNorm perthPriorCov u :=
      mul_nonneg (by norm_num) (priorNorm_nonneg perthPriorCov u)
    rw [pi_norm_le_iff_of_nonneg h10nn]
    intro i
    have hsq : ‖u i‖ ^ 2 ≤ (10 * priorNorm perthPriorCov u) ^ 2 := by
      have hdiag_le : (1 : ℝ) ≤ (perthPriorCov i i)⁻¹ := by
        fin_cases i <;> norm_num [perthPriorCov_def, hdiag_val]
      have hterm : u i ^ 2 ≤ (perthPriorCov i i)⁻¹ * (u i * u i) := by
        nlinarith [sq_nonneg (u i)]
      have hsum : (perthPriorCov i i)⁻¹ * (u i * u i) ≤ priorNorm perthPriorCov u ^ 2 := by
        rw [sq_priorNorm perthPriorCov_posDef, priorInner_apply, dotProduct, hinv]
        simp only [Matrix.mulVec_diagonal, perthPriorCov_def, Matrix.diagonal_apply_eq]
        have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin 5)),
            0 ≤ u j * ((perthPriorDiag j)⁻¹ * u j) := fun j _ ↦ by
          have hj_pos : 0 ≤ (perthPriorDiag j)⁻¹ := by
            fin_cases j <;> norm_num [hdiag_val]
          have heq : u j * ((perthPriorDiag j)⁻¹ * u j) = (perthPriorDiag j)⁻¹ * u j ^ 2 := by
            ring
          rw [heq]
          exact mul_nonneg hj_pos (sq_nonneg (u j))
        have hsingle := Finset.single_le_sum hnonneg (Finset.mem_univ i)
        linarith
      rw [Real.norm_eq_abs, sq_abs]
      have h100 : (10 * priorNorm perthPriorCov u) ^ 2 = 100 * priorNorm perthPriorCov u ^ 2 := by
        ring
      nlinarith [sq_nonneg (priorNorm perthPriorCov u)]
    exact le_of_sq_le_sq hsq h10nn
  refine ⟨(B * 10) / 0.360 + 1, by positivity, fun θ hθ ↦ ?_⟩
  have hle : stateBound perthPriorCov (perthGalerkinStateMap W) θ ≤ (B * 10) / 0.360 := by
    rw [stateBound_def]
    refine Real.sSup_le (fun r ⟨u, hu, hr⟩ ↦ ?_) (by positivity)
    rw [hr, div_le_iff₀ (priorNorm_pos perthPriorCov_posDef hu)]
    calc ‖perthGalerkinStateMap W θ u‖
        ≤ (1 / 0.360) * ‖perthBasalLoad u‖ := norm_perthGalerkinStateMap_le W hθ u
      _ ≤ (1 / 0.360) * (B * ‖u‖) := mul_le_mul_of_nonneg_left (hload_le u) (by norm_num)
      _ ≤ (1 / 0.360) * (B * (10 * priorNorm perthPriorCov u)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hnorm_le_prior u) hB_nonneg) (by norm_num)
      _ = ((B * 10) / 0.360) * priorNorm perthPriorCov u := by ring
  linarith

/-- Whenever a complete conforming subspace `W ≤ PerthH1State` contains the five polynomial
lifting modes `perthFEBasis`, the Galerkin forward operator has a strictly positive uniform
sensitivity floor `0 < ηMin ≤ \underline{\eta}_W(θ)` across `P`. -/
theorem perthGalerkin_stateSensitivityMin_pos (W : Submodule ℝ PerthH1State) [CompleteSpace W]
    (hspan : ∀ i : Fin 5, perthFEBasis i ∈ W) :
    ∃ ηMin > 0, ∀ θ ∈ perthParamDomain,
      ηMin ≤ stateSensitivityMin perthPriorCov (perthGalerkinStateMap W) θ := by
  let M : ℝ := 1 + ∑ i : Fin 5, ‖perthFEBasis i‖
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin 5, ‖perthFEBasis i‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
    linarith
  let ηMin : ℝ := 1 / (15 * 1.360 * M)
  have hη_pos : 0 < ηMin := by positivity
  have hdiag_val : perthPriorDiag 0 = 1 ∧ perthPriorDiag 1 = 1 / 10 ∧
      perthPriorDiag 2 = 1 / 10 ∧ perthPriorDiag 3 = 1 / 100 ∧
      perthPriorDiag 4 = 1 / 100 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hinv : perthPriorCov⁻¹ = Matrix.diagonal (fun j : Fin 5 ↦ (perthPriorDiag j)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [perthPriorCov_def, Matrix.mul_apply, Fin.sum_univ_five, hdiag_val]
  refine ⟨ηMin, hη_pos, fun θ hθ ↦ ?_⟩
  rw [stateSensitivityMin_def]
  have hne : {r : ℝ | ∃ u : Fin 5 → ℝ, u ≠ 0 ∧
      r = ‖perthGalerkinStateMap W θ u‖ / priorNorm perthPriorCov u}.Nonempty :=
    ⟨‖perthGalerkinStateMap W θ (Pi.single 0 1)‖ / priorNorm perthPriorCov (Pi.single 0 1),
      ⟨Pi.single 0 1, by simp, rfl⟩⟩
  refine le_csInf hne fun r ⟨u, hu, hr⟩ ↦ ?_
  rw [hr, le_div_iff₀ (priorNorm_pos perthPriorCov_posDef hu)]
  have hcoord : ∀ i : Fin 5, |u i| ≤ 1.360 * M * ‖perthGalerkinStateMap W θ u‖ := fun i ↦ by
    have hweak := perthGalerkinStateMap_weak_form W hθ u (hspan i)
    rw [perthBasalLoad_apply] at hweak
    have hbdd := norm_perthBilinForm_le hθ
      (perthGalerkinStateMap W θ u : PerthH1State) (perthFEBasis i)
    rw [Real.norm_eq_abs, hweak, Submodule.norm_coe] at hbdd
    simp_rw [perthBasalModeFunctional_perthFEBasis] at hbdd
    have hleM : ‖perthFEBasis i‖ ≤ M := by
      have hsingle : ‖perthFEBasis i‖ ≤ ∑ j : Fin 5, ‖perthFEBasis j‖ :=
        Finset.single_le_sum (fun j _ ↦ norm_nonneg _) (Finset.mem_univ i)
      dsimp [M]; linarith
    have hsum_eq : (∑ j : Fin 5, u j * if j = i then (1 : ℝ) else 0) = u i := by simp
    rw [hsum_eq] at hbdd
    calc |u i|
        ≤ 1.360 * ‖perthGalerkinStateMap W θ u‖ * ‖perthFEBasis i‖ := hbdd
      _ ≤ 1.360 * ‖perthGalerkinStateMap W θ u‖ * M :=
            mul_le_mul_of_nonneg_left hleM (by positivity)
      _ = 1.360 * M * ‖perthGalerkinStateMap W θ u‖ := by ring
  have hB_nn : 0 ≤ 15 * 1.360 * M * ‖perthGalerkinStateMap W θ u‖ := by positivity
  have hprior_le : priorNorm perthPriorCov u ≤ 15 * 1.360 * M * ‖perthGalerkinStateMap W θ u‖ := by
    have hsq : priorNorm perthPriorCov u ^ 2 ≤
        (15 * 1.360 * M * ‖perthGalerkinStateMap W θ u‖) ^ 2 := by
      rw [sq_priorNorm perthPriorCov_posDef, priorInner_apply, dotProduct, Fin.sum_univ_five, hinv]
      simp only [Matrix.mulVec_diagonal, hdiag_val]
      have h0 : u 0 ^ 2 ≤ (1.360 * M * ‖perthGalerkinStateMap W θ u‖) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u 0)]) (hcoord 0)
      have h1 : u 1 ^ 2 ≤ (1.360 * M * ‖perthGalerkinStateMap W θ u‖) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u 1)]) (hcoord 1)
      have h2 : u 2 ^ 2 ≤ (1.360 * M * ‖perthGalerkinStateMap W θ u‖) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u 2)]) (hcoord 2)
      have h3 : u 3 ^ 2 ≤ (1.360 * M * ‖perthGalerkinStateMap W θ u‖) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u 3)]) (hcoord 3)
      have h4 : u 4 ^ 2 ≤ (1.360 * M * ‖perthGalerkinStateMap W θ u‖) ^ 2 := by
        rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (u 4)]) (hcoord 4)
      have hsq_eq : (15 * 1.360 * M * ‖perthGalerkinStateMap W θ u‖) ^ 2 =
          225 * (1.360 * M * ‖perthGalerkinStateMap W θ u‖) ^ 2 := by ring
      nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3),
        sq_nonneg (u 4), sq_nonneg (1.360 * M * ‖perthGalerkinStateMap W θ u‖)]
    exact le_of_sq_le_sq hsq hB_nn
  dsimp [ηMin]
  rw [one_div, inv_mul_le_iff₀ (by positivity)]
  exact hprior_le

/-- Reduced-basis surrogate certification on a conforming Galerkin subspace `W ≤ PerthH1State`
when the relative state error satisfies `< 1e-4` (`\eqref{eq:Bayes:results:errorbound}`). -/
theorem perthGalerkin_surrogate_cert_of_relBound (W : Submodule ℝ PerthH1State) [CompleteSpace W]
    {K : ℕ} {SigmaL : Matrix (Fin K) (Fin K) ℝ} (hSigmaL : SigmaL.PosDef)
    (obs : W →L[ℝ] (Fin K → ℝ)) (surrogateMap : (Fin 3 → ℝ) → (Fin 5 → ℝ) →L[ℝ] W)
    {θ : Fin 3 → ℝ} (_hθ : θ ∈ perthParamDomain) {eps : ℝ}
    (heps : IsRelStateApprox (perthGalerkinStateMap W) (fun t u ↦ surrogateMap t u) θ eps)
    {ηBar : ℝ} (hηBar : stateBound perthPriorCov (perthGalerkinStateMap W) θ ≤ ηBar) :
    surrogateParamObsCoef SigmaL perthPriorCov obs (fun t u ↦ surrogateMap t u) θ -
        obsContinuity SigmaL obs * ηBar * eps ≤
      paramObsCoef SigmaL perthPriorCov (paramToObsMap obs (perthGalerkinStateMap W) θ) := by
  have hsurr := (surrogateParamObsCoef_bounds hSigmaL perthPriorCov_posDef obs
    (perthGalerkinStateMap W) (fun t u ↦ surrogateMap t u) θ heps).1
  have hcont_nonneg : 0 ≤ obsContinuity SigmaL obs := obsContinuity_nonneg SigmaL obs
  have herr :
      obsContinuity SigmaL obs * stateBound perthPriorCov (perthGalerkinStateMap W) θ * eps ≤
        obsContinuity SigmaL obs * ηBar * eps :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hηBar hcont_nonneg) heps.1
  linarith

end GeneralGalerkin

/-! ### 2. Conforming 5-Mode Polynomial Lifting Subspace `PerthFEMSpace` -/

section PerthFEMSubspace

/-- Conforming 5-dimensional polynomial lifting finite-element subspace
`W_FE := span{φ_0, …, φ_4} ≤ PerthH1State`. -/
@[expose]
noncomputable def PerthFEMSpace : Submodule ℝ PerthH1State :=
  Submodule.span ℝ (Set.range perthFEBasis)

theorem perthFEBasis_mem_PerthFEMSpace (j : Fin 5) : perthFEBasis j ∈ PerthFEMSpace :=
  Submodule.subset_span ⟨j, rfl⟩

/-- Linear independence of the five boundary-fitted polynomial lifting functions `perthFEBasis`.
-/
theorem linearIndependent_perthFEBasis : LinearIndependent ℝ perthFEBasis := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h0 : perthBasalModeFunctional j (∑ i : Fin 5, c i • perthFEBasis i) = 0 := by
    rw [hc, map_zero]
  rw [map_sum] at h0
  simp only [map_smul, smul_eq_mul, perthBasalModeFunctional_perthFEBasis, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h0
  exact h0

theorem finrank_perthFEMSpace : Module.finrank ℝ PerthFEMSpace = 5 := by
  rw [PerthFEMSpace, finrank_span_eq_card linearIndependent_perthFEBasis, Fintype.card_fin]

noncomputable instance : FiniteDimensional ℝ PerthFEMSpace :=
  FiniteDimensional.span_of_finite ℝ (Set.finite_range perthFEBasis)

noncomputable instance : CompleteSpace PerthFEMSpace :=
  FiniteDimensional.completeSpace ℝ PerthFEMSpace

/-- Conforming Galerkin finite-element forward state map on `PerthFEMSpace`. -/
noncomputable def perthFEMStateMap (θ : Fin 3 → ℝ) : (Fin 5 → ℝ) →L[ℝ] PerthFEMSpace :=
  perthGalerkinStateMap PerthFEMSpace θ

/-- Canonical basis element `φ_j` viewed inside `PerthFEMSpace`. -/
noncomputable def perthFEMBasisVec (j : Fin 5) : PerthFEMSpace :=
  ⟨perthFEBasis j, perthFEBasis_mem_PerthFEMSpace j⟩

/-- Dual basis coordinate functional `w ↦ ∫_{Γ_In} p_i (T_{Γ_In} w) dμHE[2]` on `PerthFEMSpace`.
-/
noncomputable def perthFEMCoord (i : Fin 5) : StrongDual ℝ PerthFEMSpace :=
  (perthBasalModeFunctional i).comp PerthFEMSpace.subtypeL

theorem perthFEMCoord_perthFEMBasisVec (i j : Fin 5) :
    perthFEMCoord i (perthFEMBasisVec j) = if i = j then 1 else 0 :=
  perthBasalModeFunctional_perthFEBasis i j

/-- Exact basis expansion `w = ∑ i, perthFEMCoord i w • perthFEMBasisVec i` on `PerthFEMSpace`.
-/
theorem eq_sum_perthFEMCoord (w : PerthFEMSpace) :
    w = ∑ i : Fin 5, perthFEMCoord i w • perthFEMBasisVec i := by
  have hmem : w.1 ∈ Submodule.span ℝ (Set.range perthFEBasis) := w.2
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hw : w = ∑ j : Fin 5, c j • perthFEMBasisVec j := Subtype.ext hc.symm
  have hcoord : ∀ i : Fin 5, perthFEMCoord i w = c i := fun i ↦ by
    rw [hw, map_sum]
    simp only [map_smul, smul_eq_mul, perthFEMCoord_perthFEMBasisVec, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp_rw [hcoord]
  exact hw

end PerthFEMSubspace

/-! ### 3. Point-Evaluation Sensors and Intrinsic Spherical Variogram Covariance -/

section PointSensorsAndCov

private noncomputable def perthPointSensorLinear (x : EuclideanSpace ℝ (Fin 3)) :
    PerthFEMSpace →ₗ[ℝ] ℝ where
  toFun w := ∑ i : Fin 5, perthFEFun i x * perthFEMCoord i w
  map_add' w₁ w₂ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c w := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

/-- Point-evaluation sensor functional `ℓ_x(w) = w(x)` on `PerthFEMSpace` for any spatial point
`x ∈ ℝ^3`. -/
noncomputable def perthPointSensor (x : EuclideanSpace ℝ (Fin 3)) : StrongDual ℝ PerthFEMSpace :=
  LinearMap.mkContinuous (perthPointSensorLinear x)
    (∑ i : Fin 5, |perthFEFun i x| * ‖perthFEMCoord i‖) fun w ↦ by
      dsimp [perthPointSensorLinear]
      calc |∑ i : Fin 5, perthFEFun i x * perthFEMCoord i w|
          ≤ ∑ i : Fin 5, |perthFEFun i x * perthFEMCoord i w| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin 5, |perthFEFun i x| * ‖perthFEMCoord i w‖ := by
              simp_rw [abs_mul, Real.norm_eq_abs]
        _ ≤ ∑ i : Fin 5, |perthFEFun i x| * (‖perthFEMCoord i‖ * ‖w‖) :=
              Finset.sum_le_sum fun i _ ↦
                mul_le_mul_of_nonneg_left ((perthFEMCoord i).le_opNorm w) (abs_nonneg _)
        _ = (∑ i : Fin 5, |perthFEFun i x| * ‖perthFEMCoord i‖) * ‖w‖ := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring

theorem perthPointSensor_apply (x : EuclideanSpace ℝ (Fin 3)) (w : PerthFEMSpace) :
    perthPointSensor x w = ∑ i : Fin 5, perthFEFun i x * perthFEMCoord i w := by
  rw [perthPointSensor, LinearMap.mkContinuous_apply]; rfl

theorem perthPointSensor_perthFEMBasisVec (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 5) :
    perthPointSensor x (perthFEMBasisVec j) = perthFEFun j x := by
  simp [perthPointSensor_apply, perthFEMCoord_perthFEMBasisVec]

theorem perthPointSensor_sum (x : EuclideanSpace ℝ (Fin 3)) (c : Fin 5 → ℝ) :
    perthPointSensor x (∑ j : Fin 5, c j • perthFEMBasisVec j) =
      ∑ j : Fin 5, c j * perthFEFun j x := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, perthPointSensor_perthFEMBasisVec]

private lemma vec3_zero (a b c : ℝ) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) 0 = a := rfl

private lemma vec3_one (a b c : ℝ) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) 1 = b := rfl

private lemma vec3_two (a b c : ℝ) :
    (WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3)) 2 = c := rfl

/-- Intrinsic horizontal drilling coordinate `(0, x₁, x₂)` extracted from a point-evaluation
functional `ℓ : StrongDual ℝ PerthFEMSpace` via its action on the first three basis modes. -/
noncomputable def sensorHorizPoint (ℓ : StrongDual ℝ PerthFEMSpace) :
    EuclideanSpace ℝ (Fin 3) :=
  let s0 := ℓ (perthFEMBasisVec 0)
  let s1 := ℓ (perthFEMBasisVec 1)
  let s2 := ℓ (perthFEMBasisVec 2)
  WithLp.toLp 2
    ![0, (9 / 10) * ((s2 / s0) / (2 * Real.sqrt 3) + 1 / 2),
      (s1 / s0) / (2 * Real.sqrt 3) + 1 / 2]

theorem sensorHorizPoint_perthPointSensor {x : EuclideanSpace ℝ (Fin 3)} (hx0 : x 0 ≠ 0.2714) :
    sensorHorizPoint (perthPointSensor x) = WithLp.toLp 2 ![0, x 1, x 2] := by
  have hdiff : (0.2714 - x 0) / 0.2714 ≠ 0 :=
    div_ne_zero (sub_ne_zero.mpr hx0.symm) (by norm_num)
  have hs10 : Real.sqrt 10 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have h30 : Real.sqrt 30 = Real.sqrt 10 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  have h0 : perthPointSensor x (perthFEMBasisVec 0) =
      ((0.2714 - x 0) / 0.2714) * (Real.sqrt 10 / 3) := by
    simp only [perthPointSensor_perthFEMBasisVec, perthFEFun_def, perthFluxBasis_zero]
  have h1 : perthPointSensor x (perthFEMBasisVec 1) =
      ((0.2714 - x 0) / 0.2714) * ((2 * Real.sqrt 30 / 3) * (x 2 - 1 / 2)) := by
    simp only [perthPointSensor_perthFEMBasisVec, perthFEFun_def, perthFluxBasis_one]
  have h2 : perthPointSensor x (perthFEMBasisVec 2) =
      ((0.2714 - x 0) / 0.2714) * ((2 * Real.sqrt 30 / 3) * ((10 / 9) * x 1 - 1 / 2)) := by
    simp only [perthPointSensor_perthFEMBasisVec, perthFEFun_def, perthFluxBasis_two]
  have hr1 : perthPointSensor x (perthFEMBasisVec 1) / perthPointSensor x (perthFEMBasisVec 0) =
      2 * Real.sqrt 3 * (x 2 - 1 / 2) := by
    rw [h1, h0, h30]; field_simp
  have hr2 : perthPointSensor x (perthFEMBasisVec 2) / perthPointSensor x (perthFEMBasisVec 0) =
      2 * Real.sqrt 3 * ((10 / 9) * x 1 - 1 / 2) := by
    rw [h2, h0, h30]; field_simp
  apply WithLp.ofLp_injective 2
  ext i; fin_cases i
  · rfl
  · change (9 / 10) *
        ((perthPointSensor x (perthFEMBasisVec 2) / perthPointSensor x (perthFEMBasisVec 0)) /
          (2 * Real.sqrt 3) + 1 / 2) = x 1
    rw [hr2]; field_simp; ring
  · change (perthPointSensor x (perthFEMBasisVec 1) / perthPointSensor x (perthFEMBasisVec 0)) /
        (2 * Real.sqrt 3) + 1 / 2 = x 2
    rw [hr1]; field_simp; ring

/-- Symmetric 3D spherical variogram covariance kernel on `StrongDual ℝ PerthFEMSpace`. -/
noncomputable def perthSensorCov (ℓ₁ ℓ₂ : StrongDual ℝ PerthFEMSpace) : ℝ :=
  perthSphericalCov (sensorHorizPoint ℓ₁) (sensorHorizPoint ℓ₂)

theorem perthSensorCov_symm (ℓ₁ ℓ₂ : StrongDual ℝ PerthFEMSpace) :
    perthSensorCov ℓ₁ ℓ₂ = perthSensorCov ℓ₂ ℓ₁ :=
  perthSphericalCov_symm _ _

theorem noiseCov_perthSensorCov_eq_perthPointCov {K : ℕ}
    (loc : Fin K → EuclideanSpace ℝ (Fin 3)) (hloc : ∀ i : Fin K, loc i 0 ≠ 0.2714) :
    noiseCov perthSensorCov (fun i ↦ perthPointSensor (loc i)) = perthPointCov loc := by
  ext i j
  simp only [noiseCov_apply, perthSensorCov, perthPointCov_apply,
    sensorHorizPoint_perthPointSensor (hloc i), sensorHorizPoint_perthPointSensor (hloc j),
    perthSphericalCov_def, horizDist_def]
  rfl

theorem posDef_noiseCov_perthPointSensor {K : ℕ}
    (loc : Fin K → EuclideanSpace ℝ (Fin 3))
    (hmem : ∀ i : Fin K, loc i ∈ perthDomain)
    (hdistinct : ∀ i j : Fin K, i ≠ j → (loc i 1, loc i 2) ≠ (loc j 1, loc j 2)) :
    (noiseCov perthSensorCov (fun i ↦ perthPointSensor (loc i))).PosDef := by
  have hloc : ∀ i : Fin K, loc i 0 ≠ 0.2714 := fun i ↦ ((mem_perthDomain_iff _).mp (hmem i)).1.2.ne
  rw [noiseCov_perthSensorCov_eq_perthPointCov loc hloc]
  exact perthPointCov_posDef loc hdistinct

end PointSensorsAndCov

/-! ### 4. Default 5-Borehole E-OED Bound and `5 × 5` Restricted Library Greedy Run -/

section ConcreteSensorSelection

/-- Five default borehole locations in `Ω₁` (`x₀ = 0.045`) at distinct horizontal coordinates
unisolvent for the five quadratic basal heat-flux modes. -/
noncomputable def perthDefaultLoc : Fin 5 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![0.045, 0.15, 0.2]
  | 1 => WithLp.toLp 2 ![0.045, 0.15, 0.5]
  | 2 => WithLp.toLp 2 ![0.045, 0.15, 0.8]
  | 3 => WithLp.toLp 2 ![0.045, 0.45, 0.2]
  | 4 => WithLp.toLp 2 ![0.045, 0.75, 0.2]

theorem perthDefaultLoc_mem_domain (i : Fin 5) : perthDefaultLoc i ∈ perthDomain := by
  fin_cases i <;>
    simp only [perthDefaultLoc, mem_perthDomain_iff] <;>
    exact ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

theorem perthDefaultLoc_distinct_horiz (i j : Fin 5) (hij : i ≠ j) :
    (perthDefaultLoc i 1, perthDefaultLoc i 2) ≠ (perthDefaultLoc j 1, perthDefaultLoc j 2) := by
  intro heq
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  simp only [perthDefaultLoc] at h1 h2
  fin_cases i <;> fin_cases j <;> simp at h1 h2 <;> first | exact hij rfl | linarith

/-- Five point-evaluation observation functionals on `PerthFEMSpace` at `perthDefaultLoc`. -/
noncomputable def perthDefaultObs : Fin 5 → StrongDual ℝ PerthFEMSpace :=
  fun i ↦ perthPointSensor (perthDefaultLoc i)

theorem perthDefaultCov_posDef : (noiseCov perthSensorCov perthDefaultObs).PosDef :=
  posDef_noiseCov_perthPointSensor perthDefaultLoc perthDefaultLoc_mem_domain
    perthDefaultLoc_distinct_horiz

private lemma perthDefaultObs_injective : Function.Injective (obsOp perthDefaultObs) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rw [eq_sum_perthFEMCoord w] at hw ⊢
  let c : Fin 5 → ℝ := fun j ↦ perthFEMCoord j w
  have hscale : ((0.2714 - 0.045) / 0.2714 : ℝ) ≠ 0 :=
    div_ne_zero (by norm_num : (0.2714 - 0.045 : ℝ) ≠ 0) (by norm_num : (0.2714 : ℝ) ≠ 0)
  have hnode : ∀ k : Fin 5,
      ∑ j : Fin 5, c j * perthFluxBasis j (perthDefaultLoc k 1, perthDefaultLoc k 2) = 0 :=
    fun k ↦ by
      have hk : perthDefaultObs k (∑ j : Fin 5, c j • perthFEMBasisVec j) = 0 :=
        congrFun hw k
      dsimp [perthDefaultObs] at hk
      rw [perthPointSensor_sum] at hk
      have hx0 : perthDefaultLoc k 0 = 0.045 := by fin_cases k <;> rfl
      have hfac :
          (∑ j : Fin 5, c j * perthFEFun j (perthDefaultLoc k)) =
            ((0.2714 - 0.045) / 0.2714) *
              ∑ j : Fin 5, c j * perthFluxBasis j (perthDefaultLoc k 1, perthDefaultLoc k 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [perthFEFun_def, hx0]
        ring
      rw [hfac] at hk
      exact (mul_eq_zero.mp hk).resolve_left hscale
  have h0 := hnode 0; have h1 := hnode 1; have h2 := hnode 2
  have h3 := hnode 3; have h4 := hnode 4
  simp only [Fin.sum_univ_five, perthDefaultLoc, vec3_one, vec3_two,
    perthFluxBasis_zero, perthFluxBasis_one, perthFluxBasis_two,
    perthFluxBasis_three, perthFluxBasis_four] at h0 h1 h2 h3 h4
  have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs10 : Real.sqrt 10 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs30 : Real.sqrt 30 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hc1 : c 1 = 0 :=
    (mul_eq_zero.mp (by linarith : (2 * Real.sqrt 30 / 5) * c 1 = 0)).resolve_left
      (div_ne_zero (mul_ne_zero (by norm_num) hs30) (by norm_num))
  have hc3 : c 3 = 0 :=
    (mul_eq_zero.mp (by linarith : (9 * Real.sqrt 2 / 5) * c 3 = 0)).resolve_left
      (div_ne_zero (mul_ne_zero (by norm_num) hs2) (by norm_num))
  have hc2 : c 2 = 0 :=
    (mul_eq_zero.mp (by linarith : (4 * Real.sqrt 30 / 9) * c 2 = 0)).resolve_left
      (div_ne_zero (mul_ne_zero (by norm_num) hs30) (by norm_num))
  have hc4 : c 4 = 0 :=
    (mul_eq_zero.mp (by linarith : (20 * Real.sqrt 2 / 9) * c 4 = 0)).resolve_left
      (div_ne_zero (mul_ne_zero (by norm_num) hs2) (by norm_num))
  have hc0 : c 0 = 0 :=
    (mul_eq_zero.mp (by linarith : (Real.sqrt 10 / 3) * c 0 = 0)).resolve_left
      (div_ne_zero hs10 (by norm_num))
  change ∑ i : Fin 5, c i • perthFEMBasisVec i = 0
  rw [Fin.sum_univ_five]
  simp [c, hc0, hc1, hc2, hc3, hc4]

/-- Non-vacuous uniform posterior E-OED eigenvalue bound for `perthFEMStateMap` with the 5
default borehole point-evaluation sensors across `P`. -/
theorem perthDefault_eOedValue_postCov_uniform_le {σSq : ℝ} (hσ : 0 < σSq) :
    ∃ βMin > 0, ∀ θ ∈ perthParamDomain,
      let SigmaL := noiseCov perthSensorCov perthDefaultObs
      let Gmat := paramToObsMatrix (obsOp perthDefaultObs) perthFEMStateMap θ
      let SigmaPost := postCov σSq SigmaL perthPriorCov Gmat
      eOedValue SigmaPost (posDef_postCov hσ perthDefaultCov_posDef perthPriorCov_posDef Gmat) ≤
        ((1 / σSq) * βMin ^ 2 + 1)⁻¹ * perthPriorCov_posDef.1.eigenvalues₀ 0 := by
  let SigmaL := noiseCov perthSensorCov perthDefaultObs
  have hSigmaL : SigmaL.PosDef := perthDefaultCov_posDef
  have hlamMax : 0 < hSigmaL.1.eigenvalues₀ 0 := eigenvalues₀_pos_of_posDef hSigmaL 0
  let S : Set PerthFEMSpace := Metric.sphere 0 1
  have hS_ne : S.Nonempty := by
    have hb0 : perthFEMBasisVec 0 ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (perthFEMCoord 0) h0
      simp [perthFEMCoord_perthFEMBasisVec] at h1
    have hb0_coe : (perthFEMBasisVec 0 : PerthH1State) ≠ 0 := by exact_mod_cast hb0
    refine ⟨‖perthFEMBasisVec 0‖⁻¹ • perthFEMBasisVec 0, ?_⟩
    simp [S, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb0_coe)]
  let f : PerthFEMSpace → ℝ := fun w ↦ ‖obsOp perthDefaultObs w‖
  obtain ⟨wMin, hwMin_mem, hwMin⟩ := (isCompact_sphere (0 : PerthFEMSpace) 1).exists_isMinOn
    hS_ne (continuous_norm.comp (obsOp perthDefaultObs).continuous).continuousOn
  have hwMin_ne : wMin ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨wMin, hwMin_mem⟩
  have hcObs_pos : 0 < f wMin :=
    norm_pos_iff.mpr fun h0 ↦ hwMin_ne (perthDefaultObs_injective (by simpa [f] using h0))
  have hobs_lower : ∀ w : PerthFEMSpace, f wMin * ‖w‖ ≤ ‖obsOp perthDefaultObs w‖ := fun w ↦ by
    rcases eq_or_ne w 0 with rfl | hw
    · simp
    · have hw_coe : (w : PerthH1State) ≠ 0 := by exact_mod_cast hw
      have hwnorm : 0 < ‖(w : PerthH1State)‖ := norm_pos_iff.mpr hw_coe
      have hmem : ‖w‖⁻¹ • w ∈ S := by
        simp [S, norm_smul, inv_mul_cancel₀ hwnorm.ne']
      have hle := hwMin hmem
      dsimp [f] at hle
      rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hwnorm)] at hle
      change f wMin ≤ (‖(w : PerthH1State)‖)⁻¹ * ‖obsOp perthDefaultObs w‖ at hle
      rwa [inv_mul_eq_div, le_div_iff₀ hwnorm] at hle
  obtain ⟨ηMin, hηMin_pos, hηMin⟩ := perthGalerkin_stateSensitivityMin_pos PerthFEMSpace
    perthFEBasis_mem_PerthFEMSpace
  let cCov : ℝ := Real.sqrt (hSigmaL.1.eigenvalues₀ 0)⁻¹
  have hcCov_pos : 0 < cCov := Real.sqrt_pos.mpr (inv_pos.mpr hlamMax)
  let βMin : ℝ := cCov * (f wMin * ηMin)
  have hβMin_pos : 0 < βMin := mul_pos hcCov_pos (mul_pos hcObs_pos hηMin_pos)
  refine ⟨βMin, hβMin_pos, fun θ hθ ↦ ?_⟩
  refine eOedValue_postCov_uniform_le hσ hSigmaL perthPriorCov_posDef
    (obsOp perthDefaultObs) perthFEMStateMap hβMin_pos.le (fun θ' hθ' ↦ ?_) hθ
  refine le_paramObsCoef_of_forall SigmaL perthPriorCov_posDef
    (paramToObsMap (obsOp perthDefaultObs) perthFEMStateMap θ') fun u _ ↦ ?_
  let d : Fin 5 → ℝ := paramToObsMap (obsOp perthDefaultObs) perthFEMStateMap θ' u
  have hd_norm : f wMin * (ηMin * priorNorm perthPriorCov u) ≤ ‖d‖ := by
    calc f wMin * (ηMin * priorNorm perthPriorCov u)
        ≤ f wMin * (stateSensitivityMin perthPriorCov perthFEMStateMap θ' *
            priorNorm perthPriorCov u) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (hηMin θ' hθ') (priorNorm_nonneg _ _))
                hcObs_pos.le
      _ ≤ f wMin * ‖perthFEMStateMap θ' u‖ :=
            mul_le_mul_of_nonneg_left
              (stateSensitivityMin_mul_priorNorm_le perthPriorCov_posDef perthFEMStateMap θ' u)
              hcObs_pos.le
      _ ≤ ‖obsOp perthDefaultObs (perthFEMStateMap θ' u)‖ := hobs_lower _
  have hdot_nonneg : 0 ≤ d ⬝ᵥ d := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg (d j)
  have hdot_le : ‖d‖ ^ 2 ≤ d ⬝ᵥ d := by
    have h1 : ‖d‖ ≤ Real.sqrt (d ⬝ᵥ d) := by
      rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
      intro i
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs, sq]
      exact Real.sqrt_le_sqrt
        (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (d j)) (Finset.mem_univ i))
    calc ‖d‖ ^ 2 ≤ Real.sqrt (d ⬝ᵥ d) ^ 2 := pow_le_pow_left₀ (norm_nonneg d) h1 2
      _ = d ⬝ᵥ d := Real.sq_sqrt hdot_nonneg
  have hnonneg : 0 ≤ f wMin * (ηMin * priorNorm perthPriorCov u) :=
    mul_nonneg hcObs_pos.le (mul_nonneg hηMin_pos.le (priorNorm_nonneg perthPriorCov u))
  have hdata_sq : (βMin * priorNorm perthPriorCov u) ^ 2 ≤ dataNorm SigmaL d ^ 2 := by
    rw [sq_dataNorm hSigmaL, dataInner_def]
    calc (βMin * priorNorm perthPriorCov u) ^ 2
        = (hSigmaL.1.eigenvalues₀ 0)⁻¹ * (f wMin * (ηMin * priorNorm perthPriorCov u)) ^ 2 := by
            dsimp [βMin]; rw [mul_pow, mul_pow, Real.sq_sqrt (inv_pos.mpr hlamMax).le]; ring
      _ ≤ (hSigmaL.1.eigenvalues₀ 0)⁻¹ * ‖d‖ ^ 2 :=
            mul_le_mul_of_nonneg_left
              (sq_le_sq' (by linarith) hd_norm) (inv_pos.mpr hlamMax).le
      _ ≤ (hSigmaL.1.eigenvalues₀ 0)⁻¹ * (d ⬝ᵥ d) :=
            mul_le_mul_of_nonneg_left hdot_le (inv_pos.mpr hlamMax).le
      _ ≤ weightedInner SigmaL⁻¹ d d :=
            inv_maxEigenvalue_mul_dotProduct_le_weightedInner_inv hSigmaL d
  exact le_of_sq_le_sq hdata_sq (dataNorm_nonneg SigmaL d)

/-- `5 × 5` (`25`-sensor) restricted drilling library locations in `Ω₁` (`642_restricted.tex`). -/
noncomputable def perthGrid5x5Loc : Fin 25 → EuclideanSpace ℝ (Fin 3) :=
  fun k ↦ WithLp.toLp 2
    ![0.045, 0.15 * (((k.1 / 5 : ℕ) : ℝ) + 1), 0.16 * (((k.1 % 5 : ℕ) : ℝ) + 1)]

theorem perthGrid5x5Loc_mem_domain (k : Fin 25) : perthGrid5x5Loc k ∈ perthDomain := by
  rw [mem_perthDomain_iff]
  have hdiv_le : ((k.1 / 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show k.1 / 5 ≤ 4 by omega)
  have hmod_le : ((k.1 % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (show k.1 % 5 ≤ 4 by omega)
  have hdiv_nn : (0 : ℝ) ≤ ((k.1 / 5 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hmod_nn : (0 : ℝ) ≤ ((k.1 % 5 : ℕ) : ℝ) := Nat.cast_nonneg _
  simp only [perthGrid5x5Loc, vec3_zero, vec3_one, vec3_two]
  exact ⟨⟨by norm_num, by norm_num⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

theorem perthGrid5x5Loc_distinct_horiz (i j : Fin 25) (hij : i ≠ j) :
    (perthGrid5x5Loc i 1, perthGrid5x5Loc i 2) ≠
      (perthGrid5x5Loc j 1, perthGrid5x5Loc j 2) := by
  intro heq
  have h1 : perthGrid5x5Loc i 1 = perthGrid5x5Loc j 1 := congrArg Prod.fst heq
  have h2 : perthGrid5x5Loc i 2 = perthGrid5x5Loc j 2 := congrArg Prod.snd heq
  simp only [perthGrid5x5Loc, vec3_one, vec3_two] at h1 h2
  have hd : i.1 / 5 = j.1 / 5 := Nat.cast_injective (by linarith : ((i.1 / 5 : ℕ) : ℝ) = _)
  have hm : i.1 % 5 = j.1 % 5 := Nat.cast_injective (by linarith : ((i.1 % 5 : ℕ) : ℝ) = _)
  exact hij (Fin.ext (by omega))

/-- Restricted `5 × 5` (`25`-sensor) observation library `\mathcal{L}_{5×5}` on `PerthFEMSpace`.
-/
noncomputable def perthGrid5x5 : Fin 25 → StrongDual ℝ PerthFEMSpace :=
  fun k ↦ perthPointSensor (perthGrid5x5Loc k)

theorem perthGrid5x5_posDef : (noiseCov perthSensorCov perthGrid5x5).PosDef :=
  posDef_noiseCov_perthPointSensor perthGrid5x5Loc perthGrid5x5Loc_mem_domain
    perthGrid5x5Loc_distinct_horiz

/-- Concrete 8-point hyperparameter training grid in `perthParamDomain` containing `perthParamRef`.
-/
def perthTrainGrid : Fin 8 → (Fin 3 → ℝ)
  | 0 => perthParamRef
  | 1 => ![0.453, 0.448, 0.360]
  | 2 => ![1.360, 0.448, 0.360]
  | 3 => ![0.453, 1.343, 0.360]
  | 4 => ![1.360, 1.343, 0.360]
  | 5 => ![0.453, 0.448, 1.081]
  | 6 => ![1.360, 0.448, 1.081]
  | 7 => ![1.360, 1.343, 1.081]

theorem perthTrainGrid_mem_domain (i : Fin 8) : perthTrainGrid i ∈ perthParamDomain := by
  fin_cases i
  · exact perthParamRef_mem
  all_goals
    simp only [perthTrainGrid, mem_perthParamDomain_iff, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num

/-- **Greedy sensor selection (`8` out of `25`) on the restricted `5 × 5` Perth Basin library**:
instantiates `Algorithm 4` (`greedyRun`) on `perthGrid5x5` with `perthFEMStateMap` and any
surrogate `surrogateMap`, certifying stepwise observability monotonicity, Löwner posterior
covariance antitonicity, training minimum/mean monotonicity for `k ≥ 4`, uniform E-OED posterior
eigenvalue certification, and `8` vs `40` full-order state solves (`642_restricted.tex`). -/
theorem perthRestricted_greedy8_properties
    (surrogateMap : (Fin 3 → ℝ) → (Fin 5 → ℝ) →L[ℝ] PerthFEMSpace)
    {σSq : ℝ} (hσ : 0 < σSq) :
    (∀ (θ : Fin 3 → ℝ) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (hk₂ : k₂ ≤ 8),
      let st₁ := greedyRun perthSensorCov_symm perthGrid5x5 perthGrid5x5_posDef perthTrainGrid
        perthPriorCov_posDef perthFEMStateMap surrogateMap k₁ (h12.trans (by omega))
      let st₂ := greedyRun perthSensorCov_symm perthGrid5x5 perthGrid5x5_posDef perthTrainGrid
        perthPriorCov_posDef perthFEMStateMap surrogateMap k₂ (by omega)
      paramObsCoef (noiseCov perthSensorCov st₁.sensors) perthPriorCov
          (paramToObsMap st₁.obs perthFEMStateMap θ) ≤
        paramObsCoef (noiseCov perthSensorCov st₂.sensors) perthPriorCov
          (paramToObsMap st₂.obs perthFEMStateMap θ) ∧
      loewnerLE
        (postCov σSq (noiseCov perthSensorCov st₂.sensors) perthPriorCov
          (paramToObsMatrix st₂.obs perthFEMStateMap θ))
        (postCov σSq (noiseCov perthSensorCov st₁.sensors) perthPriorCov
          (paramToObsMatrix st₁.obs perthFEMStateMap θ))) ∧
    (∀ {k₁ k₂ : ℕ} (_ : 4 ≤ k₁) (h12 : k₁ ≤ k₂) (_hk₂ : k₂ + 1 ≤ 8),
      let st₁ := greedyRun perthSensorCov_symm perthGrid5x5 perthGrid5x5_posDef perthTrainGrid
        perthPriorCov_posDef perthFEMStateMap surrogateMap (k₁ + 1)
        ((Nat.succ_le_succ h12).trans (by omega))
      let st₂ := greedyRun perthSensorCov_symm perthGrid5x5 perthGrid5x5_posDef perthTrainGrid
        perthPriorCov_posDef perthFEMStateMap surrogateMap (k₂ + 1) (by omega)
      trainMin (fun i ↦ surrogateParamObsVal (st₁.noiseCov_posDef perthGrid5x5_posDef)
          perthPriorCov_posDef st₁.obs surrogateMap (perthTrainGrid i)) ≤
        trainMin (fun i ↦ surrogateParamObsVal (st₂.noiseCov_posDef perthGrid5x5_posDef)
          perthPriorCov_posDef st₂.obs surrogateMap (perthTrainGrid i)) ∧
      trainMean (fun i ↦ surrogateParamObsVal (st₁.noiseCov_posDef perthGrid5x5_posDef)
          perthPriorCov_posDef st₁.obs surrogateMap (perthTrainGrid i)) ≤
        trainMean (fun i ↦ surrogateParamObsVal (st₂.noiseCov_posDef perthGrid5x5_posDef)
          perthPriorCov_posDef st₂.obs surrogateMap (perthTrainGrid i))) ∧
    (Fintype.card (Fin 8) = 8 ∧
      Fintype.card (Fin 8 × Fin 5) = 40 ∧
      Fintype.card (Fin 8 × Fin 5) - Fintype.card (Fin 8) = 32) := by
  refine ⟨?_, ?_, greedyFullOrderSolve_count 8 4⟩
  · intro θ k₁ k₂ h12 hk₂
    exact ⟨greedy_paramObsCoef_mono perthSensorCov_symm perthGrid5x5 perthGrid5x5_posDef
        perthTrainGrid perthPriorCov_posDef perthFEMStateMap surrogateMap θ h12 (by omega),
      greedy_postCov_anti perthSensorCov_symm perthGrid5x5 perthGrid5x5_posDef
        perthTrainGrid perthPriorCov_posDef perthFEMStateMap surrogateMap hσ θ h12 (by omega)⟩
  · intro k₁ k₂ h4k h12 hk₂
    exact ⟨greedy_trainMin_mono perthSensorCov_symm perthGrid5x5 perthGrid5x5_posDef
        perthTrainGrid perthPriorCov_posDef perthFEMStateMap surrogateMap h4k h12 (by omega),
      greedy_trainMean_mono perthSensorCov_symm perthGrid5x5 perthGrid5x5_posDef
        perthTrainGrid perthPriorCov_posDef perthFEMStateMap surrogateMap h4k h12 (by omega)⟩

end ConcreteSensorSelection

end Papers.arxiv_2301_12019
