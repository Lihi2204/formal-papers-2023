module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dinesh Krishnamoorthy, "An Improved Data
   Augmentation Scheme for Model Predictive Control Policy Approximation", arXiv:2303.05607
   (v2), https://arxiv.org/abs/2303.05607v2, DOI: https://doi.org/10.1109/LCSYS.2023.3282383.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05607.SensitivityDefs
public import PaperLib.NumericalAnalysis.NonlinearEquations.PicardNewton

/-!
# SQP/Newton Corrector Algebra and Predictor–Corrector Data Augmentation Algorithm

Formalization of the SQP/Newton corrector algebra and Algorithm 1 of Section II.C of
`arXiv:2303.05607v2`:

1. **SQP corrector algebra and Newton step equivalence (`Eq:NewtonCorrector`, `key`)**:
   - Identifies the SQP corrector step `newtonCorrectorStep` with a full Newton–Raphson step on
     the compact active KKT map `compactKKTMap` (`newtonCorrectorStep_eq_sub_inv_compactKKTMap`,
     `newtonCorrectorStep_eq_newtonStep`).
   - Establishes equivalence with both the `Δp = 0` SQP linear corrector system
     (`sqp_system_iff_newtonCorrectorStep`) and the combined `Δp ≠ 0` linearized KKT system
     (`predictor_corrector_combined_system_iff`).
2. **Predictor–corrector iteration and Algorithm 1 (`alg:SensitivityTraining2`)**:
   - Defines `predictorCorrectorIter` and proves local quadratic-basin convergence and finite
     termination below the user-specified KKT residual tolerance `ε_tol > 0`
     (`tendsto_predictorCorrectorIter`, `exists_predictorCorrectorIter_mem_localKKTSublevelSet`,
     `exists_predictorCorrectorIter_residual_le`) via
     `NumericalAnalysis.NonlinearEquations.tendsto_newtonIter`.
   - Defines the augmented sample state `augmentSampleState`, sample pair `augmentSample`, and
     full augmented dataset `augmentDataset` (`alg:SensitivityTraining2`).

## Main declarations

- `Papers.arxiv_2303_05607.kktMatrix_mulVec_dual_add_correctorResidual_eq_compactKKTMap`,
  `Papers.arxiv_2303_05607.newtonCorrectorStep_eq_sub_inv_compactKKTMap`,
  `Papers.arxiv_2303_05607.newtonCorrectorStep_eq_self_iff`,
  `Papers.arxiv_2303_05607.newtonCorrectorStep_eq_newtonStep`,
  `Papers.arxiv_2303_05607.sqp_system_iff_newtonCorrectorStep`,
  `Papers.arxiv_2303_05607.predictor_corrector_combined_system_iff`.
- `Papers.arxiv_2303_05607.predictorCorrectorIter`,
  `Papers.arxiv_2303_05607.tendsto_predictorCorrectorIter`,
  `Papers.arxiv_2303_05607.exists_predictorCorrectorIter_mem_localKKTSublevelSet`,
  `Papers.arxiv_2303_05607.exists_predictorCorrectorIter_residual_le`,
  `Papers.arxiv_2303_05607.augmentSampleState`,
  `Papers.arxiv_2303_05607.augmentSample`,
  `Papers.arxiv_2303_05607.augmentDataset`.

## Source correspondence

Anchored to `main_PredCorrDataAug.tex` (`arXiv:2303.05607v2`,
lines 312–430):
- `\label{Eq:NewtonCorrector}`, `\label{key}`:
  `kktMatrix_mulVec_dual_add_correctorResidual_eq_compactKKTMap`,
  `newtonCorrectorStep_eq_sub_inv_compactKKTMap`, `newtonCorrectorStep_eq_self_iff`,
  `newtonCorrectorStep_eq_newtonStep`, `sqp_system_iff_newtonCorrectorStep`,
  `predictor_corrector_combined_system_iff`.
- `\label{alg:SensitivityTraining2}`: `predictorCorrectorIter`,
  `tendsto_predictorCorrectorIter`, `exists_predictorCorrectorIter_mem_localKKTSublevelSet`,
  `exists_predictorCorrectorIter_residual_le`, `augmentSampleState`, `augmentSample`,
  `augmentDataset`.

## Formalization notes

See `Papers/arxiv_2303_05607/README.md` (`## Formalization Notes`) for mathematical notes on
statement conditions in `arXiv:2303.05607v2`.
-/

@[expose] public section

open Filter Matrix Metric Set
open scoped BigOperators Gradient InnerProductSpace NNReal Topology

namespace Papers.arxiv_2303_05607

/-! ### 1. SQP Corrector Algebra and Newton Step Equivalence -/

section SQPCorrectorAlgebra
variable {n_w n_p n_c n_g : ℕ} {A : Finset (Fin n_g)}

private lemma toEuclideanLin_inv_apply_self
    (M : Matrix (ActiveIndex n_w n_c A) (ActiveIndex n_w n_c A) ℝ)
    (hUnit : IsUnit M) (x : ActiveState n_w n_c A) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x := by
  have hinv : M⁻¹ * M = 1 :=
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hUnit)
  refine PiLp.ext fun k ↦ ?_
  change (M⁻¹ *ᵥ (M *ᵥ x.ofLp)) k = x.ofLp k
  rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

private lemma toEuclideanLin_apply_inv_self
    (M : Matrix (ActiveIndex n_w n_c A) (ActiveIndex n_w n_c A) ℝ)
    (hUnit : IsUnit M) (y : ActiveState n_w n_c A) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin y) = y := by
  have hinv : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hUnit)
  refine PiLp.ext fun k ↦ ?_
  change (M *ᵥ (M⁻¹ *ᵥ y.ofLp)) k = y.ofLp k
  rw [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]

/-- Fundamental KKT matrix identity: applying `kktMatrix` to the dual vector `[0; λ; μ_A]` and
adding `correctorResidual` yields `compactKKTMap P A s p`. -/
theorem kktMatrix_mulVec_dual_add_correctorResidual_eq_compactKKTMap
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (s : ActiveState n_w n_c A) (p : EuclideanSpace ℝ (Fin n_p))
    (hObj : DifferentiableAt ℝ (fun x ↦ P.obj x p) (stateW s))
    (hEq : ∀ i, DifferentiableAt ℝ (fun x ↦ P.eqCon i x p) (stateW s))
    (hIneq : ∀ j, DifferentiableAt ℝ (fun x ↦ P.ineqCon j x p) (stateW s)) :
    (kktMatrix P A (stateW s) (stateLam s) (stateMu s) p).toEuclideanLin
        (ofPrimalDual A 0 (stateLam s) (stateMu s)) +
      correctorResidual P A (stateW s) p = compactKKTMap P A s p := by
  refine PiLp.ext fun k ↦ ?_
  rcases k with r | (i | j)
  · simp only [PiLp.add_apply, correctorResidual_apply_w, compactKKTMap_apply_w]
    have hgrad := congr_arg (fun v : EuclideanSpace ℝ (Fin n_w) ↦ v.ofLp r)
      (P.lagrangianGrad_eq_gradient_add (stateW s) (stateLam s) (stateMu s) p hObj hEq hIneq)
    simp only [PiLp.add_apply] at hgrad
    rw [← ParametricNLP.lagrangianGrad_def, hgrad,
      add_assoc ((∇ (fun x ↦ P.obj x p) (stateW s)).ofLp r),
      add_comm ((∇ (fun x ↦ P.obj x p) (stateW s)).ofLp r)]
    congr 1
    change ((kktMatrix P A (stateW s) (stateLam s) (stateMu s) p) *ᵥ
      (ofPrimalDual A 0 (stateLam s) (stateMu s)).ofLp) (Sum.inl r) = _
    rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h0 : ∑ x : Fin n_w, kktMatrix P A (stateW s) (stateLam s) (stateMu s) p
        (Sum.inl r) (Sum.inl x) *
        (ofPrimalDual A 0 (stateLam s) (stateMu s)).ofLp (Sum.inl x) = 0 :=
      Finset.sum_eq_zero (M := ℝ) fun x _ ↦ by
        rw [ofPrimalDual_apply_w, PiLp.zero_apply, mul_zero]
    rw [h0, zero_add]
    congr 1
    · rw [show (∑ i, stateLam s i • ∇ (fun x ↦ P.eqCon i x p) (stateW s)).ofLp r =
          ∑ i, stateLam s i * (∇ (fun x ↦ P.eqCon i x p) (stateW s)).ofLp r by simp]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [kktMatrix_w_eq, ofPrimalDual_apply_eq, coordDerivW_eq_gradient_apply, mul_comm]
    · have hsub : ∑ x : {j : Fin n_g // j ∈ A},
          kktMatrix P A (stateW s) (stateLam s) (stateMu s) p
            (Sum.inl r) (Sum.inr (Sum.inr x)) *
          (ofPrimalDual (n_w := n_w) A 0 (stateLam s) (stateMu s)).ofLp (Sum.inr (Sum.inr x)) =
          ∑ x : {j : Fin n_g // j ∈ A},
            stateMu s x.1 * (∇ (fun y ↦ P.ineqCon x.1 y p) (stateW s)).ofLp r := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [kktMatrix_w_ineq, ofPrimalDual_apply_ineq, coordDerivW_eq_gradient_apply, mul_comm]
      rw [show (∑ j, stateMu s j • ∇ (fun x ↦ P.ineqCon j x p) (stateW s)).ofLp r =
          ∑ j, stateMu s j * (∇ (fun x ↦ P.ineqCon j x p) (stateW s)).ofLp r by simp]
      rw [hsub, Finset.sum_coe_sort A
        (fun j ↦ stateMu s j * (∇ (fun y ↦ P.ineqCon j y p) (stateW s)).ofLp r)]
      refine Finset.sum_subset (Finset.subset_univ A) fun j _ hjA ↦ ?_
      simp [stateMu_notMem s hjA]
  · simp only [PiLp.add_apply, correctorResidual_apply_eq, compactKKTMap_apply_eq]
    have h0 : ((kktMatrix P A (stateW s) (stateLam s) (stateMu s) p) *ᵥ
        (ofPrimalDual A 0 (stateLam s) (stateMu s)).ofLp) (Sum.inr (Sum.inl i)) = 0 := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp [kktMatrix_dual_dual]
    change ((kktMatrix P A (stateW s) (stateLam s) (stateMu s) p) *ᵥ
      (ofPrimalDual A 0 (stateLam s) (stateMu s)).ofLp) (Sum.inr (Sum.inl i)) +
      P.eqCon i (stateW s) p = P.eqCon i (stateW s) p
    rw [h0, zero_add]
  · simp only [PiLp.add_apply, correctorResidual_apply_ineq, compactKKTMap_apply_ineq]
    have h0 : ((kktMatrix P A (stateW s) (stateLam s) (stateMu s) p) *ᵥ
        (ofPrimalDual A 0 (stateLam s) (stateMu s)).ofLp) (Sum.inr (Sum.inr j)) = 0 := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
      simp [kktMatrix_dual_dual]
    change ((kktMatrix P A (stateW s) (stateLam s) (stateMu s) p) *ᵥ
      (ofPrimalDual A 0 (stateLam s) (stateMu s)).ofLp) (Sum.inr (Sum.inr j)) +
      P.ineqCon j.1 (stateW s) p = P.ineqCon j.1 (stateW s) p
    rw [h0, zero_add]

/-- Newton step identity (`Eq:NewtonCorrector`, `key`): when the KKT Jacobian is nonsingular,
`newtonCorrectorStep P A s p = s - M(s, p)⁻¹ φ_A(s, p)`. -/
theorem newtonCorrectorStep_eq_sub_inv_compactKKTMap
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (s : ActiveState n_w n_c A) (p : EuclideanSpace ℝ (Fin n_p))
    (hObj : DifferentiableAt ℝ (fun x ↦ P.obj x p) (stateW s))
    (hEq : ∀ i, DifferentiableAt ℝ (fun x ↦ P.eqCon i x p) (stateW s))
    (hIneq : ∀ j, DifferentiableAt ℝ (fun x ↦ P.ineqCon j x p) (stateW s))
    (hUnit : IsUnit (kktMatrix P A (stateW s) (stateLam s) (stateMu s) p)) :
    newtonCorrectorStep P A s p =
      s - (kktMatrix P A (stateW s) (stateLam s) (stateMu s) p)⁻¹.toEuclideanLin
            (compactKKTMap P A s p) := by
  set M := kktMatrix P A (stateW s) (stateLam s) (stateMu s) p
  have hlin := congr_arg M⁻¹.toEuclideanLin
    (kktMatrix_mulVec_dual_add_correctorResidual_eq_compactKKTMap P A s p hObj hEq hIneq)
  rw [map_add, toEuclideanLin_inv_apply_self M hUnit] at hlin
  rw [newtonCorrectorStep_def, ← hlin, ← sub_sub]
  congr 1
  symm
  rw [sub_eq_iff_eq_add]
  exact activeState_eq_ofPrimalDual_add s

/-- Fixed-point characterization of `newtonCorrectorStep`: when `kktMatrix` is nonsingular,
`newtonCorrectorStep P A s p = s` holds if and only if `compactKKTMap P A s p = 0`. -/
theorem newtonCorrectorStep_eq_self_iff
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (s : ActiveState n_w n_c A) (p : EuclideanSpace ℝ (Fin n_p))
    (hObj : DifferentiableAt ℝ (fun x ↦ P.obj x p) (stateW s))
    (hEq : ∀ i, DifferentiableAt ℝ (fun x ↦ P.eqCon i x p) (stateW s))
    (hIneq : ∀ j, DifferentiableAt ℝ (fun x ↦ P.ineqCon j x p) (stateW s))
    (hUnit : IsUnit (kktMatrix P A (stateW s) (stateLam s) (stateMu s) p)) :
    newtonCorrectorStep P A s p = s ↔ compactKKTMap P A s p = 0 := by
  rw [newtonCorrectorStep_eq_sub_inv_compactKKTMap P A s p hObj hEq hIneq hUnit, sub_eq_self]
  set M := kktMatrix P A (stateW s) (stateLam s) (stateMu s) p
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  simpa [toEuclideanLin_apply_inv_self M hUnit] using congr_arg M.toEuclideanLin h

/-- Bridge to `NumericalAnalysis.NonlinearEquations.newtonStep`: whenever `J s` agrees with the
Euclidean linear map of `kktMatrix` at `s`, `newtonCorrectorStep P A s p` coincides identically
with `newtonStep J (fun x ↦ compactKKTMap P A x p) s`. -/
theorem newtonCorrectorStep_eq_newtonStep
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (J : ActiveState n_w n_c A → ActiveState n_w n_c A ≃L[ℝ] ActiveState n_w n_c A)
    (s : ActiveState n_w n_c A) (p : EuclideanSpace ℝ (Fin n_p))
    (hObj : DifferentiableAt ℝ (fun x ↦ P.obj x p) (stateW s))
    (hEq : ∀ i, DifferentiableAt ℝ (fun x ↦ P.eqCon i x p) (stateW s))
    (hIneq : ∀ j, DifferentiableAt ℝ (fun x ↦ P.ineqCon j x p) (stateW s))
    (hUnit : IsUnit (kktMatrix P A (stateW s) (stateLam s) (stateMu s) p))
    (hJ : (J s).toContinuousLinearMap =
      (kktMatrix P A (stateW s) (stateLam s) (stateMu s) p).toEuclideanLin.toContinuousLinearMap) :
    newtonCorrectorStep P A s p =
      NumericalAnalysis.NonlinearEquations.newtonStep J (fun x ↦ compactKKTMap P A x p) s := by
  set M := kktMatrix P A (stateW s) (stateLam s) (stateMu s) p
  rw [newtonCorrectorStep_eq_sub_inv_compactKKTMap P A s p hObj hEq hIneq hUnit,
    NumericalAnalysis.NonlinearEquations.newtonStep_eq_sub]
  congr 1
  apply (J s).injective
  rw [(J s).apply_symm_apply]
  have hJ_apply := congr_arg
    (fun L : ActiveState n_w n_c A →L[ℝ] ActiveState n_w n_c A ↦
      L (M⁻¹.toEuclideanLin (compactKKTMap P A s p))) hJ
  simpa [toEuclideanLin_apply_inv_self M hUnit] using hJ_apply

/-- Equivalence between the SQP linear corrector system (`Eq:NewtonCorrector`) and the explicit
corrector update (`key`): `M [Δw; Δλ + λ^*; Δμ_A + μ_A^*] + Q = 0` holds if and only if
`s + [Δw; Δλ; Δμ_A] = newtonCorrectorStep P A s p`. -/
theorem sqp_system_iff_newtonCorrectorStep
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (s : ActiveState n_w n_c A) (p : EuclideanSpace ℝ (Fin n_p))
    (hUnit : IsUnit (kktMatrix P A (stateW s) (stateLam s) (stateMu s) p))
    (Δw : EuclideanSpace ℝ (Fin n_w)) (Δlam : Fin n_c → ℝ) (Δmu : Fin n_g → ℝ) :
    (kktMatrix P A (stateW s) (stateLam s) (stateMu s) p).toEuclideanLin
        (ofPrimalDual A Δw (Δlam + stateLam s) (Δmu + stateMu s)) +
      correctorResidual P A (stateW s) p = 0 ↔
      s + ofPrimalDual A Δw Δlam Δmu = newtonCorrectorStep P A s p := by
  set M := kktMatrix P A (stateW s) (stateLam s) (stateMu s) p
  set u := ofPrimalDual A Δw (Δlam + stateLam s) (Δmu + stateMu s)
  have hdecomp : s + ofPrimalDual A Δw Δlam Δmu = ofPrimalDual A (stateW s) 0 0 + u := by
    refine PiLp.ext fun k ↦ ?_
    rcases k with r | (i | j) <;> simp [u, add_comm]
  rw [hdecomp, newtonCorrectorStep_def]
  constructor
  · intro hsqp
    have hinv := congr_arg M⁻¹.toEuclideanLin hsqp
    rw [map_add, map_zero, toEuclideanLin_inv_apply_self M hUnit] at hinv
    have hu : u = -M⁻¹.toEuclideanLin (correctorResidual P A (stateW s) p) :=
      eq_neg_of_add_eq_zero_left hinv
    rw [hu, sub_eq_add_neg]
  · intro hstep
    have hu : u = -M⁻¹.toEuclideanLin (correctorResidual P A (stateW s) p) := by
      rw [sub_eq_add_neg] at hstep
      exact add_left_cancel hstep
    rw [hu, map_neg, toEuclideanLin_apply_inv_self M hUnit, neg_add_cancel]

/-- Combined predictor–corrector linearized KKT system (`Δp ≠ 0`, lines 368–386):
`M [Δw; Δλ + λ^*; Δμ_A + μ_A^*] + Q(w, p) + N Δp = 0` holds if and only if
`[w; λ^*; μ_A^*] + [Δw; Δλ; Δμ_A] = linearPredictor P A w lam mu p Δp - [0; λ^*; μ_A^*] -`
`M⁻¹ Q(w, p)`. -/
theorem predictor_corrector_combined_system_iff
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (w : EuclideanSpace ℝ (Fin n_w)) (lam : Fin n_c → ℝ) (mu : Fin n_g → ℝ)
    (p Δp : EuclideanSpace ℝ (Fin n_p))
    (hUnit : IsUnit (kktMatrix P A w lam mu p))
    (Δw : EuclideanSpace ℝ (Fin n_w)) (Δlam : Fin n_c → ℝ) (Δmu : Fin n_g → ℝ) :
    (kktMatrix P A w lam mu p).toEuclideanLin
        (ofPrimalDual A Δw (Δlam + lam) (Δmu + mu)) +
      correctorResidual P A w p +
      (paramSensitivityMatrix P A w lam mu p).toEuclideanLin Δp = 0 ↔
      ofPrimalDual A w lam mu + ofPrimalDual A Δw Δlam Δmu =
        linearPredictor P A w lam mu p Δp - ofPrimalDual A 0 lam mu -
          (kktMatrix P A w lam mu p)⁻¹.toEuclideanLin (correctorResidual P A w p) := by
  set M := kktMatrix P A w lam mu p
  set N := paramSensitivityMatrix P A w lam mu p
  set u := ofPrimalDual A Δw (Δlam + lam) (Δmu + mu)
  have hlhs : ofPrimalDual A w lam mu + ofPrimalDual A Δw Δlam Δmu =
      ofPrimalDual A w 0 0 + u := by
    refine PiLp.ext fun k ↦ ?_
    rcases k with r | (i | j) <;> simp [u, add_comm]
  have hrhs : linearPredictor P A w lam mu p Δp - ofPrimalDual A 0 lam mu -
      M⁻¹.toEuclideanLin (correctorResidual P A w p) =
      ofPrimalDual A w 0 0 +
        ((sensitivityMatrix P A w lam mu p).toEuclideanLin Δp -
          M⁻¹.toEuclideanLin (correctorResidual P A w p)) := by
    rw [linearPredictor_def]
    refine PiLp.ext fun k ↦ ?_
    rcases k with r | (i | j) <;> simp [sub_eq_add_neg]; ring
  have hsens : (sensitivityMatrix P A w lam mu p).toEuclideanLin Δp =
      -M⁻¹.toEuclideanLin (N.toEuclideanLin Δp) := by
    rw [sensitivityMatrix_def]
    refine PiLp.ext fun k ↦ ?_
    change ((-(M⁻¹ * N)) *ᵥ Δp.ofLp) k = -(M⁻¹ *ᵥ (N *ᵥ Δp.ofLp)) k
    simp [Matrix.neg_mulVec]
  rw [hlhs, hrhs, add_left_cancel_iff, hsens]
  constructor
  · intro hcomb
    have hinv := congr_arg M⁻¹.toEuclideanLin hcomb
    rw [map_add, map_add, map_zero, toEuclideanLin_inv_apply_self M hUnit] at hinv
    have hu : u = -(M⁻¹.toEuclideanLin (correctorResidual P A w p) +
        M⁻¹.toEuclideanLin (N.toEuclideanLin Δp)) :=
      eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hinv)
    rw [hu]
    abel
  · intro hu
    rw [hu, map_sub, map_neg, toEuclideanLin_apply_inv_self M hUnit,
      toEuclideanLin_apply_inv_self M hUnit]
    abel

end SQPCorrectorAlgebra

/-! ### 2. Predictor–Corrector Iteration and Algorithm 1 (`alg:SensitivityTraining2`) -/

section Algorithm1
variable {n_w n_p n_c n_g : ℕ}

/-- `k`-fold SQP/Newton corrector iteration starting from `s₀` at fixed parameter `p`
(lines 10–12 of `alg:SensitivityTraining2`). -/
noncomputable def predictorCorrectorIter (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (p : EuclideanSpace ℝ (Fin n_p))
    (s₀ : ActiveState n_w n_c A) (k : ℕ) : ActiveState n_w n_c A :=
  (fun s ↦ newtonCorrectorStep P A s p)^[k] s₀

theorem predictorCorrectorIter_def (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (p : EuclideanSpace ℝ (Fin n_p))
    (s₀ : ActiveState n_w n_c A) (k : ℕ) :
    predictorCorrectorIter P A p s₀ k = (fun s ↦ newtonCorrectorStep P A s p)^[k] s₀ := rfl

@[simp, grind =]
theorem predictorCorrectorIter_zero (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (p : EuclideanSpace ℝ (Fin n_p))
    (s₀ : ActiveState n_w n_c A) :
    predictorCorrectorIter P A p s₀ 0 = s₀ := rfl

@[simp, grind =]
theorem predictorCorrectorIter_succ (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (p : EuclideanSpace ℝ (Fin n_p))
    (s₀ : ActiveState n_w n_c A) (k : ℕ) :
    predictorCorrectorIter P A p s₀ (k + 1) =
      newtonCorrectorStep P A (predictorCorrectorIter P A p s₀ k) p :=
  Function.iterate_succ_apply' (fun s ↦ newtonCorrectorStep P A s p) k s₀

@[grind =]
theorem predictorCorrectorIter_add (P : ParametricNLP n_w n_p n_c n_g)
    (A : Finset (Fin n_g)) (p : EuclideanSpace ℝ (Fin n_p))
    (s₀ : ActiveState n_w n_c A) (m n : ℕ) :
    predictorCorrectorIter P A p s₀ (m + n) =
      predictorCorrectorIter P A p (predictorCorrectorIter P A p s₀ m) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← Nat.add_assoc, predictorCorrectorIter_succ, ih, predictorCorrectorIter_succ]

private noncomputable def kktJacobianEquiv
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (p : EuclideanSpace ℝ (Fin n_p)) (sStar : ActiveState n_w n_c A) (r : ℝ)
    (hUnit : ∀ y ∈ closedBall sStar r,
      IsUnit (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p))
    (y : ActiveState n_w n_c A) :
    ActiveState n_w n_c A ≃L[ℝ] ActiveState n_w n_c A := by
  classical
  exact if hy : y ∈ closedBall sStar r then
    { toLinearEquiv :=
        { toFun := (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p).toEuclideanLin
          invFun := (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p)⁻¹.toEuclideanLin
          left_inv := toEuclideanLin_inv_apply_self _ (hUnit y hy)
          right_inv := toEuclideanLin_apply_inv_self _ (hUnit y hy)
          map_add' := fun u v ↦ map_add _ u v
          map_smul' := fun c u ↦ map_smul _ c u }
      continuous_toFun := LinearMap.continuous_of_finiteDimensional _
      continuous_invFun := LinearMap.continuous_of_finiteDimensional _ }
  else ContinuousLinearEquiv.refl ℝ (ActiveState n_w n_c A)

private lemma kktJacobianEquiv_coe_of_mem
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (p : EuclideanSpace ℝ (Fin n_p)) (sStar : ActiveState n_w n_c A) (r : ℝ)
    (hUnit : ∀ y ∈ closedBall sStar r,
      IsUnit (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p))
    {y : ActiveState n_w n_c A} (hy : y ∈ closedBall sStar r) :
    (kktJacobianEquiv P A p sStar r hUnit y).toContinuousLinearMap =
      (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p).toEuclideanLin.toContinuousLinearMap :=
  by
    unfold kktJacobianEquiv
    rw [dite_eq_left hy]
    rfl

private lemma kktJacobianEquiv_symm_coe_of_mem
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (p : EuclideanSpace ℝ (Fin n_p)) (sStar : ActiveState n_w n_c A) (r : ℝ)
    (hUnit : ∀ y ∈ closedBall sStar r,
      IsUnit (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p))
    {y : ActiveState n_w n_c A} (hy : y ∈ closedBall sStar r) :
    (kktJacobianEquiv P A p sStar r hUnit y).symm.toContinuousLinearMap =
      (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p)⁻¹.toEuclideanLin.toContinuousLinearMap
    := by
  unfold kktJacobianEquiv
  rw [dite_eq_left hy]
  rfl

private lemma predictorCorrectorIter_basin_spec
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (p : EuclideanSpace ℝ (Fin n_p)) {sStar s₀ : ActiveState n_w n_c A} {r M : ℝ} {L : ℝ≥0}
    (hroot : compactKKTMap P A sStar p = 0)
    (hObj : ∀ y ∈ closedBall sStar r, DifferentiableAt ℝ (fun x ↦ P.obj x p) (stateW y))
    (hEq : ∀ y ∈ closedBall sStar r, ∀ i, DifferentiableAt ℝ (fun x ↦ P.eqCon i x p) (stateW y))
    (hIneq : ∀ y ∈ closedBall sStar r, ∀ j,
      DifferentiableAt ℝ (fun x ↦ P.ineqCon j x p) (stateW y))
    (hUnit : ∀ y ∈ closedBall sStar r,
      IsUnit (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p))
    (hM : ∀ y ∈ closedBall sStar r,
      ‖(kktMatrix P A (stateW y) (stateLam y) (stateMu y)
        p)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ M)
    (hF : ∀ y ∈ closedBall sStar r, HasFDerivAt (fun x ↦ compactKKTMap P A x p)
      (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p).toEuclideanLin.toContinuousLinearMap y)
    (hJ : LipschitzOnWith L
      (fun y ↦
        (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p).toEuclideanLin.toContinuousLinearMap)
      (closedBall sStar r))
    (hs₀ : s₀ ∈ closedBall sStar r) (hq : (M * (L : ℝ) / 2) * ‖s₀ - sStar‖ < 1) :
    Tendsto (predictorCorrectorIter P A p s₀) atTop (𝓝 sStar) ∧
      ∀ k : ℕ, predictorCorrectorIter P A p s₀ k ∈ closedBall sStar r := by
  let J := kktJacobianEquiv P A p sStar r hUnit
  have hF' : ∀ y ∈ closedBall sStar r,
      HasFDerivAt (fun x ↦ compactKKTMap P A x p) (J y).toContinuousLinearMap y := fun y hy ↦ by
    rw [kktJacobianEquiv_coe_of_mem P A p sStar r hUnit hy]
    exact hF y hy
  have hJ' : LipschitzOnWith L (fun y ↦ (J y).toContinuousLinearMap) (closedBall sStar r) := by
    intro x hx y hy
    dsimp only
    rw [kktJacobianEquiv_coe_of_mem P A p sStar r hUnit hx,
      kktJacobianEquiv_coe_of_mem P A p sStar r hUnit hy]
    exact hJ hx hy
  have hM' : ∀ y ∈ closedBall sStar r, ‖(J y).symm.toContinuousLinearMap‖ ≤ M := fun y hy ↦ by
    rw [kktJacobianEquiv_symm_coe_of_mem P A p sStar r hUnit hy]
    exact hM y hy
  have heq_ball : ∀ k : ℕ,
      predictorCorrectorIter P A p s₀ k =
        NumericalAnalysis.NonlinearEquations.newtonIter J (fun x ↦ compactKKTMap P A x p) s₀ k ∧
      predictorCorrectorIter P A p s₀ k ∈ closedBall sStar r := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hs₀⟩
    | succ k ih =>
      have hmem_newt := NumericalAnalysis.NonlinearEquations.newtonIter_mem_closedBall
        hroot hF' hJ' hM' hs₀ hq (k + 1)
      have hstep := newtonCorrectorStep_eq_newtonStep P A J (predictorCorrectorIter P A p s₀ k) p
        (hObj _ ih.2) (hEq _ ih.2) (hIneq _ ih.2) (hUnit _ ih.2)
        (kktJacobianEquiv_coe_of_mem P A p sStar r hUnit ih.2)
      have heq : predictorCorrectorIter P A p s₀ (k + 1) =
          NumericalAnalysis.NonlinearEquations.newtonIter J (fun x ↦ compactKKTMap P A x p) s₀
            (k + 1) := by
        rw [predictorCorrectorIter_succ, hstep, ih.1,
          NumericalAnalysis.NonlinearEquations.newtonIter_succ]
      exact ⟨heq, heq ▸ hmem_newt⟩
  exact ⟨(NumericalAnalysis.NonlinearEquations.tendsto_newtonIter hroot hF' hJ' hM' hs₀ hq).congr
    fun k ↦ (heq_ball k).1.symm, fun k ↦ (heq_ball k).2⟩

/-- Local quadratic-basin convergence `Tendsto (predictorCorrectorIter P A p s₀) atTop (𝓝 sStar)`
deduced from `NumericalAnalysis.NonlinearEquations.tendsto_newtonIter`. -/
theorem tendsto_predictorCorrectorIter
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (p : EuclideanSpace ℝ (Fin n_p)) {sStar s₀ : ActiveState n_w n_c A} {r M : ℝ} {L : ℝ≥0}
    (hroot : compactKKTMap P A sStar p = 0)
    (hObj : ∀ y ∈ closedBall sStar r, DifferentiableAt ℝ (fun x ↦ P.obj x p) (stateW y))
    (hEq : ∀ y ∈ closedBall sStar r, ∀ i, DifferentiableAt ℝ (fun x ↦ P.eqCon i x p) (stateW y))
    (hIneq : ∀ y ∈ closedBall sStar r, ∀ j,
      DifferentiableAt ℝ (fun x ↦ P.ineqCon j x p) (stateW y))
    (hUnit : ∀ y ∈ closedBall sStar r,
      IsUnit (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p))
    (hM : ∀ y ∈ closedBall sStar r,
      ‖(kktMatrix P A (stateW y) (stateLam y) (stateMu y)
        p)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ M)
    (hF : ∀ y ∈ closedBall sStar r, HasFDerivAt (fun x ↦ compactKKTMap P A x p)
      (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p).toEuclideanLin.toContinuousLinearMap y)
    (hJ : LipschitzOnWith L
      (fun y ↦
        (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p).toEuclideanLin.toContinuousLinearMap)
      (closedBall sStar r))
    (hs₀ : s₀ ∈ closedBall sStar r) (hq : (M * (L : ℝ) / 2) * ‖s₀ - sStar‖ < 1) :
    Tendsto (predictorCorrectorIter P A p s₀) atTop (𝓝 sStar) :=
  (predictorCorrectorIter_basin_spec P A p hroot hObj hEq hIneq hUnit hM hF hJ hs₀ hq).1

/-- Finite termination in `localKKTSublevelSet`: for any tolerance `ε_tol > 0`, there exists an
iteration index `k : ℕ` at which `predictorCorrectorIter P A p s₀ k` enters
`localKKTSublevelSet P A p sStar r ε_tol`. -/
theorem exists_predictorCorrectorIter_mem_localKKTSublevelSet
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (p : EuclideanSpace ℝ (Fin n_p)) {sStar s₀ : ActiveState n_w n_c A} {r M : ℝ} {L : ℝ≥0}
    (hroot : compactKKTMap P A sStar p = 0)
    (hObj : ∀ y ∈ closedBall sStar r, DifferentiableAt ℝ (fun x ↦ P.obj x p) (stateW y))
    (hEq : ∀ y ∈ closedBall sStar r, ∀ i, DifferentiableAt ℝ (fun x ↦ P.eqCon i x p) (stateW y))
    (hIneq : ∀ y ∈ closedBall sStar r, ∀ j,
      DifferentiableAt ℝ (fun x ↦ P.ineqCon j x p) (stateW y))
    (hUnit : ∀ y ∈ closedBall sStar r,
      IsUnit (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p))
    (hM : ∀ y ∈ closedBall sStar r,
      ‖(kktMatrix P A (stateW y) (stateLam y) (stateMu y)
        p)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ M)
    (hF : ∀ y ∈ closedBall sStar r, HasFDerivAt (fun x ↦ compactKKTMap P A x p)
      (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p).toEuclideanLin.toContinuousLinearMap y)
    (hJ : LipschitzOnWith L
      (fun y ↦
        (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p).toEuclideanLin.toContinuousLinearMap)
      (closedBall sStar r))
    (hs₀ : s₀ ∈ closedBall sStar r) (hq : (M * (L : ℝ) / 2) * ‖s₀ - sStar‖ < 1)
    {ε_tol : ℝ} (hε : 0 < ε_tol) :
    ∃ k : ℕ, predictorCorrectorIter P A p s₀ k ∈ localKKTSublevelSet P A p sStar r ε_tol := by
  have hr0 : 0 ≤ r := dist_nonneg.trans (mem_closedBall.mp hs₀)
  have hsStar_mem : sStar ∈ closedBall sStar r := mem_closedBall_self hr0
  have hcont : ContinuousAt (fun x ↦ compactKKTMap P A x p) sStar :=
    (hF sStar hsStar_mem).continuousAt
  obtain ⟨ht, hball⟩ :=
    predictorCorrectorIter_basin_spec P A p hroot hObj hEq hIneq hUnit hM hF hJ hs₀ hq
  have ht_res : Tendsto (fun k ↦ compactKKTMap P A (predictorCorrectorIter P A p s₀ k) p)
      atTop (𝓝 0) := by
    rw [← hroot]
    exact hcont.tendsto.comp ht
  obtain ⟨k, hk⟩ := (ht_res.eventually (Metric.closedBall_mem_nhds 0 hε)).exists
  rw [dist_zero_right] at hk
  exact ⟨k, ⟨hball k, hk⟩⟩

/-- Finite termination of the corrector stopping criterion in Algorithm 1: for any `ε_tol > 0`,
there exists `k : ℕ` with `‖compactKKTMap P A (predictorCorrectorIter P A p s₀ k) p‖ ≤ ε_tol`. -/
theorem exists_predictorCorrectorIter_residual_le
    (P : ParametricNLP n_w n_p n_c n_g) (A : Finset (Fin n_g))
    (p : EuclideanSpace ℝ (Fin n_p)) {sStar s₀ : ActiveState n_w n_c A} {r M : ℝ} {L : ℝ≥0}
    (hroot : compactKKTMap P A sStar p = 0)
    (hObj : ∀ y ∈ closedBall sStar r, DifferentiableAt ℝ (fun x ↦ P.obj x p) (stateW y))
    (hEq : ∀ y ∈ closedBall sStar r, ∀ i, DifferentiableAt ℝ (fun x ↦ P.eqCon i x p) (stateW y))
    (hIneq : ∀ y ∈ closedBall sStar r, ∀ j,
      DifferentiableAt ℝ (fun x ↦ P.ineqCon j x p) (stateW y))
    (hUnit : ∀ y ∈ closedBall sStar r,
      IsUnit (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p))
    (hM : ∀ y ∈ closedBall sStar r,
      ‖(kktMatrix P A (stateW y) (stateLam y) (stateMu y)
        p)⁻¹.toEuclideanLin.toContinuousLinearMap‖ ≤ M)
    (hF : ∀ y ∈ closedBall sStar r, HasFDerivAt (fun x ↦ compactKKTMap P A x p)
      (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p).toEuclideanLin.toContinuousLinearMap y)
    (hJ : LipschitzOnWith L
      (fun y ↦
        (kktMatrix P A (stateW y) (stateLam y) (stateMu y) p).toEuclideanLin.toContinuousLinearMap)
      (closedBall sStar r))
    (hs₀ : s₀ ∈ closedBall sStar r) (hq : (M * (L : ℝ) / 2) * ‖s₀ - sStar‖ < 1)
    {ε_tol : ℝ} (hε : 0 < ε_tol) :
    ∃ k : ℕ, ‖compactKKTMap P A (predictorCorrectorIter P A p s₀ k) p‖ ≤ ε_tol := by
  obtain ⟨k, hk⟩ := exists_predictorCorrectorIter_mem_localKKTSublevelSet
    P A p hroot hObj hEq hIneq hUnit hM hF hJ hs₀ hq hε
  exact ⟨k, hk.2⟩

/-- Predictor–corrector primal-dual state `ŝ(p_i + Δp_j)` generated by `k` corrector steps
initialized from `linearPredictor P A_i w_i lam_i mu_i p_i Δp_j` (`alg:SensitivityTraining2`). -/
noncomputable def augmentSampleState (P : ParametricNLP n_w n_p n_c n_g)
    (A_i : Finset (Fin n_g)) (w_i : EuclideanSpace ℝ (Fin n_w))
    (lam_i : Fin n_c → ℝ) (mu_i : Fin n_g → ℝ)
    (p_i Δp_j : EuclideanSpace ℝ (Fin n_p)) (k : ℕ) : ActiveState n_w n_c A_i :=
  predictorCorrectorIter P A_i (p_i + Δp_j) (linearPredictor P A_i w_i lam_i mu_i p_i Δp_j) k

theorem augmentSampleState_def (P : ParametricNLP n_w n_p n_c n_g)
    (A_i : Finset (Fin n_g)) (w_i : EuclideanSpace ℝ (Fin n_w))
    (lam_i : Fin n_c → ℝ) (mu_i : Fin n_g → ℝ)
    (p_i Δp_j : EuclideanSpace ℝ (Fin n_p)) (k : ℕ) :
    augmentSampleState P A_i w_i lam_i mu_i p_i Δp_j k =
      predictorCorrectorIter P A_i (p_i + Δp_j)
        (linearPredictor P A_i w_i lam_i mu_i p_i Δp_j) k := rfl

/-- Single augmented training pair `(p_i + Δp_j, û_j^*)` produced by `alg:SensitivityTraining2`. -/
noncomputable def augmentSample {n_u n_theta : ℕ}
    (π : ParametricPolicy n_w n_p n_u n_theta) (P : ParametricNLP n_w n_p n_c n_g)
    (A_i : Finset (Fin n_g)) (w_i : EuclideanSpace ℝ (Fin n_w))
    (lam_i : Fin n_c → ℝ) (mu_i : Fin n_g → ℝ)
    (p_i Δp_j : EuclideanSpace ℝ (Fin n_p)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n_p) × EuclideanSpace ℝ (Fin n_u) :=
  (p_i + Δp_j, π.extractActiveAction (augmentSampleState P A_i w_i lam_i mu_i p_i Δp_j k))

theorem augmentSample_def {n_u n_theta : ℕ}
    (π : ParametricPolicy n_w n_p n_u n_theta) (P : ParametricNLP n_w n_p n_c n_g)
    (A_i : Finset (Fin n_g)) (w_i : EuclideanSpace ℝ (Fin n_w))
    (lam_i : Fin n_c → ℝ) (mu_i : Fin n_g → ℝ)
    (p_i Δp_j : EuclideanSpace ℝ (Fin n_p)) (k : ℕ) :
    augmentSample π P A_i w_i lam_i mu_i p_i Δp_j k =
      (p_i + Δp_j,
        π.extractActiveAction (augmentSampleState P A_i w_i lam_i mu_i p_i Δp_j k)) := rfl

@[simp, grind =]
theorem augmentSample_fst {n_u n_theta : ℕ}
    (π : ParametricPolicy n_w n_p n_u n_theta) (P : ParametricNLP n_w n_p n_c n_g)
    (A_i : Finset (Fin n_g)) (w_i : EuclideanSpace ℝ (Fin n_w))
    (lam_i : Fin n_c → ℝ) (mu_i : Fin n_g → ℝ)
    (p_i Δp_j : EuclideanSpace ℝ (Fin n_p)) (k : ℕ) :
    (augmentSample π P A_i w_i lam_i mu_i p_i Δp_j k).1 = p_i + Δp_j := rfl

@[simp, grind =]
theorem augmentSample_snd {n_u n_theta : ℕ}
    (π : ParametricPolicy n_w n_p n_u n_theta) (P : ParametricNLP n_w n_p n_c n_g)
    (A_i : Finset (Fin n_g)) (w_i : EuclideanSpace ℝ (Fin n_w))
    (lam_i : Fin n_c → ℝ) (mu_i : Fin n_g → ℝ)
    (p_i Δp_j : EuclideanSpace ℝ (Fin n_p)) (k : ℕ) :
    (augmentSample π P A_i w_i lam_i mu_i p_i Δp_j k).2 =
      π.extractActiveAction (augmentSampleState P A_i w_i lam_i mu_i p_i Δp_j k) := rfl

/-- Full augmented dataset `D` of size `N_s + N_s * m` combining `N_s` exact base samples
`(p_i, u_i^*)` and `M = N_s * m` predictor–corrector samples (`alg:SensitivityTraining2`). -/
noncomputable def augmentDataset {n_u n_theta N_s m : ℕ}
    (π : ParametricPolicy n_w n_p n_u n_theta) (P : ParametricNLP n_w n_p n_c n_g)
    (A : Fin N_s → Finset (Fin n_g))
    (p : Fin N_s → EuclideanSpace ℝ (Fin n_p))
    (w : Fin N_s → EuclideanSpace ℝ (Fin n_w))
    (lam : Fin N_s → (Fin n_c → ℝ))
    (mu : Fin N_s → (Fin n_g → ℝ))
    (Δp : Fin N_s → Fin m → EuclideanSpace ℝ (Fin n_p))
    (kIter : Fin N_s → Fin m → ℕ) :
    Fin N_s ⊕ (Fin N_s × Fin m) →
      EuclideanSpace ℝ (Fin n_p) × EuclideanSpace ℝ (Fin n_u)
  | Sum.inl i => (p i, π.extractAction (w i))
  | Sum.inr (i, j) => augmentSample π P (A i) (w i) (lam i) (mu i) (p i) (Δp i j) (kIter i j)

@[simp, grind =]
theorem augmentDataset_inl {n_u n_theta N_s m : ℕ}
    (π : ParametricPolicy n_w n_p n_u n_theta) (P : ParametricNLP n_w n_p n_c n_g)
    (A : Fin N_s → Finset (Fin n_g))
    (p : Fin N_s → EuclideanSpace ℝ (Fin n_p))
    (w : Fin N_s → EuclideanSpace ℝ (Fin n_w))
    (lam : Fin N_s → (Fin n_c → ℝ))
    (mu : Fin N_s → (Fin n_g → ℝ))
    (Δp : Fin N_s → Fin m → EuclideanSpace ℝ (Fin n_p))
    (kIter : Fin N_s → Fin m → ℕ) (i : Fin N_s) :
    augmentDataset π P A p w lam mu Δp kIter (Sum.inl i) = (p i, π.extractAction (w i)) := rfl

@[simp, grind =]
theorem augmentDataset_inr {n_u n_theta N_s m : ℕ}
    (π : ParametricPolicy n_w n_p n_u n_theta) (P : ParametricNLP n_w n_p n_c n_g)
    (A : Fin N_s → Finset (Fin n_g))
    (p : Fin N_s → EuclideanSpace ℝ (Fin n_p))
    (w : Fin N_s → EuclideanSpace ℝ (Fin n_w))
    (lam : Fin N_s → (Fin n_c → ℝ))
    (mu : Fin N_s → (Fin n_g → ℝ))
    (Δp : Fin N_s → Fin m → EuclideanSpace ℝ (Fin n_p))
    (kIter : Fin N_s → Fin m → ℕ) (i : Fin N_s) (j : Fin m) :
    augmentDataset π P A p w lam mu Δp kIter (Sum.inr (i, j)) =
      augmentSample π P (A i) (w i) (lam i) (mu i) (p i) (Δp i j) (kIter i j) := rfl

end Algorithm1

end Papers.arxiv_2303_05607
