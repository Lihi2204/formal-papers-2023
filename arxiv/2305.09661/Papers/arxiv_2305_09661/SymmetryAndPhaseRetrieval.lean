module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Talkington, Santiago Grijalva,
   "Phase Retrieval via Model-Free Power Flow Jacobian Recovery", arXiv:2305.09661 (v1),
   https://arxiv.org/abs/2305.09661. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2305_09661.PowerFlow

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Multivariable Power Flow Linearization, Phaseless Jacobian Symmetry, and Phase Retrieval

This module formalizes multivariable Fréchet linearization of the polar AC power flow equations,
topology- and angle-free symmetries of the power flow Jacobian, Newton-Raphson iteration
equivalence on a two-bus test circuit, unit-circle phase retrieval and four-quadrant `atan2`
recovery, and complex current injection recovery (`arXiv:2305.09661v1`), verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2305_09661.powerInjectionVec`, `Papers.arxiv_2305_09661.powerFlowMismatch`,
  `Papers.arxiv_2305_09661.powerFlowJacobianCLM`,
  `Papers.arxiv_2305_09661.hasFDerivAt_activePower`,
  `Papers.arxiv_2305_09661.hasFDerivAt_reactivePower`,
  `Papers.arxiv_2305_09661.hasFDerivAt_powerInjectionVec`,
  `Papers.arxiv_2305_09661.powerInjectionVec_firstOrder_isLittleO`
- `Papers.arxiv_2305_09661.dpdth_eq_phaseless`, `Papers.arxiv_2305_09661.dqdth_eq_phaseless`,
  `Papers.arxiv_2305_09661.phaselessDpdth`, `Papers.arxiv_2305_09661.phaselessDqdth`,
  `Papers.arxiv_2305_09661.phaselessDpdth_eq_dpdth`,
  `Papers.arxiv_2305_09661.phaselessDqdth_eq_dqdth`,
  `Papers.arxiv_2305_09661.phaselessJacobian`,
  `Papers.arxiv_2305_09661.phaselessJacobian_eq_powerFlowJacobian`
- `Papers.arxiv_2305_09661.nrStepStandard`, `Papers.arxiv_2305_09661.nrStepPhaseless`,
  `Papers.arxiv_2305_09661.nrSeqStandard`, `Papers.arxiv_2305_09661.nrSeqPhaseless`,
  `Papers.arxiv_2305_09661.nrStepPhaseless_eq_nrStepStandard`,
  `Papers.arxiv_2305_09661.nrSeqPhaseless_eq_nrSeqStandard`,
  `Papers.arxiv_2305_09661.twoBus_nrStep_one`
- `Papers.arxiv_2305_09661.unitPhaseVec`, `Papers.arxiv_2305_09661.paperAtan2`,
  `Papers.arxiv_2305_09661.paperAtan2_eq_arg`,
  `Papers.arxiv_2305_09661.paperAtan2_unitPhaseVec`,
  `Papers.arxiv_2305_09661.nrPhaseRetrievalObj`,
  `Papers.arxiv_2305_09661.deltaThetaFromActive`,
  `Papers.arxiv_2305_09661.deltaThetaFromReactive`,
  `Papers.arxiv_2305_09661.eq_deltaThetaFromActive_of_mulVec_eq`,
  `Papers.arxiv_2305_09661.eq_deltaThetaFromReactive_of_mulVec_eq`,
  `Papers.arxiv_2305_09661.deltaThetaFromActive_eq_deltaThetaFromReactive_of_linearized`
- `Papers.arxiv_2305_09661.currentPhasor`, `Papers.arxiv_2305_09661.recoveredCurrent`,
  `Papers.arxiv_2305_09661.recoveredCurrent_eq_currentPhasor`,
  `Papers.arxiv_2305_09661.phaseRetrieval_nonvacuity_threeBus`

## Source correspondence

- `main_arxiv.tex` (`arXiv:2305.09661v1`):
  - Section 2.3 (`\eqref{eq:power_balance}`, `\eqref{eq:nr_pf_definition}`,
    `\eqref{eq:first-order-linearization}`): `powerInjectionVec`, `powerFlowMismatch`,
    `hasFDerivAt_activePower`, `hasFDerivAt_reactivePower`, `hasFDerivAt_powerInjectionVec`,
    `powerInjectionVec_firstOrder_isLittleO`.
  - Section 3.1 (`\label{lemma:phaseless-symmetry}`, `\eqref{eq:thm1_expressions}`, repaired
    `\eqref{eq:augmented-phase-sensitivities}`,
    `figs/circuit.tex`, Appendix C.2 `\label{apdx:phaseless-nrpf-iter}`): `dpdth_eq_phaseless`,
    `dqdth_eq_phaseless`, `phaselessDpdth`, `phaselessDqdth`, `phaselessJacobian`,
    `nrStepStandard`, `nrStepPhaseless`, `nrSeqStandard`, `nrSeqPhaseless`, `twoBusG`, `twoBusB`,
    `twoBus_nrStep_one`.
  - Section 3.2 (Footnote 1, `\eqref{eq:generic-nr-phase-recovery}`,
    `\eqref{eq:nr-phret-program-with-symmetry-constraints}`,
    `\eqref{eq:delta-theta-recovery-expression}`,
    `\eqref{eq:delta-theta-reactive-recovery-expression}`): `unitPhaseVec`, `paperAtan2`,
    `paperAtan2_eq_arg`, `paperAtan2_unitPhaseVec`, `nrPhaseRetrievalObj`,
    `deltaThetaFromActive`, `deltaThetaFromReactive`, `eq_deltaThetaFromActive_of_mulVec_eq`,
    `eq_deltaThetaFromReactive_of_mulVec_eq`,
    `deltaThetaFromActive_eq_deltaThetaFromReactive_of_linearized`.
  - Section 3.2.3: `currentPhasor`,
    `complexPower_eq_voltagePhasor_mul_star_currentPhasor`, `recoveredCurrent`,
    `recoveredCurrent_eq_currentPhasor`.

## Formalization Notes

- Erratum 1 (`\eqref{eq:augmented-phase-sensitivities}`, `main_arxiv.tex:439-440`): the paper
  writes `\diag(\vv) \DQDV - 2 \diag(\vq)` and `-\diag(\vv) \DPDV + 2 \diag(\vp)` with left
  multiplication by `\diag(\vv)`, which places factor `v_i` rather than `v_k` on off-diagonal
  entry `(i, k)`. Consistent with Lemma 1 (`\eqref{eq:thm1_expressions}`), `phaselessDpdth` and
  `phaselessDqdth` use right multiplication by `Matrix.diagonal v`: `dqdvMat * Matrix.diagonal v -
  2 • Matrix.diagonal q` and `-(dpdvMat * Matrix.diagonal v) + 2 • Matrix.diagonal p`.
- Footnote 1 (`main_arxiv.tex:475`): `paperAtan2 y x` is guarded at `(0, 0)` since the paper
  leaves `atan2(0, 0)` undefined while `Complex.arg 0 = 0`.
- Equation `\eqref{eq:generic-nr-phase-recovery}` (`main_arxiv.tex:491`): the modulus constraint
  `|diag(Δv) *ᵥ u(Δθ)| = Δv` is dropped in `\eqref{eq:nr-phret-program-with-symmetry-constraints}`,
  which `nrPhaseRetrievalObj` formalizes directly without assuming `0 ≤ Δv`.
-/

public section

namespace Papers.arxiv_2305_09661

open scoped Matrix

/-! ### Power balance vectorization and multivariable Fréchet linearization -/

/-- Stacked power injection vector `[p(θ, v); q(θ, v)] : ι ⊕ ι → ℝ` for state `x = (θ, v)`. -/
noncomputable def powerInjectionVec {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℝ) (x : (ι → ℝ) × (ι → ℝ)) : ι ⊕ ι → ℝ :=
  Sum.elim (activePower G B x.1 x.2) (reactivePower G B x.1 x.2)

/-- Definitional expansion of `powerInjectionVec`. -/
theorem powerInjectionVec_def {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℝ) (x : (ι → ℝ) × (ι → ℝ)) :
    powerInjectionVec G B x = Sum.elim (activePower G B x.1 x.2) (reactivePower G B x.1 x.2) := by
  rfl

/-- Active-power component of `powerInjectionVec`. -/
@[simp] theorem powerInjectionVec_apply_inl {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℝ) (x : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    powerInjectionVec G B x (Sum.inl i) = activePower G B x.1 x.2 i := by
  rfl

/-- Reactive-power component of `powerInjectionVec`. -/
@[simp] theorem powerInjectionVec_apply_inr {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℝ) (x : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    powerInjectionVec G B x (Sum.inr i) = reactivePower G B x.1 x.2 i := by
  rfl

/-- Power flow mismatch `g(θ, v) - [(pG - pD), (qG - qD)]` relative to specified generation and
demand profiles. -/
noncomputable def powerFlowMismatch {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℝ) (pG pD qG qD : ι → ℝ) (x : (ι → ℝ) × (ι → ℝ)) : ι ⊕ ι → ℝ :=
  powerInjectionVec G B x - Sum.elim (pG - pD) (qG - qD)

/-- Definitional expansion of `powerFlowMismatch`. -/
theorem powerFlowMismatch_def {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℝ) (pG pD qG qD : ι → ℝ) (x : (ι → ℝ) × (ι → ℝ)) :
    powerFlowMismatch G B pG pD qG qD x =
      powerInjectionVec G B x - Sum.elim (pG - pD) (qG - qD) := by
  rfl

/-- Active-power component of `powerFlowMismatch`. -/
@[simp] theorem powerFlowMismatch_apply_inl {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℝ) (pG pD qG qD : ι → ℝ) (x : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    powerFlowMismatch G B pG pD qG qD x (Sum.inl i) =
      activePower G B x.1 x.2 i - (pG i - pD i) := by
  rfl

/-- Reactive-power component of `powerFlowMismatch`. -/
@[simp] theorem powerFlowMismatch_apply_inr {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℝ) (pG pD qG qD : ι → ℝ) (x : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    powerFlowMismatch G B pG pD qG qD x (Sum.inr i) =
      reactivePower G B x.1 x.2 i - (qG i - qD i) := by
  rfl

/-- Zero power flow mismatch is equivalent to active and reactive power balance at every bus. -/
theorem powerFlowMismatch_eq_zero_iff {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℝ) (pG pD qG qD : ι → ℝ) (x : (ι → ℝ) × (ι → ℝ)) :
    powerFlowMismatch G B pG pD qG qD x = 0 ↔
      (∀ i, activePower G B x.1 x.2 i = pG i - pD i) ∧
        (∀ i, reactivePower G B x.1 x.2 i = qG i - qD i) := by
  constructor
  · intro h
    exact ⟨fun i ↦ sub_eq_zero.mp (congrFun h (Sum.inl i)),
      fun i ↦ sub_eq_zero.mp (congrFun h (Sum.inr i))⟩
  · rintro ⟨hp, hq⟩
    ext s; cases s <;> simp [*]

/-- Linear equivalence `((ι → ℝ) × (ι → ℝ)) ≃ₗ[ℝ] (ι ⊕ ι → ℝ)` via `Sum.elim`. -/
def sumElimLinearEquiv (ι : Type*) : ((ι → ℝ) × (ι → ℝ)) ≃ₗ[ℝ] (ι ⊕ ι → ℝ) where
  toFun p := Sum.elim p.1 p.2
  invFun w := (w ∘ Sum.inl, w ∘ Sum.inr)
  left_inv p := by ext <;> rfl
  right_inv w := by ext s; cases s <;> rfl
  map_add' p q := by ext s; cases s <;> rfl
  map_smul' c p := by ext s; cases s <;> rfl

/-- Evaluation of `sumElimLinearEquiv`. -/
@[simp] theorem sumElimLinearEquiv_apply {ι : Type*} (p : (ι → ℝ) × (ι → ℝ)) :
    sumElimLinearEquiv ι p = Sum.elim p.1 p.2 := by
  rfl

/-- Inverse evaluation of `sumElimLinearEquiv`. -/
@[simp] theorem sumElimLinearEquiv_symm_apply {ι : Type*} (w : ι ⊕ ι → ℝ) :
    (sumElimLinearEquiv ι).symm w = (w ∘ Sum.inl, w ∘ Sum.inr) := by
  rfl

/-- Equivalence between `↥(Finset.univ : Finset ι) ⊕ ↥(Finset.univ : Finset ι)` and `ι ⊕ ι`. -/
def univSumEquiv (ι : Type*) [Fintype ι] :
    ↥(Finset.univ : Finset ι) ⊕ ↥(Finset.univ : Finset ι) ≃ ι ⊕ ι :=
  Equiv.sumCongr
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Left-summand evaluation of `univSumEquiv`. -/
@[simp] theorem univSumEquiv_apply_inl {ι : Type*} [Fintype ι] (i : ↥(Finset.univ : Finset ι)) :
    univSumEquiv ι (Sum.inl i) = Sum.inl i.1 := by
  rfl

/-- Right-summand evaluation of `univSumEquiv`. -/
@[simp] theorem univSumEquiv_apply_inr {ι : Type*} [Fintype ι] (i : ↥(Finset.univ : Finset ι)) :
    univSumEquiv ι (Sum.inr i) = Sum.inr i.1 := by
  rfl

/-- Inverse left-summand evaluation of `univSumEquiv`. -/
@[simp] theorem univSumEquiv_symm_apply_inl {ι : Type*} [Fintype ι] (i : ι) :
    (univSumEquiv ι).symm (Sum.inl i) = Sum.inl ⟨i, Finset.mem_univ i⟩ := by
  rfl

/-- Inverse right-summand evaluation of `univSumEquiv`. -/
@[simp] theorem univSumEquiv_symm_apply_inr {ι : Type*} [Fintype ι] (i : ι) :
    (univSumEquiv ι).symm (Sum.inr i) = Sum.inr ⟨i, Finset.mem_univ i⟩ := by
  rfl

/-- Continuous linear map `((ι → ℝ) × (ι → ℝ)) →L[ℝ] (ι ⊕ ι → ℝ)` given by
`Matrix.mulVecLin (powerFlowJacobian G B θ v Finset.univ)` composed with `sumElimLinearEquiv`. -/
noncomputable def powerFlowJacobianCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) : ((ι → ℝ) × (ι → ℝ)) →L[ℝ] (ι ⊕ ι → ℝ) :=
  ((LinearEquiv.funCongrLeft ℝ ℝ (univSumEquiv ι).symm).toLinearMap.comp
    ((Matrix.mulVecLin (powerFlowJacobian G B θ v Finset.univ)).comp
      ((LinearEquiv.funCongrLeft ℝ ℝ (univSumEquiv ι)).toLinearMap.comp
        (sumElimLinearEquiv ι).toLinearMap))).toContinuousLinearMap

/-- Definitional expansion of `powerFlowJacobianCLM`. -/
theorem powerFlowJacobianCLM_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) :
    powerFlowJacobianCLM G B θ v =
      ((LinearEquiv.funCongrLeft ℝ ℝ (univSumEquiv ι).symm).toLinearMap.comp
        ((Matrix.mulVecLin (powerFlowJacobian G B θ v Finset.univ)).comp
          ((LinearEquiv.funCongrLeft ℝ ℝ (univSumEquiv ι)).toLinearMap.comp
            (sumElimLinearEquiv ι).toLinearMap))).toContinuousLinearMap := by
  rfl

/-- Active-power coordinate evaluation of `powerFlowJacobianCLM`. -/
@[simp] theorem powerFlowJacobianCLM_apply_inl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (dx : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    powerFlowJacobianCLM G B θ v dx (Sum.inl i) =
      ∑ k : ι, dpdth G B θ v i k * dx.1 k + ∑ k : ι, dpdv G B θ v i k * dx.2 k := by
  simp only [powerFlowJacobianCLM_def, LinearMap.coe_toContinuousLinearMap',
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Matrix.mulVecLin_apply, sumElimLinearEquiv_apply,
    univSumEquiv_symm_apply_inl, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  let e : ↥(Finset.univ : Finset ι) ≃ ι :=
    ⟨Subtype.val, fun j ↦ ⟨j, Finset.mem_univ j⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  congr 1
  · refine Fintype.sum_equiv (M := ℝ) e _ _ fun j ↦ ?_
    simp [e, powerFlowJacobian_apply₁₁]
  · refine Fintype.sum_equiv (M := ℝ) e _ _ fun j ↦ ?_
    simp [e, powerFlowJacobian_apply₁₂]

/-- Reactive-power coordinate evaluation of `powerFlowJacobianCLM`. -/
@[simp] theorem powerFlowJacobianCLM_apply_inr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (dx : (ι → ℝ) × (ι → ℝ)) (i : ι) :
    powerFlowJacobianCLM G B θ v dx (Sum.inr i) =
      ∑ k : ι, dqdth G B θ v i k * dx.1 k + ∑ k : ι, dqdv G B θ v i k * dx.2 k := by
  simp only [powerFlowJacobianCLM_def, LinearMap.coe_toContinuousLinearMap',
    LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.funCongrLeft_apply,
    LinearMap.funLeft_apply, Matrix.mulVecLin_apply, sumElimLinearEquiv_apply,
    univSumEquiv_symm_apply_inr, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  let e : ↥(Finset.univ : Finset ι) ≃ ι :=
    ⟨Subtype.val, fun j ↦ ⟨j, Finset.mem_univ j⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  congr 1
  · refine Fintype.sum_equiv (M := ℝ) e _ _ fun j ↦ ?_
    simp [e, powerFlowJacobian_apply₂₁]
  · refine Fintype.sum_equiv (M := ℝ) e _ _ fun j ↦ ?_
    simp [e, powerFlowJacobian_apply₂₂]

/-- Reindexed matrix-vector product form of `powerFlowJacobianCLM`. -/
theorem powerFlowJacobianCLM_eq_reindex_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (dx : (ι → ℝ) × (ι → ℝ)) :
    powerFlowJacobianCLM G B θ v dx =
      (powerFlowJacobian G B θ v Finset.univ).reindex (univSumEquiv ι) (univSumEquiv ι) *ᵥ
        sumElimLinearEquiv ι dx := by
  ext s
  rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  cases s with
  | inl i => simp [Matrix.reindex_apply, powerFlowJacobian_apply₁₁, powerFlowJacobian_apply₁₂]
  | inr i => simp [Matrix.reindex_apply, powerFlowJacobian_apply₂₁, powerFlowJacobian_apply₂₂]

private noncomputable def angleProjCLM {ι : Type*} (k : ι) :
    ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ))

private noncomputable def magProjCLM {ι : Type*} (k : ι) :
    ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj k).comp (ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ))

private lemma hasFDerivAt_angleProj {ι : Type*} (k : ι) (x : (ι → ℝ) × (ι → ℝ)) :
    HasFDerivAt (fun z : (ι → ℝ) × (ι → ℝ) ↦ z.1 k) (angleProjCLM k) x :=
  (angleProjCLM k).hasFDerivAt

private lemma hasFDerivAt_magProj {ι : Type*} (k : ι) (x : (ι → ℝ) × (ι → ℝ)) :
    HasFDerivAt (fun z : (ι → ℝ) × (ι → ℝ) ↦ z.2 k) (magProjCLM k) x :=
  (magProjCLM k).hasFDerivAt

private lemma hasFDerivAt_powerKernelSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι → ℝ) (θ v : ι → ℝ) (i : ι) (L : ((ι → ℝ) × (ι → ℝ)) →L[ℝ] ℝ)
    (hL : ∀ dtheta dv,
      L (dtheta, dv) =
        ∑ k : ι, (if i = k then
            v i * ∑ j ∈ Finset.univ.erase i,
              v j * (b j * Real.cos (θ i - θ j) - a j * Real.sin (θ i - θ j))
          else
            v i * v k * (a k * Real.sin (θ i - θ k) - b k * Real.cos (θ i - θ k))) * dtheta k +
        ∑ k : ι, (if i = k then
            2 * v i * a i + ∑ j ∈ Finset.univ.erase i,
              v j * (a j * Real.cos (θ i - θ j) + b j * Real.sin (θ i - θ j))
          else
            v i * (a k * Real.cos (θ i - θ k) + b k * Real.sin (θ i - θ k))) * dv k) :
    HasFDerivAt
      (fun x : (ι → ℝ) × (ι → ℝ) ↦
        x.2 i * ∑ k : ι, x.2 k * (a k * Real.cos (x.1 i - x.1 k) + b k * Real.sin (x.1 i - x.1 k)))
      L (θ, v) := by
  have hterm : ∀ k : ι,
      HasFDerivAt
        (fun x : (ι → ℝ) × (ι → ℝ) ↦
          x.2 k * (a k * Real.cos (x.1 i - x.1 k) + b k * Real.sin (x.1 i - x.1 k)))
        ((a k * Real.cos (θ i - θ k) + b k * Real.sin (θ i - θ k)) • magProjCLM k +
          v k • ((b k * Real.cos (θ i - θ k) - a k * Real.sin (θ i - θ k)) •
            (angleProjCLM i - angleProjCLM k)))
        (θ, v) := by
    intro k
    have hdiff : HasFDerivAt (fun x : (ι → ℝ) × (ι → ℝ) ↦ x.1 i - x.1 k)
        (angleProjCLM i - angleProjCLM k) (θ, v) :=
      (hasFDerivAt_angleProj i (θ, v)).fun_sub (hasFDerivAt_angleProj k (θ, v))
    have hcos := (Real.hasDerivAt_cos (θ i - θ k)).comp_hasFDerivAt (θ, v) hdiff
    have hsin := (Real.hasDerivAt_sin (θ i - θ k)).comp_hasFDerivAt (θ, v) hdiff
    have htrig : HasFDerivAt
        (fun x : (ι → ℝ) × (ι → ℝ) ↦
          a k * Real.cos (x.1 i - x.1 k) + b k * Real.sin (x.1 i - x.1 k))
        ((b k * Real.cos (θ i - θ k) - a k * Real.sin (θ i - θ k)) •
          (angleProjCLM i - angleProjCLM k))
        (θ, v) := by
      refine ((hcos.const_mul (a k)).fun_add (hsin.const_mul (b k))).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun dx ↦ ?_
      simp [smul_eq_mul]; ring
    refine ((hasFDerivAt_magProj k (θ, v)).fun_mul htrig).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun dx ↦ ?_
    simp [smul_eq_mul]; ring
  have hprod := (hasFDerivAt_magProj i (θ, v)).fun_mul
    (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k)
  refine hprod.congr_fderiv (ContinuousLinearMap.ext fun ⟨dtheta, dv⟩ ↦ ?_)
  rw [hL dtheta dv]
  simp only [add_apply, smul_apply, sum_apply, sub_apply, smul_eq_mul]
  change v i * ∑ k : ι,
        ((a k * Real.cos (θ i - θ k) + b k * Real.sin (θ i - θ k)) * dv k +
          v k * ((b k * Real.cos (θ i - θ k) - a k * Real.sin (θ i - θ k)) *
            (dtheta i - dtheta k))) +
      (∑ k : ι, v k * (a k * Real.cos (θ i - θ k) + b k * Real.sin (θ i - θ k))) * dv i = _
  rw [add_comm, mul_comm _ (dv i), Finset.sum_add_distrib, mul_add]
  have hth :
      v i * ∑ k : ι, v k * ((b k * Real.cos (θ i - θ k) - a k * Real.sin (θ i - θ k)) *
          (dtheta i - dtheta k)) =
        ∑ k : ι, (if i = k then
            v i * ∑ j ∈ Finset.univ.erase i,
              v j * (b j * Real.cos (θ i - θ j) - a j * Real.sin (θ i - θ j))
          else
            v i * v k * (a k * Real.sin (θ i - θ k) - b k * Real.cos (θ i - θ k))) * dtheta k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ (if i = k then _ else _) * dtheta k)
        (Finset.mem_univ i)]
    simp only [sub_self, mul_zero, zero_add, ite_true]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
    simp only [hik, ite_false]; ring
  have hv :
      dv i * ∑ k : ι, v k * (a k * Real.cos (θ i - θ k) + b k * Real.sin (θ i - θ k)) +
          v i * ∑ k : ι, (a k * Real.cos (θ i - θ k) + b k * Real.sin (θ i - θ k)) * dv k =
        ∑ k : ι, (if i = k then
            2 * v i * a i + ∑ j ∈ Finset.univ.erase i,
              v j * (a j * Real.cos (θ i - θ j) + b j * Real.sin (θ i - θ j))
          else
            v i * (a k * Real.cos (θ i - θ k) + b k * Real.sin (θ i - θ k))) * dv k := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ (a k * Real.cos (θ i - θ k) +
        b k * Real.sin (θ i - θ k)) * dv k) (Finset.mem_univ i),
      ← Finset.add_sum_erase Finset.univ (fun k ↦ (if i = k then _ else _) * dv k)
        (Finset.mem_univ i)]
    simp only [sub_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero, ite_true]
    have hoff :
        v i * ∑ k ∈ Finset.univ.erase i,
            ((a k * Real.cos (θ i - θ k) + b k * Real.sin (θ i - θ k)) * dv k) =
          ∑ k ∈ Finset.univ.erase i, (if i = k then
              2 * v i * a i + ∑ j ∈ Finset.univ.erase i,
                v j * (a j * Real.cos (θ i - θ j) + b j * Real.sin (θ i - θ j))
            else v i * (a k * Real.cos (θ i - θ k) + b k * Real.sin (θ i - θ k))) * dv k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      simp only [(Finset.ne_of_mem_erase hk).symm, ite_false]; ring
    rw [mul_add, mul_add, add_mul, hoff]
    ring
  linarith

/-- Exact multivariable Fréchet derivative of `activePower G B · · i` at `(θ, v)`. -/
theorem hasFDerivAt_activePower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i : ι) :
    HasFDerivAt (fun x : (ι → ℝ) × (ι → ℝ) ↦ activePower G B x.1 x.2 i)
      ((ContinuousLinearMap.proj (Sum.inl i)).comp (powerFlowJacobianCLM G B θ v)) (θ, v) := by
  have heq : (fun x : (ι → ℝ) × (ι → ℝ) ↦ activePower G B x.1 x.2 i) =
      fun x : (ι → ℝ) × (ι → ℝ) ↦ x.2 i * ∑ k : ι,
        x.2 k * (G i k * Real.cos (x.1 i - x.1 k) + B i k * Real.sin (x.1 i - x.1 k)) :=
    funext fun x ↦ activePower_apply G B x.1 x.2 i
  rw [heq]
  refine hasFDerivAt_powerKernelSum (G i) (B i) θ v i _ fun dtheta dv ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    powerFlowJacobianCLM_apply_inl]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
  · rw [dpdth_apply]
    split_ifs
    · congr 1
      rw [neg_mul, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    · ring
  · rw [dpdv_apply]

/-- Exact multivariable Fréchet derivative of `reactivePower G B · · i` at `(θ, v)`. -/
theorem hasFDerivAt_reactivePower {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i : ι) :
    HasFDerivAt (fun x : (ι → ℝ) × (ι → ℝ) ↦ reactivePower G B x.1 x.2 i)
      ((ContinuousLinearMap.proj (Sum.inr i)).comp (powerFlowJacobianCLM G B θ v)) (θ, v) := by
  have heq : (fun x : (ι → ℝ) × (ι → ℝ) ↦ reactivePower G B x.1 x.2 i) =
      fun x : (ι → ℝ) × (ι → ℝ) ↦ x.2 i * ∑ k : ι,
        x.2 k * ((-B i k) * Real.cos (x.1 i - x.1 k) + G i k * Real.sin (x.1 i - x.1 k)) := by
    funext x
    rw [reactivePower_apply]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  refine hasFDerivAt_powerKernelSum (fun k ↦ -B i k) (G i) θ v i _ fun dtheta dv ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    powerFlowJacobianCLM_apply_inr]
  congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_
  · rw [dqdth_apply]
    split_ifs
    · congr 2; exact Finset.sum_congr rfl fun j _ ↦ by ring
    · ring
  · rw [dqdv_apply]
    split_ifs
    · congr 1
      have : ∑ j ∈ Finset.univ.erase i,
          v j * (-B i j * Real.cos (θ i - θ j) + G i j * Real.sin (θ i - θ j)) =
          ∑ j ∈ Finset.univ.erase i,
            v j * (G i j * Real.sin (θ i - θ j) - B i j * Real.cos (θ i - θ j)) :=
        Finset.sum_congr rfl fun j _ ↦ by ring
      rw [this]; ring
    · ring

/-- Exact multivariable Fréchet derivative of `powerInjectionVec G B` at `(θ, v)`. -/
theorem hasFDerivAt_powerInjectionVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) :
    HasFDerivAt (powerInjectionVec G B) (powerFlowJacobianCLM G B θ v) (θ, v) := by
  refine hasFDerivAt_pi'.mpr fun s ↦ ?_
  cases s with
  | inl i => simpa only [powerInjectionVec_apply_inl] using hasFDerivAt_activePower G B θ v i
  | inr i => simpa only [powerInjectionVec_apply_inr] using hasFDerivAt_reactivePower G B θ v i

/-- First-order Taylor remainder bound around `x₀`:
`g(x₁) - (g(x₀) + J(x₀) *ᵥ (x₁ - x₀)) =o[nhds x₀] (x₁ - x₀)`. -/
theorem powerInjectionVec_firstOrder_isLittleO {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (x₀ : (ι → ℝ) × (ι → ℝ)) :
    (fun x₁ : (ι → ℝ) × (ι → ℝ) ↦
      powerInjectionVec G B x₁ -
        (powerInjectionVec G B x₀ +
          (powerFlowJacobian G B x₀.1 x₀.2 Finset.univ).reindex (univSumEquiv ι) (univSumEquiv ι)
            *ᵥ sumElimLinearEquiv ι (x₁ - x₀))) =o[nhds x₀]
      (fun x₁ ↦ x₁ - x₀) := by
  have h := (hasFDerivAt_powerInjectionVec G B x₀.1 x₀.2).isLittleO
  refine h.congr' (Filter.Eventually.of_forall fun x₁ ↦ ?_)
    (Filter.Eventually.of_forall fun _ ↦ rfl)
  dsimp only
  rw [← powerFlowJacobianCLM_eq_reindex_mulVec]
  exact sub_sub _ _ _

/-! ### Phaseless power flow Jacobian symmetry -/

/-- Entrywise topology- and angle-free identity for `dpdth` in terms of `dqdv`, `v`, and `q`. -/
theorem dpdth_eq_phaseless {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) :
    dpdth G B θ v i k =
      if i = k then v i * dqdv G B θ v i i - 2 * reactivePower G B θ v i
      else v k * dqdv G B θ v i k := by
  by_cases hik : i = k
  · subst hik
    simp only [dpdth_apply, dqdv_apply, ite_true]
    rw [reactivePower_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [sub_self, Real.sin_zero, Real.cos_zero, mul_zero, mul_one, zero_sub]
    ring
  · simp only [dpdth_apply, dqdv_apply, hik, ite_false]; ring

/-- Entrywise topology- and angle-free identity for `dqdth` in terms of `dpdv`, `v`, and `p`. -/
theorem dqdth_eq_phaseless {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i k : ι) :
    dqdth G B θ v i k =
      if i = k then -(v i * dpdv G B θ v i i) + 2 * activePower G B θ v i
      else -(v k * dpdv G B θ v i k) := by
  by_cases hik : i = k
  · subst hik
    simp only [dqdth_apply, dpdv_apply, ite_true]
    rw [activePower_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [sub_self, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]
    ring
  · simp only [dqdth_apply, dpdv_apply, hik, ite_false]; ring

/-- Repaired phaseless matrix `dqdvMat * diag(v) - 2 • diag(q)` for `∂p/∂θ` (right-multiplying
by `Matrix.diagonal v` so entry `(i, k)` receives factor `v k`). -/
def phaselessDpdth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dqdvMat : Matrix ι ι ℝ) (v q : ι → ℝ) : Matrix ι ι ℝ :=
  dqdvMat * Matrix.diagonal v - 2 • Matrix.diagonal q

/-- Definitional expansion of `phaselessDpdth`. -/
theorem phaselessDpdth_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dqdvMat : Matrix ι ι ℝ) (v q : ι → ℝ) :
    phaselessDpdth dqdvMat v q = dqdvMat * Matrix.diagonal v - 2 • Matrix.diagonal q := by
  rfl

/-- Entrywise evaluation of `phaselessDpdth`. -/
@[simp] theorem phaselessDpdth_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dqdvMat : Matrix ι ι ℝ) (v q : ι → ℝ) (i k : ι) :
    phaselessDpdth dqdvMat v q i k =
      if i = k then v i * dqdvMat i i - 2 * q i else v k * dqdvMat i k := by
  rw [phaselessDpdth_def, Matrix.sub_apply, Matrix.mul_diagonal]
  by_cases hik : i = k
  · subst hik; simp [mul_comm]
  · simp [hik, mul_comm]

/-- Repaired phaseless matrix `-(dpdvMat * diag(v)) + 2 • diag(p)` for `∂q/∂θ` (right-multiplying
by `Matrix.diagonal v` so entry `(i, k)` receives factor `-v k`). -/
def phaselessDqdth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dpdvMat : Matrix ι ι ℝ) (v p : ι → ℝ) : Matrix ι ι ℝ :=
  -(dpdvMat * Matrix.diagonal v) + 2 • Matrix.diagonal p

/-- Definitional expansion of `phaselessDqdth`. -/
theorem phaselessDqdth_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dpdvMat : Matrix ι ι ℝ) (v p : ι → ℝ) :
    phaselessDqdth dpdvMat v p = -(dpdvMat * Matrix.diagonal v) + 2 • Matrix.diagonal p := by
  rfl

/-- Entrywise evaluation of `phaselessDqdth`. -/
@[simp] theorem phaselessDqdth_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dpdvMat : Matrix ι ι ℝ) (v p : ι → ℝ) (i k : ι) :
    phaselessDqdth dpdvMat v p i k =
      if i = k then -(v i * dpdvMat i i) + 2 * p i else -(v k * dpdvMat i k) := by
  rw [phaselessDqdth_def, Matrix.add_apply, Matrix.neg_apply, Matrix.mul_diagonal]
  by_cases hik : i = k
  · subst hik; simp [mul_comm]
  · simp [hik, mul_comm]

/-- Matrix equality `phaselessDpdth (dqdv G B θ v) v (reactivePower G B θ v) = dpdth G B θ v`. -/
theorem phaselessDpdth_eq_dpdth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) :
    phaselessDpdth (dqdv G B θ v) v (reactivePower G B θ v) = dpdth G B θ v := by
  ext i k; rw [phaselessDpdth_apply, dpdth_eq_phaseless]

/-- Matrix equality `phaselessDqdth (dpdv G B θ v) v (activePower G B θ v) = dqdth G B θ v`. -/
theorem phaselessDqdth_eq_dqdth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) :
    phaselessDqdth (dpdv G B θ v) v (activePower G B θ v) = dqdth G B θ v := by
  ext i k; rw [phaselessDqdth_apply, dqdth_eq_phaseless]

/-- Principal-submatrix equality for `phaselessDpdth` on a PQ bus subset `Bset`. -/
theorem phaselessDpdth_sub_eq_dpdthSub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) :
    phaselessDpdth (dqdvSub G B θ v Bset) (fun i ↦ v i) (fun i ↦ reactivePower G B θ v i) =
      dpdthSub G B θ v Bset := by
  ext i k
  rw [phaselessDpdth_apply, dpdthSub_apply, dqdvSub_apply, dqdvSub_apply, dpdth_eq_phaseless]
  by_cases hik : i = k
  · subst hik; simp
  · have hval : i.1 ≠ k.1 := fun h ↦ hik (Subtype.ext h)
    simp [hik, hval]

/-- Principal-submatrix equality for `phaselessDqdth` on a PQ bus subset `Bset`. -/
theorem phaselessDqdth_sub_eq_dqdthSub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) :
    phaselessDqdth (dpdvSub G B θ v Bset) (fun i ↦ v i) (fun i ↦ activePower G B θ v i) =
      dqdthSub G B θ v Bset := by
  ext i k
  rw [phaselessDqdth_apply, dqdthSub_apply, dpdvSub_apply, dpdvSub_apply, dqdth_eq_phaseless]
  by_cases hik : i = k
  · subst hik; simp
  · have hval : i.1 ≠ k.1 := fun h ↦ hik (Subtype.ext h)
    simp [hik, hval]

/-- Phaseless block power flow Jacobian constructed purely from `dpdv`, `dqdv`, `v`, `p`, and `q`.
-/
def phaselessJacobian {κ : Type*} [Fintype κ] [DecidableEq κ]
    (dpdvMat dqdvMat : Matrix κ κ ℝ) (v p q : κ → ℝ) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ :=
  Matrix.fromBlocks (phaselessDpdth dqdvMat v q) dpdvMat (phaselessDqdth dpdvMat v p) dqdvMat

/-- Definitional expansion of `phaselessJacobian`. -/
theorem phaselessJacobian_def {κ : Type*} [Fintype κ] [DecidableEq κ]
    (dpdvMat dqdvMat : Matrix κ κ ℝ) (v p q : κ → ℝ) :
    phaselessJacobian dpdvMat dqdvMat v p q =
      Matrix.fromBlocks (phaselessDpdth dqdvMat v q) dpdvMat
        (phaselessDqdth dpdvMat v p) dqdvMat := by
  rfl

/-- Exact equality between the phaseless Jacobian and `powerFlowJacobian` on any PQ bus subset. -/
theorem phaselessJacobian_eq_powerFlowJacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (Bset : Finset ι) :
    phaselessJacobian (dpdvSub G B θ v Bset) (dqdvSub G B θ v Bset)
        (fun i ↦ v i) (fun i ↦ activePower G B θ v i) (fun i ↦ reactivePower G B θ v i) =
      powerFlowJacobian G B θ v Bset := by
  rw [phaselessJacobian_def, powerFlowJacobian_def, phaselessDpdth_sub_eq_dpdthSub,
    phaselessDqdth_sub_eq_dqdthSub]

/-! ### Newton-Raphson iteration equivalence and two-bus test circuit -/

/-- One Newton-Raphson power flow iteration using `powerFlowJacobian`, updating `Bset` entries and
keeping buses outside `Bset` fixed. -/
noncomputable def nrStepStandard {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (pSpec qSpec : ι → ℝ) (Bset : Finset ι)
    (x : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  let mismatch : ↥Bset ⊕ ↥Bset → ℝ :=
    Sum.elim (fun i ↦ activePower G B x.1 x.2 i - pSpec i)
      (fun i ↦ reactivePower G B x.1 x.2 i - qSpec i)
  let dx : ↥Bset ⊕ ↥Bset → ℝ := (powerFlowJacobian G B x.1 x.2 Bset)⁻¹ *ᵥ mismatch
  (fun i ↦ if hi : i ∈ Bset then x.1 i - dx (Sum.inl ⟨i, hi⟩) else x.1 i,
   fun i ↦ if hi : i ∈ Bset then x.2 i - dx (Sum.inr ⟨i, hi⟩) else x.2 i)

/-- One Newton-Raphson power flow iteration using the angle-free `phaselessJacobian`, updating
`Bset` entries and keeping buses outside `Bset` fixed. -/
noncomputable def nrStepPhaseless {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (pSpec qSpec : ι → ℝ) (Bset : Finset ι)
    (x : (ι → ℝ) × (ι → ℝ)) : (ι → ℝ) × (ι → ℝ) :=
  let mismatch : ↥Bset ⊕ ↥Bset → ℝ :=
    Sum.elim (fun i ↦ activePower G B x.1 x.2 i - pSpec i)
      (fun i ↦ reactivePower G B x.1 x.2 i - qSpec i)
  let J := phaselessJacobian (dpdvSub G B x.1 x.2 Bset) (dqdvSub G B x.1 x.2 Bset)
    (fun i ↦ x.2 i) (fun i ↦ activePower G B x.1 x.2 i) (fun i ↦ reactivePower G B x.1 x.2 i)
  let dx : ↥Bset ⊕ ↥Bset → ℝ := J⁻¹ *ᵥ mismatch
  (fun i ↦ if hi : i ∈ Bset then x.1 i - dx (Sum.inl ⟨i, hi⟩) else x.1 i,
   fun i ↦ if hi : i ∈ Bset then x.2 i - dx (Sum.inr ⟨i, hi⟩) else x.2 i)

/-- Recursive Newton-Raphson sequence generated by `nrStepStandard`. -/
noncomputable def nrSeqStandard {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (pSpec qSpec : ι → ℝ) (Bset : Finset ι)
    (x₀ : (ι → ℝ) × (ι → ℝ)) : ℕ → (ι → ℝ) × (ι → ℝ)
  | 0 => x₀
  | k + 1 => nrStepStandard G B pSpec qSpec Bset (nrSeqStandard G B pSpec qSpec Bset x₀ k)

/-- Recursive Newton-Raphson sequence generated by `nrStepPhaseless`. -/
noncomputable def nrSeqPhaseless {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (pSpec qSpec : ι → ℝ) (Bset : Finset ι)
    (x₀ : (ι → ℝ) × (ι → ℝ)) : ℕ → (ι → ℝ) × (ι → ℝ)
  | 0 => x₀
  | k + 1 => nrStepPhaseless G B pSpec qSpec Bset (nrSeqPhaseless G B pSpec qSpec Bset x₀ k)

/-- Base case of `nrSeqStandard`. -/
@[simp] theorem nrSeqStandard_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (pSpec qSpec : ι → ℝ) (Bset : Finset ι) (x₀ : (ι → ℝ) × (ι → ℝ)) :
    nrSeqStandard G B pSpec qSpec Bset x₀ 0 = x₀ := by rfl

/-- Step case of `nrSeqStandard`. -/
@[simp] theorem nrSeqStandard_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (pSpec qSpec : ι → ℝ) (Bset : Finset ι) (x₀ : (ι → ℝ) × (ι → ℝ))
    (k : ℕ) :
    nrSeqStandard G B pSpec qSpec Bset x₀ (k + 1) =
      nrStepStandard G B pSpec qSpec Bset (nrSeqStandard G B pSpec qSpec Bset x₀ k) := by rfl

/-- Base case of `nrSeqPhaseless`. -/
@[simp] theorem nrSeqPhaseless_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (pSpec qSpec : ι → ℝ) (Bset : Finset ι) (x₀ : (ι → ℝ) × (ι → ℝ)) :
    nrSeqPhaseless G B pSpec qSpec Bset x₀ 0 = x₀ := by rfl

/-- Step case of `nrSeqPhaseless`. -/
@[simp] theorem nrSeqPhaseless_succ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (pSpec qSpec : ι → ℝ) (Bset : Finset ι) (x₀ : (ι → ℝ) × (ι → ℝ))
    (k : ℕ) :
    nrSeqPhaseless G B pSpec qSpec Bset x₀ (k + 1) =
      nrStepPhaseless G B pSpec qSpec Bset (nrSeqPhaseless G B pSpec qSpec Bset x₀ k) := by rfl

/-- One phaseless Newton-Raphson step equals one standard Newton-Raphson step identically. -/
theorem nrStepPhaseless_eq_nrStepStandard {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (pSpec qSpec : ι → ℝ) (Bset : Finset ι) (x : (ι → ℝ) × (ι → ℝ)) :
    nrStepPhaseless G B pSpec qSpec Bset x = nrStepStandard G B pSpec qSpec Bset x := by
  dsimp only [nrStepPhaseless, nrStepStandard]
  rw [phaselessJacobian_eq_powerFlowJacobian]

/-- At every iteration `k : ℕ`, the phaseless and standard Newton-Raphson iterates coincide. -/
theorem nrSeqPhaseless_eq_nrSeqStandard {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (pSpec qSpec : ι → ℝ) (Bset : Finset ι) (x₀ : (ι → ℝ) × (ι → ℝ))
    (k : ℕ) :
    nrSeqPhaseless G B pSpec qSpec Bset x₀ k = nrSeqStandard G B pSpec qSpec Bset x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [nrSeqPhaseless_succ, nrSeqStandard_succ, ih, nrStepPhaseless_eq_nrStepStandard]

/-- At every iteration `k : ℕ`, the phaseless and standard Newton-Raphson mismatches coincide. -/
theorem nrSeqPhaseless_mismatch_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G B : Matrix ι ι ℝ) (pG pD qG qD : ι → ℝ) (Bset : Finset ι) (x₀ : (ι → ℝ) × (ι → ℝ))
    (k : ℕ) :
    powerFlowMismatch G B pG pD qG qD
        (nrSeqPhaseless G B (pG - pD) (qG - qD) Bset x₀ k) =
      powerFlowMismatch G B pG pD qG qD
        (nrSeqStandard G B (pG - pD) (qG - qD) Bset x₀ k) := by
  rw [nrSeqPhaseless_eq_nrSeqStandard]

/-- Conductance matrix of the two-bus lossless test circuit (`G = 0`). -/
def twoBusG : Matrix (Fin 2) (Fin 2) ℝ := 0

/-- Susceptance matrix of the two-bus test circuit with series reactance `0.1` p.u. -/
def twoBusB : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of (fun i j : Fin 2 ↦ if i = j then -10 else 10)

/-- PQ bus subset `{1}` of the two-bus test circuit (bus `0` is slack). -/
def twoBusPQSet : Finset (Fin 2) := {1}

/-- Specified net active power injections `![0, -2]` for the two-bus load `2 + i 1` p.u. -/
def twoBusTargetP : Fin 2 → ℝ := ![0, -2]

/-- Specified net reactive power injections `![0, -1]` for the two-bus load `2 + i 1` p.u. -/
def twoBusTargetQ : Fin 2 → ℝ := ![0, -1]

/-- Flat-start phase angles `![0, 0]` for the two-bus test circuit. -/
def twoBusFlatTheta : Fin 2 → ℝ := ![0, 0]

/-- Flat-start voltage magnitudes `![1, 1]` for the two-bus test circuit. -/
def twoBusFlatV : Fin 2 → ℝ := ![1, 1]

/-- At flat start, the two-bus circuit has zero active and reactive power injections. -/
theorem twoBus_powerInjectionVec_flat :
    powerInjectionVec twoBusG twoBusB (twoBusFlatTheta, twoBusFlatV) = 0 := by
  ext s
  cases s with
  | inl i => fin_cases i <;>
      simp [activePower_apply, twoBusG, twoBusB, twoBusFlatTheta, twoBusFlatV, Fin.sum_univ_two]
  | inr i => fin_cases i <;>
      simp [reactivePower_apply, twoBusG, twoBusB, twoBusFlatTheta, twoBusFlatV, Fin.sum_univ_two]

/-- At flat start, both the standard and phaseless two-bus Jacobians on `{1}` equal `10 • 1`. -/
theorem twoBus_powerFlowJacobian_flat :
    powerFlowJacobian twoBusG twoBusB twoBusFlatTheta twoBusFlatV twoBusPQSet =
      (10 : ℝ) • (1 : Matrix (↥twoBusPQSet ⊕ ↥twoBusPQSet) (↥twoBusPQSet ⊕ ↥twoBusPQSet) ℝ) ∧
    phaselessJacobian (dpdvSub twoBusG twoBusB twoBusFlatTheta twoBusFlatV twoBusPQSet)
        (dqdvSub twoBusG twoBusB twoBusFlatTheta twoBusFlatV twoBusPQSet)
        (fun i ↦ twoBusFlatV i)
        (fun i ↦ activePower twoBusG twoBusB twoBusFlatTheta twoBusFlatV i)
        (fun i ↦ reactivePower twoBusG twoBusB twoBusFlatTheta twoBusFlatV i) =
      (10 : ℝ) • (1 : Matrix (↥twoBusPQSet ⊕ ↥twoBusPQSet) (↥twoBusPQSet ⊕ ↥twoBusPQSet) ℝ) := by
  have hstd :
      powerFlowJacobian twoBusG twoBusB twoBusFlatTheta twoBusFlatV twoBusPQSet =
        (10 : ℝ) •
          (1 : Matrix (↥twoBusPQSet ⊕ ↥twoBusPQSet) (↥twoBusPQSet ⊕ ↥twoBusPQSet) ℝ) := by
    ext r c
    rcases r with ⟨r, hr⟩ | ⟨r, hr⟩ <;> rcases c with ⟨c, hc⟩ | ⟨c, hc⟩ <;>
      simp only [twoBusPQSet, Finset.mem_singleton] at hr hc <;> subst hr hc
    · simp [dpdth_apply, twoBusG, twoBusB, twoBusFlatTheta, twoBusFlatV]
    · simp [dpdv_apply, twoBusG, twoBusB, twoBusFlatTheta, twoBusFlatV]
    · simp [dqdth_apply, twoBusG, twoBusB, twoBusFlatTheta, twoBusFlatV]
    · simp [dqdv_apply, twoBusG, twoBusB, twoBusFlatTheta, twoBusFlatV]; norm_num
  refine ⟨hstd, ?_⟩
  rw [phaselessJacobian_eq_powerFlowJacobian, hstd]

/-- First Newton-Raphson iterate from flat start on the two-bus circuit gives `θ₁ = -1 / 5` and
`v₁ = 9 / 10`, with identical phaseless and standard trajectories for all `k`. -/
theorem twoBus_nrStep_one :
    (nrSeqStandard twoBusG twoBusB twoBusTargetP twoBusTargetQ twoBusPQSet
      (twoBusFlatTheta, twoBusFlatV) 1).1 1 = -1 / 5 ∧
    (nrSeqStandard twoBusG twoBusB twoBusTargetP twoBusTargetQ twoBusPQSet
      (twoBusFlatTheta, twoBusFlatV) 1).2 1 = 9 / 10 ∧
    nrSeqPhaseless twoBusG twoBusB twoBusTargetP twoBusTargetQ twoBusPQSet
      (twoBusFlatTheta, twoBusFlatV) =
      nrSeqStandard twoBusG twoBusB twoBusTargetP twoBusTargetQ twoBusPQSet
        (twoBusFlatTheta, twoBusFlatV) := by
  have hJ := twoBus_powerFlowJacobian_flat.1
  have hinv :
      ((10 : ℝ) •
          (1 : Matrix (↥twoBusPQSet ⊕ ↥twoBusPQSet) (↥twoBusPQSet ⊕ ↥twoBusPQSet) ℝ))⁻¹ =
        ((1 / 10 : ℝ) •
          (1 : Matrix (↥twoBusPQSet ⊕ ↥twoBusPQSet) (↥twoBusPQSet ⊕ ↥twoBusPQSet) ℝ)) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]; norm_num
  have hp1 : activePower twoBusG twoBusB twoBusFlatTheta twoBusFlatV 1 = 0 :=
    congrFun twoBus_powerInjectionVec_flat (Sum.inl 1)
  have hq1 : reactivePower twoBusG twoBusB twoBusFlatTheta twoBusFlatV 1 = 0 :=
    congrFun twoBus_powerInjectionVec_flat (Sum.inr 1)
  have hmem : (1 : Fin 2) ∈ twoBusPQSet := by simp [twoBusPQSet]
  have hth :
      (nrSeqStandard twoBusG twoBusB twoBusTargetP twoBusTargetQ twoBusPQSet
        (twoBusFlatTheta, twoBusFlatV) 1).1 1 = -1 / 5 := by
    change (nrStepStandard twoBusG twoBusB twoBusTargetP twoBusTargetQ twoBusPQSet
      (twoBusFlatTheta, twoBusFlatV)).1 1 = -1 / 5
    dsimp only [nrStepStandard]
    rw [dite_eq_left hmem, hJ, hinv, Matrix.smul_mulVec, Matrix.one_mulVec]
    dsimp
    rw [hp1]
    simp [twoBusFlatTheta, twoBusTargetP]
    norm_num
  have hv :
      (nrSeqStandard twoBusG twoBusB twoBusTargetP twoBusTargetQ twoBusPQSet
        (twoBusFlatTheta, twoBusFlatV) 1).2 1 = 9 / 10 := by
    change (nrStepStandard twoBusG twoBusB twoBusTargetP twoBusTargetQ twoBusPQSet
      (twoBusFlatTheta, twoBusFlatV)).2 1 = 9 / 10
    dsimp only [nrStepStandard]
    rw [dite_eq_left hmem, hJ, hinv, Matrix.smul_mulVec, Matrix.one_mulVec]
    dsimp
    rw [hq1]
    simp [twoBusFlatV, twoBusTargetQ]
    norm_num
  exact ⟨hth, hv, funext fun k ↦ nrSeqPhaseless_eq_nrSeqStandard _ _ _ _ _ _ k⟩

/-! ### Unit-circle phase representation, four-quadrant `atan2`, and NR phase retrieval -/

/-- Unit-circle complex phase representation `cos (θ i) + i * sin (θ i)`. -/
noncomputable def unitPhaseVec {ι : Type*} (θ : ι → ℝ) (i : ι) : ℂ :=
  (Real.cos (θ i) : ℂ) + Complex.I * (Real.sin (θ i) : ℂ)

/-- Definitional expansion of `unitPhaseVec`. -/
theorem unitPhaseVec_def {ι : Type*} (θ : ι → ℝ) :
    unitPhaseVec θ = fun i ↦ (Real.cos (θ i) : ℂ) + Complex.I * (Real.sin (θ i) : ℂ) := by rfl

/-- Pointwise evaluation of `unitPhaseVec`. -/
@[simp] theorem unitPhaseVec_apply {ι : Type*} (θ : ι → ℝ) (i : ι) :
    unitPhaseVec θ i = (Real.cos (θ i) : ℂ) + Complex.I * (Real.sin (θ i) : ℂ) := by rfl

/-- Every coordinate of `unitPhaseVec` lies on the unit circle. -/
theorem norm_unitPhaseVec_eq_one {ι : Type*} (θ : ι → ℝ) (i : ι) :
    ‖unitPhaseVec θ i‖ = 1 := by
  have hsq : ‖unitPhaseVec θ i‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [unitPhaseVec_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    nlinarith [Real.sin_sq_add_cos_sq (θ i)]
  nlinarith [norm_nonneg (unitPhaseVec θ i)]

/-- Factorization `voltagePhasor v θ = Matrix.diagonal (v : ℂ) *ᵥ unitPhaseVec θ`. -/
theorem voltagePhasor_eq_diagonal_mulVec_unitPhaseVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v θ : ι → ℝ) :
    voltagePhasor v θ = Matrix.diagonal (fun i ↦ (v i : ℂ)) *ᵥ unitPhaseVec θ := by
  ext i; rw [Matrix.mulVec_diagonal, voltagePhasor_apply, unitPhaseVec_apply]

/-- Four-quadrant phase angle function `atan2(y, x)` defined piecewise via `Real.arctan` and
indicator terms; meaningful off `(x, y) = (0, 0)`. -/
noncomputable def paperAtan2 (y x : ℝ) : ℝ :=
  Real.arctan (y / x) * (if x ≠ 0 then 1 else 0) +
    (1 - 2 * (if y < 0 then 1 else 0)) *
      (Real.pi * (if x < 0 then 1 else 0) + (1 / 2 : ℝ) * Real.pi * (if x = 0 then 1 else 0))

/-- Definitional expansion of `paperAtan2`. -/
theorem paperAtan2_def :
    paperAtan2 = fun y x : ℝ ↦
      Real.arctan (y / x) * (if x ≠ 0 then 1 else 0) +
        (1 - 2 * (if y < 0 then 1 else 0)) *
          (Real.pi * (if x < 0 then 1 else 0) +
            (1 / 2 : ℝ) * Real.pi * (if x = 0 then 1 else 0)) := by rfl

/-- Pointwise evaluation of `paperAtan2`. -/
theorem paperAtan2_apply (y x : ℝ) :
    paperAtan2 y x =
      Real.arctan (y / x) * (if x ≠ 0 then 1 else 0) +
        (1 - 2 * (if y < 0 then 1 else 0)) *
          (Real.pi * (if x < 0 then 1 else 0) +
            (1 / 2 : ℝ) * Real.pi * (if x = 0 then 1 else 0)) := by rfl

private lemma arg_of_re_pos (x y : ℝ) (hx : 0 < x) :
    Complex.arg ((x : ℂ) + Complex.I * (y : ℂ)) = Real.arctan (y / x) := by
  let z : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
  have hlt : -(Real.pi / 2) < z.arg ∧ z.arg < Real.pi / 2 := by
    rw [← abs_lt]
    exact Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [z, hx]))
  have htan : Real.tan z.arg = y / x := by rw [Complex.tan_arg]; simp [z]
  rw [← htan, Real.arctan_tan hlt.1 hlt.2]

/-- Away from `(0, 0)`, `paperAtan2 y x` equals `Complex.arg (x + i * y)`. -/
theorem paperAtan2_eq_arg {y x : ℝ} (hne : x ≠ 0 ∨ y ≠ 0) :
    paperAtan2 y x = Complex.arg ((x : ℂ) + Complex.I * (y : ℂ)) := by
  let z : ℂ := (x : ℂ) + Complex.I * (y : ℂ)
  rw [paperAtan2_apply]
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hxne : x ≠ 0 := hx.ne
    have hnx : 0 < -x := neg_pos.mpr hx
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · have harg := Complex.arg_neg_eq_arg_sub_pi_of_im_pos (x := -z) (by simp [z, hy])
      rw [neg_neg] at harg
      have hpos := arg_of_re_pos (-x) (-y) hnx
      have hzneg : ((-x : ℝ) : ℂ) + Complex.I * ((-y : ℝ) : ℂ) = -z := by
        simp only [z, Complex.ofReal_neg]; ring
      rw [hzneg, neg_div_neg_eq] at hpos
      rw [harg, hpos]; simp [hx, hxne, hy]; ring
    · have harg : z.arg = Real.pi := Complex.arg_eq_pi_iff.mpr ⟨by simp [z, hx], by simp [z]⟩
      rw [harg]; simp [hx, hxne]
    · have hyn : ¬(y < 0) := not_lt.mpr hy.le
      have harg := Complex.arg_neg_eq_arg_add_pi_of_im_neg (x := -z) (by simp [z, hy])
      rw [neg_neg] at harg
      have hpos := arg_of_re_pos (-x) (-y) hnx
      have hzneg : ((-x : ℝ) : ℂ) + Complex.I * ((-y : ℝ) : ℂ) = -z := by
        simp only [z, Complex.ofReal_neg]; ring
      rw [hzneg, neg_div_neg_eq] at hpos
      rw [harg, hpos]; simp [hx, hxne, hyn]
  · have hyne : y ≠ 0 := hne.resolve_left fun h ↦ h rfl
    rcases lt_trichotomy y 0 with hy | hy0 | hy
    · have harg : z.arg = -(Real.pi / 2) :=
        Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨by simp [z], by simp [z, hy]⟩
      rw [harg]; simp [hy]; ring
    · exact absurd hy0 hyne
    · have hyn : ¬(y < 0) := not_lt.mpr hy.le
      have harg : z.arg = Real.pi / 2 :=
        Complex.arg_eq_pi_div_two_iff.mpr ⟨by simp [z], by simp [z, hy]⟩
      rw [harg]; simp [hyn]; ring
  · have hxne : x ≠ 0 := hx.ne'
    have hxn : ¬(x < 0) := not_lt.mpr hx.le
    rw [arg_of_re_pos x y hx]; simp [hxne, hxn]

/-- For angles in `(-π, π]`, `paperAtan2` recovers `θ i` from `unitPhaseVec θ i`. -/
theorem paperAtan2_unitPhaseVec {ι : Type*} (θ : ι → ℝ) (i : ι)
    (hθ : θ i ∈ Set.Ioc (-Real.pi) Real.pi) :
    paperAtan2 (unitPhaseVec θ i).im (unitPhaseVec θ i).re = θ i := by
  have hnorm : ‖unitPhaseVec θ i‖ = 1 := norm_unitPhaseVec_eq_one θ i
  have hne0 : unitPhaseVec θ i ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnorm; exact zero_ne_one hnorm
  have hne : (unitPhaseVec θ i).re ≠ 0 ∨ (unitPhaseVec θ i).im ≠ 0 := by
    by_contra h; push Not at h; exact hne0 (Complex.ext h.1 h.2)
  rw [paperAtan2_eq_arg hne]
  have huc : ((unitPhaseVec θ i).re : ℂ) + Complex.I * ((unitPhaseVec θ i).im : ℂ) =
      Complex.cos (θ i) + Complex.sin (θ i) * Complex.I := by
    simp only [unitPhaseVec_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_mul, one_mul,
      mul_zero, sub_zero, add_zero, zero_add]
    rw [Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  rw [huc, Complex.arg_cos_add_sin_mul_I hθ]

/-- Squared Euclidean residual objective `‖[Δp; Δq] - [[J_pθ, J_pv], [J_qθ, J_qv]] [Δθ; Δv]‖₂²`
of the Newton-Raphson phase retrieval program. -/
noncomputable def nrPhaseRetrievalObj {ι : Type*} [Fintype ι]
    (dpdthMat dpdvMat dqdthMat dqdvMat : Matrix ι ι ℝ) (dp dq dv dtheta : ι → ℝ) : ℝ :=
  ∑ i, (dp i - (dpdthMat *ᵥ dtheta + dpdvMat *ᵥ dv) i) ^ 2 +
    ∑ i, (dq i - (dqdthMat *ᵥ dtheta + dqdvMat *ᵥ dv) i) ^ 2

/-- Definitional expansion of `nrPhaseRetrievalObj`. -/
theorem nrPhaseRetrievalObj_def {ι : Type*} [Fintype ι]
    (dpdthMat dpdvMat dqdthMat dqdvMat : Matrix ι ι ℝ) (dp dq dv dtheta : ι → ℝ) :
    nrPhaseRetrievalObj dpdthMat dpdvMat dqdthMat dqdvMat dp dq dv dtheta =
      ∑ i, (dp i - (dpdthMat *ᵥ dtheta + dpdvMat *ᵥ dv) i) ^ 2 +
        ∑ i, (dq i - (dqdthMat *ᵥ dtheta + dqdvMat *ᵥ dv) i) ^ 2 := by rfl

/-- `nrPhaseRetrievalObj` equals the squared `ℓ₂` norm of the block residual vector in
`EuclideanSpace ℝ (ι ⊕ ι)`. -/
theorem nrPhaseRetrievalObj_eq_norm_sq {ι : Type*} [Fintype ι]
    (dpdthMat dpdvMat dqdthMat dqdvMat : Matrix ι ι ℝ) (dp dq dv dtheta : ι → ℝ) :
    nrPhaseRetrievalObj dpdthMat dpdvMat dqdthMat dqdvMat dp dq dv dtheta =
      ‖WithLp.toLp 2 (Sum.elim dp dq -
        Matrix.fromBlocks dpdthMat dpdvMat dqdthMat dqdvMat *ᵥ Sum.elim dtheta dv)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type, nrPhaseRetrievalObj_def]
  congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_ <;>
    simp [Matrix.fromBlocks_mulVec, Real.norm_eq_abs, sq_abs]

/-- `nrPhaseRetrievalObj` is always nonnegative. -/
theorem nrPhaseRetrievalObj_nonneg {ι : Type*} [Fintype ι]
    (dpdthMat dpdvMat dqdthMat dqdvMat : Matrix ι ι ℝ) (dp dq dv dtheta : ι → ℝ) :
    0 ≤ nrPhaseRetrievalObj dpdthMat dpdvMat dqdthMat dqdvMat dp dq dv dtheta :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `nrPhaseRetrievalObj` vanishes if and only if both linearized power equations hold. -/
theorem nrPhaseRetrievalObj_eq_zero_iff {ι : Type*} [Fintype ι]
    (dpdthMat dpdvMat dqdthMat dqdvMat : Matrix ι ι ℝ) (dp dq dv dtheta : ι → ℝ) :
    nrPhaseRetrievalObj dpdthMat dpdvMat dqdthMat dqdvMat dp dq dv dtheta = 0 ↔
      dp = dpdthMat *ᵥ dtheta + dpdvMat *ᵥ dv ∧
        dq = dqdthMat *ᵥ dtheta + dqdvMat *ᵥ dv := by
  rw [nrPhaseRetrievalObj_def]
  have hp0 : 0 ≤ ∑ i, (dp i - (dpdthMat *ᵥ dtheta + dpdvMat *ᵥ dv) i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hq0 : 0 ≤ ∑ i, (dq i - (dqdthMat *ᵥ dtheta + dqdvMat *ᵥ dv) i) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  constructor
  · intro h
    have hps : ∑ i, (dp i - (dpdthMat *ᵥ dtheta + dpdvMat *ᵥ dv) i) ^ 2 = 0 := by linarith
    have hqs : ∑ i, (dq i - (dqdthMat *ᵥ dtheta + dqdvMat *ᵥ dv) i) ^ 2 = 0 := by linarith
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hps hqs
    exact ⟨funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hps i (Finset.mem_univ i))),
      funext fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (hqs i (Finset.mem_univ i)))⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- Closed-form phase angle perturbation recovery from active power sensitivities:
`Δθ = dpdthMat⁻¹ *ᵥ (Δp - dpdvMat *ᵥ Δv)`. -/
noncomputable def deltaThetaFromActive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dpdthMat dpdvMat : Matrix ι ι ℝ) (dp dv : ι → ℝ) : ι → ℝ :=
  dpdthMat⁻¹ *ᵥ (dp - dpdvMat *ᵥ dv)

/-- Definitional expansion of `deltaThetaFromActive`. -/
theorem deltaThetaFromActive_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dpdthMat dpdvMat : Matrix ι ι ℝ) (dp dv : ι → ℝ) :
    deltaThetaFromActive dpdthMat dpdvMat dp dv = dpdthMat⁻¹ *ᵥ (dp - dpdvMat *ᵥ dv) := by rfl

/-- Closed-form phase angle perturbation recovery from reactive power sensitivities:
`Δθ = dqdthMat⁻¹ *ᵥ (Δq - dqdvMat *ᵥ Δv)`. -/
noncomputable def deltaThetaFromReactive {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dqdthMat dqdvMat : Matrix ι ι ℝ) (dq dv : ι → ℝ) : ι → ℝ :=
  dqdthMat⁻¹ *ᵥ (dq - dqdvMat *ᵥ dv)

/-- Definitional expansion of `deltaThetaFromReactive`. -/
theorem deltaThetaFromReactive_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (dqdthMat dqdvMat : Matrix ι ι ℝ) (dq dv : ι → ℝ) :
    deltaThetaFromReactive dqdthMat dqdvMat dq dv = dqdthMat⁻¹ *ᵥ (dq - dqdvMat *ᵥ dv) := by rfl

/-- Unique active-power recovery: if `dpdthMat` is invertible and `dp = dpdthMat *ᵥ dtheta +
dpdvMat *ᵥ dv`, then `dtheta = deltaThetaFromActive dpdthMat dpdvMat dp dv`. -/
theorem eq_deltaThetaFromActive_of_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dpdthMat dpdvMat : Matrix ι ι ℝ} {dp dv dtheta : ι → ℝ}
    (hInv : IsUnit dpdthMat) (hLin : dp = dpdthMat *ᵥ dtheta + dpdvMat *ᵥ dv) :
    dtheta = deltaThetaFromActive dpdthMat dpdvMat dp dv := by
  rw [deltaThetaFromActive_def, hLin, add_sub_cancel_right, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det dpdthMat).mp hInv), Matrix.one_mulVec]

/-- Unique reactive-power recovery: if `dqdthMat` is invertible and `dq = dqdthMat *ᵥ dtheta +
dqdvMat *ᵥ dv`, then `dtheta = deltaThetaFromReactive dqdthMat dqdvMat dq dv`. -/
theorem eq_deltaThetaFromReactive_of_mulVec_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dqdthMat dqdvMat : Matrix ι ι ℝ} {dq dv dtheta : ι → ℝ}
    (hInv : IsUnit dqdthMat) (hLin : dq = dqdthMat *ᵥ dtheta + dqdvMat *ᵥ dv) :
    dtheta = deltaThetaFromReactive dqdthMat dqdvMat dq dv := by
  rw [deltaThetaFromReactive_def, hLin, add_sub_cancel_right, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det dqdthMat).mp hInv), Matrix.one_mulVec]

/-- Substituting `deltaThetaFromActive` into the linearized active power equation recovers `dp`. -/
theorem mulVec_deltaThetaFromActive_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dpdthMat dpdvMat : Matrix ι ι ℝ} (hInv : IsUnit dpdthMat) (dp dv : ι → ℝ) :
    dpdthMat *ᵥ deltaThetaFromActive dpdthMat dpdvMat dp dv + dpdvMat *ᵥ dv = dp := by
  rw [deltaThetaFromActive_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det dpdthMat).mp hInv), Matrix.one_mulVec,
    sub_add_cancel]

/-- Substituting `deltaThetaFromReactive` into the linearized reactive power equation recovers `dq`.
-/
theorem mulVec_deltaThetaFromReactive_add {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dqdthMat dqdvMat : Matrix ι ι ℝ} (hInv : IsUnit dqdthMat) (dq dv : ι → ℝ) :
    dqdthMat *ᵥ deltaThetaFromReactive dqdthMat dqdvMat dq dv + dqdvMat *ᵥ dv = dq := by
  rw [deltaThetaFromReactive_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det dqdthMat).mp hInv), Matrix.one_mulVec,
    sub_add_cancel]

/-- Minimality of `deltaThetaFromActive` for the squared active-power residual. -/
theorem sum_sq_activeResidual_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dpdthMat dpdvMat : Matrix ι ι ℝ} (hInv : IsUnit dpdthMat) (dp dv dtheta : ι → ℝ) :
    ∑ i, (dp i - (dpdthMat *ᵥ deltaThetaFromActive dpdthMat dpdvMat dp dv + dpdvMat *ᵥ dv) i) ^ 2 ≤
      ∑ i, (dp i - (dpdthMat *ᵥ dtheta + dpdvMat *ᵥ dv) i) ^ 2 := by
  rw [mulVec_deltaThetaFromActive_add hInv]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Minimality of `deltaThetaFromReactive` for the squared reactive-power residual. -/
theorem sum_sq_reactiveResidual_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {dqdthMat dqdvMat : Matrix ι ι ℝ} (hInv : IsUnit dqdthMat) (dq dv dtheta : ι → ℝ) :
    ∑ i, (dq i - (dqdthMat *ᵥ deltaThetaFromReactive dqdthMat dqdvMat dq dv +
        dqdvMat *ᵥ dv) i) ^ 2 ≤
      ∑ i, (dq i - (dqdthMat *ᵥ dtheta + dqdvMat *ᵥ dv) i) ^ 2 := by
  rw [mulVec_deltaThetaFromReactive_add hInv]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero]
  exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Under the linearized power flow equations, active-based and reactive-based phase recovery
yield the identical vector `Δθ`. -/
theorem deltaThetaFromActive_eq_deltaThetaFromReactive_of_linearized {ι : Type*} [Fintype ι]
    [DecidableEq ι] {dpdthMat dpdvMat dqdthMat dqdvMat : Matrix ι ι ℝ} {dp dq dv dtheta : ι → ℝ}
    (hP : IsUnit dpdthMat) (hQ : IsUnit dqdthMat)
    (hLinP : dp = dpdthMat *ᵥ dtheta + dpdvMat *ᵥ dv)
    (hLinQ : dq = dqdthMat *ᵥ dtheta + dqdvMat *ᵥ dv) :
    deltaThetaFromActive dpdthMat dpdvMat dp dv =
      deltaThetaFromReactive dqdthMat dqdvMat dq dv := by
  rw [← eq_deltaThetaFromActive_of_mulVec_eq hP hLinP,
    ← eq_deltaThetaFromReactive_of_mulVec_eq hQ hLinQ]

/-! ### Complex current injection phase angle recovery -/

/-- Complex bus current injection vector `ℓ = Y *ᵥ vbar`. -/
noncomputable def currentPhasor {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) : ι → ℂ :=
  complexAdmittance G B *ᵥ voltagePhasor v θ

/-- Definitional expansion of `currentPhasor`. -/
theorem currentPhasor_def {ι : Type*} [Fintype ι] (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) :
    currentPhasor G B θ v = complexAdmittance G B *ᵥ voltagePhasor v θ := by rfl

/-- Pointwise evaluation of `currentPhasor`. -/
@[simp] theorem currentPhasor_apply {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i : ι) :
    currentPhasor G B θ v i = (complexAdmittance G B *ᵥ voltagePhasor v θ) i := by rfl

/-- Ohm's law complex power identity `s i = vbar i * star (ℓ i)`. -/
theorem complexPower_eq_voltagePhasor_mul_star_currentPhasor {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℝ) (θ v : ι → ℝ) (i : ι) :
    complexPower G B θ v i = voltagePhasor v θ i * star (currentPhasor G B θ v i) := by
  rw [complexPower_apply, currentPhasor_apply]

/-- Nonzero bus voltage magnitude implies nonzero complex voltage phasor. -/
theorem voltagePhasor_ne_zero_of_ne_zero {ι : Type*} (v θ : ι → ℝ) {i : ι} (hvi : v i ≠ 0) :
    voltagePhasor v θ i ≠ 0 := by
  rw [voltagePhasor_apply]
  refine mul_ne_zero (Complex.ofReal_ne_zero.mpr hvi) fun h ↦ ?_
  have hnorm : ‖unitPhaseVec θ i‖ = 1 := norm_unitPhaseVec_eq_one θ i
  rw [unitPhaseVec_apply, h, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Recovered complex current injection `star ((vbar i)⁻¹ * s i)` from voltage phasors and
complex power injections. -/
noncomputable def recoveredCurrent {ι : Type*} (v θ : ι → ℝ) (s : ι → ℂ) (i : ι) : ℂ :=
  star ((voltagePhasor v θ i)⁻¹ * s i)

/-- Definitional expansion of `recoveredCurrent`. -/
theorem recoveredCurrent_def {ι : Type*} (v θ : ι → ℝ) (s : ι → ℂ) :
    recoveredCurrent v θ s = fun i ↦ star ((voltagePhasor v θ i)⁻¹ * s i) := by rfl

/-- Pointwise evaluation of `recoveredCurrent`. -/
@[simp] theorem recoveredCurrent_apply {ι : Type*} (v θ : ι → ℝ) (s : ι → ℂ) (i : ι) :
    recoveredCurrent v θ s i = star ((voltagePhasor v θ i)⁻¹ * s i) := by rfl

/-- Matrix-diagonal expression `star ((Matrix.diagonal (voltagePhasor v θ))⁻¹ *ᵥ s)` for
`recoveredCurrent` when all voltage magnitudes are nonzero. -/
theorem recoveredCurrent_eq_star_inv_diagonal_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (v θ : ι → ℝ) (hv : ∀ i, v i ≠ 0) (s : ι → ℂ) :
    recoveredCurrent v θ s = star ((Matrix.diagonal (voltagePhasor v θ))⁻¹ *ᵥ s) := by
  have hinv : (Matrix.diagonal (voltagePhasor v θ))⁻¹ =
      Matrix.diagonal (fun i ↦ (voltagePhasor v θ i)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      rw [Matrix.diagonal_apply_eq, Matrix.one_apply_eq,
        mul_inv_cancel₀ (voltagePhasor_ne_zero_of_ne_zero v θ (hv i))]
    · simp [hij]
  ext i
  rw [Pi.star_apply, hinv, Matrix.mulVec_diagonal, recoveredCurrent_apply]

/-- Exact current injection recovery at every bus with nonzero voltage magnitude. -/
theorem recoveredCurrent_eq_currentPhasor {ι : Type*} [Fintype ι]
    (G B : Matrix ι ι ℝ) (v θ : ι → ℝ) {s : ι → ℂ} {i : ι}
    (hvi : v i ≠ 0) (hs : s i = complexPower G B θ v i) :
    recoveredCurrent v θ s i = currentPhasor G B θ v i := by
  have hvne := voltagePhasor_ne_zero_of_ne_zero v θ hvi
  rw [recoveredCurrent_apply, hs, complexPower_eq_voltagePhasor_mul_star_currentPhasor,
    inv_mul_cancel_left₀ hvne, star_star]

/-! ### Non-vacuity witness on a three-bus network with non-diagonal PQ blocks -/

/-- Joint non-vacuity witness on a three-bus network (`Fin 3`, slack bus `0`, PQ subset `{1, 2}`):
voltage magnitudes are strictly positive and distinct, phase angles lie in `(-π, π]` and are
recovered by `paperAtan2`, both `2 × 2` blocks `dpdthSub` and `dqdthSub` are non-diagonal and
invertible, phaseless blocks match standard Jacobian blocks, active and reactive recovery agree
uniquely and vanish `nrPhaseRetrievalObj`, and `recoveredCurrent` recovers `currentPhasor`. -/
theorem phaseRetrieval_nonvacuity_threeBus :
    ∃ (G B : Matrix (Fin 3) (Fin 3) ℝ) (θ v : Fin 3 → ℝ) (Bset : Finset (Fin 3))
      (dp dq dv dtheta : ↥Bset → ℝ),
      (∀ i, 0 < v i) ∧
      (∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi) ∧
      (∀ i, paperAtan2 (unitPhaseVec θ i).im (unitPhaseVec θ i).re = θ i) ∧
      (∃ i k : ↥Bset, i ≠ k ∧ dpdthSub G B θ v Bset i k ≠ 0) ∧
      (∃ i k : ↥Bset, i ≠ k ∧ dqdthSub G B θ v Bset i k ≠ 0) ∧
      IsUnit (dpdthSub G B θ v Bset) ∧
      IsUnit (dqdthSub G B θ v Bset) ∧
      dp ≠ 0 ∧ dq ≠ 0 ∧ dtheta ≠ 0 ∧
      dp = phaselessDpdth (dqdvSub G B θ v Bset) (fun i ↦ v i)
          (fun i ↦ reactivePower G B θ v i) *ᵥ dtheta + dpdvSub G B θ v Bset *ᵥ dv ∧
      dq = phaselessDqdth (dpdvSub G B θ v Bset) (fun i ↦ v i)
          (fun i ↦ activePower G B θ v i) *ᵥ dtheta + dqdvSub G B θ v Bset *ᵥ dv ∧
      nrPhaseRetrievalObj (dpdthSub G B θ v Bset) (dpdvSub G B θ v Bset)
        (dqdthSub G B θ v Bset) (dqdvSub G B θ v Bset) dp dq dv dtheta = 0 ∧
      deltaThetaFromActive (phaselessDpdth (dqdvSub G B θ v Bset) (fun i ↦ v i)
          (fun i ↦ reactivePower G B θ v i)) (dpdvSub G B θ v Bset) dp dv = dtheta ∧
      deltaThetaFromReactive (phaselessDqdth (dpdvSub G B θ v Bset) (fun i ↦ v i)
          (fun i ↦ activePower G B θ v i)) (dqdvSub G B θ v Bset) dq dv = dtheta ∧
      recoveredCurrent v θ (complexPower G B θ v) = currentPhasor G B θ v := by
  let G : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦ if i = j then 2 else -1
  let B : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j : Fin 3 ↦ if i = j then -3 else 2
  let θ : Fin 3 → ℝ := ![0, Real.pi / 2, 0]
  let v : Fin 3 → ℝ := ![1, 2, 3]
  let Bset : Finset (Fin 3) := {1, 2}
  let dv : ↥Bset → ℝ := fun _ ↦ 0
  let dtheta : ↥Bset → ℝ := fun i ↦ if i.1 = 1 then 1 / 2 else -1 / 3
  let dp : ↥Bset → ℝ := dpdthSub G B θ v Bset *ᵥ dtheta + dpdvSub G B θ v Bset *ᵥ dv
  let dq : ↥Bset → ℝ := dqdthSub G B θ v Bset *ᵥ dtheta + dqdvSub G B θ v Bset *ᵥ dv
  have hvpos : ∀ i, 0 < v i := fun i ↦ by fin_cases i <;> norm_num [v]
  have hvne : ∀ i, v i ≠ 0 := fun i ↦ (hvpos i).ne'
  have hθmem : ∀ i, θ i ∈ Set.Ioc (-Real.pi) Real.pi := by
    intro i; fin_cases i <;> simp [θ] <;> constructor <;> linarith [Real.pi_pos]
  let b1 : ↥Bset := ⟨1, by simp [Bset]⟩
  let b2 : ↥Bset := ⟨2, by simp [Bset]⟩
  have hbne : b1 ≠ b2 := by decide
  have hdpdth_entries :
      dpdthSub G B θ v Bset b1 b1 = 8 ∧ dpdthSub G B θ v Bset b1 b2 = -6 ∧
      dpdthSub G B θ v Bset b2 b1 = 6 ∧ dpdthSub G B θ v Bset b2 b2 = 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [b1, b2, dpdthSub_apply, dpdth_apply, Fin.sum_univ_three, G, B, θ, v] <;> norm_num
  have hdqdth_entries :
      dqdthSub G B θ v Bset b1 b1 = 16 ∧ dqdthSub G B θ v Bset b1 b2 = -12 ∧
      dqdthSub G B θ v Bset b2 b1 = 12 ∧ dqdthSub G B θ v Bset b2 b2 = -15 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [b1, b2, dqdthSub_apply, dqdth_apply, Fin.sum_univ_three, G, B, θ, v] <;> norm_num
  let hB_equiv : ↥Bset ≃ Fin 2 :=
    { toFun := fun i ↦ if i.1 = 1 then 0 else 1
      invFun := fun j ↦ if j = 0 then b1 else b2
      left_inv := fun ⟨i, hi⟩ ↦ by
        fin_cases i
        · simp [Bset] at hi
        · rfl
        · rfl
      right_inv := fun j ↦ by fin_cases j <;> rfl }
  have hB0 : hB_equiv.symm 0 = b1 := rfl
  have hB1 : hB_equiv.symm 1 = b2 := rfl
  have hdetP : (dpdthSub G B θ v Bset).det ≠ 0 := by
    rw [← Matrix.det_reindex_self hB_equiv (dpdthSub G B θ v Bset), Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hB0, hB1, hdpdth_entries.1, hdpdth_entries.2.1, hdpdth_entries.2.2.1,
      hdpdth_entries.2.2.2]
    norm_num
  have hdetQ : (dqdthSub G B θ v Bset).det ≠ 0 := by
    rw [← Matrix.det_reindex_self hB_equiv (dqdthSub G B θ v Bset), Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hB0, hB1, hdqdth_entries.1, hdqdth_entries.2.1, hdqdth_entries.2.2.1,
      hdqdth_entries.2.2.2]
    norm_num
  have hUnitP : IsUnit (dpdthSub G B θ v Bset) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdetP)
  have hUnitQ : IsUnit (dqdthSub G B θ v Bset) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hdetQ)
  have hsumB : ∀ f : ↥Bset → ℝ, ∑ j : ↥Bset, f j = f b1 + f b2 := fun f ↦ by
    rw [Fintype.sum_equiv hB_equiv f (fun j ↦ f (hB_equiv.symm j)) (fun x ↦ by simp),
      Fin.sum_univ_two, hB0, hB1]
  have hdpne : dp ≠ 0 := fun h ↦ by
    have h1 : (dpdthSub G B θ v Bset *ᵥ dtheta + dpdvSub G B θ v Bset *ᵥ dv) b1 = 0 :=
      congrFun h b1
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, dv, mul_zero, Finset.sum_const_zero,
      add_zero] at h1
    rw [hsumB] at h1
    rw [hdpdth_entries.1, hdpdth_entries.2.1] at h1
    simp [dtheta, b1, b2] at h1; norm_num at h1
  have hdqne : dq ≠ 0 := fun h ↦ by
    have h1 : (dqdthSub G B θ v Bset *ᵥ dtheta + dqdvSub G B θ v Bset *ᵥ dv) b1 = 0 :=
      congrFun h b1
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, dv, mul_zero, Finset.sum_const_zero,
      add_zero] at h1
    rw [hsumB] at h1
    rw [hdqdth_entries.1, hdqdth_entries.2.1] at h1
    simp [dtheta, b1, b2] at h1; norm_num at h1
  have hdthne : dtheta ≠ 0 := fun h ↦ by
    have h1 := congrFun h b1; simp [dtheta, b1] at h1
  refine ⟨G, B, θ, v, Bset, dp, dq, dv, dtheta, hvpos, hθmem,
    fun i ↦ paperAtan2_unitPhaseVec θ i (hθmem i),
    ⟨b1, b2, hbne, by rw [hdpdth_entries.2.1]; norm_num⟩,
    ⟨b1, b2, hbne, by rw [hdqdth_entries.2.1]; norm_num⟩,
    hUnitP, hUnitQ, hdpne, hdqne, hdthne,
    by rw [phaselessDpdth_sub_eq_dpdthSub],
    by rw [phaselessDqdth_sub_eq_dqdthSub],
    (nrPhaseRetrievalObj_eq_zero_iff _ _ _ _ _ _ _ _).mpr ⟨rfl, rfl⟩,
    by rw [phaselessDpdth_sub_eq_dpdthSub]
       exact (eq_deltaThetaFromActive_of_mulVec_eq hUnitP rfl).symm,
    by rw [phaselessDqdth_sub_eq_dqdthSub]
       exact (eq_deltaThetaFromReactive_of_mulVec_eq hUnitQ rfl).symm,
    funext fun i ↦ recoveredCurrent_eq_currentPhasor G B v θ (hvne i) rfl⟩

end Papers.arxiv_2305_09661
