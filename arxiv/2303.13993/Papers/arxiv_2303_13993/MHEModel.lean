module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Girish Nair, Iman Shames,
   "Nonlinear Dual control based on Fast Moving Horizon estimation and Model Predictive Control
   with an observability constraint", arXiv:2303.13993 (v1), https://arxiv.org/abs/2303.13993,
   DOI: https://doi.org/10.1109/CDC45484.2021.9683222. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13993.Defs
public import PaperLib.Optimization.FirstOrder.ConvexGradient
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Analysis.Calculus.Gradient

/-!
# Moving Horizon Parameter Estimation Model and Second-Order Strong Convexity Bridge

Formalization of the finite-horizon state rollout properties, noisy and noise-free Moving Horizon
Parameter Estimation (MHPE) objectives and optimal values, optimality and `C^3` regularity of the
noise-free objective, and the Hessian-matrix characterization of strong convexity on canonical
`Optimization.hessianMatrix` from `arXiv:2303.13993v1` (Sections 3 and 4.1), proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_13993.optCumulativeError`, `Papers.arxiv_2303_13993.optNoiseFreeError`:
  infimal values of the noisy and noise-free MHPE objectives.
* `Papers.arxiv_2303_13993.horizonState_zero`, `horizonState_succ`, `horizonState_zero_eq`,
  `contDiff_horizonState`, `contDiff_horizonPredOutput`: rollout recurrence and joint `C^3`
  regularity by induction on the time step.
* `Papers.arxiv_2303_13993.penalty_trueParam_eq_zero`, `isMinOn_penalty_trueParam`,
  `fderiv_penalty_trueParam_eq_zero`: vanishing, global optimality, and stationarity of the
  penalty function at the true parameter `\bar{p}`.
* `Papers.arxiv_2303_13993.cumulativeError_nonneg`, `noiseFreeError_nonneg`,
  `optCumulativeError_nonneg`, `noiseFreeError_trueParam`, `isMinOn_noiseFreeError_trueParam`,
  `optNoiseFreeError_eq_zero`, `contDiff_cumulativeError`, `contDiff_noiseFreeError`,
  `fderiv_noiseFreeError_trueParam`: optimality, `C^3` regularity, and stationarity at `\bar{p}`.
* `Papers.arxiv_2303_13993.hessianMatrix_sub_smul_posSemidef_iff`,
  `strongConvexOn_of_hessianMatrix_sub_posSemidef`,
  `existsUnique_isMinOn_of_strongConvexOn_compact`: Euclidean Hessian matrix bridge on
  `Optimization.hessianMatrix` and second-order strong convexity uniqueness criterion.

## Source correspondence

* `sample.tex` (`arXiv:2303.13993v1`):
  - Section 4.1:
    `optCumulativeError`, `optNoiseFreeError`, `penalty_trueParam_eq_zero`,
    `isMinOn_penalty_trueParam`, `fderiv_penalty_trueParam_eq_zero`.
  - Section 4.1 unlabelled Lemma (lines 155-166): `noiseFreeError_trueParam`,
    `isMinOn_noiseFreeError_trueParam`, `optNoiseFreeError_eq_zero`,
    `fderiv_noiseFreeError_trueParam`, `contDiff_cumulativeError`, `contDiff_noiseFreeError`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_13993

open Filter PaperLib Set Topology
open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### Penalty function properties at the true parameter -/

section SystemLemmas

variable {nx nu np ny : ℕ}

/-- Any penalty function vanishes at the true parameter `\bar{p}`. -/
@[simp]
theorem penalty_trueParam_eq_zero (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) : θ dyn.trueParam = 0 :=
  θ.eq_zero_on_paramSet dyn.trueParam dyn.trueParam_mem

/-- Any penalty function attains a global minimum at the true parameter `\bar{p}`. -/
theorem isMinOn_penalty_trueParam (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) : IsMinOn θ Set.univ dyn.trueParam := fun p _ ↦ by
  rw [penalty_trueParam_eq_zero dyn θ]
  exact θ.nonneg p

/-- The Fréchet derivative of any penalty function vanishes at the true parameter `\bar{p}`. -/
@[simp]
theorem fderiv_penalty_trueParam_eq_zero (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) : fderiv ℝ θ dyn.trueParam = 0 := by
  have hloc : IsLocalMin θ dyn.trueParam :=
    Filter.Eventually.of_forall fun p ↦ isMinOn_penalty_trueParam dyn θ (mem_univ p)
  exact hloc.fderiv_eq_zero

end SystemLemmas

/-! ### Finite-horizon rollout and MHPE objectives -/

section RolloutAndObjectives

variable {nx nu np ny : ℕ}

/-- Definitional formula for `horizonState`. -/
theorem horizonState_def (dyn : ParamDynamics nx nu np ny) (xInit : EuclideanSpace ℝ (Fin nx))
    {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (p : EuclideanSpace ℝ (Fin np))
    (k : Fin L) :
    horizonState dyn xInit uSeq p k =
      Dynamics.stateRollout (fun _ x u ↦ dyn.f x u p) xInit
        (fun j ↦ if hj : j < L then uSeq ⟨j, hj⟩ else 0) k.1 := rfl

/-- At the initial step `0`, `horizonState` equals `xInit`. -/
@[simp, grind =]
theorem horizonState_zero (dyn : ParamDynamics nx nu np ny) (xInit : EuclideanSpace ℝ (Fin nx))
    {L : ℕ} [NeZero L] (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (p : EuclideanSpace ℝ (Fin np)) :
    horizonState dyn xInit uSeq p 0 = xInit := rfl

/-- One-step recurrence for `horizonState` at index `k + 1 < L`. -/
theorem horizonState_succ (dyn : ParamDynamics nx nu np ny) (xInit : EuclideanSpace ℝ (Fin nx))
    {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (p : EuclideanSpace ℝ (Fin np))
    {k : ℕ} (hk : k + 1 < L) :
    horizonState dyn xInit uSeq p ⟨k + 1, hk⟩ =
      dyn.f (horizonState dyn xInit uSeq p ⟨k, Nat.lt_of_succ_lt hk⟩)
        (uSeq ⟨k, Nat.lt_of_succ_lt hk⟩) p := by
  simp only [horizonState_def, Dynamics.stateRollout_succ]
  have hkL : k < L := Nat.lt_of_succ_lt hk
  simp [hkL]

/-- Starting at the origin under zero control and the true parameter keeps `horizonState` at `0`. -/
theorem horizonState_zero_eq (dyn : ParamDynamics nx nu np ny) {L : ℕ} (k : Fin L) :
    horizonState dyn 0 (0 : Fin L → EuclideanSpace ℝ (Fin nu)) dyn.trueParam k = 0 := by
  rcases k with ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [horizonState_succ dyn 0 0 dyn.trueParam hk, ih (Nat.lt_of_succ_lt hk)]
    simpa using dyn.f_zero

private theorem contDiff_rollout_nat (dyn : ParamDynamics nx nu np ny) (L : ℕ) (k : ℕ) :
    ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
        (Fin L → EuclideanSpace ℝ (Fin nu)) ↦
      Dynamics.stateRollout (fun _ x u ↦ dyn.f x u z.1) z.2.1
        (fun j ↦ if hj : j < L then z.2.2 ⟨j, hj⟩ else 0) k) := by
  induction k with
  | zero =>
    exact contDiff_fst.comp contDiff_snd
  | succ k ih =>
    simp only [Dynamics.stateRollout_succ]
    have hUk : ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
        (Fin L → EuclideanSpace ℝ (Fin nu)) ↦
        if hj : k < L then z.2.2 ⟨k, hj⟩ else 0) := by
      by_cases hk : k < L
      · simp only [hk, ↓reduceDIte]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L ↦ EuclideanSpace ℝ (Fin nu))
          ⟨k, hk⟩).contDiff.comp (contDiff_snd.comp contDiff_snd)
      · simp only [hk, ↓reduceDIte]
        exact contDiff_const
    exact dyn.f_contDiff.comp (ih.prodMk (hUk.prodMk contDiff_fst))

/-- Joint `C^3` regularity of `horizonState` in `(p, xInit, uSeq)`. -/
theorem contDiff_horizonState (dyn : ParamDynamics nx nu np ny) {L : ℕ} (k : Fin L) :
    ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
        (Fin L → EuclideanSpace ℝ (Fin nu)) ↦
      horizonState dyn z.2.1 z.2.2 z.1 k) :=
  contDiff_rollout_nat dyn L k.1

/-- Partial `C^3` regularity of `horizonState` with respect to the parameter `p`. -/
theorem contDiff_horizonState_param (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (k : Fin L) : ContDiff ℝ 3 (fun p ↦ horizonState dyn xInit uSeq p k) :=
  (contDiff_horizonState dyn k).comp
    (contDiff_id.prodMk (contDiff_const (c := (xInit, uSeq))))

/-- Definitional formula for `horizonPredOutput`. -/
theorem horizonPredOutput_def (dyn : ParamDynamics nx nu np ny) (xInit : EuclideanSpace ℝ (Fin nx))
    {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (p : EuclideanSpace ℝ (Fin np))
    (k : Fin L) :
    horizonPredOutput dyn xInit uSeq p k = dyn.h (horizonState dyn xInit uSeq p k) p := rfl

/-- Joint `C^3` regularity of `horizonPredOutput` in `(p, xInit, uSeq)`. -/
theorem contDiff_horizonPredOutput (dyn : ParamDynamics nx nu np ny) {L : ℕ} (k : Fin L) :
    ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
        (Fin L → EuclideanSpace ℝ (Fin nu)) ↦
      horizonPredOutput dyn z.2.1 z.2.2 z.1 k) :=
  dyn.h_contDiff.comp ((contDiff_horizonState dyn k).prodMk contDiff_fst)

/-- Partial `C^3` regularity of `horizonPredOutput` with respect to the parameter `p`. -/
theorem contDiff_horizonPredOutput_param (dyn : ParamDynamics nx nu np ny)
    (xInit : EuclideanSpace ℝ (Fin nx)) {L : ℕ} (uSeq : Fin L → EuclideanSpace ℝ (Fin nu))
    (k : Fin L) : ContDiff ℝ 3 (fun p ↦ horizonPredOutput dyn xInit uSeq p k) :=
  (contDiff_horizonPredOutput dyn k).comp
    (contDiff_id.prodMk (contDiff_const (c := (xInit, uSeq))))

/-- Definitional formula for `cumulativeError`. -/
theorem cumulativeError_def (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (vSeq : Fin L → EuclideanSpace ℝ (Fin ny))
    (p : EuclideanSpace ℝ (Fin np)) :
    cumulativeError dyn θ xInit uSeq vSeq p =
      ∑ k : Fin L, ‖(horizonPredOutput dyn xInit uSeq dyn.trueParam k + vSeq k) -
        horizonPredOutput dyn xInit uSeq p k‖ ^ 2 + θ p := rfl

/-- Definitional formula for `noiseFreeError`. -/
theorem noiseFreeError_def (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (p : EuclideanSpace ℝ (Fin np)) :
    noiseFreeError dyn θ xInit uSeq p = cumulativeError dyn θ xInit uSeq 0 p := rfl

/-- Expanded sum formula for `noiseFreeError`. -/
theorem noiseFreeError_eq_sum (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (p : EuclideanSpace ℝ (Fin np)) :
    noiseFreeError dyn θ xInit uSeq p =
      ∑ k : Fin L, ‖horizonPredOutput dyn xInit uSeq dyn.trueParam k -
        horizonPredOutput dyn xInit uSeq p k‖ ^ 2 + θ p := by
  simp [noiseFreeError_def, cumulativeError_def]

/-- Optimal value `C^*` of the noisy MHPE problem. -/
noncomputable def optCumulativeError (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (vSeq : Fin L → EuclideanSpace ℝ (Fin ny)) : ℝ :=
  sInf (Set.range (cumulativeError dyn θ xInit uSeq vSeq))

/-- Definitional formula for `optCumulativeError`. -/
theorem optCumulativeError_def (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (vSeq : Fin L → EuclideanSpace ℝ (Fin ny)) :
    optCumulativeError dyn θ xInit uSeq vSeq =
      sInf (Set.range (cumulativeError dyn θ xInit uSeq vSeq)) := rfl

/-- Optimal value `\widebar{C}^*` of the noise-free MHPE problem. -/
noncomputable def optNoiseFreeError (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) : ℝ :=
  sInf (Set.range (noiseFreeError dyn θ xInit uSeq))

/-- Definitional formula for `optNoiseFreeError`. -/
theorem optNoiseFreeError_def (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) :
    optNoiseFreeError dyn θ xInit uSeq = sInf (Set.range (noiseFreeError dyn θ xInit uSeq)) := rfl

end RolloutAndObjectives

/-! ### Unlabelled Lemma (Section 4.1): optimality and regularity of `C` and `\bar{C}` -/

section NoiseFreeAndRegularity

variable {nx nu np ny : ℕ}

/-- Non-negativity of the noisy MHPE cumulative output error `C`. -/
theorem cumulativeError_nonneg (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (vSeq : Fin L → EuclideanSpace ℝ (Fin ny))
    (p : EuclideanSpace ℝ (Fin np)) : 0 ≤ cumulativeError dyn θ xInit uSeq vSeq p := by
  rw [cumulativeError_def]
  exact add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (θ.nonneg p)

/-- Non-negativity of the noise-free MHPE cumulative output error `\widebar{C}`. -/
theorem noiseFreeError_nonneg (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (p : EuclideanSpace ℝ (Fin np)) :
    0 ≤ noiseFreeError dyn θ xInit uSeq p :=
  cumulativeError_nonneg dyn θ xInit uSeq 0 p

/-- Lower bound for `Set.range (cumulativeError ...)`. -/
theorem bddBelow_range_cumulativeError (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (vSeq : Fin L → EuclideanSpace ℝ (Fin ny)) :
    BddBelow (Set.range (cumulativeError dyn θ xInit uSeq vSeq)) :=
  ⟨0, by rintro y ⟨p, rfl⟩; exact cumulativeError_nonneg dyn θ xInit uSeq vSeq p⟩

/-- Non-negativity of the optimal noisy MHPE cost `C^*`. -/
theorem optCumulativeError_nonneg (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (vSeq : Fin L → EuclideanSpace ℝ (Fin ny)) :
    0 ≤ optCumulativeError dyn θ xInit uSeq vSeq := by
  rw [optCumulativeError_def]
  exact Real.sInf_nonneg fun y ⟨p, hp⟩ ↦ hp ▸ cumulativeError_nonneg dyn θ xInit uSeq vSeq p

/-- The noise-free cumulative output error vanishes at the true parameter `\bar{p}`. -/
@[simp]
theorem noiseFreeError_trueParam (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) :
    noiseFreeError dyn θ xInit uSeq dyn.trueParam = 0 := by
  simp [noiseFreeError_eq_sum]

/-- The true parameter `\bar{p}` is a global minimizer of the noise-free MHPE problem. -/
theorem isMinOn_noiseFreeError_trueParam (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) :
    IsMinOn (noiseFreeError dyn θ xInit uSeq) Set.univ dyn.trueParam := fun p _ ↦ by
  rw [noiseFreeError_trueParam]
  exact noiseFreeError_nonneg dyn θ xInit uSeq p

/-- The infimal noise-free MHPE cost `\widebar{C}^*` equals zero. -/
@[simp]
theorem optNoiseFreeError_eq_zero (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) :
    optNoiseFreeError dyn θ xInit uSeq = 0 := by
  refine le_antisymm ?_ (optCumulativeError_nonneg dyn θ xInit uSeq 0)
  rw [optNoiseFreeError_def]
  exact csInf_le (bddBelow_range_cumulativeError dyn θ xInit uSeq 0)
    ⟨dyn.trueParam, noiseFreeError_trueParam dyn θ xInit uSeq⟩

private abbrev CumulEnv (nx nu np ny L : ℕ) :=
  EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
    (Fin L → EuclideanSpace ℝ (Fin nu)) × (Fin L → EuclideanSpace ℝ (Fin ny))

private theorem contDiff_cumulativeError_summand (dyn : ParamDynamics nx nu np ny)
    {L : ℕ} (k : Fin L) :
    ContDiff ℝ 3 (fun z : CumulEnv nx nu np ny L ↦
      ‖(horizonPredOutput dyn z.2.1 z.2.2.1 dyn.trueParam k + z.2.2.2 k) -
        horizonPredOutput dyn z.2.1 z.2.2.1 z.1 k‖ ^ 2) := by
  have hproj_u : ContDiff ℝ 3 (fun z : CumulEnv nx nu np ny L ↦ z.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp contDiff_snd)
  have hproj_v : ContDiff ℝ 3 (fun z : CumulEnv nx nu np ny L ↦ z.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp contDiff_snd)
  have hproj_x : ContDiff ℝ 3 (fun z : CumulEnv nx nu np ny L ↦ z.2.1) :=
    contDiff_fst.comp contDiff_snd
  have htrue : ContDiff ℝ 3 (fun z : CumulEnv nx nu np ny L ↦
      horizonPredOutput dyn z.2.1 z.2.2.1 dyn.trueParam k) :=
    (contDiff_horizonPredOutput dyn k).comp (contDiff_const.prodMk (hproj_x.prodMk hproj_u))
  have hv : ContDiff ℝ 3 (fun z : CumulEnv nx nu np ny L ↦ z.2.2.2 k) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L ↦ EuclideanSpace ℝ (Fin ny))
      k).contDiff.comp hproj_v
  have hcur : ContDiff ℝ 3 (fun z : CumulEnv nx nu np ny L ↦
      horizonPredOutput dyn z.2.1 z.2.2.1 z.1 k) :=
    (contDiff_horizonPredOutput dyn k).comp (contDiff_fst.prodMk (hproj_x.prodMk hproj_u))
  exact ((htrue.add hv).sub hcur).norm_sq ℝ

private theorem contDiff_cumulativeError_finset (dyn : ParamDynamics nx nu np ny)
    {L : ℕ} (s : Finset (Fin L)) :
    ContDiff ℝ 3 (fun z : CumulEnv nx nu np ny L ↦
      ∑ k ∈ s, ‖(horizonPredOutput dyn z.2.1 z.2.2.1 dyn.trueParam k + z.2.2.2 k) -
        horizonPredOutput dyn z.2.1 z.2.2.1 z.1 k‖ ^ 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using contDiff_const
  | @insert a s ha ih =>
    have heq : (fun z : CumulEnv nx nu np ny L ↦
      ∑ k ∈ insert a s, ‖(horizonPredOutput dyn z.2.1 z.2.2.1 dyn.trueParam k + z.2.2.2 k) -
        horizonPredOutput dyn z.2.1 z.2.2.1 z.1 k‖ ^ 2) =
      fun z ↦ ‖(horizonPredOutput dyn z.2.1 z.2.2.1 dyn.trueParam a + z.2.2.2 a) -
        horizonPredOutput dyn z.2.1 z.2.2.1 z.1 a‖ ^ 2 +
        ∑ k ∈ s, ‖(horizonPredOutput dyn z.2.1 z.2.2.1 dyn.trueParam k + z.2.2.2 k) -
          horizonPredOutput dyn z.2.1 z.2.2.1 z.1 k‖ ^ 2 := by
      ext z
      exact Finset.sum_insert ha
    rw [heq]
    exact (contDiff_cumulativeError_summand dyn a).add ih

/-- Joint `C^3` regularity of `cumulativeError` in `(p, xInit, uSeq, vSeq)`. -/
theorem contDiff_cumulativeError (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} :
    ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
        (Fin L → EuclideanSpace ℝ (Fin nu)) × (Fin L → EuclideanSpace ℝ (Fin ny)) ↦
      cumulativeError dyn θ z.2.1 z.2.2.1 z.2.2.2 z.1) := by
  have hsum : ContDiff ℝ 3 (fun z : CumulEnv nx nu np ny L ↦
      ∑ k : Fin L, ‖(horizonPredOutput dyn z.2.1 z.2.2.1 dyn.trueParam k + z.2.2.2 k) -
        horizonPredOutput dyn z.2.1 z.2.2.1 z.1 k‖ ^ 2) :=
    contDiff_cumulativeError_finset dyn (L := L) Finset.univ
  have hpen : ContDiff ℝ 3 (fun z : CumulEnv nx nu np ny L ↦ θ z.1) :=
    (θ.contDiff.of_le le_top).comp contDiff_fst
  exact ContDiff.add hsum hpen

/-- Partial `C^3` regularity of `cumulativeError` with respect to `p`. -/
theorem contDiff_cumulativeError_param (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) (vSeq : Fin L → EuclideanSpace ℝ (Fin ny)) :
    ContDiff ℝ 3 (cumulativeError dyn θ xInit uSeq vSeq) := by
  have harg : ContDiff ℝ 3 (fun p : EuclideanSpace ℝ (Fin np) ↦ (p, xInit, uSeq, vSeq)) :=
    contDiff_id.prodMk contDiff_const
  change ContDiff ℝ 3 ((fun z : CumulEnv nx nu np ny L ↦
    cumulativeError dyn θ z.2.1 z.2.2.1 z.2.2.2 z.1) ∘ fun p ↦ (p, xInit, uSeq, vSeq))
  exact (contDiff_cumulativeError dyn θ).comp harg

/-- Joint `C^3` regularity of `noiseFreeError` in `(p, xInit, uSeq)`. -/
theorem contDiff_noiseFreeError (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} :
    ContDiff ℝ 3 (fun z : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
        (Fin L → EuclideanSpace ℝ (Fin nu)) ↦
      noiseFreeError dyn θ z.2.1 z.2.2 z.1) := by
  let g : EuclideanSpace ℝ (Fin np) × EuclideanSpace ℝ (Fin nx) ×
      (Fin L → EuclideanSpace ℝ (Fin nu)) → CumulEnv nx nu np ny L :=
    fun z ↦ (z.1, z.2.1, z.2.2, (0 : Fin L → EuclideanSpace ℝ (Fin ny)))
  have harg : ContDiff ℝ 3 g :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const))
  change ContDiff ℝ 3 ((fun z : CumulEnv nx nu np ny L ↦
    cumulativeError dyn θ z.2.1 z.2.2.1 z.2.2.2 z.1) ∘ g)
  exact (contDiff_cumulativeError dyn θ (L := L)).comp harg

/-- Partial `C^3` regularity of `noiseFreeError` with respect to `p`. -/
theorem contDiff_noiseFreeError_param (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) :
    ContDiff ℝ 3 (noiseFreeError dyn θ xInit uSeq) :=
  contDiff_cumulativeError_param dyn θ xInit uSeq 0

/-- The Fréchet derivative of `\widebar{C}` with respect to `p` vanishes at `\bar{p}`. -/
@[simp]
theorem fderiv_noiseFreeError_trueParam (dyn : ParamDynamics nx nu np ny)
    (θ : PenaltyFunction np dyn.paramSet) {L : ℕ} (xInit : EuclideanSpace ℝ (Fin nx))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin nu)) :
    fderiv ℝ (noiseFreeError dyn θ xInit uSeq) dyn.trueParam = 0 := by
  have hloc : IsLocalMin (noiseFreeError dyn θ xInit uSeq) dyn.trueParam :=
    Filter.Eventually.of_forall fun p ↦
      isMinOn_noiseFreeError_trueParam dyn θ xInit uSeq (mem_univ p)
  exact hloc.fderiv_eq_zero

end NoiseFreeAndRegularity

/-! ### Second-order strong convexity bridge on `Optimization.hessianMatrix` -/

section HessianAndStrongConvexity

private lemma quadForm_hessian_sub_smul {n : ℕ} (F : EuclideanSpace ℝ (Fin n) → ℝ)
    (p v : EuclideanSpace ℝ (Fin n)) (δ : ℝ) :
    star v.ofLp ⬝ᵥ
      ((Optimization.hessianMatrix F p - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ v.ofLp) =
    fderiv ℝ (fderiv ℝ F) p v v - δ * ‖v‖ ^ 2 := by
  have hnorm : v.ofLp ⬝ᵥ v.ofLp = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, sq]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_mul_abs_self (v.ofLp i)).symm
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub,
    ← Optimization.fderiv_fderiv_eq_dotProduct_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul, hnorm]

/-- For a `C^2` function at `p`, `(Optimization.hessianMatrix F p - δ • 1).PosSemidef` is
equivalent to the quadratic lower bound `δ * ‖v‖^2 ≤ D^2 F(p)(v, v)` for all `v`. -/
theorem hessianMatrix_sub_smul_posSemidef_iff {n : ℕ} {F : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n)} (hF : ContDiffAt ℝ 2 F p) (δ : ℝ) :
    (Optimization.hessianMatrix F p - δ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ↔
      ∀ v : EuclideanSpace ℝ (Fin n), δ * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ F) p v v := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hherm :
      (Optimization.hessianMatrix F p - δ • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
    ext i j
    have hsymm : Optimization.hessianMatrix F p j i = Optimization.hessianMatrix F p i j :=
      (Optimization.hessianMatrix_isSymm hF).apply i j
    simp only [Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, star_trivial, hsymm, eq_comm]
  refine ⟨fun ⟨_, hpos⟩ v ↦ ?_, fun hquad ↦ ⟨hherm, fun x ↦ ?_⟩⟩
  · have hv := hpos v.ofLp
    rw [quadForm_hessian_sub_smul] at hv
    linarith
  · have hv := hquad (WithLp.toLp 2 x)
    have hq := quadForm_hessian_sub_smul F p (WithLp.toLp 2 x) δ
    change 0 ≤ star x ⬝ᵥ
      ((Optimization.hessianMatrix F p - δ • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x)
    linarith

/-- Second-order Hessian matrix criterion for strong convexity on a convex set `s`:
if `F` is `C^2` and `Optimization.hessianMatrix F p - m • I` is positive semidefinite for all
`p ∈ s`, then `F` is `m`-strongly convex on `s`. -/
theorem strongConvexOn_of_hessianMatrix_sub_posSemidef {n : ℕ}
    {s : Set (EuclideanSpace ℝ (Fin n))} (hs : Convex ℝ s)
    {F : EuclideanSpace ℝ (Fin n) → ℝ} (hF : ContDiff ℝ 2 F) {m : ℝ}
    (hH : ∀ p ∈ s,
      (Optimization.hessianMatrix F p - m • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef) :
    StrongConvexOn s m F := by
  refine ⟨hs, fun x hx y hy a b ha hb hab ↦ ?_⟩
  let v : EuclideanSpace ℝ (Fin n) := y - x
  let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • v
  let φ : ℝ → ℝ := fun t ↦ F (γ t)
  let g : ℝ → ℝ := fun t ↦ fderiv ℝ F (γ t) v
  let g' : ℝ → ℝ := fun t ↦ fderiv ℝ (fderiv ℝ F) (γ t) v v
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t ↦ by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
  have hF1 : Differentiable ℝ F := hF.differentiable (by decide)
  have hF2 : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) le_rfl).differentiable (by decide)
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt φ (g t) t := fun t _ ↦
    (hF1 (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hg' : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' t) t := fun t _ ↦ by
    have hdf : HasDerivAt (fun s ↦ fderiv ℝ F (γ s)) (fderiv ℝ (fderiv ℝ F) (γ t) v) t :=
      (hF2 (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    have hdf' := hdf.clm_apply (hasDerivAt_const t v)
    simpa only [g, g', map_zero, add_zero] using hdf'
  have hm : ∀ t ∈ Set.Icc (0 : ℝ) 1, m * ‖v‖ ^ 2 ≤ g' t := fun t ht ↦ by
    have hγs : γ t ∈ s := by
      have hcomb : γ t = (1 - t) • x + t • y := by
        simp only [γ, v, smul_sub, sub_smul, one_smul]
        abel
      rw [hcomb]
      exact hs hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact (hessianMatrix_sub_smul_posSemidef_iff (hF.contDiffAt (x := γ t)) m).mp
      (hH (γ t) hγs) v
  have hφ_sc : StrongConvexOn (Set.Icc (0 : ℝ) 1) (m * ‖v‖ ^ 2) φ :=
    PaperLib.Optimization.FirstOrder.strongConvexOn_of_deriv2_ge (convex_Icc 0 1) hg hg' hm
  have hstep := hφ_sc.2 (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    ha hb hab
  have hpt : a • (0 : ℝ) + b • (1 : ℝ) = b := by simp
  have hγb : γ b = a • x + b • y := by
    have ha' : a = 1 - b := by linarith
    rw [ha']
    simp only [γ, v, smul_sub, sub_smul, one_smul]
    abel
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ, v]
  rw [hpt] at hstep
  simp only [φ, hγb, hγ0, hγ1, smul_eq_mul, zero_sub, norm_neg,
    Real.norm_eq_abs, abs_one, one_pow, mul_one, norm_sub_rev x y] at hstep ⊢
  convert hstep using 2
  ring

/-- On any nonempty compact set `K`, a continuous `m`-strongly convex function with `0 < m`
admits a unique minimizer on `K`. -/
theorem existsUnique_isMinOn_of_strongConvexOn_compact {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E} (hK_comp : IsCompact K)
    (hK_ne : K.Nonempty) {F : E → ℝ} {m : ℝ} (hm : 0 < m)
    (hF_sc : StrongConvexOn K m F) (hF_cont : ContinuousOn F K) :
    ∃! pstar : E, pstar ∈ K ∧ IsMinOn F K pstar := by
  obtain ⟨pstar, hpstar_mem, hpstar_min⟩ := hK_comp.exists_isMinOn hK_ne hF_cont
  refine ⟨pstar, ⟨hpstar_mem, hpstar_min⟩, fun q ⟨hq_mem, hq_min⟩ ↦ ?_⟩
  by_contra hne
  have hstrict := (hF_sc.strictConvexOn hm).2 hpstar_mem hq_mem (Ne.symm hne)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hmid_mem : (1 / 2 : ℝ) • pstar + (1 / 2 : ℝ) • q ∈ K :=
    hF_sc.1 hpstar_mem hq_mem (by norm_num) (by norm_num) (by norm_num)
  have hmid_ge : F pstar ≤ F ((1 / 2 : ℝ) • pstar + (1 / 2 : ℝ) • q) := hpstar_min hmid_mem
  have heq : F pstar = F q := le_antisymm (hpstar_min hq_mem) (hq_min hpstar_mem)
  simp only [smul_eq_mul] at hstrict
  linarith

end HessianAndStrongConvexity

end Papers.arxiv_2303_13993

end
