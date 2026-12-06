module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Zheng, Emilie Chouzenoux, Laurent
   Duval, "PENDANTSS: PEnalized Norm-ratios Disentangling Additive Noise, Trend and Sparse
   Spikes", arXiv:2301.01514 (v1), https://arxiv.org/abs/2301.01514v1, DOI:
   https://doi.org/10.1109/LSP.2023.3251891. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.OMinimalKL
public import Papers.arxiv_2301_01514.Convolution
public import Papers.arxiv_2301_01514.SpoqPenalty

import PaperLib.Optimization.GameTheory.VariationalInequality
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# PENDANTSS Composite Objective, KL Property, TR-BC-VMFB Algorithm, and Descent Lemmas

Formalization of the composite objective $\Omega = f + g$, first-order optimality characterization,
$\mathbb{R}_{\mathrm{an}, \exp}$-definability and nonsmooth Kurdyka–Łojasiewicz (KL) property of
$\Omega$, trust-region radius schedule $\rho_{k,i}$ and inner loop termination, inexact subproblem
optimality conditions, existence of subproblem iterates via Hilbert projection, Algorithm 1
(TR-BC-VMFB), majorant metric bounds, and block sufficient-decrease lemmas from Paul Zheng,
Emilie Chouzenoux, and Laurent Duval, *PENDANTSS: PEnalized Norm-ratios Disentangling Additive
Noise, Trend and Sparse Spikes* (`arXiv:2301.01514v1`).

## Main declarations

* `Papers.arxiv_2301_01514.smoothObj`, `Papers.arxiv_2301_01514.grad1SmoothObj`,
  `Papers.arxiv_2301_01514.fderivSmoothObj`, `Papers.arxiv_2301_01514.indicatorObj`,
  `Papers.arxiv_2301_01514.totalObj`,
  `Papers.arxiv_2301_01514.zero_mem_limitingSubdiff_totalObj_iff`: composite objective, partial
  gradients, joint $C^1$-smoothness, and normal-cone / variational inequality criticality.
* `Papers.arxiv_2301_01514.isDefinableFun_spoqPenalty_anExp`,
  `Papers.arxiv_2301_01514.isDefinableEReal_totalObj_anExp`,
  `Papers.arxiv_2301_01514.isSubdiffKLFun_totalObj`: $\mathbb{R}_{\mathrm{an}, \exp}$-definability
  of the SPOQ penalty and composite objective $\Omega$, establishing
  `VariationalAnalysis.IsSubdiffKLFun`.
* `Papers.arxiv_2301_01514.trRadius`,
  `Papers.arxiv_2301_01514.mem_closedBallComplement_trRadius`,
  `Papers.arxiv_2301_01514.mem_closedBallComplement_trRadius_max`: trust-region radius update
  $\rho_{k,i}$ and guaranteed inner loop termination within at most $\mathcal{I}$ trials.
* `Papers.arxiv_2301_01514.IsSignalSubproblemSol`,
  `Papers.arxiv_2301_01514.IsKernelSubproblemSol`,
  `Papers.arxiv_2301_01514.exists_isSignalSubproblemSol_of_closed_convex`,
  `Papers.arxiv_2301_01514.exists_isKernelSubproblemSol_of_closed_convex`: inexact variable-metric
  and Euclidean forward-backward subproblem conditions and existence on closed convex sets.
* `Papers.arxiv_2301_01514.IsTRBCVMFBSeq`, `Papers.arxiv_2301_01514.exists_tr_bc_vmfb_seq`,
  `Papers.arxiv_2301_01514.loewner_lower_and_lipConst2_ge`,
  `Papers.arxiv_2301_01514.loewner_and_lipConst2_bounds_of_bdd`,
  `Papers.arxiv_2301_01514.counterexample_unguarded_lipConst2_zero`,
  `Papers.arxiv_2301_01514.sufficient_decrease_signal`,
  `Papers.arxiv_2301_01514.sufficient_decrease_kernel`,
  `Papers.arxiv_2301_01514.sufficient_decrease_step`: TR-BC-VMFB sequence specification,
  existence, majorant metric Loewner bounds, and block sufficient-decrease inequalities.

## Source correspondence

Anchored to `main.tex` (`arXiv:2301.01514v1`) and
`supplementary_final.tex`:

* `main.tex`, Section II-A, Eq. (5) (`main.tex:202–205`) & Section III-A, Eqs. (10)–(12)
  (`main.tex:241–256`): `smoothObj`, `grad1SmoothObj`, `indicatorObj`, `totalObj`,
  `zero_mem_limitingSubdiff_totalObj_iff`.
* `main.tex`, Section III-B, Algorithm 1 (`main.tex:262–288`), Eq. (16) (`main.tex:314–322`),
  Eq. (17) (`main.tex:324–331`), Eq. (19) (`main.tex:341–348`): `trRadius`,
  `IsSignalSubproblemSol`, `IsKernelSubproblemSol`, `IsTRBCVMFBSeq`.
* `main.tex`, Section III-C, Theorem 1 (`main.tex:358–361`, KL hypothesis):
  `isSubdiffKLFun_totalObj`.
* `supplementary_final.tex`, Lemma 1 (`supplementary_final.tex:131–143`, Eq. (A1)) & Lemma 2
  (`supplementary_final.tex:146–157`, Eqs. (A2)–(A3)): `loewner_and_lipConst2_bounds_of_bdd`,
  `counterexample_unguarded_lipConst2_zero`, `sufficient_decrease_signal`,
  `sufficient_decrease_kernel`, `sufficient_decrease_step`.

## Formalization Notes

* Uses the repaired normalized initial trust-region radius
  $\rho_{k,1} = (\sum_{n=1}^N |s_{n,k}|^q)^{1/q}$ in `trRadius` and safeguarded Lipschitz
  constants `lipConst1`/`lipConst2` with $\Lambda_{\min} > 0$
  (`counterexample_unguarded_lipConst2_zero`; see `README.md#formalization-notes`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2301_01514

/-! ### Section 1: Composite Objective, Smoothness, and Criticality -/

section CompositeObjective

/-- Smooth part $f(\bm{s}, \bm{\pi}) = \rho(\bm{s}, \bm{\pi}) + \lambda \Psi(\bm{s})$ of the
PENDANTSS objective. -/
def smoothObj {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam p q α β η : ℝ)
    (s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) : ℝ :=
  dataFidelity H y s π + lam * spoqPenalty p q α β η s

/-- Definitional unfolding of `smoothObj`. -/
theorem smoothObj_def {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam p q α β η : ℝ)
    (s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    smoothObj H y lam p q α β η s π =
      dataFidelity H y s π + lam * spoqPenalty p q α β η s := by rfl

/-- Partial gradient $\nabla_1 f(\bm{s}, \bm{\pi}) = \nabla_1 \rho(\bm{s}, \bm{\pi}) +
\lambda \nabla \Psi(\bm{s})$ of `smoothObj` with respect to the signal $\bm{s}$. -/
def grad1SmoothObj {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam p q α β η : ℝ)
    (s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    EuclideanSpace ℝ (Fin N) :=
  grad1DataFidelity H y s π + lam • gradSpoqPenalty p q α β η s

/-- Definitional unfolding of `grad1SmoothObj`. -/
theorem grad1SmoothObj_def {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam p q α β η : ℝ)
    (s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    grad1SmoothObj H y lam p q α β η s π =
      grad1DataFidelity H y s π + lam • gradSpoqPenalty p q α β η s := by rfl

/-- Joint continuous linear Fréchet derivative of `(s, π) ↦ smoothObj H y lam p q α β η s π`. -/
def fderivSmoothObj {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam p q α β η : ℝ)
    (s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) →L[ℝ] ℝ :=
  (innerSL ℝ (grad1SmoothObj H y lam p q α β η s π)).comp
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin L))) +
    (innerSL ℝ (grad2DataFidelity H y s π)).comp
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin L)))

/-- Definitional unfolding of `fderivSmoothObj`. -/
theorem fderivSmoothObj_def {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam p q α β η : ℝ)
    (s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    fderivSmoothObj H y lam p q α β η s π =
      (innerSL ℝ (grad1SmoothObj H y lam p q α β η s π)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin L))) +
        (innerSL ℝ (grad2DataFidelity H y s π)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin L))) := by
  rfl

/-- Partial gradient `HasGradientAt` of `s ↦ smoothObj H y lam p q α β η s π`. -/
theorem hasGradientAt_smoothObj_fst {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam : ℝ) {p q α β η : ℝ}
    (hp : 0 < p) (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    (s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    HasGradientAt (fun u ↦ smoothObj H y lam p q α β η u π)
      (grad1SmoothObj H y lam p q α β η s π) s := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasGradientAt_dataFidelity_fst H y s π).hasFDerivAt.add
    ((hasGradientAt_spoqPenalty hp hq hα hβ hη s).hasFDerivAt.const_mul lam)).congr_fderiv ?_
  ext ds
  simp [grad1SmoothObj]

/-- Partial gradient `HasGradientAt` of `π ↦ smoothObj H y lam p q α β η s π`. -/
theorem hasGradientAt_smoothObj_snd {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam p q α β η : ℝ)
    (s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    HasGradientAt (fun ω ↦ smoothObj H y lam p q α β η s ω)
      (grad2DataFidelity H y s π) π :=
  (hasGradientAt_dataFidelity_snd H y s π).add_const (lam * spoqPenalty p q α β η s)

/-- Joint Fréchet derivative `HasFDerivAt` of `(s, π) ↦ smoothObj H y lam p q α β η s π`. -/
theorem hasFDerivAt_smoothObj {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam : ℝ) {p q α β η : ℝ}
    (hp : 0 < p) (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)) :
    HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) ↦
        smoothObj H y lam p q α β η w.1 w.2)
      (fderivSmoothObj H y lam p q α β η z.1 z.2) z := by
  have h1 := hasFDerivAt_dataFidelity H y z
  have h2 := ((hasGradientAt_spoqPenalty hp hq hα hβ hη z.1).hasFDerivAt.comp z
    (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N))
      (EuclideanSpace ℝ (Fin L))).hasFDerivAt).const_mul lam
  refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun ⟨ds, dπ⟩ ↦ ?_)
  change (⟪grad1DataFidelity H y z.1 z.2, ds⟫ + ⟪grad2DataFidelity H y z.1 z.2, dπ⟫) +
      lam * ⟪gradSpoqPenalty p q α β η z.1, ds⟫ =
    ⟪grad1DataFidelity H y z.1 z.2 + lam • gradSpoqPenalty p q α β η z.1, ds⟫ +
      ⟪grad2DataFidelity H y z.1 z.2, dπ⟫
  rw [inner_add_left, inner_smul_left]
  simp only [conj_trivial]
  ring

/-- Joint `C^1` smoothness of `(s, π) ↦ smoothObj H y lam p q α β η s π`. -/
theorem contDiff_smoothObj {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam : ℝ) {p q α β η : ℝ}
    (hp : 0 < p) (hp2 : p < 2) (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) :
    ContDiff ℝ 1
      (fun z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) ↦
        smoothObj H y lam p q α β η z.1 z.2) :=
  ((contDiff_two_dataFidelity H y).of_le (one_le_two : (1 : WithTop ℕ∞) ≤ 2)).add
    (contDiff_const.mul ((contDiff_spoqPenalty hp hp2 hq hα hβ hη).comp contDiff_fst))

/-- Nonsmooth indicator sum $g(\bm{s}, \bm{\pi}) = \iota_{C_1}(\bm{s}) + \iota_{C_2}(\bm{\pi})$. -/
def indicatorObj {N L : ℕ}
    (C₁ : Set (EuclideanSpace ℝ (Fin N))) (C₂ : Set (EuclideanSpace ℝ (Fin L)))
    (s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) : EReal :=
  VariationalAnalysis.charIndicator C₁ s + VariationalAnalysis.charIndicator C₂ π

/-- Definitional unfolding of `indicatorObj`. -/
theorem indicatorObj_def {N L : ℕ}
    (C₁ : Set (EuclideanSpace ℝ (Fin N))) (C₂ : Set (EuclideanSpace ℝ (Fin L)))
    (s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    indicatorObj C₁ C₂ s π =
      VariationalAnalysis.charIndicator C₁ s + VariationalAnalysis.charIndicator C₂ π := by rfl

/-- `indicatorObj C₁ C₂ s π` coincides with the characteristic indicator of `C₁ ×ˢ C₂`. -/
theorem indicatorObj_eq_charIndicator_prod {N L : ℕ}
    (C₁ : Set (EuclideanSpace ℝ (Fin N))) (C₂ : Set (EuclideanSpace ℝ (Fin L)))
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)) :
    indicatorObj C₁ C₂ z.1 z.2 = VariationalAnalysis.charIndicator (C₁ ×ˢ C₂) z := by
  by_cases h1 : z.1 ∈ C₁
  · by_cases h2 : z.2 ∈ C₂
    · simp [indicatorObj, VariationalAnalysis.charIndicator_of_mem, h1, h2]
    · have hnot : z ∉ C₁ ×ˢ C₂ := fun h ↦ h2 h.2
      simp [indicatorObj, VariationalAnalysis.charIndicator_of_mem h1,
        VariationalAnalysis.charIndicator_of_notMem h2,
        VariationalAnalysis.charIndicator_of_notMem hnot]
  · have hnot : z ∉ C₁ ×ˢ C₂ := fun h ↦ h1 h.1
    simp [indicatorObj, VariationalAnalysis.charIndicator_of_notMem h1,
      VariationalAnalysis.charIndicator_of_notMem hnot,
      EReal.top_add_of_ne_bot (VariationalAnalysis.charIndicator_ne_bot C₂ z.2)]

/-- Full composite PENDANTSS objective
$\Omega(\bm{s}, \bm{\pi}) = f(\bm{s}, \bm{\pi}) + g(\bm{s}, \bm{\pi})$. -/
def totalObj {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam p q α β η : ℝ)
    (C₁ : Set (EuclideanSpace ℝ (Fin N))) (C₂ : Set (EuclideanSpace ℝ (Fin L)))
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)) : EReal :=
  (smoothObj H y lam p q α β η z.1 z.2 : EReal) + indicatorObj C₁ C₂ z.1 z.2

/-- Definitional unfolding of `totalObj`. -/
theorem totalObj_def {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam p q α β η : ℝ)
    (C₁ : Set (EuclideanSpace ℝ (Fin N))) (C₂ : Set (EuclideanSpace ℝ (Fin L)))
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)) :
    totalObj H y lam p q α β η C₁ C₂ z =
      (smoothObj H y lam p q α β η z.1 z.2 : EReal) + indicatorObj C₁ C₂ z.1 z.2 := by rfl

/-- `totalObj` never takes the value `⊥`. -/
theorem totalObj_ne_bot {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam p q α β η : ℝ)
    (C₁ : Set (EuclideanSpace ℝ (Fin N))) (C₂ : Set (EuclideanSpace ℝ (Fin L)))
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)) :
    totalObj H y lam p q α β η C₁ C₂ z ≠ ⊥ := by
  rw [totalObj_def, indicatorObj_eq_charIndicator_prod]
  exact EReal.add_ne_bot_iff.2
    ⟨EReal.coe_ne_bot _, VariationalAnalysis.charIndicator_ne_bot (C₁ ×ˢ C₂) z⟩

/-- `totalObj` is finite (`≠ ⊤`) if and only if `z.1 ∈ C₁` and `z.2 ∈ C₂`. -/
theorem totalObj_ne_top_iff {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam p q α β η : ℝ)
    (C₁ : Set (EuclideanSpace ℝ (Fin N))) (C₂ : Set (EuclideanSpace ℝ (Fin L)))
    (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)) :
    totalObj H y lam p q α β η C₁ C₂ z ≠ ⊤ ↔ z.1 ∈ C₁ ∧ z.2 ∈ C₂ := by
  rw [totalObj_def, indicatorObj_eq_charIndicator_prod]
  by_cases hz : z ∈ C₁ ×ˢ C₂
  · rw [VariationalAnalysis.charIndicator_of_mem hz, add_zero]
    exact ⟨fun _ ↦ hz, fun _ ↦ EReal.coe_ne_top _⟩
  · rw [VariationalAnalysis.charIndicator_of_notMem hz,
      EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
    exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h hz⟩

/-- On the feasible set `C₁ ×ˢ C₂`, `totalObj` reduces to `(smoothObj ... : EReal)`. -/
@[simp, grind =]
theorem totalObj_of_mem {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam p q α β η : ℝ)
    {C₁ : Set (EuclideanSpace ℝ (Fin N))} {C₂ : Set (EuclideanSpace ℝ (Fin L))}
    {z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)}
    (hs : z.1 ∈ C₁) (hπ : z.2 ∈ C₂) :
    totalObj H y lam p q α β η C₁ C₂ z = (smoothObj H y lam p q α β η z.1 z.2 : EReal) := by
  have hz : z ∈ C₁ ×ˢ C₂ := ⟨hs, hπ⟩
  rw [totalObj_def, indicatorObj_eq_charIndicator_prod,
    VariationalAnalysis.charIndicator_of_mem hz, add_zero]

/-- Operator-norm bound for a block-decomposed dual functional on `E₁ × E₂`. -/
theorem opNorm_dualPair_le {N L : ℕ}
    (u₁ : EuclideanSpace ℝ (Fin N)) (u₂ : EuclideanSpace ℝ (Fin L)) :
    ‖(innerSL ℝ u₁).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin L))) +
      (innerSL ℝ u₂).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin L)))‖ ≤
      ‖u₁‖ + ‖u₂‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ⟨ds, dπ⟩ ↦ ?_
  change ‖⟪u₁, ds⟫ + ⟪u₂, dπ⟫‖ ≤ (‖u₁‖ + ‖u₂‖) * ‖(ds, dπ)‖
  have h1 : |⟪u₁, ds⟫| ≤ ‖u₁‖ * ‖ds‖ := abs_real_inner_le_norm u₁ ds
  have h2 : |⟪u₂, dπ⟫| ≤ ‖u₂‖ * ‖dπ‖ := abs_real_inner_le_norm u₂ dπ
  have hd1 : ‖ds‖ ≤ ‖(ds, dπ)‖ := norm_fst_le (ds, dπ)
  have hd2 : ‖dπ‖ ≤ ‖(ds, dπ)‖ := norm_snd_le (ds, dπ)
  rw [Real.norm_eq_abs]
  calc |⟪u₁, ds⟫ + ⟪u₂, dπ⟫|
      ≤ |⟪u₁, ds⟫| + |⟪u₂, dπ⟫| := abs_add_le _ _
    _ ≤ ‖u₁‖ * ‖ds‖ + ‖u₂‖ * ‖dπ‖ := add_le_add h1 h2
    _ ≤ ‖u₁‖ * ‖(ds, dπ)‖ + ‖u₂‖ * ‖(ds, dπ)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hd1 (norm_nonneg _))
          (mul_le_mul_of_nonneg_left hd2 (norm_nonneg _))
    _ = (‖u₁‖ + ‖u₂‖) * ‖(ds, dπ)‖ := by ring

/-- Limiting subgradient membership for `totalObj` from limiting normal cone vectors `r₁, r₂`. -/
theorem mem_limitingSubdiff_totalObj_of_normalCone {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam : ℝ) {p q α β η : ℝ}
    (hp : 0 < p) (hp2 : p < 2) (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    {C₁ : Set (EuclideanSpace ℝ (Fin N))} {C₂ : Set (EuclideanSpace ℝ (Fin L))}
    {s : EuclideanSpace ℝ (Fin N)} {π : EuclideanSpace ℝ (Fin L)}
    (hs : s ∈ C₁) (hπ : π ∈ C₂)
    {r₁ : EuclideanSpace ℝ (Fin N)} {r₂ : EuclideanSpace ℝ (Fin L)}
    (hr₁ : innerSL ℝ r₁ ∈ VariationalAnalysis.limitingNormalCone C₁ s)
    (hr₂ : innerSL ℝ r₂ ∈ VariationalAnalysis.limitingNormalCone C₂ π) :
    (innerSL ℝ (grad1SmoothObj H y lam p q α β η s π + r₁)).comp
        (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin L))) +
      (innerSL ℝ (grad2DataFidelity H y s π + r₂)).comp
        (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin L))) ∈
      VariationalAnalysis.limitingSubdiff (totalObj H y lam p q α β η C₁ C₂) (s, π) := by
  have hr₁' : innerSL ℝ r₁ ∈
      VariationalAnalysis.limitingSubdiff (VariationalAnalysis.charIndicator C₁) s :=
    (VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hs).2 hr₁
  have hr₂' : innerSL ℝ r₂ ∈
      VariationalAnalysis.limitingSubdiff (VariationalAnalysis.charIndicator C₂) π :=
    (VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hπ).2 hr₂
  have hprod := VariationalAnalysis.mem_limitingSubdiff_add_prod hr₁' hr₂'
  have hcomm : totalObj H y lam p q α β η C₁ C₂ =
      fun w ↦ indicatorObj C₁ C₂ w.1 w.2 + (smoothObj H y lam p q α β η w.1 w.2 : EReal) :=
    funext fun w ↦ add_comm _ _
  have hind : (fun w : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) ↦
      indicatorObj C₁ C₂ w.1 w.2) =
      fun q_pt ↦ VariationalAnalysis.charIndicator C₁ q_pt.1 +
        VariationalAnalysis.charIndicator C₂ q_pt.2 := rfl
  have heq_clm :
      ((innerSL ℝ (grad1SmoothObj H y lam p q α β η s π + r₁)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin L))) +
        (innerSL ℝ (grad2DataFidelity H y s π + r₂)).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin L)))) -
      fderivSmoothObj H y lam p q α β η s π =
      (innerSL ℝ r₁).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin L))) +
        (innerSL ℝ r₂).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin L))) := by
    refine ContinuousLinearMap.ext fun ⟨ds, dπ⟩ ↦ ?_
    change (⟪grad1SmoothObj H y lam p q α β η s π + r₁, ds⟫ +
        ⟪grad2DataFidelity H y s π + r₂, dπ⟫) -
      (⟪grad1SmoothObj H y lam p q α β η s π, ds⟫ + ⟪grad2DataFidelity H y s π, dπ⟫) =
      ⟪r₁, ds⟫ + ⟪r₂, dπ⟫
    rw [inner_add_left, inner_add_left]
    ring
  rw [hcomm, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
    (contDiff_smoothObj H y lam hp hp2 hq hα hβ hη).contDiffAt,
    (hasFDerivAt_smoothObj H y lam hp hq hα hβ hη (s, π)).fderiv, hind, heq_clm]
  exact hprod

/-- Critical point characterization (`0 ∈ limitingSubdiff Ω (s, π)`) for convex `C₁, C₂` via
block variational inequalities. -/
theorem zero_mem_limitingSubdiff_totalObj_iff {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam : ℝ) {p q α β η : ℝ}
    (hp : 0 < p) (hp2 : p < 2) (hq : 2 ≤ q) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    {C₁ : Set (EuclideanSpace ℝ (Fin N))} {C₂ : Set (EuclideanSpace ℝ (Fin L))}
    (hC₁ : Convex ℝ C₁) (hC₂ : Convex ℝ C₂)
    (s : EuclideanSpace ℝ (Fin N)) (π : EuclideanSpace ℝ (Fin L)) :
    (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) →L[ℝ] ℝ) ∈
        VariationalAnalysis.limitingSubdiff (totalObj H y lam p q α β η C₁ C₂) (s, π) ↔
      s ∈ C₁ ∧ π ∈ C₂ ∧
        (∀ s' ∈ C₁, 0 ≤ ⟪grad1SmoothObj H y lam p q α β η s π, s' - s⟫) ∧
        (∀ π' ∈ C₂, 0 ≤ ⟪grad2DataFidelity H y s π, π' - π⟫) := by
  have hcomm : totalObj H y lam p q α β η C₁ C₂ =
      fun w ↦ VariationalAnalysis.charIndicator (C₁ ×ˢ C₂) w +
        (smoothObj H y lam p q α β η w.1 w.2 : EReal) :=
    funext fun w ↦ by rw [totalObj_def, indicatorObj_eq_charIndicator_prod, add_comm]
  rw [hcomm, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt
    (contDiff_smoothObj H y lam hp hp2 hq hα hβ hη).contDiffAt,
    (hasFDerivAt_smoothObj H y lam hp hq hα hβ hη (s, π)).fderiv, zero_sub]
  constructor
  · intro h
    have hmem : (s, π) ∈ C₁ ×ˢ C₂ := by
      by_contra hnot
      exact h.2.1 (VariationalAnalysis.charIndicator_of_notMem hnot)
    have hnc : -fderivSmoothObj H y lam p q α β η s π ∈
        VariationalAnalysis.frechetNormalCone (C₁ ×ˢ C₂) (s, π) := by
      rw [← VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex
        (hC₁.prod hC₂) hmem,
        ← VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hmem]
      exact h
    have hvi := (VariationalAnalysis.mem_frechetNormalCone_iff_of_convex
      (hC₁.prod hC₂) hmem).1 hnc
    refine ⟨hmem.1, hmem.2, fun s' hs' ↦ ?_, fun π' hπ' ↦ ?_⟩
    · have h1 := hvi (s', π) ⟨hs', hmem.2⟩
      change -(⟪grad1SmoothObj H y lam p q α β η s π, s' - s⟫ +
        ⟪grad2DataFidelity H y s π, π - π⟫) ≤ 0 at h1
      rw [sub_self, inner_zero_right, add_zero, neg_nonpos] at h1
      exact h1
    · have h2 := hvi (s, π') ⟨hmem.1, hπ'⟩
      change -(⟪grad1SmoothObj H y lam p q α β η s π, s - s⟫ +
        ⟪grad2DataFidelity H y s π, π' - π⟫) ≤ 0 at h2
      rw [sub_self, inner_zero_right, zero_add, neg_nonpos] at h2
      exact h2
  · rintro ⟨hs, hπ, hvi₁, hvi₂⟩
    have hmem : (s, π) ∈ C₁ ×ˢ C₂ := ⟨hs, hπ⟩
    rw [VariationalAnalysis.mem_limitingSubdiff_charIndicator_iff_mem_limitingNormalCone hmem,
      VariationalAnalysis.limitingNormalCone_eq_frechetNormalCone_of_convex (hC₁.prod hC₂) hmem,
      VariationalAnalysis.mem_frechetNormalCone_iff_of_convex (hC₁.prod hC₂) hmem]
    rintro ⟨s', π'⟩ ⟨hs', hπ'⟩
    change -(⟪grad1SmoothObj H y lam p q α β η s π, s' - s⟫ +
      ⟪grad2DataFidelity H y s π, π' - π⟫) ≤ 0
    linarith [hvi₁ s' hs', hvi₂ π' hπ']

end CompositeObjective

/-! ### Section 2: $\mathbb{R}_{\mathrm{an}, \exp}$-Definability and Nonsmooth KL Property -/

section KLProperty

private lemma isDefinableFun_finset_sum {D : Real.OMinimalStructure} {n : ℕ}
    {U : Set (Fin n → ℝ)} (hU : D.IsDefinable U) {ι : Type*} (s : Finset ι)
    {f : ι → (Fin n → ℝ) → ℝ} (hf : ∀ i ∈ s, D.IsDefinableFun U (f i)) :
    D.IsDefinableFun U (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (Real.OMinimalStructure.IsDefinableFun.const hU 0).congr fun _ _ ↦ by simp
  | insert a s ha ih =>
    exact ((hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr fun _ _ ↦ by
        simp [Finset.sum_insert ha]

private lemma isDefinableFun_comp_vec1 {D : Real.OMinimalStructure} {n : ℕ}
    {U : Set (Fin n → ℝ)} {V : Set (Fin 1 → ℝ)}
    {f : (Fin n → ℝ) → ℝ} {g : (Fin 1 → ℝ) → ℝ}
    (hg : D.IsDefinableFun V g) (hf : D.IsDefinableFun U f) (hUV : ∀ x ∈ U, ![f x] ∈ V) :
    D.IsDefinableFun U (fun x ↦ g ![f x]) :=
  hg.comp_map (f := fun x ↦ ![f x])
    ⟨hf.definable_domain, fun i ↦ by fin_cases i; exact hf⟩ hUV

private lemma isDefinableFun_rpow_nonneg_anExp (r : ℝ) :
    Real.anExpOMinimalStructure.IsDefinableFun {x : Fin 1 → ℝ | 0 ≤ x 0}
      (fun x ↦ (x 0) ^ r) := by
  let D := Real.anExpOMinimalStructure
  have hr : r ∈ D.definableExponents := by
    rw [Real.definableExponents_anExpOMinimalStructure]; exact Set.mem_univ r
  let U₁ : Set (Fin 1 → ℝ) := {x | 0 < x 0}
  let U₂ : Set (Fin 1 → ℝ) := {x | x 0 = 0}
  have hU₁ : D.IsDefinable U₁ := Real.OMinimalStructure.IsDefinable.const_lt_coord D 0 0
  have hU₂ : D.IsDefinable U₂ :=
    (Real.OMinimalStructure.IsDefinable.poly_zero D (MvPolynomial.X 0)).of_eq
      (Set.ext fun x ↦ by simp [U₂])
  have hf₁ : D.IsDefinableFun U₁ (fun x ↦ (x 0) ^ r) :=
    Real.OMinimalStructure.isDefinableFun_rpow_Ioi_zero_of_mem_definableExponents hr
  have hf₂ : D.IsDefinableFun U₂ (fun _ ↦ (0 : ℝ) ^ r) :=
    Real.OMinimalStructure.IsDefinableFun.const hU₂ ((0 : ℝ) ^ r)
  have hunion : U₁ ∪ U₂ = {x : Fin 1 → ℝ | 0 ≤ x 0} := by
    ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, U₁, U₂, le_iff_lt_or_eq, eq_comm]
  rw [← hunion]
  exact hf₁.glue hf₂ (fun _ _ ↦ rfl) (fun x hx ↦ by rw [hx.1])

/-- The SPOQ penalty `spoqPenalty p q α β η` pulled back to `Fin N → ℝ` is globally definable in
$\mathbb{R}_{\mathrm{an}, \exp}$ (`Real.anExpOMinimalStructure`). -/
theorem isDefinableFun_spoqPenalty_anExp {N : ℕ} {p q α β η : ℝ}
    (hp : 0 < p) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) :
    Real.anExpOMinimalStructure.IsDefinableFun Set.univ
      (fun x : Fin N → ℝ ↦ spoqPenalty p q α β η ((WithLp.equiv 2 (Fin N → ℝ)).symm x)) := by
  let D := Real.anExpOMinimalStructure
  have hU : D.IsDefinable (Set.univ : Set (Fin N → ℝ)) :=
    Real.OMinimalStructure.IsDefinable.univ D N
  have hlog := Real.isDefinableFun_log_anExpOMinimalStructure
  have hp_term : ∀ n : Fin N, D.IsDefinableFun Set.univ
      (fun x : Fin N → ℝ ↦ (x n ^ 2 + α ^ 2) ^ (p / 2) - α ^ p) := fun n ↦ by
    have hxn := Real.OMinimalStructure.IsDefinableFun.proj hU n
    have hbase : D.IsDefinableFun Set.univ (fun x : Fin N → ℝ ↦ x n ^ 2 + α ^ 2) :=
      ((hxn.mul hxn).add (Real.OMinimalStructure.IsDefinableFun.const hU (α ^ 2))).congr
        (fun x _ ↦ by ring)
    have hrpow := isDefinableFun_comp_vec1 (isDefinableFun_rpow_nonneg_anExp (p / 2)) hbase
      (fun x _ ↦ by simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero]; positivity)
    exact hrpow.sub (Real.OMinimalStructure.IsDefinableFun.const hU (α ^ p))
  have hDp_inner : D.IsDefinableFun Set.univ
      (fun x : Fin N → ℝ ↦
        ellPAlphaPow p α ((WithLp.equiv 2 (Fin N → ℝ)).symm x) + β ^ p) :=
    ((isDefinableFun_finset_sum hU Finset.univ fun n _ ↦ hp_term n).add
      (Real.OMinimalStructure.IsDefinableFun.const hU (β ^ p))).congr
        (fun x _ ↦ by rw [ellPAlphaPow_def]; rfl)
  have hlog_p : D.IsDefinableFun Set.univ
      (fun x : Fin N → ℝ ↦
        (1 / p) * Real.log (ellPAlphaPow p α ((WithLp.equiv 2 (Fin N → ℝ)).symm x) + β ^ p)) :=
    (Real.OMinimalStructure.IsDefinableFun.const hU (1 / p)).mul
      (isDefinableFun_comp_vec1 hlog hDp_inner fun x _ ↦
        ellPAlphaPow_add_rpow_pos hp hα hβ _)
  have hq_term : ∀ n : Fin N, D.IsDefinableFun Set.univ
      (fun x : Fin N → ℝ ↦ |x n| ^ q) := fun n ↦ by
    have habs : D.IsDefinableFun Set.univ (fun x : Fin N → ℝ ↦ |x n|) :=
      ((Real.OMinimalStructure.IsDefinableFun.proj hU n).abs).congr
        (fun x _ ↦ abs_eq_max_neg.symm)
    exact isDefinableFun_comp_vec1 (isDefinableFun_rpow_nonneg_anExp q) habs
      (fun x _ ↦ by simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero]; exact abs_nonneg (x n))
  have hDq_inner : D.IsDefinableFun Set.univ
      (fun x : Fin N → ℝ ↦ ellQEtaPow q η ((WithLp.equiv 2 (Fin N → ℝ)).symm x)) :=
    ((Real.OMinimalStructure.IsDefinableFun.const hU (η ^ q)).add
      (isDefinableFun_finset_sum hU Finset.univ fun n _ ↦ hq_term n)).congr
        (fun x _ ↦ by rw [ellQEtaPow_def]; rfl)
  have hlog_q : D.IsDefinableFun Set.univ
      (fun x : Fin N → ℝ ↦
        (1 / q) * Real.log (ellQEtaPow q η ((WithLp.equiv 2 (Fin N → ℝ)).symm x))) :=
    (Real.OMinimalStructure.IsDefinableFun.const hU (1 / q)).mul
      (isDefinableFun_comp_vec1 hlog hDq_inner fun x _ ↦ ellQEtaPow_pos q hη _)
  exact (hlog_p.sub hlog_q).congr fun x _ ↦
    (spoqPenalty_eq_sub_log hp hα hβ hη ((WithLp.equiv 2 (Fin N → ℝ)).symm x)).symm

/-- When `C₁` and `C₂` are semialgebraic, the composite objective `totalObj` pulled back along
`prodLpEquiv N L` is `VariationalAnalysis.IsDefinableEReal Real.anExpOMinimalStructure`. -/
theorem isDefinableEReal_totalObj_anExp {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam : ℝ) {p q α β η : ℝ}
    (hp : 0 < p) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    {C₁ : Set (EuclideanSpace ℝ (Fin N))} {C₂ : Set (EuclideanSpace ℝ (Fin L))}
    (hC₁_sa : TauCeti.IsSemialgebraic ((WithLp.equiv 2 (Fin N → ℝ)) '' C₁))
    (hC₂_sa : TauCeti.IsSemialgebraic ((WithLp.equiv 2 (Fin L → ℝ)) '' C₂)) :
    VariationalAnalysis.IsDefinableEReal Real.anExpOMinimalStructure
      (fun z : Fin (N + L) → ℝ ↦
        totalObj H y lam p q α β η C₁ C₂ (prodLpEquiv N L z)) := by
  let D := Real.anExpOMinimalStructure
  have hfid : VariationalAnalysis.IsDefinableEReal D
      (fun z : Fin (N + L) → ℝ ↦
        (dataFidelity H y (prodLpEquiv N L z).1 (prodLpEquiv N L z).2 : EReal)) :=
    VariationalAnalysis.isDefinableEReal_of_isSemialgebraicEReal D
      (isSemialgebraicEReal_dataFidelity H y)
  have hspoq_x : D.IsDefinableFun Set.univ
      (fun x : Fin N → ℝ ↦
        lam * spoqPenalty p q α β η ((WithLp.equiv 2 (Fin N → ℝ)).symm x)) :=
    (Real.OMinimalStructure.IsDefinableFun.const
      (Real.OMinimalStructure.IsDefinable.univ D N) lam).mul
      (isDefinableFun_spoqPenalty_anExp hp hα hβ hη)
  have hspoq : VariationalAnalysis.IsDefinableEReal D
      (fun z : Fin (N + L) → ℝ ↦
        (lam * spoqPenalty p q α β η (prodLpEquiv N L z).1 : EReal)) := by
    convert VariationalAnalysis.isDefinableEReal_preimage_coord
      (VariationalAnalysis.isDefinableEReal_coe hspoq_x) (Fin.castAdd L) using 1
    ext z
    simp [prodLpEquiv_fst, Function.comp_def]
  have hC₁_def : D.IsDefinable ((WithLp.equiv 2 (Fin N → ℝ)) '' C₁) :=
    VariationalAnalysis.isDefinable_of_isSemialgebraic D hC₁_sa
  have hC₂_def : D.IsDefinable ((WithLp.equiv 2 (Fin L → ℝ)) '' C₂) :=
    VariationalAnalysis.isDefinable_of_isSemialgebraic D hC₂_sa
  have hprod_def : D.IsDefinable
      {z : Fin (N + L) → ℝ | prodLpEquiv N L z ∈ C₁ ×ˢ C₂} := by
    refine ((hC₁_def.preimage_coord (Fin.castAdd L)).inter
      (hC₂_def.preimage_coord (Fin.natAdd N))).of_eq (Set.ext fun z ↦ ?_)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod]
    refine ⟨fun ⟨⟨s, hs, hseq⟩, ⟨π, hπ, hπeq⟩⟩ ↦ ⟨?_, ?_⟩,
      fun ⟨hs, hπ⟩ ↦
        ⟨⟨(prodLpEquiv N L z).1, hs, by simp [prodLpEquiv_fst, Function.comp_def]⟩,
         ⟨(prodLpEquiv N L z).2, hπ, by simp [prodLpEquiv_snd, Function.comp_def]⟩⟩⟩
    · have : (prodLpEquiv N L z).1 = s :=
        (WithLp.equiv 2 (Fin N → ℝ)).injective
          (by rw [prodLpEquiv_fst, (WithLp.equiv 2 (Fin N → ℝ)).apply_symm_apply]; exact hseq.symm)
      rwa [this]
    · have : (prodLpEquiv N L z).2 = π :=
        (WithLp.equiv 2 (Fin L → ℝ)).injective
          (by rw [prodLpEquiv_snd, (WithLp.equiv 2 (Fin L → ℝ)).apply_symm_apply]; exact hπeq.symm)
      rwa [this]
  have hind : VariationalAnalysis.IsDefinableEReal D
      (fun z : Fin (N + L) → ℝ ↦
        indicatorObj C₁ C₂ (prodLpEquiv N L z).1 (prodLpEquiv N L z).2) := by
    convert VariationalAnalysis.isDefinableEReal_charIndicator hprod_def using 1
    ext z
    rw [indicatorObj_eq_charIndicator_prod]
    by_cases hz : prodLpEquiv N L z ∈ C₁ ×ˢ C₂
    · rw [VariationalAnalysis.charIndicator_of_mem hz,
        VariationalAnalysis.charIndicator_of_mem (S := {z | prodLpEquiv N L z ∈ C₁ ×ˢ C₂}) hz]
    · rw [VariationalAnalysis.charIndicator_of_notMem hz,
        VariationalAnalysis.charIndicator_of_notMem (S := {z | prodLpEquiv N L z ∈ C₁ ×ˢ C₂}) hz]
  convert VariationalAnalysis.isDefinableEReal_add
    (VariationalAnalysis.isDefinableEReal_add hfid hspoq) hind using 1
  ext z
  simp only [totalObj_def, smoothObj_def, EReal.coe_add, EReal.coe_mul, add_assoc]

/-- **Nonsmooth Kurdyka–Łojasiewicz property of the PENDANTSS objective**: for any semialgebraic
constraint sets `C₁, C₂` and valid SPOQ parameters, `totalObj H y lam p q α β η C₁ C₂` satisfies
`VariationalAnalysis.IsSubdiffKLFun`. -/
theorem isSubdiffKLFun_totalObj {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam : ℝ) {p q α β η : ℝ}
    (hp : 0 < p) (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η)
    {C₁ : Set (EuclideanSpace ℝ (Fin N))} {C₂ : Set (EuclideanSpace ℝ (Fin L))}
    (hC₁_sa : TauCeti.IsSemialgebraic ((WithLp.equiv 2 (Fin N → ℝ)) '' C₁))
    (hC₂_sa : TauCeti.IsSemialgebraic ((WithLp.equiv 2 (Fin L → ℝ)) '' C₂)) :
    VariationalAnalysis.IsSubdiffKLFun (totalObj H y lam p q α β η C₁ C₂) :=
  VariationalAnalysis.isSubdiffKLFun_of_isAnExpDefinableEReal_comp (prodLpEquiv N L)
    (isDefinableEReal_totalObj_anExp H y lam hp hα hβ hη hC₁_sa hC₂_sa)

end KLProperty

/-! ### Section 3: Trust-Region Radius Schedule and Inner Loop Termination -/

section TrustRegionRadius

/-- Trust-region radius $\rho_{k,i}$ for trial $i \in \{1, \dots, I_{\max}\}$:
$\rho_{k,1} = (\sum_{n=1}^N |s_{k,n}|^q)^{1/q}$ when $1 < I_{\max}$,
$\rho_{k,i} = \theta^{i-1} (\sum_{n=1}^N |s_{k,n}|^q)^{1/q}$ for $1 \le i < I_{\max}$, and
$\rho_{k,i} = 0$ for $i \ge I_{\max}$. -/
def trRadius {N : ℕ} (I_max : ℕ) (θ q : ℝ) (sk : EuclideanSpace ℝ (Fin N)) (i : ℕ) : ℝ :=
  if I_max ≤ i then 0
  else θ ^ (i - 1) * (∑ n : Fin N, |sk n| ^ q) ^ (1 / q)

/-- Definitional unfolding of `trRadius`. -/
theorem trRadius_def {N : ℕ} (I_max : ℕ) (θ q : ℝ) (sk : EuclideanSpace ℝ (Fin N)) (i : ℕ) :
    trRadius I_max θ q sk i =
      if I_max ≤ i then 0
      else θ ^ (i - 1) * (∑ n : Fin N, |sk n| ^ q) ^ (1 / q) := by rfl

/-- Nonnegativity of `trRadius` when `0 ≤ θ`. -/
theorem trRadius_nonneg {N : ℕ} (I_max : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) (q : ℝ)
    (sk : EuclideanSpace ℝ (Fin N)) (i : ℕ) :
    0 ≤ trRadius I_max θ q sk i := by
  dsimp only [trRadius]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg hθ _)
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q) _)

/-- At $i = 1 < I_{\max}$, `trRadius` equals the $\ell_q$ norm $(\sum_n |s_{k,n}|^q)^{1/q}$. -/
theorem trRadius_one {N : ℕ} {I_max : ℕ} (hI : 1 < I_max) (θ q : ℝ)
    (sk : EuclideanSpace ℝ (Fin N)) :
    trRadius I_max θ q sk 1 = (∑ n : Fin N, |sk n| ^ q) ^ (1 / q) := by
  dsimp only [trRadius]
  split_ifs with h
  · omega
  · simp

/-- Geometric decay $\rho_{k, i+1} = \theta \rho_{k,i}$ for $1 \le i$ and $i + 1 < I_{\max}$. -/
theorem trRadius_succ_of_lt {N : ℕ} {I_max : ℕ} (θ q : ℝ)
    (sk : EuclideanSpace ℝ (Fin N)) {i : ℕ} (hi1 : 1 ≤ i) (hi_lt : i + 1 < I_max) :
    trRadius I_max θ q sk (i + 1) = θ * trRadius I_max θ q sk i := by
  dsimp only [trRadius]
  rw [ite_eq_right (fun h ↦ absurd h (by omega)), ite_eq_right (fun h ↦ absurd h (by omega))]
  have hsub : i + 1 - 1 = (i - 1) + 1 := by omega
  rw [hsub, pow_succ']
  ring

/-- At the terminal trial $i = I_{\max}$, `trRadius` vanishes: $\rho_{k, I_{\max}} = 0$. -/
@[simp, grind =]
theorem trRadius_max {N : ℕ} (I_max : ℕ) (θ q : ℝ) (sk : EuclideanSpace ℝ (Fin N)) :
    trRadius I_max θ q sk I_max = 0 := by
  simp [trRadius]

/-- For every trial $i \in \mathbb{N}$ with $0 < q$ and $0 \le \theta \le 1$, the current iterate
`sk` always lies in `closedBallComplement q (trRadius I_max θ q sk i)`. -/
theorem mem_closedBallComplement_trRadius {N : ℕ} (I_max : ℕ) {θ q : ℝ}
    (hq : 0 < q) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (sk : EuclideanSpace ℝ (Fin N)) (i : ℕ) :
    sk ∈ closedBallComplement q (trRadius I_max θ q sk i) := by
  dsimp only [trRadius]
  split_ifs with hI
  · rw [closedBallComplement_zero hq]; exact Set.mem_univ sk
  · refine mem_closedBallComplement_of_le_lqqNorm hq
      (mul_nonneg (pow_nonneg hθ0 _)
        (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q) _))
      sk ?_
    have hpow : θ ^ (i - 1) ≤ 1 := pow_le_one₀ hθ0 hθ1
    have hnorm_nn : 0 ≤ (∑ n : Fin N, |sk n| ^ q) ^ (1 / q) :=
      Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) q) _
    calc θ ^ (i - 1) * (∑ n : Fin N, |sk n| ^ q) ^ (1 / q)
        ≤ 1 * (∑ n : Fin N, |sk n| ^ q) ^ (1 / q) :=
          mul_le_mul_of_nonneg_right hpow hnorm_nn
      _ = (∑ n : Fin N, |sk n| ^ q) ^ (1 / q) := one_mul _

/-- Guaranteed trust-region inner loop termination: at $i = I_{\max}$, every candidate signal
`s'` belongs to `closedBallComplement q (trRadius I_max θ q sk I_max)`. -/
theorem mem_closedBallComplement_trRadius_max {N : ℕ} (I_max : ℕ) {θ q : ℝ} (hq : 0 < q)
    (sk s' : EuclideanSpace ℝ (Fin N)) :
    s' ∈ closedBallComplement q (trRadius I_max θ q sk I_max) := by
  rw [trRadius_max, closedBallComplement_zero hq]
  exact Set.mem_univ s'

end TrustRegionRadius

/-! ### Section 4: Inexact Subproblem Optimality Conditions and Existence -/

section SubproblemConditions

/-- Inexact first-order optimality conditions (`main.tex` Eq. (17)) for the signal subproblem at
iterate `(sk, πk)` with trust-region radius `ρ`, Lipschitz constant `Λ₁`, step size `γ_s`, and
relative error tolerance `κ₁`. -/
def IsSignalSubproblemSol {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam p q α β η Λ₁ ρ γ_s κ₁ : ℝ)
    (C₁ : Set (EuclideanSpace ℝ (Fin N)))
    (sk : EuclideanSpace ℝ (Fin N)) (πk : EuclideanSpace ℝ (Fin L))
    (s' : EuclideanSpace ℝ (Fin N)) : Prop :=
  s' ∈ C₁ ∧
    inner ℝ (grad1SmoothObj H y lam p q α β η sk πk) (s' - sk) +
      γ_s⁻¹ * mmNormSq Λ₁ lam p q α β η ρ sk (s' - sk) ≤ 0 ∧
    ∃ r₁ : EuclideanSpace ℝ (Fin N),
      innerSL ℝ r₁ ∈ VariationalAnalysis.limitingNormalCone C₁ s' ∧
        ‖grad1SmoothObj H y lam p q α β η sk πk + r₁‖ ≤
          κ₁ * mmNorm Λ₁ lam p q α β η ρ sk (s' - sk)

/-- Definitional unfolding of `IsSignalSubproblemSol`. -/
theorem isSignalSubproblemSol_def {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (lam p q α β η Λ₁ ρ γ_s κ₁ : ℝ)
    (C₁ : Set (EuclideanSpace ℝ (Fin N)))
    (sk : EuclideanSpace ℝ (Fin N)) (πk : EuclideanSpace ℝ (Fin L))
    (s' : EuclideanSpace ℝ (Fin N)) :
    IsSignalSubproblemSol H y lam p q α β η Λ₁ ρ γ_s κ₁ C₁ sk πk s' =
      (s' ∈ C₁ ∧
        inner ℝ (grad1SmoothObj H y lam p q α β η sk πk) (s' - sk) +
          γ_s⁻¹ * mmNormSq Λ₁ lam p q α β η ρ sk (s' - sk) ≤ 0 ∧
        ∃ r₁ : EuclideanSpace ℝ (Fin N),
          innerSL ℝ r₁ ∈ VariationalAnalysis.limitingNormalCone C₁ s' ∧
            ‖grad1SmoothObj H y lam p q α β η sk πk + r₁‖ ≤
              κ₁ * mmNorm Λ₁ lam p q α β η ρ sk (s' - sk)) := by rfl

/-- Characterization equivalence for `IsSignalSubproblemSol`. -/
@[grind =]
theorem isSignalSubproblemSol_iff {N L : ℕ}
    {H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)} {lam p q α β η Λ₁ ρ γ_s κ₁ : ℝ}
    {C₁ : Set (EuclideanSpace ℝ (Fin N))}
    {sk : EuclideanSpace ℝ (Fin N)} {πk : EuclideanSpace ℝ (Fin L)}
    {s' : EuclideanSpace ℝ (Fin N)} :
    IsSignalSubproblemSol H y lam p q α β η Λ₁ ρ γ_s κ₁ C₁ sk πk s' ↔
      s' ∈ C₁ ∧
        inner ℝ (grad1SmoothObj H y lam p q α β η sk πk) (s' - sk) +
          γ_s⁻¹ * mmNormSq Λ₁ lam p q α β η ρ sk (s' - sk) ≤ 0 ∧
        ∃ r₁ : EuclideanSpace ℝ (Fin N),
          innerSL ℝ r₁ ∈ VariationalAnalysis.limitingNormalCone C₁ s' ∧
            ‖grad1SmoothObj H y lam p q α β η sk πk + r₁‖ ≤
              κ₁ * mmNorm Λ₁ lam p q α β η ρ sk (s' - sk) := by exact Iff.rfl

/-- Inexact first-order optimality conditions (`main.tex` Eq. (19)) for the kernel subproblem at
updated signal `s_next` and current kernel `πk` with Lipschitz constant `Λ₂`, step size `γ_π`, and
relative error tolerance `κ₂`. -/
def IsKernelSubproblemSol {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (Λ₂ γ_π κ₂ : ℝ)
    (C₂ : Set (EuclideanSpace ℝ (Fin L)))
    (s_next : EuclideanSpace ℝ (Fin N)) (πk : EuclideanSpace ℝ (Fin L))
    (π' : EuclideanSpace ℝ (Fin L)) : Prop :=
  π' ∈ C₂ ∧
    inner ℝ (grad2DataFidelity H y s_next πk) (π' - πk) +
      γ_π⁻¹ * Λ₂ * ‖π' - πk‖ ^ 2 ≤ 0 ∧
    ∃ r₂ : EuclideanSpace ℝ (Fin L),
      innerSL ℝ r₂ ∈ VariationalAnalysis.limitingNormalCone C₂ π' ∧
        ‖grad2DataFidelity H y s_next πk + r₂‖ ≤ κ₂ * Real.sqrt Λ₂ * ‖π' - πk‖

/-- Definitional unfolding of `IsKernelSubproblemSol`. -/
theorem isKernelSubproblemSol_def {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) (Λ₂ γ_π κ₂ : ℝ)
    (C₂ : Set (EuclideanSpace ℝ (Fin L)))
    (s_next : EuclideanSpace ℝ (Fin N)) (πk : EuclideanSpace ℝ (Fin L))
    (π' : EuclideanSpace ℝ (Fin L)) :
    IsKernelSubproblemSol H y Λ₂ γ_π κ₂ C₂ s_next πk π' =
      (π' ∈ C₂ ∧
        inner ℝ (grad2DataFidelity H y s_next πk) (π' - πk) +
          γ_π⁻¹ * Λ₂ * ‖π' - πk‖ ^ 2 ≤ 0 ∧
        ∃ r₂ : EuclideanSpace ℝ (Fin L),
          innerSL ℝ r₂ ∈ VariationalAnalysis.limitingNormalCone C₂ π' ∧
            ‖grad2DataFidelity H y s_next πk + r₂‖ ≤ κ₂ * Real.sqrt Λ₂ * ‖π' - πk‖) := by rfl

/-- Characterization equivalence for `IsKernelSubproblemSol`. -/
@[grind =]
theorem isKernelSubproblemSol_iff {N L : ℕ}
    {H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)} {Λ₂ γ_π κ₂ : ℝ}
    {C₂ : Set (EuclideanSpace ℝ (Fin L))}
    {s_next : EuclideanSpace ℝ (Fin N)} {πk : EuclideanSpace ℝ (Fin L)}
    {π' : EuclideanSpace ℝ (Fin L)} :
    IsKernelSubproblemSol H y Λ₂ γ_π κ₂ C₂ s_next πk π' ↔
      π' ∈ C₂ ∧
        inner ℝ (grad2DataFidelity H y s_next πk) (π' - πk) +
          γ_π⁻¹ * Λ₂ * ‖π' - πk‖ ^ 2 ≤ 0 ∧
        ∃ r₂ : EuclideanSpace ℝ (Fin L),
          innerSL ℝ r₂ ∈ VariationalAnalysis.limitingNormalCone C₂ π' ∧
            ‖grad2DataFidelity H y s_next πk + r₂‖ ≤ κ₂ * Real.sqrt Λ₂ * ‖π' - πk‖ := by
  exact Iff.rfl

/-- Any point `s' ∈ C₁` satisfying the `mmMetricOp`-weighted variational inequality
`inner ℝ (sk - s') (mmMetricOp ... sk (z - s')) - γ_s * inner ℝ grad1 (z - s') ≤ 0` for all
`z ∈ C₁` satisfies `IsSignalSubproblemSol` whenever `γ_s⁻¹ * Real.sqrt w_max ≤ κ₁` and
`mmDiagWeight ... n ≤ w_max`. -/
theorem isSignalSubproblemSol_of_weighted_vi {N L : ℕ}
    {H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)} {lam p q α β η Λ₁ ρ γ_s κ₁ w_max : ℝ}
    (hΛ₁ : 0 < Λ₁) (hlam : 0 ≤ lam) (hp : 0 < p) (hq : 2 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (hγ : 0 < γ_s) (hw_pos : 0 < w_max)
    {C₁ : Set (EuclideanSpace ℝ (Fin N))} (hC₁ : Convex ℝ C₁)
    {sk : EuclideanSpace ℝ (Fin N)} (hsk : sk ∈ C₁)
    (hw_le : ∀ n : Fin N, mmDiagWeight Λ₁ lam p q α β η ρ sk n ≤ w_max)
    (hκ : γ_s⁻¹ * Real.sqrt w_max ≤ κ₁)
    {πk : EuclideanSpace ℝ (Fin L)} {s' : EuclideanSpace ℝ (Fin N)}
    (hs' : s' ∈ C₁)
    (hvi : ∀ z ∈ C₁,
      inner ℝ (sk - s') (mmMetricOp Λ₁ lam p q α β η ρ sk (z - s')) -
        γ_s * inner ℝ (grad1SmoothObj H y lam p q α β η sk πk) (z - s') ≤ 0) :
    IsSignalSubproblemSol H y lam p q α β η Λ₁ ρ γ_s κ₁ C₁ sk πk s' := by
  set g := grad1SmoothObj H y lam p q α β η sk πk
  set A := mmMetricOp Λ₁ lam p q α β η ρ sk
  refine ⟨hs', ?_, -g - γ_s⁻¹ • A (s' - sk), ?_, ?_⟩
  · have h0 := hvi sk hsk
    have hsym : inner ℝ (sk - s') (A (sk - s')) = mmNormSq Λ₁ lam p q α β η ρ sk (s' - sk) := by
      rw [inner_mmMetricOp_eq_mmNormSq, mmNormSq_def, mmNormSq_def]
      simp only [PiLp.sub_apply]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hsym, ← neg_sub s' sk, inner_neg_right] at h0
    have hmul := mul_le_mul_of_nonneg_left h0 (inv_nonneg.2 hγ.le)
    rw [mul_zero, mul_sub, ← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul] at hmul
    linarith
  · apply VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone
    rw [VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hC₁ hs']
    intro z hz
    have hz_vi := hvi z hz
    have hsym_z : inner ℝ (s' - sk) (A (z - s')) = inner ℝ (A (s' - sk)) (z - s') := by
      rw [inner_mmMetricOp_symm]
    have hneg_vec : sk - s' = -(s' - sk) := (neg_sub s' sk).symm
    have h1 : inner ℝ (A (s' - sk)) (z - s') + γ_s * inner ℝ g (z - s') ≥ 0 := by
      rw [hneg_vec, inner_neg_left, hsym_z] at hz_vi
      linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hγ.le)
    rw [mul_zero, mul_add, ← mul_assoc, inv_mul_cancel₀ hγ.ne', one_mul] at hmul
    change inner ℝ (-g - γ_s⁻¹ • A (s' - sk)) (z - s') ≤ 0
    rw [inner_sub_left, inner_neg_left, inner_smul_left]
    simp only [conj_trivial]
    linarith
  · have hadd : g + (-g - γ_s⁻¹ • A (s' - sk)) = -(γ_s⁻¹ • A (s' - sk)) := by abel
    rw [hadd, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hγ.le)]
    have hA_norm : ‖A (s' - sk)‖ ≤ Real.sqrt w_max * mmNorm Λ₁ lam p q α β η ρ sk (s' - sk) := by
      have hsq : ‖A (s' - sk)‖ ^ 2 ≤
          (Real.sqrt w_max * mmNorm Λ₁ lam p q α β η ρ sk (s' - sk)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hw_pos.le,
          mmNorm_sq hΛ₁ hlam hp hq hα hβ hη hρ sk (s' - sk),
          EuclideanSpace.real_norm_sq_eq, mmNormSq_def, Finset.mul_sum]
        refine Finset.sum_le_sum fun n _ ↦ ?_
        simp only [A, mmMetricOp_apply, PiLp.sub_apply]
        have hw_nn : 0 ≤ mmDiagWeight Λ₁ lam p q α β η ρ sk n :=
          (mmDiagWeight_pos hΛ₁ hlam hp hq hα hβ hη hρ sk n).le
        have hsq_eq : (mmDiagWeight Λ₁ lam p q α β η ρ sk n * (s' n - sk n)) ^ 2 =
            mmDiagWeight Λ₁ lam p q α β η ρ sk n *
              (mmDiagWeight Λ₁ lam p q α β η ρ sk n * (s' n - sk n) ^ 2) := by ring
        rw [hsq_eq]
        exact mul_le_mul_of_nonneg_right (hw_le n) (mul_nonneg hw_nn (sq_nonneg _))
      nlinarith [norm_nonneg (A (s' - sk)),
        mul_nonneg (Real.sqrt_nonneg w_max) (mmNorm_nonneg Λ₁ lam p q α β η ρ sk (s' - sk))]
    calc γ_s⁻¹ * ‖A (s' - sk)‖
        ≤ γ_s⁻¹ * (Real.sqrt w_max * mmNorm Λ₁ lam p q α β η ρ sk (s' - sk)) :=
          mul_le_mul_of_nonneg_left hA_norm (inv_nonneg.2 hγ.le)
      _ = (γ_s⁻¹ * Real.sqrt w_max) * mmNorm Λ₁ lam p q α β η ρ sk (s' - sk) := by ring
      _ ≤ κ₁ * mmNorm Λ₁ lam p q α β η ρ sk (s' - sk) :=
          mul_le_mul_of_nonneg_right hκ (mmNorm_nonneg _ _ _ _ _ _ _ _ _ _)

/-- Any point `π' ∈ C₂` satisfying the Euclidean variational inequality
`inner ℝ ((πk - γ_π * Λ₂⁻¹ • grad2) - π') (z - π') ≤ 0` for all `z ∈ C₂` satisfies
`IsKernelSubproblemSol` whenever `γ_π⁻¹ * Real.sqrt Λ₂ ≤ κ₂`. -/
theorem isKernelSubproblemSol_of_vi {N L : ℕ}
    {H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)} {Λ₂ γ_π κ₂ : ℝ}
    (hΛ₂ : 0 < Λ₂) (hγ : 0 < γ_π) (hκ : γ_π⁻¹ * Real.sqrt Λ₂ ≤ κ₂)
    {C₂ : Set (EuclideanSpace ℝ (Fin L))} (hC₂ : Convex ℝ C₂)
    {s_next : EuclideanSpace ℝ (Fin N)}
    {πk : EuclideanSpace ℝ (Fin L)} (hπk : πk ∈ C₂)
    {π' : EuclideanSpace ℝ (Fin L)} (hπ' : π' ∈ C₂)
    (hvi : ∀ z ∈ C₂,
      inner ℝ ((πk - (γ_π * Λ₂⁻¹) • grad2DataFidelity H y s_next πk) - π') (z - π') ≤ 0) :
    IsKernelSubproblemSol H y Λ₂ γ_π κ₂ C₂ s_next πk π' := by
  set g := grad2DataFidelity H y s_next πk
  have hcancel : γ_π⁻¹ * Λ₂ * (γ_π * Λ₂⁻¹) = 1 := by field_simp [hγ.ne', hΛ₂.ne']
  refine ⟨hπ', ?_, -g - (γ_π⁻¹ * Λ₂) • (π' - πk), ?_, ?_⟩
  · have h0 := hvi πk hπk
    have hrew1 : (πk - (γ_π * Λ₂⁻¹) • g) - π' = -(π' - πk) - (γ_π * Λ₂⁻¹) • g := by abel
    have hrew2 : πk - π' = -(π' - πk) := by abel
    rw [hrew1, hrew2, inner_sub_left, inner_neg_left, inner_neg_right, inner_neg_right,
      inner_smul_left, real_inner_self_eq_norm_sq, sub_neg_eq_add, neg_neg] at h0
    simp only [conj_trivial] at h0
    have hcoeff : 0 < γ_π⁻¹ * Λ₂ := mul_pos (inv_pos.2 hγ) hΛ₂
    have hmul := mul_le_mul_of_nonneg_left h0 hcoeff.le
    have hmul_eq : γ_π⁻¹ * Λ₂ * (‖π' - πk‖ ^ 2 + γ_π * Λ₂⁻¹ * ⟪g, π' - πk⟫) =
        γ_π⁻¹ * Λ₂ * ‖π' - πk‖ ^ 2 + (γ_π⁻¹ * Λ₂ * (γ_π * Λ₂⁻¹)) * ⟪g, π' - πk⟫ := by ring
    rw [mul_zero, hmul_eq, hcancel, one_mul] at hmul
    linarith
  · apply VariationalAnalysis.frechetNormalCone_subset_limitingNormalCone
    rw [VariationalAnalysis.mem_frechetNormalCone_iff_of_convex hC₂ hπ']
    intro z hz
    have hz_vi := hvi z hz
    have hrew : (πk - (γ_π * Λ₂⁻¹) • g) - π' = -(π' - πk) - (γ_π * Λ₂⁻¹) • g := by abel
    rw [hrew, inner_sub_left, inner_neg_left, inner_smul_left] at hz_vi
    simp only [conj_trivial] at hz_vi
    have hcoeff : 0 < γ_π⁻¹ * Λ₂ := mul_pos (inv_pos.2 hγ) hΛ₂
    have hmul := mul_le_mul_of_nonneg_left hz_vi hcoeff.le
    have hmul_eq : γ_π⁻¹ * Λ₂ * (-⟪π' - πk, z - π'⟫ - γ_π * Λ₂⁻¹ * ⟪g, z - π'⟫) =
        -(γ_π⁻¹ * Λ₂) * ⟪π' - πk, z - π'⟫ -
          (γ_π⁻¹ * Λ₂ * (γ_π * Λ₂⁻¹)) * ⟪g, z - π'⟫ := by ring
    rw [mul_zero, hmul_eq, hcancel, one_mul] at hmul
    change inner ℝ (-g - (γ_π⁻¹ * Λ₂) • (π' - πk)) (z - π') ≤ 0
    rw [inner_sub_left, inner_neg_left, inner_smul_left]
    simp only [conj_trivial]
    linarith
  · have hadd : g + (-g - (γ_π⁻¹ * Λ₂) • (π' - πk)) = -((γ_π⁻¹ * Λ₂) • (π' - πk)) := by abel
    rw [hadd, norm_neg, norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.2 hγ.le) hΛ₂.le)]
    have hsqrt : Λ₂ = Real.sqrt Λ₂ * Real.sqrt Λ₂ := (Real.mul_self_sqrt hΛ₂.le).symm
    calc γ_π⁻¹ * Λ₂ * ‖π' - πk‖
        = (γ_π⁻¹ * Real.sqrt Λ₂) * Real.sqrt Λ₂ * ‖π' - πk‖ := by
          conv_lhs => rw [hsqrt]
          ring
      _ ≤ κ₂ * Real.sqrt Λ₂ * ‖π' - πk‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg Λ₂)) (norm_nonneg _)

/-- Diagonal square-root scaling equivalence `D^{1/2}` associated with `mmDiagWeight`. -/
def mmSqrtEquiv {N : ℕ} (Λ₁ lam p q α β η ρ : ℝ) (sk : EuclideanSpace ℝ (Fin N))
    (hw : ∀ n : Fin N, 0 < mmDiagWeight Λ₁ lam p q α β η ρ sk n) :
    EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun z ↦
        WithLp.toLp 2 fun n ↦ Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n) * z n
      invFun := fun w ↦
        WithLp.toLp 2 fun n ↦ (Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n))⁻¹ * w n
      map_add' := fun x y ↦ by ext n; simp [mul_add]
      map_smul' := fun c x ↦ by ext n; simp; ring
      left_inv := fun z ↦ by
        ext n
        change (Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n))⁻¹ *
          (Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n) * z n) = z n
        rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (hw n)).ne', one_mul]
      right_inv := fun w ↦ by
        ext n
        change Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n) *
          ((Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n))⁻¹ * w n) = w n
        rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.2 (hw n)).ne', one_mul] }

/-- Existence of a solution `s' ∈ C₁` to Eq. (17) (`IsSignalSubproblemSol`) on any nonempty
closed convex set `C₁` via `GameTheory.hilbertProjection` in the `mmMetricOp`-weighted metric. -/
theorem exists_isSignalSubproblemSol_of_closed_convex {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) {lam p q α β η Λ₁ ρ γ_s : ℝ}
    (hΛ₁ : 0 < Λ₁) (hlam : 0 ≤ lam) (hp : 0 < p) (hp2 : p < 2) (hq : 2 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hρ : 0 ≤ ρ) (hγ : 0 < γ_s)
    {C₁ : Set (EuclideanSpace ℝ (Fin N))} (hC₁_closed : IsClosed C₁) (hC₁_conv : Convex ℝ C₁)
    {sk : EuclideanSpace ℝ (Fin N)} (hsk : sk ∈ C₁) (πk : EuclideanSpace ℝ (Fin L)) :
    ∃ s' : EuclideanSpace ℝ (Fin N),
      IsSignalSubproblemSol H y lam p q α β η Λ₁ ρ γ_s
        (γ_s⁻¹ * Real.sqrt (Λ₁ + lam * ((q - 1) / η ^ 2 + α ^ (p - 2) / β ^ p)))
        C₁ sk πk s' := by
  have hw_pos : ∀ n : Fin N, 0 < mmDiagWeight Λ₁ lam p q α β η ρ sk n := fun n ↦
    mmDiagWeight_pos hΛ₁ hlam hp hq hα hβ hη hρ sk n
  let D := mmSqrtEquiv Λ₁ lam p q α β η ρ sk hw_pos
  let K : Set (EuclideanSpace ℝ (Fin N)) := D '' C₁
  have hK_ne : K.Nonempty := ⟨D sk, sk, hsk, rfl⟩
  have hK_comp : IsComplete K := by
    have hK_closed : IsClosed K := by
      have heq : K = D.symm ⁻¹' C₁ := by
        ext w; simp only [K, Set.mem_image, Set.mem_preimage]
        exact ⟨fun ⟨x, hx, hxw⟩ ↦ by rw [← hxw, D.symm_apply_apply]; exact hx,
          fun hw ↦ ⟨D.symm w, hw, D.apply_symm_apply w⟩⟩
      rw [heq]; exact hC₁_closed.preimage D.symm.continuous
    exact hK_closed.isComplete
  have hK_conv : Convex ℝ K := hC₁_conv.linear_image D.toLinearMap
  let g := grad1SmoothObj H y lam p q α β η sk πk
  let target : EuclideanSpace ℝ (Fin N) := D sk - γ_s • D.symm g
  let w_proj : EuclideanSpace ℝ (Fin N) :=
    GameTheory.hilbertProjection K hK_ne hK_comp hK_conv target
  let s' : EuclideanSpace ℝ (Fin N) := D.symm w_proj
  have hw_mem : w_proj ∈ K := GameTheory.hilbertProjection_mem K hK_ne hK_comp hK_conv target
  have hs'_mem : s' ∈ C₁ := by
    rcases hw_mem with ⟨x, hx, hxw⟩
    have : s' = x := by dsimp only [s']; rw [← hxw, D.symm_apply_apply]
    rwa [this]
  have hw_max_pos : 0 < Λ₁ + lam * ((q - 1) / η ^ 2 + α ^ (p - 2) / β ^ p) := by
    have : 0 ≤ lam * ((q - 1) / η ^ 2 + α ^ (p - 2) / β ^ p) :=
      mul_nonneg hlam (add_nonneg (div_nonneg (by linarith) (sq_nonneg η))
        (div_nonneg (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg hβ.le p)))
    linarith
  refine ⟨s', isSignalSubproblemSol_of_weighted_vi hΛ₁ hlam hp hq hα hβ hη hρ hγ hw_max_pos
    hC₁_conv hsk (fun n ↦ mmDiagWeight_le_upper hlam hp hp2 hq hα hβ hη hρ sk n) le_rfl
    hs'_mem fun z hz ↦ ?_⟩
  have hproj_vi := GameTheory.inner_hilbertProjection_le_zero hK_ne hK_comp hK_conv target
    ⟨z, hz, rfl⟩
  have hDs' : D s' = w_proj := D.apply_symm_apply w_proj
  have hinner_eq :
      inner ℝ (target - w_proj) (D z - w_proj) =
        inner ℝ (sk - s') (mmMetricOp Λ₁ lam p q α β η ρ sk (z - s')) -
          γ_s * inner ℝ g (z - s') := by
    rw [← hDs']
    simp only [target, PiLp.inner_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      mmMetricOp_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hsqrt_sq : Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n) *
        Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n) =
        mmDiagWeight Λ₁ lam p q α β η ρ sk n := Real.mul_self_sqrt (hw_pos n).le
    have hsqrt_ne : Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n) ≠ 0 :=
      (Real.sqrt_pos.2 (hw_pos n)).ne'
    change (Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n) * z n -
        Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n) * s' n) *
      (Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n) * sk n -
        γ_s * ((Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n))⁻¹ * g n) -
        Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n) * s' n) =
      mmDiagWeight Λ₁ lam p q α β η ρ sk n * (z n - s' n) * (sk n - s' n) -
        γ_s * ((z n - s' n) * g n)
    calc (Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n) * z n -
          Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n) * s' n) *
        (Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n) * sk n -
          γ_s * ((Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n))⁻¹ * g n) -
          Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n) * s' n)
        = (Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n) *
            Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n)) * (z n - s' n) * (sk n - s' n) -
          γ_s * (Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n) *
            (Real.sqrt (mmDiagWeight Λ₁ lam p q α β η ρ sk n))⁻¹) * ((z n - s' n) * g n) := by
          ring
      _ = mmDiagWeight Λ₁ lam p q α β η ρ sk n * (z n - s' n) * (sk n - s' n) -
          γ_s * ((z n - s' n) * g n) := by
          rw [hsqrt_sq, mul_inv_cancel₀ hsqrt_ne, mul_one]
  linarith

/-- Existence of a solution `π' ∈ C₂` to Eq. (19) (`IsKernelSubproblemSol`) on any nonempty
closed convex set `C₂` via `GameTheory.hilbertProjection`. -/
theorem exists_isKernelSubproblemSol_of_closed_convex {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) {Λ₂ γ_π : ℝ}
    (hΛ₂ : 0 < Λ₂) (hγ : 0 < γ_π)
    {C₂ : Set (EuclideanSpace ℝ (Fin L))} (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂)
    (s_next : EuclideanSpace ℝ (Fin N))
    {πk : EuclideanSpace ℝ (Fin L)} (hπk : πk ∈ C₂) :
    ∃ π' : EuclideanSpace ℝ (Fin L),
      IsKernelSubproblemSol H y Λ₂ γ_π (γ_π⁻¹ * Real.sqrt Λ₂) C₂ s_next πk π' := by
  have hC₂_ne : C₂.Nonempty := ⟨πk, hπk⟩
  let target : EuclideanSpace ℝ (Fin L) :=
    πk - (γ_π * Λ₂⁻¹) • grad2DataFidelity H y s_next πk
  let π' : EuclideanSpace ℝ (Fin L) :=
    GameTheory.hilbertProjection C₂ hC₂_ne hC₂_closed.isComplete hC₂_conv target
  exact ⟨π', isKernelSubproblemSol_of_vi hΛ₂ hγ le_rfl hC₂_conv hπk
    (GameTheory.hilbertProjection_mem C₂ hC₂_ne hC₂_closed.isComplete hC₂_conv target)
    (fun _ hz ↦ GameTheory.inner_hilbertProjection_le_zero hC₂_ne hC₂_closed.isComplete
      hC₂_conv target hz)⟩

end SubproblemConditions

/-! ### Section 5: TR-BC-VMFB Algorithm, Metric Bounds, and Descent Lemmas -/

section AlgorithmAndDescent

/-- Sequence predicate for Algorithm 1 (TR-BC-VMFB) generating `(s_k, π_k)_{k ∈ ℕ}` from
`(s_0, π_0) ∈ C₁ × C₂`. -/
def IsTRBCVMFBSeq {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N))
    (lam p q α β η Λ_min θ κ₁ κ₂ : ℝ) (I_max : ℕ)
    (γ_s γ_π : ℕ → ℝ)
    (C₁ : Set (EuclideanSpace ℝ (Fin N))) (C₂ : Set (EuclideanSpace ℝ (Fin L)))
    (s : ℕ → EuclideanSpace ℝ (Fin N)) (π : ℕ → EuclideanSpace ℝ (Fin L)) : Prop :=
  s 0 ∈ C₁ ∧ π 0 ∈ C₂ ∧
    ∀ k : ℕ,
      (∃ i : ℕ, 1 ≤ i ∧ i ≤ I_max ∧
        let ρ := trRadius I_max θ q (s k) i
        s (k + 1) ∈ closedBallComplement q ρ ∧
        IsSignalSubproblemSol H y lam p q α β η
          (lipConst1 Λ_min H (π k)) ρ (γ_s k) κ₁ C₁ (s k) (π k) (s (k + 1))) ∧
      IsKernelSubproblemSol H y (lipConst2 L Λ_min H (s (k + 1)))
        (γ_π k) κ₂ C₂ (s (k + 1)) (π k) (π (k + 1))

/-- Definitional unfolding of `IsTRBCVMFBSeq`. -/
theorem isTRBCVMFBSeq_def {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N))
    (lam p q α β η Λ_min θ κ₁ κ₂ : ℝ) (I_max : ℕ)
    (γ_s γ_π : ℕ → ℝ)
    (C₁ : Set (EuclideanSpace ℝ (Fin N))) (C₂ : Set (EuclideanSpace ℝ (Fin L)))
    (s : ℕ → EuclideanSpace ℝ (Fin N)) (π : ℕ → EuclideanSpace ℝ (Fin L)) :
    IsTRBCVMFBSeq H y lam p q α β η Λ_min θ κ₁ κ₂ I_max γ_s γ_π C₁ C₂ s π =
      (s 0 ∈ C₁ ∧ π 0 ∈ C₂ ∧
        ∀ k : ℕ,
          (∃ i : ℕ, 1 ≤ i ∧ i ≤ I_max ∧
            let ρ := trRadius I_max θ q (s k) i
            s (k + 1) ∈ closedBallComplement q ρ ∧
            IsSignalSubproblemSol H y lam p q α β η
              (lipConst1 Λ_min H (π k)) ρ (γ_s k) κ₁ C₁ (s k) (π k) (s (k + 1))) ∧
          IsKernelSubproblemSol H y (lipConst2 L Λ_min H (s (k + 1)))
            (γ_π k) κ₂ C₂ (s (k + 1)) (π k) (π (k + 1))) := by rfl

/-- Characterization equivalence for `IsTRBCVMFBSeq`. -/
@[grind =]
theorem isTRBCVMFBSeq_iff {N L : ℕ}
    {H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)}
    {lam p q α β η Λ_min θ κ₁ κ₂ : ℝ} {I_max : ℕ}
    {γ_s γ_π : ℕ → ℝ}
    {C₁ : Set (EuclideanSpace ℝ (Fin N))} {C₂ : Set (EuclideanSpace ℝ (Fin L))}
    {s : ℕ → EuclideanSpace ℝ (Fin N)} {π : ℕ → EuclideanSpace ℝ (Fin L)} :
    IsTRBCVMFBSeq H y lam p q α β η Λ_min θ κ₁ κ₂ I_max γ_s γ_π C₁ C₂ s π ↔
      s 0 ∈ C₁ ∧ π 0 ∈ C₂ ∧
        ∀ k : ℕ,
          (∃ i : ℕ, 1 ≤ i ∧ i ≤ I_max ∧
            let ρ := trRadius I_max θ q (s k) i
            s (k + 1) ∈ closedBallComplement q ρ ∧
            IsSignalSubproblemSol H y lam p q α β η
              (lipConst1 Λ_min H (π k)) ρ (γ_s k) κ₁ C₁ (s k) (π k) (s (k + 1))) ∧
          IsKernelSubproblemSol H y (lipConst2 L Λ_min H (s (k + 1)))
            (γ_π k) κ₂ C₂ (s (k + 1)) (π k) (π (k + 1)) := by exact Iff.rfl

/-- Every iterate generated by `IsTRBCVMFBSeq` remains feasible in `C₁ × C₂`. -/
theorem IsTRBCVMFBSeq.mem_feasible {N L : ℕ}
    {H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)}
    {lam p q α β η Λ_min θ κ₁ κ₂ : ℝ} {I_max : ℕ}
    {γ_s γ_π : ℕ → ℝ}
    {C₁ : Set (EuclideanSpace ℝ (Fin N))} {C₂ : Set (EuclideanSpace ℝ (Fin L))}
    {s : ℕ → EuclideanSpace ℝ (Fin N)} {π : ℕ → EuclideanSpace ℝ (Fin L)}
    (hseq : IsTRBCVMFBSeq H y lam p q α β η Λ_min θ κ₁ κ₂ I_max γ_s γ_π C₁ C₂ s π) (k : ℕ) :
    s k ∈ C₁ ∧ π k ∈ C₂ := by
  cases k with
  | zero => exact ⟨hseq.1, hseq.2.1⟩
  | succ k =>
    rcases (hseq.2.2 k).1 with ⟨_, _, _, _, hs_sol⟩
    exact ⟨hs_sol.1, (hseq.2.2 k).2.1⟩

/-- Monotonicity of `IsSignalSubproblemSol` in the relative error tolerance `κ₁`. -/
theorem IsSignalSubproblemSol.mono_tol {N L : ℕ}
    {H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)} {lam p q α β η Λ₁ ρ γ_s κ₁ κ₁' : ℝ}
    {C₁ : Set (EuclideanSpace ℝ (Fin N))}
    {sk : EuclideanSpace ℝ (Fin N)} {πk : EuclideanSpace ℝ (Fin L)}
    {s' : EuclideanSpace ℝ (Fin N)} (hκ : κ₁ ≤ κ₁')
    (h : IsSignalSubproblemSol H y lam p q α β η Λ₁ ρ γ_s κ₁ C₁ sk πk s') :
    IsSignalSubproblemSol H y lam p q α β η Λ₁ ρ γ_s κ₁' C₁ sk πk s' := by
  rcases h with ⟨hs', hdesc, r₁, hr₁, hnorm⟩
  exact ⟨hs', hdesc, r₁, hr₁,
    hnorm.trans (mul_le_mul_of_nonneg_right hκ (mmNorm_nonneg _ _ _ _ _ _ _ _ _ _))⟩

/-- Monotonicity of `IsKernelSubproblemSol` in the relative error tolerance `κ₂`. -/
theorem IsKernelSubproblemSol.mono_tol {N L : ℕ}
    {H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {y : EuclideanSpace ℝ (Fin N)} {Λ₂ γ_π κ₂ κ₂' : ℝ}
    {C₂ : Set (EuclideanSpace ℝ (Fin L))}
    {s_next : EuclideanSpace ℝ (Fin N)} {πk π' : EuclideanSpace ℝ (Fin L)}
    (hκ : κ₂ ≤ κ₂')
    (h : IsKernelSubproblemSol H y Λ₂ γ_π κ₂ C₂ s_next πk π') :
    IsKernelSubproblemSol H y Λ₂ γ_π κ₂' C₂ s_next πk π' := by
  rcases h with ⟨hπ', hdesc, r₂, hr₂, hnorm⟩
  exact ⟨hπ', hdesc, r₂, hr₂,
    hnorm.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hκ (Real.sqrt_nonneg _)) (norm_nonneg _))⟩

/-- Existence of an Algorithm 1 (TR-BC-VMFB) sequence `(s, π)` from any feasible starting point
`(s₀, π₀) ∈ C₁ × C₂` with uniform relative error tolerances `(κ₁, κ₂)` whenever `C₁, C₂` are
closed, convex, and bounded and `1 ≤ I_max`. -/
theorem exists_tr_bc_vmfb_seq {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N)) {lam p q α β η Λ_min θ γ_min γ_max : ℝ} {I_max : ℕ}
    (hI : 1 ≤ I_max) (hlam : 0 ≤ lam) (hp : 0 < p) (hp2 : p < 2) (hq : 2 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hΛ_min : 0 < Λ_min)
    (hγ_pos : 0 < γ_min)
    {γ_s γ_π : ℕ → ℝ} (hγs : ∀ k, γ_s k ∈ Set.Icc γ_min γ_max)
    (hγπ : ∀ k, γ_π k ∈ Set.Icc γ_min γ_max)
    {C₁ : Set (EuclideanSpace ℝ (Fin N))} {C₂ : Set (EuclideanSpace ℝ (Fin L))}
    (hC₁_closed : IsClosed C₁) (hC₁_conv : Convex ℝ C₁) (hC₁_bdd : Bornology.IsBounded C₁)
    (hC₂_closed : IsClosed C₂) (hC₂_conv : Convex ℝ C₂) (hC₂_bdd : Bornology.IsBounded C₂)
    {s₀ : EuclideanSpace ℝ (Fin N)} (hs₀ : s₀ ∈ C₁)
    {π₀ : EuclideanSpace ℝ (Fin L)} (hπ₀ : π₀ ∈ C₂) :
    ∃ (κ₁ κ₂ : ℝ) (s : ℕ → EuclideanSpace ℝ (Fin N)) (π : ℕ → EuclideanSpace ℝ (Fin L)),
      0 < κ₁ ∧ 0 < κ₂ ∧ s 0 = s₀ ∧ π 0 = π₀ ∧
        IsTRBCVMFBSeq H y lam p q α β η Λ_min θ κ₁ κ₂ I_max γ_s γ_π C₁ C₂ s π := by
  have hq0 : 0 < q := lt_of_lt_of_le two_pos hq
  obtain ⟨Λ₁_max, hΛ₁_max_pos, hΛ₁_max_le⟩ := exists_lipConst1_le_of_bdd H Λ_min hC₂_bdd
  obtain ⟨Λ₂_max, hΛ₂_max_pos, hΛ₂_max_le⟩ := exists_lipConst2_le_of_bdd L H Λ_min hC₁_bdd
  let c_spoq : ℝ := lam * ((q - 1) / η ^ 2 + α ^ (p - 2) / β ^ p)
  have hc_spoq_nn : 0 ≤ c_spoq :=
    mul_nonneg hlam (add_nonneg (div_nonneg (by linarith) (sq_nonneg η))
      (div_nonneg (Real.rpow_nonneg hα.le _) (Real.rpow_nonneg hβ.le p)))
  let κ₁ : ℝ := γ_min⁻¹ * Real.sqrt (Λ₁_max + c_spoq)
  let κ₂ : ℝ := γ_min⁻¹ * Real.sqrt Λ₂_max
  have hκ₁_pos : 0 < κ₁ := mul_pos (inv_pos.2 hγ_pos) (Real.sqrt_pos.2 (by linarith))
  have hκ₂_pos : 0 < κ₂ := mul_pos (inv_pos.2 hγ_pos) (Real.sqrt_pos.2 hΛ₂_max_pos)
  let StepRel : ℕ → (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)) →
      (EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)) → Prop := fun k z w ↦
    (∃ i : ℕ, 1 ≤ i ∧ i ≤ I_max ∧
      w.1 ∈ closedBallComplement q (trRadius I_max θ q z.1 i) ∧
      IsSignalSubproblemSol H y lam p q α β η
        (lipConst1 Λ_min H z.2) (trRadius I_max θ q z.1 i) (γ_s k) κ₁ C₁ z.1 z.2 w.1) ∧
    IsKernelSubproblemSol H y (lipConst2 L Λ_min H w.1) (γ_π k) κ₂ C₂ w.1 z.2 w.2
  have hex_step : ∀ (k : ℕ) (z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L)),
      z.1 ∈ C₁ ∧ z.2 ∈ C₂ → ∃ w, StepRel k z w := by
    intro k ⟨sk, πk⟩ ⟨hsk, hπk⟩
    have hγsk_pos : 0 < γ_s k := lt_of_lt_of_le hγ_pos (hγs k).1
    have hγπk_pos : 0 < γ_π k := lt_of_lt_of_le hγ_pos (hγπ k).1
    have hρ_max_nn : 0 ≤ trRadius I_max θ q sk I_max := by rw [trRadius_max]
    obtain ⟨s', hs'_sol⟩ := exists_isSignalSubproblemSol_of_closed_convex H y
      (lipConst1_pos hΛ_min H πk) hlam hp hp2 hq hα hβ hη hρ_max_nn hγsk_pos
      hC₁_closed hC₁_conv hsk πk
    have hκ₁_le : (γ_s k)⁻¹ * Real.sqrt (lipConst1 Λ_min H πk + c_spoq) ≤ κ₁ :=
      mul_le_mul (inv_anti₀ hγ_pos (hγs k).1)
        (Real.sqrt_le_sqrt (add_le_add (hΛ₁_max_le πk hπk) le_rfl))
        (Real.sqrt_nonneg _) (inv_nonneg.2 hγ_pos.le)
    have hs'_sol' := hs'_sol.mono_tol hκ₁_le
    obtain ⟨π', hπ'_sol⟩ := exists_isKernelSubproblemSol_of_closed_convex H y
      (lipConst2_pos L hΛ_min H s') hγπk_pos hC₂_closed hC₂_conv s' hπk
    have hκ₂_le : (γ_π k)⁻¹ * Real.sqrt (lipConst2 L Λ_min H s') ≤ κ₂ :=
      mul_le_mul (inv_anti₀ hγ_pos (hγπ k).1)
        (Real.sqrt_le_sqrt (hΛ₂_max_le s' hs'_sol'.1))
        (Real.sqrt_nonneg _) (inv_nonneg.2 hγ_pos.le)
    exact ⟨(s', π'),
      ⟨I_max, hI, le_rfl, mem_closedBallComplement_trRadius_max I_max hq0 sk s', hs'_sol'⟩,
      hπ'_sol.mono_tol hκ₂_le⟩
  let FeasPair := {z : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L) //
    z.1 ∈ C₁ ∧ z.2 ∈ C₂}
  let stepFn : ℕ → FeasPair → FeasPair := fun k prev ↦
    let h := hex_step k prev.1 prev.2
    ⟨Classical.choose h,
      ⟨by rcases (Classical.choose_spec h).1 with ⟨_, _, _, _, hs_sol⟩; exact hs_sol.1,
       (Classical.choose_spec h).2.1⟩⟩
  let seq : ℕ → FeasPair := Nat.rec ⟨(s₀, π₀), hs₀, hπ₀⟩ stepFn
  refine ⟨κ₁, κ₂, fun k ↦ (seq k).1.1, fun k ↦ (seq k).1.2, hκ₁_pos, hκ₂_pos, rfl, rfl,
    hs₀, hπ₀, fun k ↦ Classical.choose_spec (hex_step k (seq k).1 (seq k).2)⟩

/-- Unconditional lower Loewner bound $\Lambda_{\min} \|\bm{z}\|^2 \le
\langle \bm{z}, \bm{A}_{1,\rho}(\bm{s}_k, \bm{\pi}_k)\bm{z}\rangle$ and lower bound
$\Lambda_{\min} \le \Lambda_2(\bm{s}_k)$ (`supplementary_final.tex`, Lemma 1 lower half). -/
theorem loewner_lower_and_lipConst2_ge {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    {lam p q α β η Λ_min ρ : ℝ}
    (hlam : 0 ≤ lam) (hp : 0 < p) (hp2 : p < 2) (hq : 2 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hρ : 0 ≤ ρ)
    (sk : EuclideanSpace ℝ (Fin N)) (πk : EuclideanSpace ℝ (Fin L))
    (z : EuclideanSpace ℝ (Fin N)) :
    Λ_min * ‖z‖ ^ 2 ≤
        inner ℝ z (mmMetricOp (lipConst1 Λ_min H πk) lam p q α β η ρ sk z) ∧
      Λ_min ≤ lipConst2 L Λ_min H sk :=
  ⟨(mul_le_mul_of_nonneg_right (le_lipConst1 Λ_min H πk) (sq_nonneg ‖z‖)).trans
    (loewner_mmMetricOp hlam hp hp2 hq hα hβ hη hρ sk z).1,
   le_lipConst2 L Λ_min H sk⟩

/-- **Lemma 1** (`supplementary_final.tex`, Eq. (A1)): for any bounded sequence
`(s_k, π_k)_{k ∈ ℕ}`, there exist positive constants
$0 < \underline{\lambda} \le \overline{\lambda}$ such that for all $k \in \mathbb{N}$ and all
trial indices $i \in \mathbb{N}$,
$\underline{\lambda}\mathbf{I}_N \preceq \bm{A}_{1,\rho_{k,i}}(\bm{s}_k, \bm{\pi}_k) \preceq
\overline{\lambda}\mathbf{I}_N$ and
$\underline{\lambda} \le \Lambda_2(\bm{s}_k) \le \overline{\lambda}$. -/
theorem loewner_and_lipConst2_bounds_of_bdd {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    {lam p q α β η Λ_min θ : ℝ} (I_max : ℕ)
    (hlam : 0 ≤ lam) (hp : 0 < p) (hp2 : p < 2) (hq : 2 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hΛ_min : 0 < Λ_min) (hθ : 0 ≤ θ)
    {s : ℕ → EuclideanSpace ℝ (Fin N)} {π : ℕ → EuclideanSpace ℝ (Fin L)}
    (hbdd : Bornology.IsBounded (Set.range fun k ↦ (s k, π k))) :
    ∃ lam_lo lam_hi : ℝ, 0 < lam_lo ∧ lam_lo ≤ lam_hi ∧
      ∀ (k i : ℕ) (z : EuclideanSpace ℝ (Fin N)),
        lam_lo * ‖z‖ ^ 2 ≤
          inner ℝ z (mmMetricOp (lipConst1 Λ_min H (π k)) lam p q α β η
            (trRadius I_max θ q (s k) i) (s k) z) ∧
        inner ℝ z (mmMetricOp (lipConst1 Λ_min H (π k)) lam p q α β η
          (trRadius I_max θ q (s k) i) (s k) z) ≤ lam_hi * ‖z‖ ^ 2 ∧
        lam_lo ≤ lipConst2 L Λ_min H (s k) ∧ lipConst2 L Λ_min H (s k) ≤ lam_hi := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall
    (0 : EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin L))
  have hR' : ∀ k : ℕ, ‖(s k, π k)‖ ≤ R := fun k ↦ by
    have hk := hR (Set.mem_range_self k)
    rwa [Metric.mem_closedBall, dist_zero_right] at hk
  have hbdd_s : Bornology.IsBounded (Set.range s) :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin N))) (r := R)).subset (by
      rintro _ ⟨k, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_fst_le (s k, π k)).trans (hR' k))
  have hbdd_π : Bornology.IsBounded (Set.range π) :=
    (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin L))) (r := R)).subset (by
      rintro _ ⟨k, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_snd_le (s k, π k)).trans (hR' k))
  obtain ⟨Λ₁_max, _, hΛ₁_le⟩ := exists_lipConst1_le_of_bdd H Λ_min hbdd_π
  obtain ⟨Λ₂_max, _, hΛ₂_le⟩ := exists_lipConst2_le_of_bdd L H Λ_min hbdd_s
  let c_spoq : ℝ := lam * ((q - 1) / η ^ 2 + α ^ (p - 2) / β ^ p)
  let lam_hi : ℝ := max Λ₂_max (Λ₁_max + c_spoq)
  have hΛ_le_hi : Λ_min ≤ lam_hi :=
    (le_lipConst2 L Λ_min H (s 0)).trans
      ((hΛ₂_le (s 0) (Set.mem_range_self 0)).trans (le_max_left Λ₂_max (Λ₁_max + c_spoq)))
  refine ⟨Λ_min, lam_hi, hΛ_min, hΛ_le_hi, fun k i z ↦ ?_⟩
  have hρ_nn : 0 ≤ trRadius I_max θ q (s k) i := trRadius_nonneg I_max hθ q (s k) i
  have hloew := loewner_mmMetricOp (Λ₁ := lipConst1 Λ_min H (π k))
    hlam hp hp2 hq hα hβ hη hρ_nn (s k) z
  have hupper_coeff : lipConst1 Λ_min H (π k) + c_spoq ≤ lam_hi :=
    (add_le_add (hΛ₁_le (π k) (Set.mem_range_self k)) (le_refl c_spoq)).trans
      (le_max_right Λ₂_max (Λ₁_max + c_spoq))
  refine ⟨(loewner_lower_and_lipConst2_ge H hlam hp hp2 hq hα hβ hη hρ_nn (s k) (π k) z).1,
    hloew.2.trans (mul_le_mul_of_nonneg_right hupper_coeff (sq_nonneg ‖z‖)),
    le_lipConst2 L Λ_min H (s k),
    (hΛ₂_le (s k) (Set.mem_range_self k)).trans (le_max_left Λ₂_max (Λ₁_max + c_spoq))⟩

/-- Unguarded lower Lipschitz constant (`Λ_min = 0`) vanishes on `0 ∈ [0, 100]¹`, violating
the positive uniform lower bound `0 < lam_lo ≤ Λ₂(s_k)` of `supplementary_final.tex` Lemma 1
(`line 136`, Eq. (A1)). -/
theorem counterexample_unguarded_lipConst2_zero :
    let H := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
    let s₀ : EuclideanSpace ℝ (Fin 1) := 0
    (∀ n : Fin 1, 0 ≤ s₀ n ∧ s₀ n ≤ 100) ∧ lipConst2 1 0 H s₀ = 0 ∧
      ¬ ∃ lam_lo : ℝ, 0 < lam_lo ∧ lam_lo ≤ lipConst2 1 0 H s₀ := by
  have hs₀ : ∀ n : Fin 1, 0 ≤ (0 : EuclideanSpace ℝ (Fin 1)) n ∧
      (0 : EuclideanSpace ℝ (Fin 1)) n ≤ 100 := fun _ ↦ ⟨le_rfl, by norm_num⟩
  have hlip0 : lipConst2 1 0 (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) 0 = 0 := by
    rw [lipConst2_def, convKernelOp_zero, ContinuousLinearMap.comp_zero, norm_zero]; norm_num
  refine ⟨hs₀, hlip0, fun ⟨_, hpos, hle⟩ ↦ ?_⟩
  rw [hlip0] at hle; linarith

/-- **Lemma 2, signal step** (`supplementary_final.tex`, Eq. (A2)):
any trust-region signal iterate `s'` satisfying `IsSignalSubproblemSol` and
`s' ∈ closedBallComplement q ρ` decreases `totalObj` by at least
$\frac{\mu_1}{2} \|\bm{s}' - \bm{s}_k\|^2$ with
$\mu_1 = \Lambda_{\min}\overline{\gamma}/(2-\overline{\gamma}) > 0$. -/
theorem sufficient_decrease_signal {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N))
    {lam p q α β η Λ_min ρ γ_s γ_bar κ₁ : ℝ}
    (hlam : 0 ≤ lam) (hp : 0 < p) (hp2 : p < 2) (hq : 2 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hΛ_min : 0 < Λ_min) (hρ : 0 ≤ ρ)
    (hγ_pos : 0 < γ_s) (hγ_ub : γ_s ≤ 2 - γ_bar) (hγ_bar : 0 < γ_bar)
    {C₁ : Set (EuclideanSpace ℝ (Fin N))} {C₂ : Set (EuclideanSpace ℝ (Fin L))}
    {sk s' : EuclideanSpace ℝ (Fin N)} {πk : EuclideanSpace ℝ (Fin L)}
    (hsk_C₁ : sk ∈ C₁) (hπk_C₂ : πk ∈ C₂)
    (hsk_tr : sk ∈ closedBallComplement q ρ) (hs'_tr : s' ∈ closedBallComplement q ρ)
    (hs'_sol : IsSignalSubproblemSol H y lam p q α β η
      (lipConst1 Λ_min H πk) ρ γ_s κ₁ C₁ sk πk s') :
    totalObj H y lam p q α β η C₁ C₂ (s', πk) +
        (((Λ_min * γ_bar / (2 - γ_bar)) / 2 * ‖s' - sk‖ ^ 2 : ℝ) : EReal) ≤
      totalObj H y lam p q α β η C₁ C₂ (sk, πk) := by
  have h2_sub : 0 < 2 - γ_bar := by linarith
  have hmaj := composite_majorant_on_closedBallComplement
    (hasLipschitzGrad_dataFidelity_fst H y πk Λ_min) hlam hp hp2 hq hα hβ hη hρ hs'_tr hsk_tr
  rw [inner_mmMetricOp_eq_mmNormSq] at hmaj
  have hvi := hs'_sol.2.1
  have hquad_le :
      (γ_s⁻¹ - 1 / 2) * mmNormSq (lipConst1 Λ_min H πk) lam p q α β η ρ sk (s' - sk) ≤
        smoothObj H y lam p q α β η sk πk - smoothObj H y lam p q α β η s' πk := by
    dsimp only [smoothObj, grad1SmoothObj] at hmaj hvi ⊢
    linarith
  have hcoeff : γ_bar / (2 * (2 - γ_bar)) ≤ γ_s⁻¹ - 1 / 2 := by
    have hinv := inv_anti₀ hγ_pos hγ_ub
    have hid : γ_bar / (2 * (2 - γ_bar)) = (2 - γ_bar)⁻¹ - 1 / 2 := by
      field_simp [h2_sub.ne']; ring
    linarith
  have hnorm_lo :
      Λ_min * ‖s' - sk‖ ^ 2 ≤ mmNormSq (lipConst1 Λ_min H πk) lam p q α β η ρ sk (s' - sk) := by
    rw [← inner_mmMetricOp_eq_mmNormSq]
    exact (loewner_lower_and_lipConst2_ge H hlam hp hp2 hq hα hβ hη hρ sk πk (s' - sk)).1
  have hmul : (γ_bar / (2 * (2 - γ_bar))) * (Λ_min * ‖s' - sk‖ ^ 2) ≤
      (γ_s⁻¹ - 1 / 2) * mmNormSq (lipConst1 Λ_min H πk) lam p q α β η ρ sk (s' - sk) :=
    mul_le_mul hcoeff hnorm_lo (mul_nonneg hΛ_min.le (sq_nonneg _))
      (le_trans (by positivity) hcoeff)
  have halg : (Λ_min * γ_bar / (2 - γ_bar)) / 2 * ‖s' - sk‖ ^ 2 =
      (γ_bar / (2 * (2 - γ_bar))) * (Λ_min * ‖s' - sk‖ ^ 2) := by
    field_simp [h2_sub.ne']
  rw [totalObj_of_mem H y lam p q α β η hs'_sol.1 hπk_C₂,
    totalObj_of_mem H y lam p q α β η hsk_C₁ hπk_C₂, ← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith

/-- **Lemma 2, kernel step** (`supplementary_final.tex`, Eq. (A3)):
any kernel iterate `π'` satisfying `IsKernelSubproblemSol` decreases `totalObj` by at least
$\frac{\mu_2}{2} \|\bm{\pi}' - \bm{\pi}_k\|^2$ with
$\mu_2 = \Lambda_{\min}\overline{\gamma}/(2-\overline{\gamma}) > 0$. -/
theorem sufficient_decrease_kernel {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N))
    {lam p q α β η Λ_min γ_π γ_bar κ₂ : ℝ}
    (hΛ_min : 0 < Λ_min) (hγ_pos : 0 < γ_π) (hγ_ub : γ_π ≤ 2 - γ_bar) (hγ_bar : 0 < γ_bar)
    {C₁ : Set (EuclideanSpace ℝ (Fin N))} {C₂ : Set (EuclideanSpace ℝ (Fin L))}
    {s_next : EuclideanSpace ℝ (Fin N)} {πk π' : EuclideanSpace ℝ (Fin L)}
    (hs_next_C₁ : s_next ∈ C₁) (hπk_C₂ : πk ∈ C₂)
    (hπ'_sol : IsKernelSubproblemSol H y (lipConst2 L Λ_min H s_next) γ_π κ₂ C₂ s_next πk π') :
    totalObj H y lam p q α β η C₁ C₂ (s_next, π') +
        (((Λ_min * γ_bar / (2 - γ_bar)) / 2 * ‖π' - πk‖ ^ 2 : ℝ) : EReal) ≤
      totalObj H y lam p q α β η C₁ C₂ (s_next, πk) := by
  have h2_sub : 0 < 2 - γ_bar := by linarith
  have hmaj := dataFidelity_le_quadratic_snd H y s_next πk π' Λ_min
  have hvi := hπ'_sol.2.1
  have hquad_le : (γ_π⁻¹ - 1 / 2) * (lipConst2 L Λ_min H s_next * ‖π' - πk‖ ^ 2) ≤
      dataFidelity H y s_next πk - dataFidelity H y s_next π' := by linarith
  have hcoeff : γ_bar / (2 * (2 - γ_bar)) ≤ γ_π⁻¹ - 1 / 2 := by
    have hinv := inv_anti₀ hγ_pos hγ_ub
    have hid : γ_bar / (2 * (2 - γ_bar)) = (2 - γ_bar)⁻¹ - 1 / 2 := by
      field_simp [h2_sub.ne']; ring
    linarith
  have hnorm_lo : Λ_min * ‖π' - πk‖ ^ 2 ≤ lipConst2 L Λ_min H s_next * ‖π' - πk‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (le_lipConst2 L Λ_min H s_next) (sq_nonneg _)
  have hmul : (γ_bar / (2 * (2 - γ_bar))) * (Λ_min * ‖π' - πk‖ ^ 2) ≤
      (γ_π⁻¹ - 1 / 2) * (lipConst2 L Λ_min H s_next * ‖π' - πk‖ ^ 2) :=
    mul_le_mul hcoeff hnorm_lo (mul_nonneg hΛ_min.le (sq_nonneg _))
      (le_trans (by positivity) hcoeff)
  have halg : (Λ_min * γ_bar / (2 - γ_bar)) / 2 * ‖π' - πk‖ ^ 2 =
      (γ_bar / (2 * (2 - γ_bar))) * (Λ_min * ‖π' - πk‖ ^ 2) := by
    field_simp [h2_sub.ne']
  rw [totalObj_of_mem H y lam p q α β η hs_next_C₁ hπ'_sol.1,
    totalObj_of_mem H y lam p q α β η hs_next_C₁ hπk_C₂, ← EReal.coe_add, EReal.coe_le_coe_iff]
  dsimp only [smoothObj]
  linarith

/-- **Lemma 2, combined full-step sufficient decrease**: along any `IsTRBCVMFBSeq` trajectory
with step sizes in `[γ_min, 2 - γ_bar]` (`0 < γ_min`, `0 < γ_bar`), the full objective `totalObj`
decreases by at least $\frac{\mu}{2} \|(\bm{s}_{k+1}, \bm{\pi}_{k+1}) - (\bm{s}_k, \bm{\pi}_k)\|^2$
at every iteration $k \in \mathbb{N}$, where
$\mu = \Lambda_{\min}\overline{\gamma}/(2-\overline{\gamma}) > 0$. -/
theorem sufficient_decrease_step {N L : ℕ}
    (H : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin N))
    {lam p q α β η Λ_min θ γ_min γ_bar κ₁ κ₂ : ℝ} {I_max : ℕ}
    (hlam : 0 ≤ lam) (hp : 0 < p) (hp2 : p < 2) (hq : 2 ≤ q)
    (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) (hΛ_min : 0 < Λ_min) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hγ_pos : 0 < γ_min) (hγ_bar : 0 < γ_bar)
    {γ_s γ_π : ℕ → ℝ} (hγs : ∀ k, γ_s k ∈ Set.Icc γ_min (2 - γ_bar))
    (hγπ : ∀ k, γ_π k ∈ Set.Icc γ_min (2 - γ_bar))
    {C₁ : Set (EuclideanSpace ℝ (Fin N))} {C₂ : Set (EuclideanSpace ℝ (Fin L))}
    {s : ℕ → EuclideanSpace ℝ (Fin N)} {π : ℕ → EuclideanSpace ℝ (Fin L)}
    (hseq : IsTRBCVMFBSeq H y lam p q α β η Λ_min θ κ₁ κ₂ I_max γ_s γ_π C₁ C₂ s π) (k : ℕ) :
    totalObj H y lam p q α β η C₁ C₂ (s (k + 1), π (k + 1)) +
        (((Λ_min * γ_bar / (2 - γ_bar)) / 2 *
          ‖(s (k + 1), π (k + 1)) - (s k, π k)‖ ^ 2 : ℝ) : EReal) ≤
      totalObj H y lam p q α β η C₁ C₂ (s k, π k) := by
  have hk_feas := hseq.mem_feasible k
  have hk1_feas := hseq.mem_feasible (k + 1)
  rcases (hseq.2.2 k).1 with ⟨i, _, _, hs_tr, hs_sol⟩
  have hπ_sol := (hseq.2.2 k).2
  have h1 := sufficient_decrease_signal H y hlam hp hp2 hq hα hβ hη hΛ_min
    (trRadius_nonneg I_max hθ q (s k) i)
    (lt_of_lt_of_le hγ_pos (hγs k).1) (hγs k).2 hγ_bar hk_feas.1 hk_feas.2
    (mem_closedBallComplement_trRadius I_max (lt_of_lt_of_le two_pos hq) hθ hθ1 (s k) i)
    hs_tr hs_sol
  have h2 := sufficient_decrease_kernel H y
    (lam := lam) (p := p) (q := q) (α := α) (β := β) (η := η)
    hΛ_min (lt_of_lt_of_le hγ_pos (hγπ k).1) (hγπ k).2 hγ_bar hk1_feas.1 hk_feas.2 hπ_sol
  have h2_sub : 0 < 2 - γ_bar := by linarith [(hγs 0).1, (hγs 0).2]
  have hμ_nn : 0 ≤ (Λ_min * γ_bar / (2 - γ_bar)) / 2 := by positivity
  have hprod_sq : ‖(s (k + 1), π (k + 1)) - (s k, π k)‖ ^ 2 ≤
      ‖s (k + 1) - s k‖ ^ 2 + ‖π (k + 1) - π k‖ ^ 2 := by
    have hnorm_def : ‖(s (k + 1), π (k + 1)) - (s k, π k)‖ =
        max ‖s (k + 1) - s k‖ ‖π (k + 1) - π k‖ := rfl
    rw [hnorm_def]
    rcases le_total ‖s (k + 1) - s k‖ ‖π (k + 1) - π k‖ with hle | hle
    · rw [max_eq_right hle]; exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [max_eq_left hle]; exact le_add_of_nonneg_right (sq_nonneg _)
  rw [totalObj_of_mem H y lam p q α β η (z := (s (k + 1), π (k + 1))) hk1_feas.1 hk1_feas.2,
    totalObj_of_mem H y lam p q α β η (z := (s k, π k)) hk_feas.1 hk_feas.2,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [totalObj_of_mem H y lam p q α β η (z := (s (k + 1), π (k + 1))) hk1_feas.1 hk1_feas.2,
    totalObj_of_mem H y lam p q α β η (z := (s (k + 1), π k)) hk1_feas.1 hk_feas.2,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  rw [totalObj_of_mem H y lam p q α β η (z := (s (k + 1), π k)) hk1_feas.1 hk_feas.2,
    totalObj_of_mem H y lam p q α β η (z := (s k, π k)) hk_feas.1 hk_feas.2,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  nlinarith

end AlgorithmAndDescent

end Papers.arxiv_2301_01514
