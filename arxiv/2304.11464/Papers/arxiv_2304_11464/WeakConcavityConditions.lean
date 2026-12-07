module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysios S. Kalogerias, "Model-Free Learning of Two-Stage Beamformers for Passive IRS-Aided
   Network Design", arXiv:2304.11464 (v2), https://arxiv.org/abs/2304.11464. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11464.Defs
public import PaperLib.Optimization.NonsmoothOptimization.WeaklyConvexRegularity
public import Mathlib.Analysis.Calculus.ImplicitContDiff

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Second-Stage SSOSC, Uniform Hölder Error Bounds, and Weak Concavity (Appendix B)

Formalization of Appendix B of Hashmi, Pougkakiotis, and Kalogerias (`arXiv:2304.11464` v1),
establishing weak convexity and weak concavity of the second-stage value function
`θ ↦ secondStageVal F (powerBall M K P) H θ w₀` under strong second-order sufficient optimality
conditions (`SecondStageSSOSC`) on the repaired maximization Lagrangian
`ssrmLagrangian F H P θ w₀ W lam`:

1. **KKT / SSOSC predicates and sphere KKT extraction**: repaired tangential-definiteness
   `SecondStageSSOSC` and literal source-printed `SecondStageSSOSCLiteral` (full Lagrangian
   Hessian invertibility from `zosga_arxiv_revision_1.tex:789`, shown inequivalent in both
   directions in `AppendixErrataAndWitnesses.lean`), bordered KKT Jacobian invertibility
   (`kktBorderedMap`, `isInvertible_kktBorderedMap_of_tangential_neg`), and KKT multiplier
   extraction on `powerBall M K P` (`exists_kkt_multiplier_on_powerBall`).
2. **Appendix B Case 1 (unique argmax + SSOSC)**: local `C²` regularity of the second-stage
   value function (`exists_local_contDiffOn_two_of_unique_argmax_ssosc`) via
   `ContDiffAt.implicitFunction`, yielding `C²` regularity on an open neighborhood of `Θ` and weak
   convexity / weak concavity on `Θ` (`case1_secondStageVal_contDiff_and_weaklyConcave`).
3. **Appendix B Lemma 6 and repaired general-`(F, H)` error-bound envelope theory**: Lemma 6
   (`secondStageArgmax_nonempty_isCompact` and `continuousOn_secondStageVal_of_compact`) under
   `(A1)-(A3)` alone, plus the repaired general-`(F, H)` selection, differentiability, and weak
   concavity results under explicit `UniformHolderErrorBound` and `SecondStageSSOSC`. Note that
   for the source's `(2SSRM)` Case 2 specialization (`zosga_arxiv_revision_1.tex:791, 918–953`),
   `(U(1))^K` phase invariance causes `SecondStageSSOSC` and `SecondStageSSOSCLiteral` to fail
   at every maximizer (`case2_sumrate_ssosc_refuted`), and deriving the Hölder/Łojasiewicz bound
   from real-analytic `H` and `sumrateUtility` relies on the unrefereed preprint
   `[denkowska2018upc]` (`arXiv:1804.10567`); the retained general-`(F, H)` theorem applies to
   discrete nondegenerate maximizers (`repaired_holder_ssosc_nonunique_witness`).

All results use standard Lean axioms.
-/

public section

noncomputable section

namespace Optimization
open scoped Gradient InnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Partial Fréchet derivative of `J : E × F → ℝ` with respect to the first variable. -/
def paramPartialFDerivM [NormedSpace ℝ E] (J : E × F → ℝ) (m : E) (θ : F) : E →L[ℝ] ℝ :=
  (fderiv ℝ J (m, θ)).comp (ContinuousLinearMap.inl ℝ E F)
/-- Definitional unfolding of `paramPartialFDerivM`. -/
theorem paramPartialFDerivM_def [NormedSpace ℝ E] (J : E × F → ℝ) (m : E) (θ : F) :
    paramPartialFDerivM J m θ = (fderiv ℝ J (m, θ)).comp (ContinuousLinearMap.inl ℝ E F) := by rfl
/-- Evaluation of `paramPartialFDerivM`. -/
theorem paramPartialFDerivM_apply [NormedSpace ℝ E] (J : E × F → ℝ) (m : E) (θ : F) (v : E) :
    paramPartialFDerivM J m θ v = fderiv ℝ J (m, θ) (v, 0) := by rfl
/-- Slice `fderiv` identity for `paramPartialFDerivM`. -/
theorem paramPartialFDerivM_eq_fderiv [NormedSpace ℝ E] {J : E × F → ℝ} {m : E} {θ : F}
    (hdiff : DifferentiableAt ℝ J (m, θ)) :
    paramPartialFDerivM J m θ = fderiv ℝ (fun m' ↦ J (m', θ)) m :=
  (hdiff.hasFDerivAt.comp m (hasFDerivAt_prodMk_left m θ)).fderiv.symm
/-- Partial Hessian map of `J` with respect to the first variable. -/
def paramHessianM [NormedSpace ℝ E] (J : E × F → ℝ) (m : E) (θ : F) : E →L[ℝ] (E →L[ℝ] ℝ) :=
  fderiv ℝ (fun m' ↦ paramPartialFDerivM J m' θ) m
/-- Definitional unfolding of `paramHessianM`. -/
theorem paramHessianM_def [NormedSpace ℝ E] (J : E × F → ℝ) (m : E) (θ : F) :
    paramHessianM J m θ = fderiv ℝ (fun m' ↦ paramPartialFDerivM J m' θ) m := by rfl
section Inner
variable [InnerProductSpace ℝ E] [CompleteSpace E]
/-- Riesz gradient of `J : E × F → ℝ` with respect to the first variable. -/
def paramGradM (J : E × F → ℝ) (m : E) (θ : F) : E :=
  (InnerProductSpace.toDual ℝ E).symm (paramPartialFDerivM J m θ)
/-- Definitional unfolding of `paramGradM`. -/
theorem paramGradM_def (J : E × F → ℝ) (m : E) (θ : F) :
    paramGradM J m θ = (InnerProductSpace.toDual ℝ E).symm (paramPartialFDerivM J m θ) := by rfl
/-- Slice `gradient` identity for `paramGradM`. -/
theorem paramGradM_eq_gradient {J : E × F → ℝ} {m : E} {θ : F}
    (hdiff : DifferentiableAt ℝ J (m, θ)) : paramGradM J m θ = gradient (fun m' ↦ J (m', θ)) m := by
  rw [paramGradM_def, paramPartialFDerivM_eq_fderiv hdiff, gradient]
/-- Partial Hessian operator of `J` with respect to the first variable. -/
def paramHessianOp (J : E × F → ℝ) (m : E) (θ : F) : E →L[ℝ] E :=
  fderiv ℝ (fun m' ↦ paramGradM J m' θ) m
/-- Definitional unfolding of `paramHessianOp`. -/
theorem paramHessianOp_def (J : E × F → ℝ) (m : E) (θ : F) :
    paramHessianOp J m θ = fderiv ℝ (fun m' ↦ paramGradM J m' θ) m := by rfl
/-- Invertibility equivalence between `paramHessianOp` and `paramHessianM`. -/
theorem isInvertible_paramHessianOp_iff (J : E × F → ℝ) (m : E) (θ : F) :
    (paramHessianOp J m θ).IsInvertible ↔ (paramHessianM J m θ).IsInvertible := by
  let e : (E →L[ℝ] ℝ) ≃L[ℝ] E := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv
  have hrel : paramHessianOp J m θ = e.toContinuousLinearMap.comp (paramHessianM J m θ) :=
    e.comp_fderiv (f := fun m' ↦ paramPartialFDerivM J m' θ) (x := m)
  rw [hrel]
  refine ⟨fun ⟨g, hg⟩ ↦ ⟨g.trans e.symm, ContinuousLinearMap.ext fun v ↦ ?_⟩,
    fun ⟨g, hg⟩ ↦ ⟨g.trans e, ContinuousLinearMap.ext fun v ↦ ?_⟩⟩
  · simpa [e] using congrArg (fun T ↦ e.symm (T v)) hg
  · simpa [e] using congrArg (fun T ↦ e (T v)) hg
/-- Positivity of `⟪paramHessianOp J m θ v, v⟫_ℝ` implies invertibility of `paramHessianM`. -/
theorem isInvertible_paramHessianM_of_pos_inner [FiniteDimensional ℝ E] {J : E × F → ℝ} {m : E}
    {θ : F} (hpos : ∀ v : E, v ≠ 0 → 0 < ⟪paramHessianOp J m θ v, v⟫_ℝ) :
    (paramHessianM J m θ).IsInvertible := by
  rw [← isInvertible_paramHessianOp_iff]
  have hinj : Function.Injective (paramHessianOp J m θ) :=
    (injective_iff_map_eq_zero _).mpr fun v hv ↦ by
      by_contra hne; have h := hpos v hne; rw [hv, inner_zero_left] at h; exact lt_irrefl 0 h
  exact ⟨(LinearEquiv.ofBijective _
    ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩).toContinuousLinearEquiv, rfl⟩
end Inner
end Optimization

namespace Papers.arxiv_2304_11464

open Filter Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace NNReal RealInnerProductSpace

/-! ### 1. KKT / SSOSC Predicates, Bordered Jacobian, and Sphere KKT Extraction -/

section KKTAndSSOSC

/-- Repaired strong second-order sufficient optimality condition (`SecondStageSSOSC`) for the
maximization Lagrangian `ssrmLagrangian F H P θ w₀ W lam` on `{W | ‖W‖ ^ 2 ≤ P}` (`0 < P`).
When `‖WStar‖ ^ 2 = P`, this replaces the source's literal full-Hessian invertibility condition
(`SecondStageSSOSCLiteral`, `zosga_arxiv_revision_1.tex:789`) with tangential negative
definiteness on `{v | ⟪WStar, v⟫_ℝ = 0}`, which is strictly inequivalent in both directions
(`erratum5_ssosc_vs_literal_inequivalence`) and gives bordered KKT invertibility. -/
def SecondStageSSOSC {S M_U : ℕ} {Ω : Type*}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (P : ℝ) (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω)
    (WStar : EuclideanSpace ℂ (Fin M_U)) (lamStar : ℝ) : Prop :=
  0 < P ∧ ‖WStar‖ ^ 2 ≤ P ∧ 0 ≤ lamStar ∧
    (‖WStar‖ ^ 2 = P ∨ lamStar = 0) ∧ (‖WStar‖ ^ 2 < P → lamStar = 0) ∧
    fderiv ℝ (fun W ↦ ssrmLagrangian F H P θ w₀ W lamStar) WStar = 0 ∧
    (‖WStar‖ ^ 2 = P → 0 < lamStar) ∧
    (‖WStar‖ ^ 2 < P →
      (Optimization.paramHessianM
        (fun p : EuclideanSpace ℂ (Fin M_U) × EuclideanSpace ℝ (Fin S) ↦
          -F p.1 (H p.2 w₀)) WStar θ).IsInvertible) ∧
    (‖WStar‖ ^ 2 = P →
      ∀ v : EuclideanSpace ℂ (Fin M_U), v ≠ 0 → ⟪WStar, v⟫_ℝ = 0 →
        ⟪fderiv ℝ (fun W' ↦ gradient (fun W ↦ ssrmLagrangian F H P θ w₀ W lamStar) W')
          WStar v, v⟫_ℝ < 0)

/-- Definitional unfolding of `SecondStageSSOSC`. -/
theorem secondStageSSOSC_def {S M_U : ℕ} {Ω : Type*}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (P : ℝ) (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω)
    (WStar : EuclideanSpace ℂ (Fin M_U)) (lamStar : ℝ) :
    SecondStageSSOSC F H P θ w₀ WStar lamStar =
      (0 < P ∧ ‖WStar‖ ^ 2 ≤ P ∧ 0 ≤ lamStar ∧
        (‖WStar‖ ^ 2 = P ∨ lamStar = 0) ∧ (‖WStar‖ ^ 2 < P → lamStar = 0) ∧
        fderiv ℝ (fun W ↦ ssrmLagrangian F H P θ w₀ W lamStar) WStar = 0 ∧
        (‖WStar‖ ^ 2 = P → 0 < lamStar) ∧
        (‖WStar‖ ^ 2 < P →
          (Optimization.paramHessianM
            (fun p : EuclideanSpace ℂ (Fin M_U) × EuclideanSpace ℝ (Fin S) ↦
              -F p.1 (H p.2 w₀)) WStar θ).IsInvertible) ∧
        (‖WStar‖ ^ 2 = P →
          ∀ v : EuclideanSpace ℂ (Fin M_U), v ≠ 0 → ⟪WStar, v⟫_ℝ = 0 →
            ⟪fderiv ℝ (fun W' ↦ gradient (fun W ↦ ssrmLagrangian F H P θ w₀ W lamStar) W')
              WStar v, v⟫_ℝ < 0)) := by
  rw [SecondStageSSOSC]

/-- Logical characterization of `SecondStageSSOSC`. -/
@[simp, grind =] theorem secondStageSSOSC_iff {S M_U : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {P : ℝ} {θ : EuclideanSpace ℝ (Fin S)} {w₀ : Ω}
    {WStar : EuclideanSpace ℂ (Fin M_U)} {lamStar : ℝ} :
    SecondStageSSOSC F H P θ w₀ WStar lamStar ↔
      0 < P ∧ ‖WStar‖ ^ 2 ≤ P ∧ 0 ≤ lamStar ∧
        (‖WStar‖ ^ 2 = P ∨ lamStar = 0) ∧ (‖WStar‖ ^ 2 < P → lamStar = 0) ∧
        fderiv ℝ (fun W ↦ ssrmLagrangian F H P θ w₀ W lamStar) WStar = 0 ∧
        (‖WStar‖ ^ 2 = P → 0 < lamStar) ∧
        (‖WStar‖ ^ 2 < P →
          (Optimization.paramHessianM
            (fun p : EuclideanSpace ℂ (Fin M_U) × EuclideanSpace ℝ (Fin S) ↦
              -F p.1 (H p.2 w₀)) WStar θ).IsInvertible) ∧
        (‖WStar‖ ^ 2 = P →
          ∀ v : EuclideanSpace ℂ (Fin M_U), v ≠ 0 → ⟪WStar, v⟫_ℝ = 0 →
            ⟪fderiv ℝ (fun W' ↦ gradient (fun W ↦ ssrmLagrangian F H P θ w₀ W lamStar) W')
              WStar v, v⟫_ℝ < 0) := by
  rw [secondStageSSOSC_def]

/-- Feasibility on `powerBall M K P` from `SecondStageSSOSC`. -/
theorem SecondStageSSOSC.mem_powerBall {S M K : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin (M * K)) → EuclideanSpace ℂ (Fin (M * K)) → ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin (M * K))}
    {P : ℝ} {θ : EuclideanSpace ℝ (Fin S)} {w₀ : Ω}
    {WStar : EuclideanSpace ℂ (Fin (M * K))} {lamStar : ℝ}
    (h : SecondStageSSOSC F H P θ w₀ WStar lamStar) :
    WStar ∈ powerBall M K P := by
  rw [secondStageSSOSC_iff] at h
  exact (mem_powerBall_iff_norm_sq_le h.1.le).mpr h.2.1

/-- Literal source second-order sufficient condition (`zosga_arxiv_revision_1.tex:789`):
strict complementarity together with invertibility of the full unconstrained Lagrangian Hessian
`∇²_W L(W*, λ*)`. Shown inequivalent in both directions to `SecondStageSSOSC` in
`erratum5_ssosc_vs_literal_inequivalence`. -/
def SecondStageSSOSCLiteral {S M_U : ℕ} {Ω : Type*}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (P : ℝ) (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω)
    (WStar : EuclideanSpace ℂ (Fin M_U)) (lamStar : ℝ) : Prop :=
  0 < P ∧ ‖WStar‖ ^ 2 ≤ P ∧ 0 ≤ lamStar ∧
    (‖WStar‖ ^ 2 = P ∨ lamStar = 0) ∧ (‖WStar‖ ^ 2 < P → lamStar = 0) ∧
    fderiv ℝ (fun W ↦ ssrmLagrangian F H P θ w₀ W lamStar) WStar = 0 ∧
    (‖WStar‖ ^ 2 = P → 0 < lamStar) ∧
    (fderiv ℝ (fun W' ↦ gradient (fun W ↦ ssrmLagrangian F H P θ w₀ W lamStar) W')
      WStar).IsInvertible

/-- Definitional unfolding of `SecondStageSSOSCLiteral`. -/
theorem secondStageSSOSCLiteral_def {S M_U : ℕ} {Ω : Type*}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (P : ℝ) (θ : EuclideanSpace ℝ (Fin S)) (w₀ : Ω)
    (WStar : EuclideanSpace ℂ (Fin M_U)) (lamStar : ℝ) :
    SecondStageSSOSCLiteral F H P θ w₀ WStar lamStar =
      (0 < P ∧ ‖WStar‖ ^ 2 ≤ P ∧ 0 ≤ lamStar ∧
        (‖WStar‖ ^ 2 = P ∨ lamStar = 0) ∧ (‖WStar‖ ^ 2 < P → lamStar = 0) ∧
        fderiv ℝ (fun W ↦ ssrmLagrangian F H P θ w₀ W lamStar) WStar = 0 ∧
        (‖WStar‖ ^ 2 = P → 0 < lamStar) ∧
        (fderiv ℝ (fun W' ↦ gradient (fun W ↦ ssrmLagrangian F H P θ w₀ W lamStar) W')
          WStar).IsInvertible) := by
  rw [SecondStageSSOSCLiteral]

/-- Logical characterization of `SecondStageSSOSCLiteral`. -/
@[simp, grind =] theorem secondStageSSOSCLiteral_iff {S M_U : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {P : ℝ} {θ : EuclideanSpace ℝ (Fin S)} {w₀ : Ω}
    {WStar : EuclideanSpace ℂ (Fin M_U)} {lamStar : ℝ} :
    SecondStageSSOSCLiteral F H P θ w₀ WStar lamStar ↔
      0 < P ∧ ‖WStar‖ ^ 2 ≤ P ∧ 0 ≤ lamStar ∧
        (‖WStar‖ ^ 2 = P ∨ lamStar = 0) ∧ (‖WStar‖ ^ 2 < P → lamStar = 0) ∧
        fderiv ℝ (fun W ↦ ssrmLagrangian F H P θ w₀ W lamStar) WStar = 0 ∧
        (‖WStar‖ ^ 2 = P → 0 < lamStar) ∧
        (fderiv ℝ (fun W' ↦ gradient (fun W ↦ ssrmLagrangian F H P θ w₀ W lamStar) W')
          WStar).IsInvertible := by
  rw [secondStageSSOSCLiteral_def]

/-- Bordered KKT Jacobian `(v, dl) ↦ (H_L v - (2 * dl) • WStar, 2 * ⟪WStar, v⟫_ℝ)`. -/
def kktBorderedMap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H_L : E →L[ℝ] E) (WStar : E) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  (H_L.comp (.fst ℝ E ℝ) -
    (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).smulRight WStar).comp (.snd ℝ E ℝ)).prod
    (((2 : ℝ) • innerSL ℝ WStar).comp (.fst ℝ E ℝ))

/-- Definitional unfolding of `kktBorderedMap`. -/
theorem kktBorderedMap_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H_L : E →L[ℝ] E) (WStar : E) :
    kktBorderedMap H_L WStar =
      (H_L.comp (.fst ℝ E ℝ) -
        (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).smulRight WStar).comp (.snd ℝ E ℝ)).prod
        (((2 : ℝ) • innerSL ℝ WStar).comp (.fst ℝ E ℝ)) := by
  rw [kktBorderedMap]

/-- Evaluation formula for `kktBorderedMap`. -/
@[simp, grind =] theorem kktBorderedMap_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (H_L : E →L[ℝ] E) (WStar : E) (p : E × ℝ) :
    kktBorderedMap H_L WStar p = (H_L p.1 - (2 * p.2) • WStar, 2 * ⟪WStar, p.1⟫_ℝ) := by
  rw [kktBorderedMap_def]
  refine Prod.ext ?_ ?_
  · simp [two_smul]; module
  · simp [two_mul]

/-- Tangential negative definiteness on `{v | ⟪WStar, v⟫_ℝ = 0}` with `‖WStar‖ ^ 2 = P > 0`
implies invertibility of the bordered KKT Jacobian `kktBorderedMap H_L WStar`. -/
theorem isInvertible_kktBorderedMap_of_tangential_neg {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {H_L : E →L[ℝ] E} {WStar : E} {P : ℝ} (hP : 0 < P) (hnorm : ‖WStar‖ ^ 2 = P)
    (htang : ∀ v : E, v ≠ 0 → ⟪WStar, v⟫_ℝ = 0 → ⟪H_L v, v⟫_ℝ < 0) :
    (kktBorderedMap H_L WStar).IsInvertible := by
  let L : (E × ℝ) →ₗ[ℝ] (E × ℝ) := (kktBorderedMap H_L WStar).toLinearMap
  have hinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨v, dl⟩ hmem
    have h0 : kktBorderedMap H_L WStar (v, dl) = (0, 0) := LinearMap.mem_ker.mp hmem
    rw [kktBorderedMap_apply, Prod.ext_iff] at h0
    have horth : ⟪WStar, v⟫_ℝ = 0 := by linarith [h0.2]
    have hHL : H_L v = (2 * dl) • WStar := sub_eq_zero.mp h0.1
    have hinner : ⟪H_L v, v⟫_ℝ = 0 := by
      rw [hHL, real_inner_smul_left, horth, mul_zero]
    have hv0 : v = 0 := by
      by_contra hvne
      exact (htang v hvne horth).ne hinner
    have hWne : WStar ≠ 0 := by
      intro hW
      have : (0 : ℝ) = P := by simpa [hW] using hnorm
      linarith
    have hdl : dl = 0 := by
      have hsm : (2 * dl) • WStar = 0 := by simpa [hv0] using hHL.symm
      rcases smul_eq_zero.mp hsm with h2 | hW
      · linarith
      · exact absurd hW hWne
    exact Prod.ext hv0 hdl
  let eL : (E × ℝ) ≃ₗ[ℝ] (E × ℝ) :=
    LinearEquiv.ofBijective L ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨eL.toContinuousLinearEquiv, ContinuousLinearMap.ext fun _ ↦ rfl⟩

/-- Elementary KKT multiplier extraction on `powerBall M K P` via the spherical curve
`γ(t) = (√P / ‖W + t • v‖) • (W + t • v)` when `‖W‖ ^ 2 = P > 0`, and Fermat's theorem when
`‖W‖ ^ 2 < P`. -/
theorem exists_kkt_multiplier_on_powerBall {S M K : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin (M * K)) → EuclideanSpace ℂ (Fin (M * K)) → ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin (M * K))}
    {P : ℝ} {θ : EuclideanSpace ℝ (Fin S)} {w₀ : Ω}
    {W : EuclideanSpace ℂ (Fin (M * K))}
    (hP : 0 < P) (hW : W ∈ powerBall M K P)
    (hmax : IsMaxOn (fun W' ↦ F W' (H θ w₀)) (powerBall M K P) W)
    (hdiff : DifferentiableAt ℝ (fun W' ↦ F W' (H θ w₀)) W) :
    ∃ lam : ℝ, 0 ≤ lam ∧ (‖W‖ ^ 2 < P → lam = 0) ∧
      (‖W‖ ^ 2 < P → fderiv ℝ (fun W' ↦ F W' (H θ w₀)) W = 0) ∧
      (‖W‖ ^ 2 = P →
        lam = fderiv ℝ (fun W' ↦ F W' (H θ w₀)) W W / (2 * P) ∧
        ∀ v : EuclideanSpace ℂ (Fin (M * K)), ⟪W, v⟫_ℝ = 0 →
          fderiv ℝ (fun W' ↦ F W' (H θ w₀)) W v = 0) ∧
      fderiv ℝ (fun W' ↦ ssrmLagrangian F H P θ w₀ W' lam) W = 0 := by
  have hle : ‖W‖ ^ 2 ≤ P := (mem_powerBall_iff_norm_sq_le hP.le).mp hW
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hball_lt : ‖W‖ < Real.sqrt P := Real.lt_sqrt_of_sq_lt hlt
    have hloc : IsLocalMax (fun W' ↦ F W' (H θ w₀)) W := by
      refine hmax.isLocalMax ?_
      rw [powerBall_def]
      refine Metric.mem_nhds_iff.mpr ⟨Real.sqrt P - ‖W‖, sub_pos.mpr hball_lt, fun y hy ↦ ?_⟩
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have hy' : ‖y‖ ≤ Real.sqrt P := by
        have := norm_le_norm_sub_add y W
        linarith
      simpa [Metric.mem_closedBall, dist_zero_right] using hy'
    have hf0 : fderiv ℝ (fun W' ↦ F W' (H θ w₀)) W = 0 := hloc.fderiv_eq_zero
    have hlag : (fun W' ↦ ssrmLagrangian F H P θ w₀ W' 0) = fun W' ↦ F W' (H θ w₀) := by
      ext W'; simp [ssrmLagrangian_apply]
    refine ⟨0, le_rfl, fun _ ↦ rfl, fun _ ↦ hf0, fun heq' ↦ absurd heq' hlt.ne, ?_⟩
    rw [hlag]; exact hf0
  · set φ := fderiv ℝ (fun W' ↦ F W' (H θ w₀)) W
    set lam : ℝ := φ W / (2 * P)
    have h0_mem : (0 : EuclideanSpace ℂ (Fin (M * K))) ∈ powerBall M K P := by
      rw [mem_powerBall_iff, norm_zero]; exact Real.sqrt_nonneg P
    have hseg : segment ℝ W 0 ⊆ powerBall M K P :=
      (convex_powerBall M K P).segment_subset hW h0_mem
    have hnegW_cone : -W ∈ posTangentConeAt (powerBall M K P) W := by
      simpa using sub_mem_posTangentConeAt_of_segment_subset hseg
    have hnonpos : φ (-W) ≤ 0 :=
      (hmax.isLocalMaxOn).hasFDerivWithinAt_nonpos hdiff.hasFDerivAt.hasFDerivWithinAt hnegW_cone
    have hφW_nonneg : 0 ≤ φ W := by
      rw [map_neg] at hnonpos; linarith
    have hlam_nonneg : 0 ≤ lam := div_nonneg hφW_nonneg (by positivity)
    have htang : ∀ v : EuclideanSpace ℂ (Fin (M * K)), ⟪W, v⟫_ℝ = 0 → φ v = 0 := by
      intro v hv
      let n2 : ℝ → ℝ := fun t ↦ P + t ^ 2 * ‖v‖ ^ 2
      let c : ℝ → ℝ := fun t ↦ Real.sqrt P / Real.sqrt (n2 t)
      let γ : ℝ → EuclideanSpace ℂ (Fin (M * K)) := fun t ↦ c t • (W + t • v)
      have hn2_pos : ∀ t : ℝ, 0 < n2 t := fun t ↦ by dsimp [n2]; positivity
      have hnorm_sq : ∀ t : ℝ, ‖W + t • v‖ ^ 2 = n2 t := fun t ↦ by
        rw [norm_add_sq_real, heq, real_inner_smul_right, hv, mul_zero, mul_zero, add_zero,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hnorm_eq : ∀ t : ℝ, ‖W + t • v‖ = Real.sqrt (n2 t) := fun t ↦ by
        rw [← hnorm_sq t, Real.sqrt_sq (norm_nonneg _)]
      have hγ_mem : ∀ t : ℝ, γ t ∈ powerBall M K P := fun t ↦ by
        rw [mem_powerBall_iff]
        dsimp [γ, c]
        rw [norm_smul, hnorm_eq t, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg P)
          (Real.sqrt_nonneg _)), div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hn2_pos t)).ne']
      have hn2_deriv : HasDerivAt n2 0 0 := by
        have h1 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖v‖ ^ 2)).const_add P
        simpa [n2] using h1
      have hc_deriv : HasDerivAt c 0 0 := by
        have hsqrt := hn2_deriv.sqrt (by simpa [n2] using hP.ne')
        have hc' := (hasDerivAt_const (0 : ℝ) (Real.sqrt P)).fun_div hsqrt
          (Real.sqrt_pos.mpr (by simpa [n2] using hP)).ne'
        simpa [c] using hc'
      have hc0 : c 0 = 1 := by
        dsimp [c, n2]
        simp [div_self (Real.sqrt_pos.mpr hP).ne']
      have hu_deriv : HasDerivAt (fun t : ℝ ↦ W + t • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add W
      have hγ_deriv : HasDerivAt γ v 0 := by
        have hsm := hc_deriv.fun_smul hu_deriv
        simpa only [γ, hc0, zero_smul, one_smul, zero_add, add_zero] using hsm
      have hγ0 : γ 0 = W := by simp [γ, hc0]
      have hloc_γ : IsLocalMax (fun t : ℝ ↦ F (γ t) (H θ w₀)) 0 :=
        Filter.Eventually.of_forall fun t ↦ by simpa [hγ0] using hmax (hγ_mem t)
      have hdiff0 : HasFDerivAt (fun W' ↦ F W' (H θ w₀)) φ (γ 0) := by
        simpa [hγ0, φ] using hdiff.hasFDerivAt
      exact hloc_γ.hasDerivAt_eq_zero (hdiff0.comp_hasDerivAt 0 hγ_deriv)
    have hlag_deriv : HasFDerivAt (fun W' ↦ ssrmLagrangian F H P θ w₀ W' lam)
        (φ - (2 * lam) • innerSL ℝ W) W := by
      have hfn : (fun W' ↦ ssrmLagrangian F H P θ w₀ W' lam) =
          fun W' ↦ F W' (H θ w₀) - lam * (‖W'‖ ^ 2 - P) := by
        ext W'; exact ssrmLagrangian_apply _ _ _ _ _ _ _
      rw [hfn]
      have h2 := ((hasStrictFDerivAt_norm_sq W).hasFDerivAt.sub
        (hasFDerivAt_const P W)).const_mul lam
      refine (hdiff.hasFDerivAt.sub h2).congr_fderiv ?_
      ext u
      simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, sub_zero]
      ring
    have hlag_zero : φ - (2 * lam) • innerSL ℝ W = 0 := by
      ext u
      have horth : ⟪W, u - (⟪W, u⟫_ℝ / P) • W⟫_ℝ = 0 := by
        rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, heq,
          div_mul_cancel₀ _ hP.ne', sub_self]
      have hφv := htang _ horth
      rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hφv
      have hlam_eq : φ W = 2 * lam * P := by
        dsimp [lam]; field_simp [hP.ne']
      simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, zero_apply]
      rw [hφv, hlam_eq]
      field_simp [hP.ne']
      ring
    refine ⟨lam, hlam_nonneg, fun hlt' ↦ absurd heq hlt'.ne, fun hlt' ↦ absurd heq hlt'.ne,
      fun _ ↦ ⟨rfl, htang⟩, ?_⟩
    rw [hlag_deriv.fderiv, hlag_zero]

end KKTAndSSOSC

/-! ### 2. Shared Local KKT-IFT Branch and Appendix B Case 1 -/

section Case1

private def gradF {S M_U : ℕ} {Ω : Type*}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (w₀ : Ω) (θ : EuclideanSpace ℝ (Fin S)) (W : EuclideanSpace ℂ (Fin M_U)) :
    EuclideanSpace ℂ (Fin M_U) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℂ (Fin M_U))).symm
    ((fderiv ℝ (Function.uncurry F) (W, H θ w₀)).comp (.inl ℝ _ _))

private lemma fderiv_F_slice {S M_U : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (w₀ : Ω) (θ : EuclideanSpace ℝ (Fin S)) (W : EuclideanSpace ℂ (Fin M_U)) :
    fderiv ℝ (fun W' ↦ F W' (H θ w₀)) W =
      (fderiv ℝ (Function.uncurry F) (W, H θ w₀)).comp (.inl ℝ _ _) := by
  have h1 := (hF.differentiable one_ne_zero (W, H θ w₀)).hasFDerivAt.comp W
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) W (H θ w₀))
  simpa [Function.comp_def] using h1.fderiv

private lemma gradient_F_slice {S M_U : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (w₀ : Ω) (θ : EuclideanSpace ℝ (Fin S)) (W : EuclideanSpace ℂ (Fin M_U)) :
    gradient (fun W' ↦ F W' (H θ w₀)) W = gradF F H w₀ θ W := by
  rw [gradient, fderiv_F_slice hF]; rfl

private lemma differentiableAt_F_slice {S M_U : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (w₀ : Ω) (θ : EuclideanSpace ℝ (Fin S)) (W : EuclideanSpace ℂ (Fin M_U)) :
    DifferentiableAt ℝ (fun W' ↦ F W' (H θ w₀)) W :=
  (hF.differentiable one_ne_zero (W, H θ w₀)).comp (g := Function.uncurry F)
    (f := fun W' ↦ (W', H θ w₀)) W
    ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const _))

private lemma gradient_ssrmLagrangian_eq {S M_U : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (P : ℝ) (w₀ : Ω) (θ : EuclideanSpace ℝ (Fin S))
    (W : EuclideanSpace ℂ (Fin M_U)) (lam : ℝ) :
    gradient (fun W' ↦ ssrmLagrangian F H P θ w₀ W' lam) W =
      gradF F H w₀ θ W - (2 * lam) • W := by
  have hdiff : DifferentiableAt ℝ (fun W' ↦ F W' (H θ w₀)) W :=
    differentiableAt_F_slice hF H w₀ θ W
  have hlag : HasFDerivAt (fun W' ↦ ssrmLagrangian F H P θ w₀ W' lam)
      ((fderiv ℝ (Function.uncurry F) (W, H θ w₀)).comp (.inl ℝ _ _) -
        (2 * lam) • innerSL ℝ W) W := by
    have hfn : (fun W' ↦ ssrmLagrangian F H P θ w₀ W' lam) =
        fun W' ↦ F W' (H θ w₀) - lam * (‖W'‖ ^ 2 - P) := by
      ext W'; exact ssrmLagrangian_apply _ _ _ _ _ _ _
    rw [hfn]
    have h1 := hdiff.hasFDerivAt
    rw [fderiv_F_slice hF] at h1
    have h2 := ((hasStrictFDerivAt_norm_sq W).hasFDerivAt.sub
      (hasFDerivAt_const P W)).const_mul lam
    refine (h1.sub h2).congr_fderiv ?_
    ext u
    simp only [sub_apply, smul_apply, smul_eq_mul, innerSL_apply_apply, sub_zero]
    ring
  rw [gradient, hlag.fderiv, map_sub, map_smul]
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℂ (Fin M_U))).symm
      (innerSL ℝ W) = W :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℂ (Fin M_U))).symm_apply_apply W
  rw [hdual]; rfl

private lemma contDiffAt_gradF {S M_U : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {w₀ : Ω} {𝒰 : Set (EuclideanSpace ℝ (Fin S))} {θ₀ : EuclideanSpace ℝ (Fin S)}
    (hF : ContDiff ℝ 2 (Function.uncurry F)) (h𝒰 : IsOpen 𝒰)
    (hH : ContDiffOn ℝ 2 (fun θ ↦ H θ w₀) 𝒰) (hθ₀ : θ₀ ∈ 𝒰)
    (W₀ : EuclideanSpace ℂ (Fin M_U)) :
    ContDiffAt ℝ 1
      (fun p : EuclideanSpace ℝ (Fin S) × EuclideanSpace ℂ (Fin M_U) ↦
        gradF F H w₀ p.1 p.2) (θ₀, W₀) := by
  let E_W := EuclideanSpace ℂ (Fin M_U)
  let T_grad : (E_W × E_W →L[ℝ] ℝ) →L[ℝ] E_W :=
    ((InnerProductSpace.toDual ℝ E_W).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (.precomp ℝ (.inl ℝ E_W E_W))
  have hF_fd : ContDiffAt ℝ 1 (fderiv ℝ (Function.uncurry F)) (W₀, H θ₀ w₀) :=
    hF.contDiffAt.fderiv_right (m := 1) (by norm_num)
  have hH_at : ContDiffAt ℝ 1 (fun θ ↦ H θ w₀) θ₀ :=
    (hH.contDiffAt (h𝒰.mem_nhds hθ₀)).of_le (by norm_num)
  have hpair : ContDiffAt ℝ 1
      (fun p : EuclideanSpace ℝ (Fin S) × E_W ↦ (p.2, H p.1 w₀)) (θ₀, W₀) :=
    contDiffAt_snd.prodMk (hH_at.comp (θ₀, W₀) contDiffAt_fst)
  have hcomp := T_grad.contDiff.contDiffAt.comp (θ₀, W₀) (hF_fd.comp (θ₀, W₀) hpair)
  simpa [T_grad, gradF, Function.comp_def] using hcomp

private lemma isInvertible_neg_iff {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    (-T).IsInvertible ↔ T.IsInvertible := by
  have hneg : ∀ S : E →L[ℝ] F, S.IsInvertible → (-S).IsInvertible := by
    rintro S ⟨e, rfl⟩
    refine ⟨{ toLinearMap := -e.toLinearMap
              invFun := fun y ↦ -e.symm y
              left_inv := fun x ↦ by simp
              right_inv := fun y ↦ by simp
              continuous_toFun := e.continuous_toFun.neg
              continuous_invFun := e.continuous_invFun.neg }, ?_⟩
    ext x; rfl
  exact ⟨fun h ↦ by simpa only [neg_neg] using hneg (-T) h, hneg T⟩

private lemma exists_kkt_ift_branch {S M K : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin (M * K)) → EuclideanSpace ℂ (Fin (M * K)) → ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin (M * K))}
    {P : ℝ} {w₀ : Ω} {𝒰 : Set (EuclideanSpace ℝ (Fin S))}
    {θ₀ : EuclideanSpace ℝ (Fin S)} {W₀ : EuclideanSpace ℂ (Fin (M * K))} {lam₀ : ℝ}
    (hP : 0 < P) (hF : ContDiff ℝ 2 (Function.uncurry F))
    (h𝒰 : IsOpen 𝒰) (hH : ContDiffOn ℝ 2 (fun θ ↦ H θ w₀) 𝒰) (hθ₀ : θ₀ ∈ 𝒰)
    (hssosc : SecondStageSSOSC F H P θ₀ w₀ W₀ lam₀) :
    ∃ (W_loc : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℂ (Fin (M * K)))
      (lam_loc : EuclideanSpace ℝ (Fin S) → ℝ)
      (V_loc : Set (EuclideanSpace ℝ (Fin S))),
      IsOpen V_loc ∧ θ₀ ∈ V_loc ∧ V_loc ⊆ 𝒰 ∧
      ContDiffOn ℝ 1 W_loc V_loc ∧ ContDiffOn ℝ 1 lam_loc V_loc ∧
      W_loc θ₀ = W₀ ∧
      (∀ θ ∈ V_loc, W_loc θ ∈ powerBall M K P) ∧
      (∀ θ ∈ V_loc, ∀ δ : EuclideanSpace ℂ (Fin (M * K)),
        fderiv ℝ (fun W' ↦ F W' (H θ w₀)) (W_loc θ) δ =
          2 * lam_loc θ * ⟪W_loc θ, δ⟫_ℝ) ∧
      ((∀ θ ∈ V_loc, lam_loc θ = 0) ∨ (∀ θ ∈ V_loc, ‖W_loc θ‖ ^ 2 = P)) ∧
      (∀ W_opt : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℂ (Fin (M * K)),
        Tendsto W_opt (𝓝 θ₀) (𝓝 W₀) →
        (∀ᶠ θ in 𝓝 θ₀, W_opt θ ∈ powerBall M K P ∧
          IsMaxOn (fun W' ↦ F W' (H θ w₀)) (powerBall M K P) (W_opt θ)) →
        ∀ᶠ θ in 𝓝 θ₀, W_opt θ = W_loc θ) := by
  let E_W := EuclideanSpace ℂ (Fin (M * K))
  let E_θ := EuclideanSpace ℝ (Fin S)
  have hF1 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (by norm_num)
  have hH_cont : ContinuousAt (fun θ ↦ H θ w₀) θ₀ :=
    ((hH.contDiffAt (h𝒰.mem_nhds hθ₀)).continuousAt)
  rw [secondStageSSOSC_iff] at hssosc
  rcases hssosc with ⟨_, hW₀_le, hlam₀_nn, _, hlam₀_lt, hstat₀, hsc₀, hint₀, htang₀⟩
  rcases lt_or_eq_of_le hW₀_le with hW₀_lt | hW₀_eq
  · have hlam₀_zero : lam₀ = 0 := hlam₀_lt hW₀_lt
    let Φ : E_θ × E_W → E_W := fun p ↦ gradF F H w₀ p.1 p.2
    have hΦ_cd : ContDiffAt ℝ 1 Φ (θ₀, W₀) := contDiffAt_gradF hF h𝒰 hH hθ₀ W₀
    have hΦ_zero : Φ (θ₀, W₀) = 0 := by
      have hlag : (fun W ↦ ssrmLagrangian F H P θ₀ w₀ W lam₀) = fun W ↦ F W (H θ₀ w₀) := by
        ext W; simp [ssrmLagrangian_apply, hlam₀_zero]
      rw [hlag] at hstat₀
      dsimp [Φ]
      rw [← gradient_F_slice hF1, gradient, hstat₀, map_zero]
    let J_neg : E_W × E_θ → ℝ := fun p ↦ -F p.1 (H p.2 w₀)
    have hgrad_neg : ∀ W : E_W,
        Optimization.paramGradM J_neg W θ₀ = -Φ (θ₀, W) := fun W ↦ by
      have hd_W : DifferentiableAt ℝ J_neg (W, θ₀) := by
        have hH_at_snd : DifferentiableAt ℝ (fun p : E_W × E_θ ↦ H p.2 w₀) (W, θ₀) :=
          ((hH.contDiffAt (h𝒰.mem_nhds hθ₀)).differentiableAt (by norm_num)).comp
            (g := fun θ ↦ H θ w₀) (f := Prod.snd) (W, θ₀)
            (differentiableAt_snd (𝕜 := ℝ) (E := E_W) (F := E_θ))
        have h1 : DifferentiableAt ℝ (fun p : E_W × E_θ ↦ (p.1, H p.2 w₀)) (W, θ₀) :=
          (differentiableAt_fst (𝕜 := ℝ) (E := E_W) (F := E_θ)).prodMk hH_at_snd
        exact ((hF.differentiable (by norm_num) (W, H θ₀ w₀)).comp (W, θ₀) h1).neg
      rw [Optimization.paramGradM_eq_gradient hd_W]
      have hfn : (fun m' ↦ J_neg (m', θ₀)) = -(fun m' ↦ F m' (H θ₀ w₀)) := rfl
      rw [hfn, gradient, fderiv_neg, map_neg, ← gradient, gradient_F_slice hF1]
    have hhess_neg : Optimization.paramHessianOp J_neg W₀ θ₀ =
        -(fderiv ℝ Φ (θ₀, W₀) ∘L .inr ℝ E_θ E_W) := by
      rw [Optimization.paramHessianOp_def]
      have hfn : (fun m' ↦ Optimization.paramGradM J_neg m' θ₀) = -(fun m' ↦ Φ (θ₀, m')) :=
        funext hgrad_neg
      have hcomp : HasFDerivAt (fun m' : E_W ↦ Φ (θ₀, m'))
          (fderiv ℝ Φ (θ₀, W₀) ∘L .inr ℝ E_θ E_W) W₀ :=
        (hΦ_cd.differentiableAt one_ne_zero).hasFDerivAt.comp W₀
          (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ₀ W₀)
      rw [hfn, fderiv_neg, hcomp.fderiv]
    have hΦ_inv : (fderiv ℝ Φ (θ₀, W₀) ∘L .inr ℝ E_θ E_W).IsInvertible := by
      have hi1 := (Optimization.isInvertible_paramHessianOp_iff J_neg W₀ θ₀).mpr (hint₀ hW₀_lt)
      rw [hhess_neg] at hi1
      exact (isInvertible_neg_iff _).mp hi1
    let W_loc : E_θ → E_W := hΦ_cd.implicitFunction one_ne_zero hΦ_inv
    have hW_cd : ContDiffAt ℝ 1 W_loc θ₀ := hΦ_cd.contDiffAt_implicitFunction one_ne_zero hΦ_inv
    obtain ⟨U₁, hU₁_nhds, hW_U₁⟩ := hW_cd.contDiffOn (m := 1) le_rfl (by simp)
    have hW_self : W_loc θ₀ = W₀ := hΦ_cd.implicitFunction_apply_self one_ne_zero hΦ_inv
    have hW_cont : ContinuousAt W_loc θ₀ := (hW_cd.continuousAt)
    have hW_lt_ev : ∀ᶠ θ in 𝓝 θ₀, ‖W_loc θ‖ ^ 2 < P :=
      (hW_cont.norm.pow 2).eventually (isOpen_Iio.mem_nhds (by simpa [hW_self] using hW₀_lt))
    have hΦ_ev : ∀ᶠ θ in 𝓝 θ₀, Φ (θ, W_loc θ) = Φ (θ₀, W₀) :=
      hΦ_cd.eventually_apply_implicitFunction one_ne_zero hΦ_inv
    have hV_mem : 𝒰 ∩ U₁ ∩ {θ | ‖W_loc θ‖ ^ 2 < P} ∩
        {θ | Φ (θ, W_loc θ) = 0} ∈ 𝓝 θ₀ :=
      Filter.inter_mem (Filter.inter_mem (Filter.inter_mem (h𝒰.mem_nhds hθ₀) hU₁_nhds)
        hW_lt_ev) (Filter.eventually_iff.mp (by simpa [hΦ_zero] using hΦ_ev))
    obtain ⟨V_loc, hV_sub, hV_open, hθ₀_V⟩ := _root_.mem_nhds_iff.mp hV_mem
    refine ⟨W_loc, fun _ ↦ 0, V_loc, hV_open, hθ₀_V,
      fun θ hθ ↦ hV_sub hθ |>.1.1.1,
      hW_U₁.mono (fun θ hθ ↦ (hV_sub hθ).1.1.2), contDiffOn_const, hW_self,
      fun θ hθ ↦ (mem_powerBall_iff_norm_sq_le hP.le).mpr (hV_sub hθ).1.2.le,
      fun θ hθ δ ↦ ?_, Or.inl fun _ _ ↦ rfl, ?_⟩
    · have hΦθ : Φ (θ, W_loc θ) = 0 := (hV_sub hθ).2
      have hfd : fderiv ℝ (fun W' ↦ F W' (H θ w₀)) (W_loc θ) = 0 := by
        have h1 : (InnerProductSpace.toDual ℝ E_W).symm
            (fderiv ℝ (fun W' ↦ F W' (H θ w₀)) (W_loc θ)) = 0 := by
          rw [fderiv_F_slice hF1]; exact hΦθ
        exact (InnerProductSpace.toDual ℝ E_W).symm.injective (h1.trans (map_zero _).symm)
      rw [hfd]; simp
    · intro W_opt hW_tend hW_max
      have hW_lt_opt : ∀ᶠ θ in 𝓝 θ₀, ‖W_opt θ‖ ^ 2 < P :=
        (hW_tend.norm.pow 2).eventually (isOpen_Iio.mem_nhds hW₀_lt)
      have h_iff := (tendsto_id.prodMk_nhds hW_tend).eventually
        (hΦ_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hΦ_inv)
      filter_upwards [hW_max, hW_lt_opt, h_iff] with θ ⟨hmem, hmax⟩ hlt hiff
      have hdiff_opt : DifferentiableAt ℝ (fun W' ↦ F W' (H θ w₀)) (W_opt θ) :=
        differentiableAt_F_slice hF1 H w₀ θ (W_opt θ)
      obtain ⟨_, _, _, hfd_zero, _, _⟩ :=
        exists_kkt_multiplier_on_powerBall hP hmem hmax hdiff_opt
      have hΦ_opt : Φ (θ, W_opt θ) = 0 := by
        dsimp [Φ]; rw [gradF, ← fderiv_F_slice hF1, hfd_zero hlt, map_zero]
      exact (hiff.mp (hΦ_opt.trans hΦ_zero.symm)).symm
  · have hlam₀_pos : 0 < lam₀ := hsc₀ hW₀_eq
    let Φ : E_θ × (E_W × ℝ) → E_W × ℝ :=
      fun p ↦ (gradF F H w₀ p.1 p.2.1 - (2 * p.2.2) • p.2.1, ‖p.2.1‖ ^ 2 - P)
    have hgrad_cd : ContDiffAt ℝ 1
        (fun p : E_θ × (E_W × ℝ) ↦ gradF F H w₀ p.1 p.2.1) (θ₀, (W₀, lam₀)) := by
      have hcomp := (contDiffAt_gradF hF h𝒰 hH hθ₀ W₀).comp (θ₀, (W₀, lam₀))
        (contDiffAt_fst.prodMk (contDiffAt_fst.comp (θ₀, (W₀, lam₀)) contDiffAt_snd))
      simpa [Function.comp_def] using hcomp
    have hsm_cd : ContDiffAt ℝ 1
        (fun p : E_θ × (E_W × ℝ) ↦ (2 * p.2.2) • p.2.1) (θ₀, (W₀, lam₀)) :=
      (contDiffAt_const.mul (contDiffAt_snd.comp (θ₀, (W₀, lam₀)) contDiffAt_snd)).smul
        (contDiffAt_fst.comp (θ₀, (W₀, lam₀)) contDiffAt_snd)
    have hnorm_cd : ContDiffAt ℝ 1
        (fun p : E_θ × (E_W × ℝ) ↦ ‖p.2.1‖ ^ 2 - P) (θ₀, (W₀, lam₀)) :=
      ((contDiffAt_fst.comp (θ₀, (W₀, lam₀)) contDiffAt_snd).norm_sq ℝ).sub contDiffAt_const
    have hΦ_cd : ContDiffAt ℝ 1 Φ (θ₀, (W₀, lam₀)) :=
      (hgrad_cd.sub hsm_cd).prodMk hnorm_cd
    have hΦ_zero : Φ (θ₀, (W₀, lam₀)) = (0, 0) := by
      refine Prod.ext ?_ (sub_eq_zero.mpr hW₀_eq)
      dsimp only [Φ]
      rw [← gradient_ssrmLagrangian_eq hF1, gradient, hstat₀, map_zero]
    let G_L : E_W → E_W := fun W' ↦ gradient (fun W ↦ ssrmLagrangian F H P θ₀ w₀ W lam₀) W'
    let H_L : E_W →L[ℝ] E_W := fderiv ℝ G_L W₀
    have hGL_eq : G_L = fun W' ↦ gradF F H w₀ θ₀ W' - (2 * lam₀) • W' :=
      funext fun W' ↦ gradient_ssrmLagrangian_eq hF1 H P w₀ θ₀ W' lam₀
    have hGL_diff : DifferentiableAt ℝ G_L W₀ := by
      have h1 : ContDiffAt ℝ 1 (fun W' ↦ gradF F H w₀ θ₀ W') W₀ :=
        (contDiffAt_gradF hF h𝒰 hH hθ₀ W₀).comp W₀ (contDiffAt_const.prodMk contDiffAt_id)
      rw [hGL_eq]
      exact (h1.sub (contDiffAt_id.const_smul (2 * lam₀))).differentiableAt one_ne_zero
    have hΦ_q_deriv : HasFDerivAt (fun q : E_W × ℝ ↦ Φ (θ₀, q))
        (kktBorderedMap H_L W₀) (W₀, lam₀) := by
      have hfst : HasFDerivAt (Prod.fst : E_W × ℝ → E_W)
          (ContinuousLinearMap.fst ℝ E_W ℝ) (W₀, lam₀) := hasFDerivAt_fst
      have hsnd : HasFDerivAt (Prod.snd : E_W × ℝ → ℝ)
          (ContinuousLinearMap.snd ℝ E_W ℝ) (W₀, lam₀) := hasFDerivAt_snd
      have hfst_eq : (fun q : E_W × ℝ ↦ (Φ (θ₀, q)).1) =
          fun q : E_W × ℝ ↦ G_L q.1 - ((2 * q.2) • q.1 - (2 * lam₀) • q.1) := by
        ext q; dsimp only [Φ]; rw [hGL_eq, sub_sub_sub_cancel_right]
      have hsm_deriv : HasFDerivAt (fun q : E_W × ℝ ↦ (2 * q.2) • q.1 - (2 * lam₀) • q.1)
          ((((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).smulRight W₀).comp (.snd ℝ E_W ℝ))
          (W₀, lam₀) := by
        have hsm1 := (hsnd.const_mul (2 : ℝ)).smul hfst
        have hsm2 := hfst.const_smul (2 * lam₀)
        refine (hsm1.sub hsm2).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
        simp only [sub_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_id', id_eq, two_smul]
        rw [add_smul, add_sub_cancel_left]
      have h1 : HasFDerivAt (fun q : E_W × ℝ ↦ (Φ (θ₀, q)).1)
          (H_L.comp (.fst ℝ E_W ℝ) -
            (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ).smulRight W₀).comp (.snd ℝ E_W ℝ))
          (W₀, lam₀) := by
        rw [hfst_eq]
        exact ((hGL_diff.hasFDerivAt.comp (W₀, lam₀) hfst).sub hsm_deriv).congr_fderiv
          (ContinuousLinearMap.ext fun _ ↦ rfl)
      have h2 : HasFDerivAt (fun q : E_W × ℝ ↦ (Φ (θ₀, q)).2)
          (((2 : ℝ) • innerSL ℝ W₀).comp (.fst ℝ E_W ℝ)) (W₀, lam₀) := by
        have hn := ((hasStrictFDerivAt_norm_sq W₀).hasFDerivAt.comp (W₀, lam₀) hfst).sub
          (hasFDerivAt_const P (W₀, lam₀))
        refine hn.congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
        simp [two_smul]
      simpa only [kktBorderedMap_def] using h1.prodMk h2
    have hΦ_inr : fderiv ℝ Φ (θ₀, (W₀, lam₀)) ∘L .inr ℝ E_θ (E_W × ℝ) =
        kktBorderedMap H_L W₀ := by
      have h1 := ((hΦ_cd.differentiableAt one_ne_zero).hasFDerivAt.comp (W₀, lam₀)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) θ₀ (W₀, lam₀))).fderiv
      change fderiv ℝ (fun q : E_W × ℝ ↦ Φ (θ₀, q)) (W₀, lam₀) = _ at h1
      rw [← h1, hΦ_q_deriv.fderiv]
    have hΦ_inv : (fderiv ℝ Φ (θ₀, (W₀, lam₀)) ∘L .inr ℝ E_θ (E_W × ℝ)).IsInvertible := by
      rw [hΦ_inr]
      exact isInvertible_kktBorderedMap_of_tangential_neg hP hW₀_eq (htang₀ hW₀_eq)
    let ψ_loc : E_θ → E_W × ℝ := hΦ_cd.implicitFunction one_ne_zero hΦ_inv
    let W_loc : E_θ → E_W := fun θ ↦ (ψ_loc θ).1
    let lam_loc : E_θ → ℝ := fun θ ↦ (ψ_loc θ).2
    have hψ_cd : ContDiffAt ℝ 1 ψ_loc θ₀ := hΦ_cd.contDiffAt_implicitFunction one_ne_zero hΦ_inv
    obtain ⟨U₁, hU₁_nhds, hψ_U₁⟩ := hψ_cd.contDiffOn (m := 1) le_rfl (by simp)
    have hψ_self : ψ_loc θ₀ = (W₀, lam₀) :=
      hΦ_cd.implicitFunction_apply_self one_ne_zero hΦ_inv
    have hΦ_ev : ∀ᶠ θ in 𝓝 θ₀, Φ (θ, ψ_loc θ) = Φ (θ₀, (W₀, lam₀)) :=
      hΦ_cd.eventually_apply_implicitFunction one_ne_zero hΦ_inv
    have hV_mem : 𝒰 ∩ U₁ ∩ {θ | Φ (θ, ψ_loc θ) = (0, 0)} ∈ 𝓝 θ₀ :=
      Filter.inter_mem (Filter.inter_mem (h𝒰.mem_nhds hθ₀) hU₁_nhds)
        (Filter.eventually_iff.mp (by simpa [hΦ_zero] using hΦ_ev))
    obtain ⟨V_loc, hV_sub, hV_open, hθ₀_V⟩ := _root_.mem_nhds_iff.mp hV_mem
    refine ⟨W_loc, lam_loc, V_loc, hV_open, hθ₀_V,
      fun θ hθ ↦ (hV_sub hθ).1.1,
      contDiffOn_fst.comp (hψ_U₁.mono fun θ hθ ↦ (hV_sub hθ).1.2) (mapsTo_univ _ _),
      contDiffOn_snd.comp (hψ_U₁.mono fun θ hθ ↦ (hV_sub hθ).1.2) (mapsTo_univ _ _),
      congrArg Prod.fst hψ_self,
      fun θ hθ ↦ (mem_powerBall_iff_norm_sq_le hP.le).mpr ?_,
      fun θ hθ δ ↦ ?_,
      Or.inr fun θ hθ ↦ ?_,
      ?_⟩
    · exact (sub_eq_zero.mp (congrArg Prod.snd (hV_sub hθ).2)).le
    · have hgrad0 : gradF F H w₀ θ (W_loc θ) - (2 * lam_loc θ) • W_loc θ = 0 :=
        congrArg Prod.fst (hV_sub hθ).2
      have hfd_eq : fderiv ℝ (fun W' ↦ F W' (H θ w₀)) (W_loc θ) =
          (2 * lam_loc θ) • innerSL ℝ (W_loc θ) := by
        have hsub : gradF F H w₀ θ (W_loc θ) = (2 * lam_loc θ) • W_loc θ := sub_eq_zero.mp hgrad0
        have hinner_eq : innerSL ℝ (W_loc θ) =
            (InnerProductSpace.toDual ℝ E_W (W_loc θ) : E_W →L[ℝ] ℝ) :=
          ContinuousLinearMap.ext fun v ↦ by
            rw [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]
        have hto : (InnerProductSpace.toDual ℝ E_W).symm
            (fderiv ℝ (fun W' ↦ F W' (H θ w₀)) (W_loc θ)) =
            (InnerProductSpace.toDual ℝ E_W).symm ((2 * lam_loc θ) • innerSL ℝ (W_loc θ)) := by
          rw [fderiv_F_slice hF1]
          change gradF F H w₀ θ (W_loc θ) = _
          rw [hsub, hinner_eq, map_smul, (InnerProductSpace.toDual ℝ E_W).symm_apply_apply]
        exact (InnerProductSpace.toDual ℝ E_W).symm.injective hto
      rw [hfd_eq]; simp [innerSL_apply_apply]
    · exact sub_eq_zero.mp (congrArg Prod.snd (hV_sub hθ).2)
    · intro W_opt hW_tend hW_max
      let evalF : E_θ → ℝ := fun θ ↦
        fderiv ℝ (Function.uncurry F) (W_opt θ, H θ w₀) (W_opt θ, 0)
      have hevalF_tend : Tendsto evalF (𝓝 θ₀)
          (𝓝 (fderiv ℝ (Function.uncurry F) (W₀, H θ₀ w₀) (W₀, 0))) := by
        have hfd_cont : ContinuousAt (fderiv ℝ (Function.uncurry F)) (W₀, H θ₀ w₀) :=
          (hF.continuous_fderiv (by norm_num)).continuousAt
        have hp_tend : Tendsto (fun θ ↦ (W_opt θ, H θ w₀)) (𝓝 θ₀) (𝓝 (W₀, H θ₀ w₀)) :=
          hW_tend.prodMk_nhds hH_cont.tendsto
        have hv_tend : Tendsto (fun θ ↦ (W_opt θ, (0 : E_W))) (𝓝 θ₀) (𝓝 (W₀, 0)) :=
          hW_tend.prodMk_nhds tendsto_const_nhds
        have heval_cont : Continuous
            (fun q : ((E_W × E_W →L[ℝ] ℝ) × (E_W × E_W)) ↦ q.1 q.2) :=
          continuous_fst.clm_apply continuous_snd
        exact heval_cont.continuousAt.tendsto.comp ((hfd_cont.tendsto.comp hp_tend).prodMk_nhds
          hv_tend)
      have hevalF_self : fderiv ℝ (Function.uncurry F) (W₀, H θ₀ w₀) (W₀, 0) =
          2 * P * lam₀ := by
        have h1 : gradF F H w₀ θ₀ W₀ = (2 * lam₀) • W₀ :=
          sub_eq_zero.mp (congrArg Prod.fst hΦ_zero)
        have h2 : fderiv ℝ (fun W' ↦ F W' (H θ₀ w₀)) W₀ = (2 * lam₀) • innerSL ℝ W₀ := by
          have hto := congrArg (InnerProductSpace.toDual ℝ E_W) h1
          rw [gradF, (InnerProductSpace.toDual ℝ E_W).apply_symm_apply, map_smul,
            ← fderiv_F_slice hF1] at hto
          exact ContinuousLinearMap.ext fun v ↦ by
            have hv := DFunLike.congr_fun hto v
            rw [smul_apply, smul_eq_mul, InnerProductSpace.toDual_apply_apply] at hv
            simpa [innerSL_apply_apply] using hv
        have h3 := DFunLike.congr_fun h2 W₀
        rw [fderiv_F_slice hF1] at h3
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
          smul_apply, smul_eq_mul, innerSL_apply_apply, real_inner_self_eq_norm_sq,
          hW₀_eq] at h3
        linarith
      have hevalF_pos : ∀ᶠ θ in 𝓝 θ₀, 0 < evalF θ :=
        hevalF_tend.eventually (isOpen_Ioi.mem_nhds
          (by rw [hevalF_self]; exact mul_pos (mul_pos zero_lt_two hP) hlam₀_pos))
      let lam_opt : E_θ → ℝ := fun θ ↦ evalF θ / (2 * P)
      have hlam_tend : Tendsto lam_opt (𝓝 θ₀) (𝓝 lam₀) := by
        have hlim : (2 * P * lam₀) / (2 * P) = lam₀ := by field_simp [hP.ne']
        rw [← hlim, ← hevalF_self]
        exact hevalF_tend.div_const (2 * P)
      have h_iff := (tendsto_id.prodMk_nhds (hW_tend.prodMk_nhds hlam_tend)).eventually
        (hΦ_cd.eventually_apply_eq_iff_implicitFunction one_ne_zero hΦ_inv)
      filter_upwards [hW_max, hevalF_pos, h_iff] with θ ⟨hmem, hmax⟩ hpos hiff
      have hdiff_opt : DifferentiableAt ℝ (fun W' ↦ F W' (H θ w₀)) (W_opt θ) :=
        differentiableAt_F_slice hF1 H w₀ θ (W_opt θ)
      obtain ⟨lam', _, _, hfd_zero, hfd_eq, hlag_zero⟩ :=
        exists_kkt_multiplier_on_powerBall hP hmem hmax hdiff_opt
      have hle' : ‖W_opt θ‖ ^ 2 ≤ P := (mem_powerBall_iff_norm_sq_le hP.le).mp hmem
      have hnorm_eq : ‖W_opt θ‖ ^ 2 = P := by
        rcases lt_or_eq_of_le hle' with hlt' | heq'
        · exfalso
          have := DFunLike.congr_fun (hfd_zero hlt') (W_opt θ)
          rw [fderiv_F_slice hF1] at this
          exact hpos.ne' this
        · exact heq'
      have hlam_eq : lam' = lam_opt θ := by
        rw [(hfd_eq hnorm_eq).1, fderiv_F_slice hF1]; rfl
      have hΦ_opt : Φ (θ, (W_opt θ, lam_opt θ)) = (0, 0) := by
        refine Prod.ext ?_ (sub_eq_zero.mpr hnorm_eq)
        dsimp only [Φ]
        rw [← hlam_eq, ← gradient_ssrmLagrangian_eq hF1, gradient, hlag_zero, map_zero]
      have hpair := hiff.mp (hΦ_opt.trans hΦ_zero.symm)
      exact (congrArg Prod.fst hpair).symm

/-- **Appendix B Case 1 (local `C²` regularity)**: around `θ₀ ∈ V₀`, if `WStar` is the unique
maximizer on `powerBall M K P` on open `V₀ ⊆ 𝒰` and satisfies `SecondStageSSOSC` at `θ₀`, then
`WStar` is locally `C¹` and `secondStageVal F (powerBall M K P) H · w₀` is `C²` on an open
neighborhood `V ⊆ V₀` of `θ₀`. -/
theorem exists_local_contDiffOn_two_of_unique_argmax_ssosc {S M K : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin (M * K)) → EuclideanSpace ℂ (Fin (M * K)) → ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin (M * K))}
    {P : ℝ} {w₀ : Ω} {𝒰 V₀ : Set (EuclideanSpace ℝ (Fin S))}
    {θ₀ : EuclideanSpace ℝ (Fin S)}
    {WStar : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℂ (Fin (M * K))}
    (hP : 0 < P) (hF : ContDiff ℝ 2 (Function.uncurry F))
    (h𝒰 : IsOpen 𝒰) (hH : ContDiffOn ℝ 2 (fun θ ↦ H θ w₀) 𝒰)
    (hV₀_open : IsOpen V₀) (hV₀_sub : V₀ ⊆ 𝒰) (hθ₀ : θ₀ ∈ V₀)
    (hmem : ∀ θ ∈ V₀, WStar θ ∈ powerBall M K P)
    (hmax : ∀ θ ∈ V₀, IsMaxOn (fun W' ↦ F W' (H θ w₀)) (powerBall M K P) (WStar θ))
    (huniq : ∀ θ ∈ V₀, ∀ W ∈ powerBall M K P,
      IsMaxOn (fun W' ↦ F W' (H θ w₀)) (powerBall M K P) W → W = WStar θ)
    (hssosc : ∃ lam₀ : ℝ, SecondStageSSOSC F H P θ₀ w₀ (WStar θ₀) lam₀) :
    ∃ V : Set (EuclideanSpace ℝ (Fin S)), IsOpen V ∧ θ₀ ∈ V ∧ V ⊆ V₀ ∧
      ContDiffOn ℝ 1 WStar V ∧
      ContDiffOn ℝ 2 (fun θ ↦ secondStageVal F (powerBall M K P) H θ w₀) V := by
  let E_W := EuclideanSpace ℂ (Fin (M * K))
  let E_θ := EuclideanSpace ℝ (Fin S)
  have hF1 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (by norm_num)
  have hJ_cont : ContinuousOn (fun p : E_W × E_θ ↦ -F p.1 (H p.2 w₀))
      (powerBall M K P ×ˢ V₀) := by
    have hH_cont : ContinuousOn (fun θ ↦ H θ w₀) V₀ :=
      hH.continuousOn.mono hV₀_sub
    have hp_cont : ContinuousOn (fun p : E_W × E_θ ↦ (p.1, H p.2 w₀))
        (powerBall M K P ×ˢ V₀) :=
      continuousOn_fst.prodMk (hH_cont.comp continuousOn_snd fun _ hp ↦ hp.2)
    exact (hF.continuous.comp_continuousOn hp_cont).neg
  have hW_cwa : ContinuousWithinAt WStar V₀ θ₀ := by
    refine IsCompact.tendsto_nhds_of_unique_mapClusterPt (isCompact_powerBall M K P)
      (eventually_of_mem self_mem_nhdsWithin hmem) fun y hyK hy ↦ ?_
    let l := comap WStar (𝓝 y) ⊓ 𝓝[V₀] θ₀
    have : l.NeBot :=
      (Filter.map_neBot_iff WStar).mp (by simpa [l, Filter.push_pull'] using hy.clusterPt.neBot)
    have hlW : Tendsto WStar l (𝓝 y) := tendsto_comap.mono_left inf_le_left
    have hlθ : Tendsto id l (𝓝 θ₀) := tendsto_id.mono_left (inf_le_right.trans nhdsWithin_le_nhds)
    have hlV : ∀ᶠ θ in l, θ ∈ V₀ := Filter.mem_inf_of_right self_mem_nhdsWithin
    have hlimW : Tendsto (fun θ ↦ -F (WStar θ) (H θ w₀)) l (𝓝 (-F y (H θ₀ w₀))) :=
      (hJ_cont (y, θ₀) ⟨hyK, hθ₀⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hlW.prodMk_nhds hlθ, hlV.mono fun θ hθ ↦ ⟨hmem θ hθ, hθ⟩⟩)
    refine huniq θ₀ hθ₀ y hyK fun W hW ↦ neg_le_neg_iff.mp (le_of_tendsto_of_tendsto hlimW
      ((hJ_cont (W, θ₀) ⟨hW, hθ₀⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
        ⟨(tendsto_const_nhds (x := W)).prodMk_nhds hlθ, hlV.mono fun θ hθ ↦ ⟨hW, hθ⟩⟩))
      (hlV.mono fun θ hθ ↦ neg_le_neg (hmax θ hθ hW)))
  have hW_tend : Tendsto WStar (𝓝 θ₀) (𝓝 (WStar θ₀)) :=
    (continuousWithinAt_iff_continuousAt (hV₀_open.mem_nhds hθ₀)).mp hW_cwa
  rcases hssosc with ⟨lam₀, hss₀⟩
  obtain ⟨W_loc, lam_loc, V_loc, hV_loc_open, hθ₀_V_loc, _, hW_loc_cd, _, _,
      _, hF_slice, hbranch, hmatch⟩ :=
    exists_kkt_ift_branch hP hF h𝒰 hH (hV₀_sub hθ₀) hss₀
  have hW_ev_eq : ∀ᶠ θ in 𝓝 θ₀, WStar θ = W_loc θ :=
    hmatch WStar hW_tend (eventually_of_mem (hV₀_open.mem_nhds hθ₀) fun θ hθ ↦
      ⟨hmem θ hθ, hmax θ hθ⟩)
  have hV_mem : V₀ ∩ V_loc ∩ {θ | WStar θ = W_loc θ} ∈ 𝓝 θ₀ :=
    Filter.inter_mem (Filter.inter_mem (hV₀_open.mem_nhds hθ₀) (hV_loc_open.mem_nhds hθ₀_V_loc))
      hW_ev_eq
  obtain ⟨V, hV_sub, hV_open, hθ₀_V⟩ := _root_.mem_nhds_iff.mp hV_mem
  have hWStar_cd : ContDiffOn ℝ 1 WStar V :=
    (hW_loc_cd.mono fun θ hθ ↦ (hV_sub hθ).1.2).congr fun θ hθ ↦ (hV_sub hθ).2
  let v : E_θ → ℝ := fun θ ↦ secondStageVal F (powerBall M K P) H θ w₀
  let g : E_θ → E_θ →L[ℝ] ℝ := fun θ ↦
    ((fderiv ℝ (Function.uncurry F) (WStar θ, H θ w₀)).comp (.inr ℝ E_W E_W)).comp
      (fderiv ℝ (fun z ↦ H z w₀) θ)
  have hv_fderiv : ∀ θ ∈ V, HasFDerivAt v (g θ) θ := fun θ hθ ↦ by
    have hθV₀ : θ ∈ V₀ := (hV_sub hθ).1.1
    have hθV_loc : θ ∈ V_loc := (hV_sub hθ).1.2
    have hv_eq : v =ᶠ[𝓝 θ] fun z ↦ F (WStar z) (H z w₀) :=
      eventually_of_mem (hV₀_open.mem_nhds hθV₀) fun z hz ↦ by
        dsimp only [v]
        rw [← secondStageVal_eq_of_mem_argmax]
        exact (mem_secondStageArgmax_iff).mpr ⟨hmem z hz, hmax z hz⟩
    have hW_diff : DifferentiableAt ℝ WStar θ :=
      (hWStar_cd.contDiffAt (hV_open.mem_nhds hθ)).differentiableAt one_ne_zero
    have hH_diff : DifferentiableAt ℝ (fun z ↦ H z w₀) θ :=
      (hH.contDiffAt (h𝒰.mem_nhds (hV₀_sub hθV₀))).differentiableAt (by norm_num)
    have hcomp := ((hF.differentiable (by norm_num) (WStar θ, H θ w₀)).hasFDerivAt.comp θ
      (hW_diff.hasFDerivAt.prodMk hH_diff.hasFDerivAt))
    have hvanish : ∀ h : E_θ,
        fderiv ℝ (fun W' ↦ F W' (H θ w₀)) (WStar θ) (fderiv ℝ WStar θ h) = 0 := fun h ↦ by
      rw [(hV_sub hθ).2, hF_slice θ hθV_loc]
      rcases hbranch with hlam0 | hnormP
      · simp [hlam0 θ hθV_loc]
      · have hconst : (fun z ↦ ‖WStar z‖ ^ 2) =ᶠ[𝓝 θ] fun _ ↦ P :=
          eventually_of_mem (hV_open.mem_nhds hθ) fun z hz ↦ by
            dsimp only; rw [(hV_sub hz).2]; exact hnormP z (hV_sub hz).1.2
        have h0 : HasFDerivAt (fun z : E_θ ↦ ‖WStar z‖ ^ 2) 0 θ :=
          (hasFDerivAt_const (𝕜 := ℝ) P θ).congr_of_eventuallyEq hconst
        have h1 := (hasStrictFDerivAt_norm_sq (WStar θ)).hasFDerivAt.comp θ hW_diff.hasFDerivAt
        have heq := DFunLike.congr_fun (h0.unique h1) h
        simp only [zero_apply, smul_apply, nsmul_eq_mul, Nat.cast_ofNat,
          ContinuousLinearMap.comp_apply, innerSL_apply_apply] at heq
        have horth : ⟪W_loc θ, fderiv ℝ WStar θ h⟫_ℝ = 0 := by
          rw [← (hV_sub hθ).2]; linarith
        rw [horth, mul_zero]
    refine (hcomp.congr_fderiv ?_).congr_of_eventuallyEq hv_eq
    ext h
    have hsplit : (fderiv ℝ WStar θ h, fderiv ℝ (fun z ↦ H z w₀) θ h) =
        (fderiv ℝ WStar θ h, (0 : E_W)) + ((0 : E_W), fderiv ℝ (fun z ↦ H z w₀) θ h) := by
      ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, g,
      ContinuousLinearMap.inr_apply]
    conv_lhs => rw [hsplit, map_add]
    have hfirst : fderiv ℝ (Function.uncurry F) (WStar θ, H θ w₀) (fderiv ℝ WStar θ h, 0) = 0 := by
      have hs := DFunLike.congr_fun (fderiv_F_slice hF1 H w₀ θ (WStar θ)) (fderiv ℝ WStar θ h)
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at hs
      rw [← hs]
      exact hvanish h
    rw [hfirst, zero_add]
  have hv_diff : DifferentiableOn ℝ v V := fun θ hθ ↦
    (hv_fderiv θ hθ).differentiableAt.differentiableWithinAt
  have hg_cd : ContDiffOn ℝ 1 g V := by
    let P_inr : (E_W × E_W →L[ℝ] ℝ) →L[ℝ] (E_W →L[ℝ] ℝ) :=
      (.precomp ℝ (.inr ℝ E_W E_W))
    have hF_fd : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry F)) := by
      rw [contDiff_iff_contDiffAt]
      exact fun x ↦ hF.contDiffAt.fderiv_right (m := 1) (by norm_num)
    have hH_cd1 : ContDiffOn ℝ 1 (fun θ ↦ H θ w₀) V :=
      (hH.mono fun θ hθ ↦ hV₀_sub (hV_sub hθ).1.1).of_le (by norm_num)
    have hA1 : ContDiffOn ℝ 1
        (fun θ ↦ (fderiv ℝ (Function.uncurry F) (WStar θ, H θ w₀)).comp (.inr ℝ E_W E_W)) V :=
      P_inr.contDiff.comp_contDiffOn
        (hF_fd.comp_contDiffOn (hWStar_cd.prodMk hH_cd1))
    have hA2 : ContDiffOn ℝ 1 (fderiv ℝ (fun z ↦ H z w₀)) V :=
      (hH.fderiv_of_isOpen h𝒰 (m := 1) le_rfl).mono fun θ hθ ↦ hV₀_sub (hV_sub hθ).1.1
    exact hA1.clm_comp hA2
  have hv_fderiv_cd : ContDiffOn ℝ 1 (fderiv ℝ v) V :=
    hg_cd.congr fun θ hθ ↦ (hv_fderiv θ hθ).fderiv
  have hv_cd2 : ContDiffOn ℝ 2 v V :=
    (contDiffOn_succ_iff_fderiv_of_isOpen (n := (1 : ℕ∞ω)) hV_open).mpr
      ⟨hv_diff, fun h ↦ absurd h (by decide), hv_fderiv_cd⟩
  exact ⟨V, hV_open, hθ₀_V, fun θ hθ ↦ (hV_sub hθ).1.1, hWStar_cd, hv_cd2⟩

/-- **Appendix B Case 1 (global `C²` and weak convexity/concavity)**: under unique argmax and
`SecondStageSSOSC` on an open neighborhood `Θ'` of compact convex `Θ` (`Θ ⊆ Θ' ⊆ 𝒰`), there
exists an open neighborhood `V_open` (`Θ ⊆ V_open ⊆ Θ'`) on which `secondStageVal` is `C²`, and
hence `ρ > 0` such that `secondStageVal` is both `ρ`-weakly convex and `ρ`-weakly concave on `Θ`. -/
theorem case1_secondStageVal_contDiff_and_weaklyConcave {S M K : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin (M * K)) → EuclideanSpace ℂ (Fin (M * K)) → ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin (M * K))}
    {Θ Θ' 𝒰 : Set (EuclideanSpace ℝ (Fin S))} {P : ℝ} {w₀ : Ω}
    {WStar : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℂ (Fin (M * K))}
    (hP : 0 < P) (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hΘ_comp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (hΘ' : IsOpen Θ') (h𝒰 : IsOpen 𝒰) (hΘΘ' : Θ ⊆ Θ') (hΘ'𝒰 : Θ' ⊆ 𝒰)
    (hH : ContDiffOn ℝ 2 (fun θ ↦ H θ w₀) 𝒰)
    (hmem : ∀ θ ∈ Θ', WStar θ ∈ powerBall M K P)
    (hmax : ∀ θ ∈ Θ', IsMaxOn (fun W' ↦ F W' (H θ w₀)) (powerBall M K P) (WStar θ))
    (huniq : ∀ θ ∈ Θ', ∀ W ∈ powerBall M K P,
      IsMaxOn (fun W' ↦ F W' (H θ w₀)) (powerBall M K P) W → W = WStar θ)
    (hssosc : ∀ θ ∈ Θ, ∃ lam : ℝ, SecondStageSSOSC F H P θ w₀ (WStar θ) lam) :
    (∃ V_open : Set (EuclideanSpace ℝ (Fin S)),
      IsOpen V_open ∧ Θ ⊆ V_open ∧ V_open ⊆ Θ' ∧
      ContDiffOn ℝ 2 (fun θ ↦ secondStageVal F (powerBall M K P) H θ w₀) V_open) ∧
    (∃ ρ : ℝ, 0 < ρ ∧
      NonsmoothOptimization.IsWeaklyConvexOn ρ Θ
        (fun θ ↦ secondStageVal F (powerBall M K P) H θ w₀) ∧
      NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ
        (fun θ ↦ secondStageVal F (powerBall M K P) H θ w₀)) := by
  let v := fun θ ↦ secondStageVal F (powerBall M K P) H θ w₀
  have hloc : ∀ θ₀ : Θ, ∃ V : Set (EuclideanSpace ℝ (Fin S)),
      IsOpen V ∧ θ₀.1 ∈ V ∧ V ⊆ Θ' ∧ ContDiffOn ℝ 2 v V := fun θ₀ ↦ by
    obtain ⟨V, hVo, hθV, hVΘ', _, hcd⟩ := exists_local_contDiffOn_two_of_unique_argmax_ssosc
      hP hF h𝒰 hH hΘ' hΘ'𝒰 (hΘΘ' θ₀.2) hmem hmax huniq (hssosc θ₀.1 θ₀.2)
    exact ⟨V, hVo, hθV, hVΘ', hcd⟩
  choose V hVo hθV hVΘ' hVcd using hloc
  let V_open := ⋃ θ₀ : Θ, V θ₀
  have hVo_open : IsOpen V_open := isOpen_iUnion hVo
  have hΘ_sub : Θ ⊆ V_open := fun θ hθ ↦ mem_iUnion.mpr ⟨⟨θ, hθ⟩, hθV ⟨θ, hθ⟩⟩
  have hV_sub : V_open ⊆ Θ' := iUnion_subset fun θ₀ ↦ hVΘ' θ₀
  have hV_cd2 : ContDiffOn ℝ 2 v V_open := fun x hx ↦ by
    rcases mem_iUnion.mp hx with ⟨θ₀, hxV⟩
    exact ((hVcd θ₀).contDiffAt ((hVo θ₀).mem_nhds hxV)).contDiffWithinAt
  have hhess_cont : ContinuousOn (fun θ ↦ fderiv ℝ (fderiv ℝ v) θ) Θ :=
    ((hV_cd2.fderiv_of_isOpen hVo_open (m := 1) le_rfl).continuousOn_fderiv_of_isOpen
      hVo_open le_rfl).mono hΘ_sub
  obtain ⟨M₀, hM₀⟩ := (hΘ_comp.image_of_continuousOn hhess_cont.norm).bddAbove
  let ρ : ℝ := max M₀ 1
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hH_le : ∀ θ ∈ Θ, ‖fderiv ℝ (fderiv ℝ v) θ‖ ≤ ρ := fun θ hθ ↦
    (hM₀ ⟨θ, hθ, rfl⟩).trans (le_max_left M₀ 1)
  exact ⟨⟨V_open, hVo_open, hΘ_sub, hV_sub, hV_cd2⟩, ρ, hρ_pos,
    NonsmoothOptimization.IsWeaklyConvexOn.of_hessian_norm_le
      hVo_open hΘ_sub hΘ_conv hρ_pos.le hV_cd2 hH_le,
    NonsmoothOptimization.IsWeaklyConcaveOn.of_hessian_norm_le
      hVo_open hΘ_sub hΘ_conv hρ_pos.le hV_cd2 hH_le⟩

end Case1

/-! ### 3. Appendix B Lemma 6 and Repaired General-(F, H) Uniform Hölder Error-Bound Theory -/

section HolderErrorBound

/-- Uniform Hölder error-bound condition on an open neighborhood `Θ'` of `Θ` inside a compact
subset `Θ'' ⊆ 𝒰` for the second-stage maximization problem over `Wset`. In source Appendix B Case 2
(`zosga_arxiv_revision_1.tex:791–797`), for real-analytic `H` and `F = sumrateUtility`, a
Łojasiewicz bound of this form with bounded constant `C(θ)` on `Θ''` is cited from
Bolte–Daniilidis–Lewis (2007) and the unrefereed preprint Denkowska–Denkowski (2018,
`arXiv:1804.10567`); here it is stated transparently as an explicit structural assumption for
general `C²` `(F, H)`, independent of `(2SSRM)` whose `SSOSC` hypothesis is refuted in
`case2_sumrate_ssosc_refuted`. -/
def UniformHolderErrorBound {S M_U : ℕ} {Ω : Type*}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (Θ Θ' Θ'' 𝒰 : Set (EuclideanSpace ℝ (Fin S))) (w₀ : Ω) : Prop :=
  IsOpen Θ' ∧ IsCompact Θ'' ∧ Θ ⊆ Θ' ∧ Θ' ⊆ Θ'' ∧ Θ'' ⊆ 𝒰 ∧
    ∃ C : ℝ, 0 < C ∧ ∃ η : ℝ, 0 < η ∧
      ∀ θ ∈ Θ', ∀ W ∈ Wset,
        Metric.infDist W (secondStageArgmax F Wset H θ w₀) ≤
          C * (secondStageVal F Wset H θ w₀ - F W (H θ w₀)) ^ η

/-- Definitional unfolding of `UniformHolderErrorBound`. -/
theorem uniformHolderErrorBound_def {S M_U : ℕ} {Ω : Type*}
    (F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ)
    (Wset : Set (EuclideanSpace ℂ (Fin M_U)))
    (H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U))
    (Θ Θ' Θ'' 𝒰 : Set (EuclideanSpace ℝ (Fin S))) (w₀ : Ω) :
    UniformHolderErrorBound F Wset H Θ Θ' Θ'' 𝒰 w₀ =
      (IsOpen Θ' ∧ IsCompact Θ'' ∧ Θ ⊆ Θ' ∧ Θ' ⊆ Θ'' ∧ Θ'' ⊆ 𝒰 ∧
        ∃ C : ℝ, 0 < C ∧ ∃ η : ℝ, 0 < η ∧
          ∀ θ ∈ Θ', ∀ W ∈ Wset,
            Metric.infDist W (secondStageArgmax F Wset H θ w₀) ≤
              C * (secondStageVal F Wset H θ w₀ - F W (H θ w₀)) ^ η) := by
  rw [UniformHolderErrorBound]

/-- Logical characterization of `UniformHolderErrorBound`. -/
@[simp, grind =] theorem uniformHolderErrorBound_iff {S M_U : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {Θ Θ' Θ'' 𝒰 : Set (EuclideanSpace ℝ (Fin S))} {w₀ : Ω} :
    UniformHolderErrorBound F Wset H Θ Θ' Θ'' 𝒰 w₀ ↔
      IsOpen Θ' ∧ IsCompact Θ'' ∧ Θ ⊆ Θ' ∧ Θ' ⊆ Θ'' ∧ Θ'' ⊆ 𝒰 ∧
        ∃ C : ℝ, 0 < C ∧ ∃ η : ℝ, 0 < η ∧
          ∀ θ ∈ Θ', ∀ W ∈ Wset,
            Metric.infDist W (secondStageArgmax F Wset H θ w₀) ≤
              C * (secondStageVal F Wset H θ w₀ - F W (H θ w₀)) ^ η := by
  rw [uniformHolderErrorBound_def]

/-- **Lemma 6 (compact-valuedness of second-stage argmax)**: for continuous `F` and nonempty
compact `Wset`, the second-stage maximizer set `secondStageArgmax F Wset H θ w₀` is nonempty and
compact for every parameter `θ`. -/
theorem secondStageArgmax_nonempty_isCompact {S M_U : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {w₀ : Ω} (hF : Continuous (Function.uncurry F))
    (hW_comp : IsCompact Wset) (hW_ne : Wset.Nonempty) (θ : EuclideanSpace ℝ (Fin S)) :
    (secondStageArgmax F Wset H θ w₀).Nonempty ∧
      IsCompact (secondStageArgmax F Wset H θ w₀) := by
  have hg : Continuous (fun W ↦ F W (H θ w₀)) := hF.comp (continuous_id.prodMk continuous_const)
  refine ⟨secondStageArgmax_nonempty hW_ne hW_comp hg.continuousOn, ?_⟩
  have hclosed : IsClosed {W : EuclideanSpace ℂ (Fin M_U) |
      IsMaxOn (fun W' ↦ F W' (H θ w₀)) Wset W} := by
    have heq : {W : EuclideanSpace ℂ (Fin M_U) | IsMaxOn (fun W' ↦ F W' (H θ w₀)) Wset W} =
        ⋂ W' ∈ Wset, (fun W ↦ F W (H θ w₀)) ⁻¹' Ici (F W' (H θ w₀)) := by
      ext W; simp [IsMaxOn, IsMaxFilter]
    rw [heq]
    exact isClosed_biInter fun W' _ ↦ isClosed_Ici.preimage hg
  rw [secondStageArgmax_def]
  exact hW_comp.inter_right hclosed

private lemma le_secondStageVal_of_mem {S M_U : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    (hF : Continuous (Function.uncurry F)) (hW_comp : IsCompact Wset)
    {θ : EuclideanSpace ℝ (Fin S)} {w₀ : Ω} {W : EuclideanSpace ℂ (Fin M_U)} (hW : W ∈ Wset) :
    F W (H θ w₀) ≤ secondStageVal F Wset H θ w₀ := by
  rw [secondStageVal_def]
  have hg : Continuous (fun W' ↦ F W' (H θ w₀)) := hF.comp (continuous_id.prodMk continuous_const)
  exact le_csSup (hW_comp.image hg).bddAbove ⟨W, hW, rfl⟩

/-- **Berge value continuity**: `θ ↦ secondStageVal F Wset H θ w₀` is continuous on `Θ''` when
`F` is jointly continuous, `Wset` is nonempty and compact, and `θ ↦ H θ w₀` is continuous on
`Θ''`. -/
theorem continuousOn_secondStageVal_of_compact {S M_U : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {Θ'' : Set (EuclideanSpace ℝ (Fin S))} {w₀ : Ω}
    (hF : Continuous (Function.uncurry F))
    (hW_comp : IsCompact Wset) (hW_ne : Wset.Nonempty)
    (hH : ContinuousOn (fun θ ↦ H θ w₀) Θ'') :
    ContinuousOn (fun θ ↦ secondStageVal F Wset H θ w₀) Θ'' := by
  classical
  let E_W := EuclideanSpace ℂ (Fin M_U)
  let E_θ := EuclideanSpace ℝ (Fin S)
  let v : E_θ → ℝ := fun θ ↦ secondStageVal F Wset H θ w₀
  intro θ hθ
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨W₀, hW₀⟩ := (secondStageArgmax_nonempty_isCompact hF hW_comp hW_ne θ).1
  have hvθ : v θ = F W₀ (H θ w₀) := (secondStageVal_eq_of_mem_argmax hW₀).symm
  have hW₀_mem : W₀ ∈ Wset := (mem_secondStageArgmax_iff.mp hW₀).1
  have hF_W₀ : ContinuousOn (fun θ' ↦ F W₀ (H θ' w₀)) Θ'' :=
    hF.comp_continuousOn (continuousOn_const.prodMk hH)
  obtain ⟨δ₀, hδ₀, hlow⟩ := Metric.continuousWithinAt_iff.mp (hF_W₀ θ hθ) ε hε
  have hjoint : ContinuousOn (fun p : E_W × E_θ ↦ F p.1 (H p.2 w₀)) (univ ×ˢ Θ'') :=
    hF.comp_continuousOn
      (continuousOn_fst.prodMk (hH.comp (continuousOn_snd (s := univ ×ˢ Θ'')) fun _ hp ↦ hp.2))
  have hcov : ∀ W : E_W, ∃ r : ℝ, 0 < r ∧
      ∀ W' : E_W, ∀ θ' ∈ Θ'', dist W' W < r → dist θ' θ < r →
        F W' (H θ' w₀) < F W (H θ w₀) + ε := fun W ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.continuousWithinAt_iff.mp (hjoint (W, θ) ⟨trivial, hθ⟩) ε hε
    refine ⟨r, hr, fun W' θ' hθ' hW' hθ'r ↦ ?_⟩
    have hprod : dist (W', θ') (W, θ) < r := by rw [Prod.dist_eq]; exact max_lt hW' hθ'r
    have hp := hball (x := (W', θ')) ⟨trivial, hθ'⟩ hprod
    rw [Real.dist_eq, abs_sub_lt_iff] at hp
    linarith [hp.1]
  choose r hr_pos hr_bound using hcov
  let U : E_W → Set E_W := fun W ↦ if W ∈ Wset then ball W (r W) else ∅
  have hU_open : ∀ W : E_W, IsOpen (U W) := fun W ↦ by
    by_cases h : W ∈ Wset <;> simp [U, h, isOpen_ball]
  have hsub : Wset ⊆ ⋃ W : E_W, U W := fun W hW ↦
    mem_iUnion.mpr ⟨W, by simp [U, hW, hr_pos W]⟩
  obtain ⟨s, hs⟩ := hW_comp.elim_finite_subcover U hU_open hsub
  have ⟨W_seed, hW_seed_mem⟩ := hW_ne
  obtain ⟨W_s, hW_s_mem, _⟩ := mem_iUnion₂.mp (hs hW_seed_mem)
  have hs_ne : s.Nonempty := ⟨W_s, hW_s_mem⟩
  let δ : ℝ := min δ₀ (s.inf' hs_ne r)
  have hδ_pos : 0 < δ := lt_min hδ₀ ((Finset.lt_inf'_iff hs_ne).mpr fun W _ ↦ hr_pos W)
  refine ⟨δ, hδ_pos, fun θ' hθ' hdist ↦ ?_⟩
  have hdist_lt_δ₀ : dist θ' θ < δ₀ := hdist.trans_le (min_le_left _ _)
  have hF_low : v θ - ε < v θ' := by
    have h1 := hlow hθ' hdist_lt_δ₀
    rw [Real.dist_eq, abs_sub_lt_iff] at h1
    have hle : F W₀ (H θ' w₀) ≤ v θ' := le_secondStageVal_of_mem hF hW_comp hW₀_mem
    linarith [h1.2, hvθ]
  obtain ⟨W', hW'⟩ := (secondStageArgmax_nonempty_isCompact hF hW_comp hW_ne θ').1
  have hvθ' : v θ' = F W' (H θ' w₀) := (secondStageVal_eq_of_mem_argmax hW').symm
  have hW'_mem : W' ∈ Wset := (mem_secondStageArgmax_iff.mp hW').1
  obtain ⟨W, hWs, hW'U⟩ := mem_iUnion₂.mp (hs hW'_mem)
  have hW_mem : W ∈ Wset := by
    by_contra hnot
    simp [U, hnot] at hW'U
  have hW'ball : dist W' W < r W := by simpa [U, hW_mem] using hW'U
  have hdist_r : dist θ' θ < r W := hdist.trans_le ((min_le_right _ _).trans (Finset.inf'_le r hWs))
  have hF_up : v θ' < v θ + ε := by
    have hlt := hr_bound W W' θ' hθ' hW'ball hdist_r
    have hle : F W (H θ w₀) ≤ v θ := le_secondStageVal_of_mem hF hW_comp hW_mem
    linarith [hvθ']
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- Filter-neighborhood selection version of Lemma 7 under `UniformHolderErrorBound`:
near any `θ ∈ Θ'` and maximizer `W₀ ∈ secondStageArgmax F Wset H θ w₀`, there is a maximizer
selection map `W_sel` on `Θ'` converging to `W₀` in `𝓝 θ`. -/
theorem exists_selection_within_nhds_of_holderErrorBound {S M_U : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {Θ Θ' Θ'' 𝒰 : Set (EuclideanSpace ℝ (Fin S))} {w₀ : Ω}
    {θ : EuclideanSpace ℝ (Fin S)} {W₀ : EuclideanSpace ℂ (Fin M_U)}
    (hF : Continuous (Function.uncurry F))
    (hW_comp : IsCompact Wset) (hW_ne : Wset.Nonempty)
    (hH : ContinuousOn (fun z ↦ H z w₀) 𝒰)
    (hLoj : UniformHolderErrorBound F Wset H Θ Θ' Θ'' 𝒰 w₀)
    (hθ : θ ∈ Θ') (hW₀ : W₀ ∈ secondStageArgmax F Wset H θ w₀) :
    ∃ W_sel : EuclideanSpace ℝ (Fin S) → EuclideanSpace ℂ (Fin M_U),
      (∀ θ' ∈ Θ', W_sel θ' ∈ secondStageArgmax F Wset H θ' w₀) ∧
      Tendsto W_sel (𝓝 θ) (𝓝 W₀) := by
  rw [uniformHolderErrorBound_iff] at hLoj
  rcases hLoj with ⟨hΘ'_open, _, _, hΘ'Θ'', hΘ''𝒰, C, hC, η, hη, hbound⟩
  have hex : ∀ θ' : EuclideanSpace ℝ (Fin S),
      ∃ W' ∈ secondStageArgmax F Wset H θ' w₀,
        dist W₀ W' = Metric.infDist W₀ (secondStageArgmax F Wset H θ' w₀) := fun θ' ↦ by
    obtain ⟨hne, hcomp⟩ := secondStageArgmax_nonempty_isCompact hF hW_comp hW_ne θ'
    obtain ⟨y, hy, hdist⟩ := Metric.exists_mem_closure_infDist_eq_dist
      (s := secondStageArgmax F Wset H θ' w₀) hne W₀
    rw [hcomp.isClosed.closure_eq] at hy
    exact ⟨y, hy, hdist.symm⟩
  choose W_sel hW_sel_mem hW_sel_dist using hex
  have hW₀_mem : W₀ ∈ Wset := (mem_secondStageArgmax_iff.mp hW₀).1
  have hv_cont : ContinuousAt (fun z ↦ secondStageVal F Wset H z w₀) θ :=
    (continuousOn_secondStageVal_of_compact hF hW_comp hW_ne
      (hH.mono hΘ''𝒰)).continuousAt (hΘ'_open.mem_nhds hθ |> Filter.mem_of_superset <| hΘ'Θ'')
  have hF_cont : ContinuousAt (fun z ↦ F W₀ (H z w₀)) θ :=
    (hF.comp_continuousOn (continuousOn_const.prodMk hH)).continuousAt
      (hΘ'_open.mem_nhds hθ |> Filter.mem_of_superset <| hΘ'Θ''.trans hΘ''𝒰)
  have hgap_tend : Tendsto
      (fun z ↦ C * (secondStageVal F Wset H z w₀ - F W₀ (H z w₀)) ^ η) (𝓝 θ) (𝓝 0) := by
    have hsub : Tendsto (fun z ↦ secondStageVal F Wset H z w₀ - F W₀ (H z w₀)) (𝓝 θ) (𝓝 0) := by
      have h0 : secondStageVal F Wset H θ w₀ - F W₀ (H θ w₀) = 0 := by
        rw [secondStageVal_eq_of_mem_argmax hW₀, sub_self]
      rw [← h0]
      exact (hv_cont.sub hF_cont).tendsto
    have hrpow : Tendsto (fun x : ℝ ↦ C * x ^ η) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hη.ne'] using
        ((Real.continuousAt_rpow_const 0 η (Or.inr hη.le)).tendsto.const_mul C)
    exact hrpow.comp hsub
  have hnorm_tend : Tendsto (fun z ↦ ‖W_sel z - W₀‖) (𝓝 θ) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap_tend
      (Eventually.of_forall fun z ↦ norm_nonneg _)
      (eventually_of_mem (hΘ'_open.mem_nhds hθ) fun z hz ↦ ?_)
    rw [← dist_eq_norm, dist_comm, hW_sel_dist z]
    exact hbound z hz W₀ hW₀_mem
  exact ⟨W_sel, fun θ' _ ↦ hW_sel_mem θ', tendsto_iff_norm_sub_tendsto_zero.mpr hnorm_tend⟩

/-- **Local continuity of optimal selection (Lemma 7 form)**: under `(A1)-(A3)` and
`UniformHolderErrorBound`, for any `θ ∈ Θ`, maximizer `W₀ ∈ secondStageArgmax F Wset H θ w₀`,
and sequence `z k → 0` with `θ + z k ∈ Θ'`, there exist selections `W_seq k` converging to `W₀`.
For `(2SSRM)` with real-analytic `H`, `UniformHolderErrorBound` is asserted in
`zosga_arxiv_revision_1.tex:791–797` via Bolte–Daniilidis–Lewis (2007), the unrefereed preprint
`[denkowska2018upc]` (`arXiv:1804.10567`), and uniform boundedness of `C(θ)` on `Θ''`. -/
theorem exists_tendsto_selection_of_holderErrorBound {S M_U : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {Θ Θ' Θ'' 𝒰 : Set (EuclideanSpace ℝ (Fin S))} {w₀ : Ω}
    {θ : EuclideanSpace ℝ (Fin S)} {W₀ : EuclideanSpace ℂ (Fin M_U)}
    (hF : Continuous (Function.uncurry F))
    (hW_comp : IsCompact Wset) (hW_ne : Wset.Nonempty)
    (hH : ContinuousOn (fun z ↦ H z w₀) 𝒰)
    (hLoj : UniformHolderErrorBound F Wset H Θ Θ' Θ'' 𝒰 w₀)
    (hθ : θ ∈ Θ) (hW₀ : W₀ ∈ secondStageArgmax F Wset H θ w₀)
    {z : ℕ → EuclideanSpace ℝ (Fin S)}
    (hz_tend : Tendsto z atTop (𝓝 0)) (hz_mem : ∀ k, θ + z k ∈ Θ') :
    ∃ W_seq : ℕ → EuclideanSpace ℂ (Fin M_U),
      (∀ k, W_seq k ∈ secondStageArgmax F Wset H (θ + z k) w₀) ∧
      Tendsto W_seq atTop (𝓝 W₀) := by
  have hθ' : θ ∈ Θ' := (uniformHolderErrorBound_iff.mp hLoj).2.2.1 hθ
  obtain ⟨W_sel, hW_sel_mem, hW_sel_tend⟩ :=
    exists_selection_within_nhds_of_holderErrorBound hF hW_comp hW_ne hH hLoj hθ' hW₀
  have hadd_tend : Tendsto (fun k ↦ θ + z k) atTop (𝓝 θ) := by
    simpa using tendsto_const_nhds.add hz_tend
  exact ⟨fun k ↦ W_sel (θ + z k), fun k ↦ hW_sel_mem _ (hz_mem k), hW_sel_tend.comp hadd_tend⟩

private lemma hasFDerivAt_F_θ_slice {S M_U : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {w₀ : Ω} {𝒰 : Set (EuclideanSpace ℝ (Fin S))}
    (h𝒰 : IsOpen 𝒰) (hH : ContDiffOn ℝ 1 (fun z ↦ H z w₀) 𝒰)
    (W : EuclideanSpace ℂ (Fin M_U)) {z : EuclideanSpace ℝ (Fin S)} (hz : z ∈ 𝒰) :
    HasFDerivAt (fun z' ↦ F W (H z' w₀))
      (((fderiv ℝ (Function.uncurry F) (W, H z w₀)).comp (.inr ℝ _ _)).comp
        (fderiv ℝ (fun z' ↦ H z' w₀) z)) z := by
  have hH_at := ((hH.contDiffAt (h𝒰.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  have hF_at := (hF.differentiable one_ne_zero (W, H z w₀)).hasFDerivAt
  refine (hF_at.comp z ((hasFDerivAt_const (𝕜 := ℝ) W z).prodMk hH_at)).congr_fderiv
    (ContinuousLinearMap.ext fun h ↦ ?_)
  simp

/-- **Envelope differentiability via uniform Hölder error bound (Lemma 8 form)**: for every
`θ ∈ Θ'` and any `WStar ∈ secondStageArgmax F Wset H θ w₀`, `z ↦ secondStageVal F Wset H z w₀` is
Fréchet differentiable at `θ` with derivative `fderiv ℝ (fun z ↦ F WStar (H z w₀)) θ`. -/
theorem hasFDerivAt_secondStageVal_of_holderErrorBound {S M_U : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin M_U) → EuclideanSpace ℂ (Fin M_U) → ℝ}
    {Wset : Set (EuclideanSpace ℂ (Fin M_U))}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin M_U)}
    {Θ Θ' Θ'' 𝒰 : Set (EuclideanSpace ℝ (Fin S))} {w₀ : Ω}
    {θ : EuclideanSpace ℝ (Fin S)} {WStar : EuclideanSpace ℂ (Fin M_U)}
    (hF : ContDiff ℝ 1 (Function.uncurry F))
    (hW_comp : IsCompact Wset) (hW_ne : Wset.Nonempty)
    (h𝒰 : IsOpen 𝒰) (hH : ContDiffOn ℝ 1 (fun z ↦ H z w₀) 𝒰)
    (hLoj : UniformHolderErrorBound F Wset H Θ Θ' Θ'' 𝒰 w₀)
    (hθ : θ ∈ Θ') (hWStar : WStar ∈ secondStageArgmax F Wset H θ w₀) :
    HasFDerivAt (fun z ↦ secondStageVal F Wset H z w₀)
      (fderiv ℝ (fun z ↦ F WStar (H z w₀)) θ) θ := by
  let E_W := EuclideanSpace ℂ (Fin M_U)
  let E_θ := EuclideanSpace ℝ (Fin S)
  let v : E_θ → ℝ := fun z ↦ secondStageVal F Wset H z w₀
  have hLoj' := uniformHolderErrorBound_iff.mp hLoj
  rcases hLoj' with ⟨hΘ'_open, _, _, hΘ'Θ'', hΘ''𝒰, _⟩
  have hΘ'𝒰 : Θ' ⊆ 𝒰 := hΘ'Θ''.trans hΘ''𝒰
  let φ' : E_W → E_θ → E_θ →L[ℝ] ℝ := fun W z ↦
    ((fderiv ℝ (Function.uncurry F) (W, H z w₀)).comp (.inr ℝ E_W E_W)).comp
      (fderiv ℝ (fun z' ↦ H z' w₀) z)
  have hL_eq : fderiv ℝ (fun z ↦ F WStar (H z w₀)) θ = φ' WStar θ :=
    (hasFDerivAt_F_θ_slice hF h𝒰 hH WStar (hΘ'𝒰 hθ)).fderiv
  rw [hL_eq]
  have hφ_cont : ContinuousAt (fun p : E_W × E_θ ↦ φ' p.1 p.2) (WStar, θ) := by
    let P_inr : (E_W × E_W →L[ℝ] ℝ) →L[ℝ] (E_W →L[ℝ] ℝ) := .precomp ℝ (.inr ℝ E_W E_W)
    have hH_snd : ContinuousAt (fun p : E_W × E_θ ↦ H p.2 w₀) (WStar, θ) :=
      (hH.continuousOn.comp (continuousOn_snd (s := univ ×ˢ 𝒰)) fun _ hp ↦ hp.2).continuousAt
        ((isOpen_univ.prod h𝒰).mem_nhds ⟨trivial, hΘ'𝒰 hθ⟩)
    have hA1 : ContinuousAt
        (fun p : E_W × E_θ ↦
          (fderiv ℝ (Function.uncurry F) (p.1, H p.2 w₀)).comp (.inr ℝ E_W E_W)) (WStar, θ) :=
      P_inr.continuous.continuousAt.comp
        ((hF.continuous_fderiv one_ne_zero).continuousAt.comp (continuousAt_fst.prodMk hH_snd))
    have hA2 : ContinuousAt (fun p : E_W × E_θ ↦ fderiv ℝ (fun z' ↦ H z' w₀) p.2) (WStar, θ) :=
      ((hH.continuousOn_fderiv_of_isOpen h𝒰 le_rfl).continuousAt
        (h𝒰.mem_nhds (hΘ'𝒰 hθ))).comp continuousAt_snd
    exact hA1.clm_comp hA2
  obtain ⟨W_sel, hW_sel_mem, hW_sel_tend⟩ :=
    exists_selection_within_nhds_of_holderErrorBound hF.continuous hW_comp hW_ne hH.continuousOn
      hLoj hθ hWStar
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousAt_iff.mp hφ_cont ε hε
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp (hΘ'_open.mem_nhds hθ)
  obtain ⟨r₃, hr₃, hball₃⟩ := Metric.mem_nhds_iff.mp (hW_sel_tend (ball_mem_nhds WStar hr₁))
  let δ : ℝ := min r₁ (min r₂ r₃)
  have hδ : 0 < δ := lt_min hr₁ (lt_min hr₂ hr₃)
  refine eventually_of_mem (ball_mem_nhds 0 hδ) fun h hh ↦ ?_
  have hθh_ball : θ + h ∈ ball θ δ := by
    simpa [mem_ball, dist_eq_norm] using mem_ball_zero_iff.mp hh
  have hs_sub_Θ' : ball θ δ ⊆ Θ' := fun z hz ↦ hball₂ (ball_subset_ball (min_le_right _ _ |>.trans
    (min_le_left _ _)) hz)
  have hW_sel_ball : W_sel (θ + h) ∈ ball WStar r₁ :=
    hball₃ (ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hθh_ball)
  have hθh_mem : θ + h ∈ Θ' := hs_sub_Θ' hθh_ball
  have hWStar_mem : WStar ∈ Wset := (mem_secondStageArgmax_iff.mp hWStar).1
  have hWsel_argmax := hW_sel_mem (θ + h) hθh_mem
  have hWsel_mem : W_sel (θ + h) ∈ Wset := (mem_secondStageArgmax_iff.mp hWsel_argmax).1
  have hmvt : ∀ W ∈ ball WStar r₁,
      ‖F W (H (θ + h) w₀) - F W (H θ w₀) - φ' WStar θ h‖ ≤ ε * ‖h‖ := fun W hW ↦ by
    let gW : E_θ → ℝ := fun z ↦ F W (H z w₀) - φ' WStar θ z
    have hderiv : ∀ z ∈ ball θ δ, HasFDerivWithinAt gW (φ' W z - φ' WStar θ) (ball θ δ) z :=
      fun z hz ↦ ((hasFDerivAt_F_θ_slice hF h𝒰 hH W (hΘ'𝒰 (hs_sub_Θ' hz))).sub
        (φ' WStar θ).hasFDerivAt).hasFDerivWithinAt
    have hbd : ∀ z ∈ ball θ δ, ‖φ' W z - φ' WStar θ‖ ≤ ε := fun z hz ↦ by
      have hz₁ : dist z θ < r₁ := (mem_ball.mp hz).trans_le (min_le_left _ _)
      have hprod : dist (W, z) (WStar, θ) < r₁ := by
        rw [Prod.dist_eq]; exact max_lt (mem_ball.mp hW) hz₁
      have hp := hball₁ (x := (W, z)) hprod
      rw [dist_eq_norm] at hp
      exact hp.le
    have hdiff := (convex_ball θ δ).norm_image_sub_le_of_norm_hasFDerivWithin_le hderiv hbd
      (mem_ball_self hδ) hθh_ball
    have hsub_eq : gW (θ + h) - gW θ = F W (H (θ + h) w₀) - F W (H θ w₀) - φ' WStar θ h := by
      dsimp only [gW]; rw [map_add]; ring
    rwa [hsub_eq, add_sub_cancel_left] at hdiff
  have hup := hmvt (W_sel (θ + h)) hW_sel_ball
  have hlow := hmvt WStar (mem_ball_self hr₁)
  rw [Real.norm_eq_abs, abs_le] at hup hlow
  have hv_θ : v θ = F WStar (H θ w₀) := (secondStageVal_eq_of_mem_argmax hWStar).symm
  have hv_θh : v (θ + h) = F (W_sel (θ + h)) (H (θ + h) w₀) :=
    (secondStageVal_eq_of_mem_argmax hWsel_argmax).symm
  have hle_θ : F (W_sel (θ + h)) (H θ w₀) ≤ v θ :=
    le_secondStageVal_of_mem hF.continuous hW_comp hWsel_mem
  have hle_θh : F WStar (H (θ + h) w₀) ≤ v (θ + h) :=
    le_secondStageVal_of_mem hF.continuous hW_comp hWStar_mem
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Repaired general-`(F, H)` Theorem 3 (Lipschitz smooth and weakly concave under
`UniformHolderErrorBound` + `SecondStageSSOSC`)**: under `(A1)-(A3)`,
`UniformHolderErrorBound` on `powerBall M K P` (`0 < P`), and `SecondStageSSOSC` at every
`θ ∈ Θ` and every maximizer `W₀ ∈ secondStageArgmax ... θ`, the second-stage value function is
differentiable on `Θ`, has globally Lipschitz Fréchet derivative on `Θ`, and is both `ρ`-weakly
convex and `ρ`-weakly concave on `Θ` for some `ρ > 0`. Does not apply to `(2SSRM)`
(`sumrateUtility`), which violates `SecondStageSSOSC` unconditionally
(`case2_sumrate_ssosc_refuted`), and applies non-vacuously to discrete multi-maximizer problems
(`repaired_holder_ssosc_nonunique_witness`). -/
theorem holderErrorBound_secondStageVal_lipschitzGrad_and_weaklyConcave
    {S M K : ℕ} {Ω : Type*}
    {F : EuclideanSpace ℂ (Fin (M * K)) → EuclideanSpace ℂ (Fin (M * K)) → ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → EuclideanSpace ℂ (Fin (M * K))}
    {Θ Θ' Θ'' 𝒰 : Set (EuclideanSpace ℝ (Fin S))} {P : ℝ} {w₀ : Ω}
    (hP : 0 < P) (hF : ContDiff ℝ 2 (Function.uncurry F))
    (hΘ_comp : IsCompact Θ) (hΘ_conv : Convex ℝ Θ)
    (h𝒰 : IsOpen 𝒰) (hH : ContDiffOn ℝ 2 (fun θ ↦ H θ w₀) 𝒰)
    (hLoj : UniformHolderErrorBound F (powerBall M K P) H Θ Θ' Θ'' 𝒰 w₀)
    (hssosc : ∀ θ ∈ Θ, ∀ W₀ ∈ secondStageArgmax F (powerBall M K P) H θ w₀,
      ∃ lam₀ : ℝ, SecondStageSSOSC F H P θ w₀ W₀ lam₀) :
    DifferentiableOn ℝ (fun θ ↦ secondStageVal F (powerBall M K P) H θ w₀) Θ ∧
    ∃ ρ : ℝ, 0 < ρ ∧
      (∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ,
        ‖fderiv ℝ (fun θ ↦ secondStageVal F (powerBall M K P) H θ w₀) θ₁ -
          fderiv ℝ (fun θ ↦ secondStageVal F (powerBall M K P) H θ w₀) θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖) ∧
      NonsmoothOptimization.IsWeaklyConvexOn ρ Θ
        (fun θ ↦ secondStageVal F (powerBall M K P) H θ w₀) ∧
      NonsmoothOptimization.IsWeaklyConcaveOn ρ Θ
        (fun θ ↦ secondStageVal F (powerBall M K P) H θ w₀) := by
  let E_W := EuclideanSpace ℂ (Fin (M * K))
  let E_θ := EuclideanSpace ℝ (Fin S)
  let v : E_θ → ℝ := fun θ ↦ secondStageVal F (powerBall M K P) H θ w₀
  have hF1 : ContDiff ℝ 1 (Function.uncurry F) := hF.of_le (by norm_num)
  have hH1 : ContDiffOn ℝ 1 (fun z ↦ H z w₀) 𝒰 := hH.of_le (by norm_num)
  have hLoj' := uniformHolderErrorBound_iff.mp hLoj
  rcases hLoj' with ⟨hΘ'_open, _, hΘΘ', hΘ'Θ'', hΘ''𝒰, _⟩
  have hΘ'𝒰 : Θ' ⊆ 𝒰 := hΘ'Θ''.trans hΘ''𝒰
  have hv_hasfd_Θ' : ∀ θ ∈ Θ', HasFDerivAt v (fderiv ℝ v θ) θ := fun θ hθ ↦ by
    obtain ⟨WStar, hWStar⟩ := (secondStageArgmax_nonempty_isCompact hF.continuous
      (isCompact_powerBall M K P) (powerBall_nonempty M K P) θ).1
    have hfd := hasFDerivAt_secondStageVal_of_holderErrorBound hF1 (isCompact_powerBall M K P)
      (powerBall_nonempty M K P) h𝒰 hH1 hLoj hθ hWStar
    change HasFDerivAt v _ θ at hfd
    exact hfd.fderiv ▸ hfd
  have hv_diff_Θ : DifferentiableOn ℝ v Θ := fun θ hθ ↦
    (hv_hasfd_Θ' θ (hΘΘ' hθ)).differentiableAt.differentiableWithinAt
  have hloc_lip : LocallyLipschitzOn Θ (fderiv ℝ v) := fun θ₀ hθ₀ ↦ by
    have hθ₀' : θ₀ ∈ Θ' := hΘΘ' hθ₀
    obtain ⟨W₀, hW₀⟩ := (secondStageArgmax_nonempty_isCompact hF.continuous
      (isCompact_powerBall M K P) (powerBall_nonempty M K P) θ₀).1
    obtain ⟨lam₀, hss₀⟩ := hssosc θ₀ hθ₀ W₀ hW₀
    obtain ⟨W_loc, _, V_loc, hV_loc_open, hθ₀_V_loc, _, hW_loc_cd, _, _, _, _, _, hmatch⟩ :=
      exists_kkt_ift_branch hP hF h𝒰 hH (hΘ'𝒰 hθ₀') hss₀
    obtain ⟨W_sel, hW_sel_mem, hW_sel_tend⟩ :=
      exists_selection_within_nhds_of_holderErrorBound hF.continuous (isCompact_powerBall M K P)
        (powerBall_nonempty M K P) hH.continuousOn hLoj hθ₀' hW₀
    have hmatch_ev : ∀ᶠ θ in 𝓝 θ₀, W_sel θ = W_loc θ :=
      hmatch W_sel hW_sel_tend (eventually_of_mem (hΘ'_open.mem_nhds hθ₀') fun θ hθ ↦
        mem_secondStageArgmax_iff.mp (hW_sel_mem θ hθ))
    have hU_mem : V_loc ∩ Θ' ∩ {θ | W_sel θ = W_loc θ} ∈ 𝓝 θ₀ :=
      Filter.inter_mem (Filter.inter_mem (hV_loc_open.mem_nhds hθ₀_V_loc)
        (hΘ'_open.mem_nhds hθ₀')) hmatch_ev
    obtain ⟨r₀, hr₀, hball_sub⟩ := Metric.mem_nhds_iff.mp hU_mem
    let B := ball θ₀ r₀
    let g_loc : E_θ → E_θ →L[ℝ] ℝ := fun θ ↦
      ((fderiv ℝ (Function.uncurry F) (W_loc θ, H θ w₀)).comp (.inr ℝ E_W E_W)).comp
        (fderiv ℝ (fun z ↦ H z w₀) θ)
    have hfd_eq : ∀ θ ∈ B, fderiv ℝ v θ = g_loc θ := fun θ hθB ↦ by
      have hsub := hball_sub hθB
      have hW_arg : W_loc θ ∈ secondStageArgmax F (powerBall M K P) H θ w₀ := by
        rw [← hsub.2]; exact hW_sel_mem θ hsub.1.2
      have hfd := (hasFDerivAt_secondStageVal_of_holderErrorBound hF1
        (isCompact_powerBall M K P) (powerBall_nonempty M K P) h𝒰 hH1 hLoj
        hsub.1.2 hW_arg).fderiv
      change fderiv ℝ v θ = _ at hfd
      rw [hfd, (hasFDerivAt_F_θ_slice hF1 h𝒰 hH1 (W_loc θ) (hΘ'𝒰 hsub.1.2)).fderiv]
    have hg_cd : ContDiffOn ℝ 1 g_loc B := by
      let P_inr : (E_W × E_W →L[ℝ] ℝ) →L[ℝ] (E_W →L[ℝ] ℝ) := .precomp ℝ (.inr ℝ E_W E_W)
      have hF_fd : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry F)) := by
        rw [contDiff_iff_contDiffAt]
        exact fun x ↦ hF.contDiffAt.fderiv_right (m := 1) (by norm_num)
      have hW_B : ContDiffOn ℝ 1 W_loc B :=
        hW_loc_cd.mono fun θ hθB ↦ (hball_sub hθB).1.1
      have hH_B : ContDiffOn ℝ 1 (fun θ ↦ H θ w₀) B :=
        hH1.mono fun θ hθB ↦ hΘ'𝒰 (hball_sub hθB).1.2
      have hA1 : ContDiffOn ℝ 1
          (fun θ ↦ (fderiv ℝ (Function.uncurry F) (W_loc θ, H θ w₀)).comp (.inr ℝ E_W E_W)) B :=
        P_inr.contDiff.comp_contDiffOn (hF_fd.comp_contDiffOn (hW_B.prodMk hH_B))
      have hA2 : ContDiffOn ℝ 1 (fderiv ℝ (fun z ↦ H z w₀)) B :=
        (hH.fderiv_of_isOpen h𝒰 (m := 1) le_rfl).mono fun θ hθB ↦ hΘ'𝒰 (hball_sub hθB).1.2
      exact hA1.clm_comp hA2
    have hB_lip := hg_cd.locallyLipschitzOn (convex_ball θ₀ r₀)
    obtain ⟨K_lip, t, ht_nhds, hKt⟩ := hB_lip (mem_ball_self hr₀)
    have ht_nhds' : t ∈ 𝓝 θ₀ := by
      rwa [isOpen_ball.nhdsWithin_eq (mem_ball_self hr₀)] at ht_nhds
    have ht_mem : t ∩ B ∈ 𝓝[Θ] θ₀ :=
      nhdsWithin_le_nhds (Filter.inter_mem ht_nhds' (isOpen_ball.mem_nhds (mem_ball_self hr₀)))
    refine ⟨K_lip, t ∩ B, ht_mem, fun x hx y hy ↦ ?_⟩
    rw [hfd_eq x hx.2, hfd_eq y hy.2]
    exact hKt hx.1 hy.1
  obtain ⟨L, hL⟩ := hloc_lip.exists_lipschitzOnWith_of_compact hΘ_comp
  let ρ : ℝ := max (L : ℝ) 1
  have hρ_pos : 0 < ρ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hlip_bd : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖fderiv ℝ v θ₁ - fderiv ℝ v θ₂‖ ≤ ρ * ‖θ₁ - θ₂‖ := by
    intro θ₁ hθ₁ θ₂ hθ₂
    have hd := hL.dist_le_mul θ₁ hθ₁ θ₂ hθ₂
    rw [dist_eq_norm, dist_eq_norm] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨hv_diff_Θ, ρ, hρ_pos, hlip_bd, ?_, ?_⟩
  · exact NonsmoothOptimization.IsWeaklyConvexOn.of_fderiv_lipschitzOn
      hΘ_conv hρ_pos.le (fun θ hθ ↦ hv_hasfd_Θ' θ (hΘΘ' hθ)) hlip_bd
  · exact NonsmoothOptimization.isWeaklyConcaveOn_of_fderiv_lipschitzOn
      hΘ_conv hρ_pos.le (fun θ hθ ↦ hv_hasfd_Θ' θ (hΘΘ' hθ)) hlip_bd

end HolderErrorBound

end Papers.arxiv_2304_11464
