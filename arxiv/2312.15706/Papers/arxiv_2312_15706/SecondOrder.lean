module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Kanzow, Felix Weiß, "An Exact
   Penalty Approach for General $ \ell_0 $-Sparse Optimization Problems", arXiv:2312.15706,
   https://arxiv.org/abs/2312.15706. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2312_15706.FirstOrderCQs

import PaperLib.Optimization.NonlinearProgramming.SecondOrderNecessity
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Deriv

/-!
# Second-Order Optimality Conditions for $\ell_0$-Sparse Optimization

Formalization of the second-order theory in Section 4 of Christian Kanzow and Felix Weiß, *An
Exact Penalty Approach for
General $\ell_0$-Sparse Optimization Problems* (`arXiv:2312.15706`,
`main_penalty.tex`): critical-cone SONC/SOSC predicates,
`spCriticalCone`, `spLagrangianSecondDeriv`, `HasSPSOSC`, `HasSPSONC`, equivalence with `(SPOref)`
and `(SPOcp)` SONC/SOSC (`sp_sonc_equivalence_tfae`, `sp_sosc_equivalence_tfae`), strict local
optimality (`isStrictLocalMinOn_spo_of_hasSPSOSC`), and witnesses for the `\label{Thm:SecOrdEquiv}`
$\nabla p^\rho(y^*)$ vs $\nabla_{yy}^2 p^\rho(y^*)$ discrepancy.

## Main declarations & source correspondence

- General NLP critical-cone conditions: `nlpCriticalCone`, `activeKernel_subset_nlpCriticalCone`,
  `nlpHasSONCAt`, `nlpHasSOSCAt`, `nlpHasSONCAt_of_nlpHasSOSCAt`, `hasSSOSC_of_nlpHasSOSCAt`.
- `\label{Thm:SecOrdEquiv}`: `SparseProgram.spCriticalCone`, `nlpCriticalCone_tightenedNLP`,
  `SparseProgram.spLagrangianSecondDeriv`, `lagrangianSecondDeriv_tightenedNLP_eq`,
  `SparseProgram.HasSPSOSC`, `SparseProgram.HasSPSONC`, `sp_sonc_equivalence_tfae`,
  `sp_sosc_equivalence_tfae`, `isStrictLocalMinOn_spo_of_hasSPSOSC`.
- Erratum witnesses: `not_posDef_diagonal_deriv_canonicalY`,
  `quarticPenalty`, `isSparsePenaltyComponent_quarticPenalty`,
  `exists_hasSPSOSC_not_nlpHasSOSC_of_second_deriv_eq_zero`.

## Formalization Notes

- `\label{Thm:SecOrdEquiv}` states positive definiteness of the diagonal matrix
  $\nabla p^\rho(y^*)$ instead of the diagonal Hessian $\nabla_{yy}^2 p^\rho(y^*)$ (formalized
  via `0 < deriv (deriv (pen k)) (s k)` for `k ∈ zeroIndices xStar`; see
  `not_posDef_diagonal_deriv_canonicalY` and
  `exists_hasSPSOSC_not_nlpHasSOSC_of_second_deriv_eq_zero`).
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2312_15706

section SecondOrderConditions
variable {E ιEq ιIneq : Type*}

/-- Standard **critical cone** of a nonlinear program `Q` at `(x, lam)`. -/
def nlpCriticalCone [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Optimization.NonlinearProgram E ιEq ιIneq) (x : E) (lam : ιIneq → ℝ) : Set E :=
  {d | (∀ i, fderiv ℝ (Q.eqCon i) x d = 0) ∧
    (∀ j ∈ Q.activeSet x, 0 < lam j → fderiv ℝ (Q.ineqCon j) x d = 0) ∧
    (∀ j ∈ Q.activeSet x, lam j = 0 → 0 ≤ fderiv ℝ (Q.ineqCon j) x d)}
theorem nlpCriticalCone_def [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Optimization.NonlinearProgram E ιEq ιIneq) (x : E) (lam : ιIneq → ℝ) :
    nlpCriticalCone Q x lam = {d | (∀ i, fderiv ℝ (Q.eqCon i) x d = 0) ∧
      (∀ j ∈ Q.activeSet x, 0 < lam j → fderiv ℝ (Q.ineqCon j) x d = 0) ∧
      (∀ j ∈ Q.activeSet x, lam j = 0 → 0 ≤ fderiv ℝ (Q.ineqCon j) x d)} := rfl
@[simp, grind =] theorem mem_nlpCriticalCone_iff [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Optimization.NonlinearProgram E ιEq ιIneq) {x d : E} {lam : ιIneq → ℝ} :
    d ∈ nlpCriticalCone Q x lam ↔ (∀ i, fderiv ℝ (Q.eqCon i) x d = 0) ∧
      (∀ j ∈ Q.activeSet x, 0 < lam j → fderiv ℝ (Q.ineqCon j) x d = 0) ∧
      (∀ j ∈ Q.activeSet x, lam j = 0 → 0 ≤ fderiv ℝ (Q.ineqCon j) x d) := Iff.rfl
/-- The origin belongs to `nlpCriticalCone Q x lam`. -/
theorem zero_mem_nlpCriticalCone [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Optimization.NonlinearProgram E ιEq ιIneq) (x : E) (lam : ιIneq → ℝ) :
    (0 : E) ∈ nlpCriticalCone Q x lam := by simp [mem_nlpCriticalCone_iff]

/-- Inclusion `Q.activeKernel x ⊆ nlpCriticalCone Q x lam`. -/
theorem activeKernel_subset_nlpCriticalCone [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Optimization.NonlinearProgram E ιEq ιIneq) (x : E) (lam : ιIneq → ℝ) :
    (Q.activeKernel x : Set E) ⊆ nlpCriticalCone Q x lam := fun _ hd ↦ by
  rw [SetLike.mem_coe, Optimization.NonlinearProgram.mem_activeKernel_iff] at hd
  exact ⟨hd.1, fun j hj _ ↦ hd.2 j hj, fun j hj _ ↦ le_of_eq (hd.2 j hj).symm⟩

/-- Standard **second-order necessary condition (SONC)** of `Q` at `(x, μ, lam)`. -/
def nlpHasSONCAt [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (Q : Optimization.NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    Prop :=
  ∀ d ∈ nlpCriticalCone Q x lam, 0 ≤ Q.lagrangianSecondDeriv x μ lam d d
theorem nlpHasSONCAt_def [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (Q : Optimization.NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    nlpHasSONCAt Q x μ lam =
      (∀ d ∈ nlpCriticalCone Q x lam, 0 ≤ Q.lagrangianSecondDeriv x μ lam d d) := rfl
@[simp, grind =] theorem nlpHasSONCAt_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq] (Q : Optimization.NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) : nlpHasSONCAt Q x μ lam ↔
      ∀ d ∈ nlpCriticalCone Q x lam, 0 ≤ Q.lagrangianSecondDeriv x μ lam d d := Iff.rfl

/-- Standard **second-order sufficient condition (SOSC)** of `Q` at `(x, μ, lam)`. -/
def nlpHasSOSCAt [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (Q : Optimization.NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    Prop :=
  ∀ d ∈ nlpCriticalCone Q x lam, d ≠ 0 → 0 < Q.lagrangianSecondDeriv x μ lam d d
theorem nlpHasSOSCAt_def [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιEq] [Fintype ιIneq]
    (Q : Optimization.NonlinearProgram E ιEq ιIneq) (x : E) (μ : ιEq → ℝ) (lam : ιIneq → ℝ) :
    nlpHasSOSCAt Q x μ lam =
      (∀ d ∈ nlpCriticalCone Q x lam, d ≠ 0 → 0 < Q.lagrangianSecondDeriv x μ lam d d) := rfl
@[simp, grind =] theorem nlpHasSOSCAt_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq] (Q : Optimization.NonlinearProgram E ιEq ιIneq) (x : E)
    (μ : ιEq → ℝ) (lam : ιIneq → ℝ) : nlpHasSOSCAt Q x μ lam ↔
      ∀ d ∈ nlpCriticalCone Q x lam, d ≠ 0 → 0 < Q.lagrangianSecondDeriv x μ lam d d := Iff.rfl

/-- Every point satisfying `nlpHasSOSCAt` also satisfies `nlpHasSONCAt`. -/
theorem nlpHasSONCAt_of_nlpHasSOSCAt [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq] {Q : Optimization.NonlinearProgram E ιEq ιIneq} {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (h : nlpHasSOSCAt Q x μ lam) :
    nlpHasSONCAt Q x μ lam := fun d hd ↦ by
  by_cases hd0 : d = 0
  · subst hd0; simp
  · exact (h d hd hd0).le

/-- `nlpHasSOSCAt` implies `HasSSOSC` since `activeKernel ⊆ nlpCriticalCone`. -/
theorem hasSSOSC_of_nlpHasSOSCAt [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ιEq] [Fintype ιIneq] {Q : Optimization.NonlinearProgram E ιEq ιIneq} {x : E}
    {μ : ιEq → ℝ} {lam : ιIneq → ℝ} (h : nlpHasSOSCAt Q x μ lam) :
    Q.HasSSOSC x μ lam := fun d hd hne ↦ h d (activeKernel_subset_nlpCriticalCone Q x lam hd) hne

end SecondOrderConditions


section SecondOrderHelpers
variable {n : ℕ}

private lemma fderiv_coord_proj (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k) x = EuclideanSpace.proj (𝕜 := ℝ) k :=
  ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt (x := x)).fderiv


private lemma fderiv_neg_fun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E → ℝ) (x : E) : fderiv ℝ (fun z ↦ -φ z) x = -fderiv ℝ φ x := by
  by_cases hφ : DifferentiableAt ℝ φ x
  · exact hφ.hasFDerivAt.neg.fderiv
  · have hneg : ¬ DifferentiableAt ℝ (fun z ↦ -φ z) x := fun h ↦ hφ (by simpa using h.neg)
    rw [fderiv_zero_of_not_differentiableAt hneg, fderiv_zero_of_not_differentiableAt hφ, neg_zero]


private lemma fderiv_apply_eq_inner_gradient (φ : EuclideanSpace ℝ (Fin n) → ℝ)
    (x d : EuclideanSpace ℝ (Fin n)) : fderiv ℝ φ x d = ⟪∇ φ x, d⟫_ℝ := by
  rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]


private lemma fderiv_comp_fst_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E → ℝ) (x : E) (y : F) (dx : E) (dy : F) :
    fderiv ℝ (fun z : E × F ↦ φ z.1) (x, y) (dx, dy) = fderiv ℝ φ x dx := by
  by_cases hφ : DifferentiableAt ℝ φ x
  · exact DFunLike.congr_fun
      ((hφ.hasFDerivAt.comp (x, y) (ContinuousLinearMap.fst ℝ E F).hasFDerivAt).fderiv) (dx, dy)
  · have hnd : ¬ DifferentiableAt ℝ (fun z : E × F ↦ φ z.1) (x, y) := fun h ↦ hφ <| by
      have hc := h.comp (x := x) ((differentiableAt_id (𝕜 := ℝ) (E := E)).prodMk
        (differentiableAt_const (𝕜 := ℝ) y))
      exact hc
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hφ]; simp

private lemma fderiv_comp_snd_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ψ : F → ℝ) (x : E) (y : F) (dx : E) (dy : F) :
    fderiv ℝ (fun z : E × F ↦ ψ z.2) (x, y) (dx, dy) = fderiv ℝ ψ y dy := by
  by_cases hψ : DifferentiableAt ℝ ψ y
  · exact DFunLike.congr_fun
      ((hψ.hasFDerivAt.comp (x, y) (ContinuousLinearMap.snd ℝ E F).hasFDerivAt).fderiv) (dx, dy)
  · have hnd : ¬ DifferentiableAt ℝ (fun z : E × F ↦ ψ z.2) (x, y) := fun h ↦
      hψ (h.comp y ((differentiableAt_const (𝕜 := ℝ) x).prodMk
        (differentiableAt_id (𝕜 := ℝ) (E := F))))
    rw [fderiv_zero_of_not_differentiableAt hnd, fderiv_zero_of_not_differentiableAt hψ]; simp

private lemma hasFDerivAt_coord_mul (i : Fin n)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.1 i * w.2 i)
      (z.2 i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.fst ℝ _ _)) +
        z.1 i • ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (ContinuousLinearMap.snd ℝ _ _))) z := by
  have h1 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z
    (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt
  have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z
    (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt
  refine (h1.mul h2).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dx, dy⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', Function.comp_apply, smul_eq_mul]
  change z.1 i * dy i + z.2 i * dx i = z.2 i * dx i + z.1 i * dy i
  ring

private lemma fderiv_coord_mul_apply (i : Fin n) (x y dx dy : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ w.1 i * w.2 i)
      (x, y) (dx, dy) = y i * dx i + x i * dy i := by
  rw [(hasFDerivAt_coord_mul i (x, y)).fderiv]; simp


end SecondOrderHelpers

namespace SparseProgram

/-! ### 5. Second-Order Optimality Conditions and Reformulation Equivalence -/

section SecondOrder
variable {n m p : ℕ}

/-- **SP-critical cone** $\mathcal{C}^{SP}(x^*, \lambda^*)$ of `P` at `(xStar, lam)`. -/
def spCriticalCone (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {d | (∀ j : Fin p, ⟪∇ (P.eqCon j) xStar, d⟫_ℝ = 0) ∧
    (∀ i ∈ P.activeIneq xStar, 0 < lam i → ⟪∇ (P.ineqCon i) xStar, d⟫_ℝ = 0) ∧
    (∀ i ∈ P.activeIneq xStar, lam i = 0 → ⟪∇ (P.ineqCon i) xStar, d⟫_ℝ ≤ 0) ∧
    (∀ k ∈ zeroIndices xStar, d k = 0)}
lemma spCriticalCone_def (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) : P.spCriticalCone xStar lam =
      {d | (∀ j : Fin p, ⟪∇ (P.eqCon j) xStar, d⟫_ℝ = 0) ∧
        (∀ i ∈ P.activeIneq xStar, 0 < lam i → ⟪∇ (P.ineqCon i) xStar, d⟫_ℝ = 0) ∧
        (∀ i ∈ P.activeIneq xStar, lam i = 0 → ⟪∇ (P.ineqCon i) xStar, d⟫_ℝ ≤ 0) ∧
        (∀ k ∈ zeroIndices xStar, d k = 0)} := rfl
@[simp, grind =] lemma mem_spCriticalCone_iff (P : SparseProgram n m p)
    {xStar d : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} :
    d ∈ P.spCriticalCone xStar lam ↔ (∀ j : Fin p, ⟪∇ (P.eqCon j) xStar, d⟫_ℝ = 0) ∧
      (∀ i ∈ P.activeIneq xStar, 0 < lam i → ⟪∇ (P.ineqCon i) xStar, d⟫_ℝ = 0) ∧
      (∀ i ∈ P.activeIneq xStar, lam i = 0 → ⟪∇ (P.ineqCon i) xStar, d⟫_ℝ ≤ 0) ∧
      (∀ k ∈ zeroIndices xStar, d k = 0) := Iff.rfl

/-- Exact identification of `P.spCriticalCone xStar lam` with
`nlpCriticalCone (P.tightenedNLP xStar) xStar lam`. -/
@[simp, grind =] theorem nlpCriticalCone_tightenedNLP (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) :
    nlpCriticalCone (P.tightenedNLP xStar) xStar lam = P.spCriticalCone xStar lam := by
  ext d
  rw [mem_nlpCriticalCone_iff, mem_spCriticalCone_iff]
  have heq : (∀ u, fderiv ℝ ((P.tightenedNLP xStar).eqCon u) xStar d = 0) ↔
      (∀ j : Fin p, ⟪∇ (P.eqCon j) xStar, d⟫_ℝ = 0) ∧ (∀ k ∈ zeroIndices xStar, d k = 0) := by
    rw [Sum.forall]
    refine and_congr (forall_congr' fun j ↦ ?_) ⟨fun h k hk ↦ ?_, fun h ⟨k, hk⟩ ↦ ?_⟩
    · rw [tightenedNLP_eqCon_inl, fderiv_apply_eq_inner_gradient]
    · have h0 := h ⟨k, hk⟩; rwa [tightenedNLP_eqCon_inr, fderiv_coord_proj] at h0
    · rw [tightenedNLP_eqCon_inr, fderiv_coord_proj]; exact h k hk
  have hineq : ∀ i : Fin m,
      fderiv ℝ ((P.tightenedNLP xStar).ineqCon i) xStar d = -⟪∇ (P.ineqCon i) xStar, d⟫_ℝ :=
    fun i ↦ by rw [tightenedNLP_ineqCon, fderiv_neg_fun, neg_apply, fderiv_apply_eq_inner_gradient]
  rw [heq, activeSet_tightenedNLP]
  constructor
  · rintro ⟨⟨h1, h4⟩, h2, h3⟩
    exact ⟨h1, fun i hi hpos ↦ by have h := h2 i hi hpos; rw [hineq] at h; linarith,
      fun i hi hz ↦ by have h := h3 i hi hz; rw [hineq] at h; linarith, h4⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨h1, h4⟩, fun i hi hpos ↦ by rw [hineq, h2 i hi hpos, neg_zero],
      fun i hi hz ↦ by rw [hineq]; linarith [h3 i hi hz]⟩

/-- Second Fréchet derivative of `x ↦ P.spLagrangian x lam μ` at `xStar`. -/
noncomputable def spLagrangianSecondDeriv (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (μ : Fin p → ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
  fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ P.spLagrangian z lam μ) y) xStar
lemma spLagrangianSecondDeriv_def (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (μ : Fin p → ℝ) :
    P.spLagrangianSecondDeriv xStar lam μ =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ P.spLagrangian z lam μ) y) xStar := rfl
@[simp, grind =] lemma spLagrangianSecondDeriv_apply (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (μ : Fin p → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin n)) : P.spLagrangianSecondDeriv xStar lam μ d₁ d₂ =
      fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ P.spLagrangian z lam μ) y) xStar d₁ d₂ := rfl

/-- Coordinate Hessian matrix bridge for `spLagrangianSecondDeriv`. -/
theorem spLagrangianSecondDeriv_eq_dotProduct_mulVec (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : Fin m → ℝ) (μ : Fin p → ℝ)
    (d₁ d₂ : EuclideanSpace ℝ (Fin n)) : P.spLagrangianSecondDeriv xStar lam μ d₁ d₂ =
      d₁.ofLp ⬝ᵥ (Optimization.hessianMatrix (fun z ↦ P.spLagrangian z lam μ) xStar *ᵥ d₂.ofLp) :=
  Optimization.fderiv_fderiv_eq_dotProduct_mulVec (fun z ↦ P.spLagrangian z lam μ) xStar d₁ d₂

/-- Agreement of `spLagrangianSecondDeriv` with `(P.tightenedNLP xStar).lagrangianSecondDeriv`. -/
theorem lagrangianSecondDeriv_tightenedNLP_eq (P : SparseProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ) (μ : Fin p → ℝ)
    (γ : {k : Fin n // xStar k = 0} → ℝ)
    (hf : ContDiffAt ℝ 2 P.obj xStar) (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) xStar)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) xStar) :
    (P.tightenedNLP xStar).lagrangianSecondDeriv xStar (Sum.elim (-μ) γ) lam =
      P.spLagrangianSecondDeriv xStar lam μ := by
  have hev : (fun y ↦
      fderiv ℝ (fun z ↦ (P.tightenedNLP xStar).lagrangian z (Sum.elim (-μ) γ) lam) y -
      fderiv ℝ (fun z ↦ P.spLagrangian z lam μ) y) =ᶠ[𝓝 xStar]
      fun _ ↦ -∑ k : {k : Fin n // xStar k = 0}, γ k • EuclideanSpace.proj (𝕜 := ℝ) k.1 := by
    filter_upwards [(hf.eventually (by norm_num)).mono fun _ h ↦ h.differentiableAt (by norm_num),
      Filter.eventually_all.2 fun i ↦ ((hIneq i).eventually (by norm_num)).mono
        fun _ h ↦ h.differentiableAt (by norm_num),
      Filter.eventually_all.2 fun j ↦ ((hEq j).eventually (by norm_num)).mono
        fun _ h ↦ h.differentiableAt (by norm_num)] with y hyf hyi hye
    have hEq_y : ∀ u, DifferentiableAt ℝ ((P.tightenedNLP xStar).eqCon u) y := by
      rintro (j | k)
      · exact hye j
      · exact (EuclideanSpace.proj (𝕜 := ℝ) k.1).differentiableAt
    rw [(P.tightenedNLP xStar).fderiv_lagrangian _ _ hyf hEq_y (fun i ↦ (hyi i).neg),
      P.fderiv_spLagrangian lam μ hyf hyi hye, Fintype.sum_sum_type]
    have hi : ∑ i, lam i • fderiv ℝ ((P.tightenedNLP xStar).ineqCon i) y =
        -∑ i, lam i • fderiv ℝ (P.ineqCon i) y := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [tightenedNLP_ineqCon, fderiv_neg_fun, smul_neg]
    have hk : ∑ k : {k : Fin n // xStar k = 0}, γ k •
        fderiv ℝ ((P.tightenedNLP xStar).eqCon (Sum.inr k)) y =
        ∑ k : {k : Fin n // xStar k = 0}, γ k • EuclideanSpace.proj (𝕜 := ℝ) k.1 :=
      Finset.sum_congr rfl fun k _ ↦ by simp [fderiv_coord_proj]
    simp only [tightenedNLP_obj, Sum.elim_inl, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib,
      tightenedNLP_eqCon_inl, Sum.elim_inr, hk, hi]; abel
  have hEq_t : ∀ u, ContDiffAt ℝ 2 ((P.tightenedNLP xStar).eqCon u) xStar := by
    rintro (j | k)
    · exact hEq j
    · exact (EuclideanSpace.proj (𝕜 := ℝ) k.1).contDiff.contDiffAt
  have hd_t : DifferentiableAt ℝ
      (fun y ↦ fderiv ℝ (fun z ↦ (P.tightenedNLP xStar).lagrangian z (Sum.elim (-μ) γ) lam) y)
      xStar := (((P.tightenedNLP xStar).contDiffAt_lagrangian _ _ hf hEq_t
        (fun i ↦ (hIneq i).neg)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd_sp : DifferentiableAt ℝ (fun y ↦ fderiv ℝ (fun z ↦ P.spLagrangian z lam μ) y) xStar :=
    ((P.contDiffAt_spLagrangian lam μ hf hIneq hEq).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have h0 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦
      (P.tightenedNLP xStar).lagrangian z (Sum.elim (-μ) γ) lam) y -
      fderiv ℝ (fun z ↦ P.spLagrangian z lam μ) y) xStar = 0 := by
    rw [hev.fderiv_eq, fderiv_const_apply]
  exact sub_eq_zero.1 (((hd_t.hasFDerivAt.sub hd_sp.hasFDerivAt).fderiv).symm.trans h0)

/-- **SP-SOSC** (sparse second-order sufficiency condition) at `(xStar, lam, μ)`. -/
def HasSPSOSC (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) : Prop :=
  ∀ d ∈ P.spCriticalCone xStar lam, d ≠ 0 → 0 < P.spLagrangianSecondDeriv xStar lam μ d d
lemma hasSPSOSC_def (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) : P.HasSPSOSC xStar lam μ =
      (∀ d ∈ P.spCriticalCone xStar lam, d ≠ 0 →
        0 < P.spLagrangianSecondDeriv xStar lam μ d d) := rfl
@[simp, grind =] lemma hasSPSOSC_iff (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) : P.HasSPSOSC xStar lam μ ↔
      ∀ d ∈ P.spCriticalCone xStar lam, d ≠ 0 →
        0 < P.spLagrangianSecondDeriv xStar lam μ d d := Iff.rfl

/-- **SP-SONC** (sparse second-order necessary condition) at `(xStar, lam, μ)`. -/
def HasSPSONC (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) : Prop :=
  ∀ d ∈ P.spCriticalCone xStar lam, 0 ≤ P.spLagrangianSecondDeriv xStar lam μ d d
lemma hasSPSONC_def (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) : P.HasSPSONC xStar lam μ =
      (∀ d ∈ P.spCriticalCone xStar lam, 0 ≤ P.spLagrangianSecondDeriv xStar lam μ d d) := rfl
@[simp, grind =] lemma hasSPSONC_iff (P : SparseProgram n m p) (xStar : EuclideanSpace ℝ (Fin n))
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) : P.HasSPSONC xStar lam μ ↔
      ∀ d ∈ P.spCriticalCone xStar lam, 0 ≤ P.spLagrangianSecondDeriv xStar lam μ d d := Iff.rfl

/-- `HasSPSOSC` implies `HasSPSONC`. -/
theorem HasSPSOSC.hasSPSONC {P : SparseProgram n m p} {xStar : EuclideanSpace ℝ (Fin n)}
    {lam : Fin m → ℝ} {μ : Fin p → ℝ} (h : P.HasSPSOSC xStar lam μ) :
    P.HasSPSONC xStar lam μ := fun d hd ↦ if hd0 : d = 0 then by simp [hd0] else (h d hd hd0).le

private lemma nlpCriticalCone_spRefNLP_eq (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ} (hpen : IsSparsePenaltyFamily ρ pen s)
    {xStar : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ) (νx : Fin n → ℝ) :
    nlpCriticalCone (P.spRefNLP pen) (xStar, canonicalY s xStar) (Sum.elim lam νx) =
      {d | d.1 ∈ P.spCriticalCone xStar lam ∧ ∀ k : Fin n, xStar k ≠ 0 → d.2 k = 0} := by
  let yStar := canonicalY s xStar
  ext ⟨dx, dy⟩
  have heq_inl : ∀ j, fderiv ℝ ((P.spRefNLP pen).eqCon (Sum.inl j)) (xStar, yStar) (dx, dy) =
      ⟪∇ (P.eqCon j) xStar, dx⟫_ℝ := fun j ↦ by
    have hc : (P.spRefNLP pen).eqCon (Sum.inl j) = fun z ↦ P.eqCon j z.1 := rfl
    rw [hc, fderiv_comp_fst_apply (P.eqCon j), fderiv_apply_eq_inner_gradient]
  have heq_inr : ∀ k, fderiv ℝ ((P.spRefNLP pen).eqCon (Sum.inr k)) (xStar, yStar) (dx, dy) =
      yStar k * dx k + xStar k * dy k := fun k ↦ fderiv_coord_mul_apply k xStar yStar dx dy
  have hineq_inl : ∀ i, fderiv ℝ ((P.spRefNLP pen).ineqCon (Sum.inl i)) (xStar, yStar) (dx, dy) =
      -⟪∇ (P.ineqCon i) xStar, dx⟫_ℝ := fun i ↦ by
    have hc : (P.spRefNLP pen).ineqCon (Sum.inl i) = fun z ↦ -P.ineqCon i z.1 := rfl
    rw [hc, fderiv_comp_fst_apply (fun z ↦ -P.ineqCon i z), fderiv_neg_fun,
      neg_apply, fderiv_apply_eq_inner_gradient]
  have hineq_inr : ∀ k, fderiv ℝ ((P.spRefNLP pen).ineqCon (Sum.inr k)) (xStar, yStar) (dx, dy) =
      dx k := fun k ↦ by
    have hc : (P.spRefNLP pen).ineqCon (Sum.inr k) = fun z ↦ z.1 k := rfl
    rw [hc, fderiv_comp_fst_apply (fun z : EuclideanSpace ℝ (Fin n) ↦ z k), fderiv_coord_proj]; rfl
  rw [mem_nlpCriticalCone_iff, mem_ofPred_eq, mem_spCriticalCone_iff]
  constructor
  · rintro ⟨heq, hpos, hzero⟩
    refine ⟨⟨fun j ↦ by have hj := heq (Sum.inl j); rwa [heq_inl] at hj,
      fun i hi hli ↦ by
        have h := hpos (Sum.inl i) (by simpa using hi) (by simpa using hli)
        rw [hineq_inl] at h; linarith,
      fun i hi hli ↦ by
        have h := hzero (Sum.inl i) (by simpa using hi) (by simpa using hli)
        rw [hineq_inl] at h; linarith,
      fun k hxk ↦ ?_⟩, fun k hxk ↦ ?_⟩
    · have hk := heq (Sum.inr k)
      rw [heq_inr, canonicalY_apply_of_eq_zero s hxk, hxk, zero_mul, add_zero] at hk
      exact (mul_eq_zero.1 hk).resolve_left (hpen k).s_pos.ne'
    · have hk := heq (Sum.inr k)
      rw [heq_inr, canonicalY_apply_of_ne_zero s hxk, zero_mul, zero_add] at hk
      exact (mul_eq_zero.1 hk).resolve_left hxk
  · rintro ⟨⟨heq_dx, hpos_dx, hzero_dx, hdx0⟩, hdy0⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro (j | k)
      · rw [heq_inl]; exact heq_dx j
      · rw [heq_inr]; by_cases hxk : xStar k = 0
        · rw [hxk, hdx0 k hxk, mul_zero, zero_mul, add_zero]
        · rw [canonicalY_apply_of_ne_zero s hxk, hdy0 k hxk, zero_mul, mul_zero, add_zero]
    · rintro (i | k) hact hgt
      · rw [hineq_inl, hpos_dx i (by simpa using hact) (by simpa using hgt), neg_zero]
      · rw [hineq_inr]; exact hdx0 k (by simpa using hact)
    · rintro (i | k) hact hz
      · rw [hineq_inl]; linarith [hzero_dx i (by simpa using hact) (by simpa using hz)]
      · rw [hineq_inr, hdx0 k (by simpa using hact)]

private lemma nlpCriticalCone_spCpNLP_eq (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ} (hpen : IsSparsePenaltyFamily ρ pen s)
    {xStar : EuclideanSpace ℝ (Fin n)} (lam : Fin m → ℝ) (νx νy : Fin n → ℝ) :
    nlpCriticalCone (P.spCpNLP pen) (xStar, canonicalY s xStar)
        (Sum.elim lam (Sum.elim νx νy)) =
      {d | d.1 ∈ P.spCriticalCone xStar lam ∧ ∀ k : Fin n, xStar k ≠ 0 → d.2 k = 0} := by
  rw [← P.nlpCriticalCone_spRefNLP_eq hpen lam νx]
  ext ⟨dx, dy⟩
  have h0 : (P.spCpNLP pen).eqCon = (P.spRefNLP pen).eqCon := rfl
  have hy_ne0 : ∀ k, canonicalY s xStar k = 0 → xStar k ≠ 0 := fun k hy0 hxk ↦ by
    rw [canonicalY_apply_of_eq_zero s hxk] at hy0; exact (hpen k).s_pos.ne' hy0
  have hineq_y : ∀ k, fderiv ℝ ((P.spCpNLP pen).ineqCon (Sum.inr (Sum.inr k)))
      (xStar, canonicalY s xStar) (dx, dy) = dy k := fun k ↦ by
    have hc : (P.spCpNLP pen).ineqCon (Sum.inr (Sum.inr k)) = fun z ↦ z.2 k := rfl
    rw [hc, fderiv_comp_snd_apply (fun z : EuclideanSpace ℝ (Fin n) ↦ z k), fderiv_coord_proj]; rfl
  constructor
  · rintro ⟨heq, hpos, hzero⟩
    refine ⟨by rwa [← h0], ?_, ?_⟩
    · rintro (i | k) ha hg
      · exact hpos (Sum.inl i) ha hg
      · exact hpos (Sum.inr (Sum.inl k)) ha hg
    · rintro (i | k) ha hz
      · exact hzero (Sum.inl i) ha hz
      · exact hzero (Sum.inr (Sum.inl k)) ha hz
  · intro href
    have hdy0 : ∀ k, xStar k ≠ 0 → dy k = 0 :=
      ((Set.ext_iff.1 (P.nlpCriticalCone_spRefNLP_eq hpen lam νx) (dx, dy)).1 href).2
    rcases href with ⟨heq, hpos, hzero⟩
    refine ⟨by rwa [h0], ?_, ?_⟩
    · rintro (i | (k | k)) ha hg
      · exact hpos (Sum.inl i) ha hg
      · exact hpos (Sum.inr k) ha hg
      · rw [hineq_y]; exact hdy0 k (hy_ne0 k (by simpa using ha))
    · rintro (i | (k | k)) ha hz
      · exact hzero (Sum.inl i) ha hz
      · exact hzero (Sum.inr k) ha hz
      · rw [hineq_y, hdy0 k (hy_ne0 k (by simpa using ha))]

private lemma hasFDerivAt_penaltyFun_fderiv {pen : Fin n → ℝ → ℝ}
    {y : EuclideanSpace ℝ (Fin n)} (hpen2 : ∀ k, ContDiff ℝ 2 (pen k)) :
    HasFDerivAt (fderiv ℝ (penaltyFun pen))
      (∑ k : Fin n, deriv (deriv (pen k)) (y k) •
        (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight (EuclideanSpace.proj (𝕜 := ℝ) k)) y := by
  have heq : fderiv ℝ (penaltyFun pen) =
      fun z ↦ ∑ k : Fin n, deriv (pen k) (z k) • EuclideanSpace.proj (𝕜 := ℝ) k :=
    funext fun z ↦ (hasFDerivAt_penaltyFun fun k ↦
      ((hpen2 k).differentiable (by decide) (z k)).hasDerivAt).fderiv
  rw [heq]; refine HasFDerivAt.fun_sum fun k _ ↦ ?_
  have hd2 : HasDerivAt (deriv (pen k)) (deriv (deriv (pen k)) (y k)) (y k) :=
    ((((hpen2 k).of_le (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)).deriv').differentiable
      one_ne_zero (y k)).hasDerivAt
  have hcomp := hd2.comp_hasFDerivAt y (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt
  refine (hcomp.smul_const (EuclideanSpace.proj (𝕜 := ℝ) k)).congr_fderiv ?_
  ext v w; simp; ring

private lemma pair_lagrangianSecondDeriv_formula (P : SparseProgram n m p)
    {pen : Fin n → ℝ → ℝ} {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) (γ νx : Fin n → ℝ)
    (hf : ContDiffAt ℝ 2 P.obj xStar) (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) xStar)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) xStar) (hpen2 : ∀ k, ContDiff ℝ 2 (pen k))
    (dx dy : EuclideanSpace ℝ (Fin n)) :
    (P.spRefNLP pen).lagrangianSecondDeriv (xStar, yStar)
        (Sum.elim (-μ) γ) (Sum.elim lam νx) (dx, dy) (dx, dy) =
      P.spLagrangianSecondDeriv xStar lam μ dx dx +
        (∑ k : Fin n, deriv (deriv (pen k)) (yStar k) * (dy k) ^ 2) -
        2 * ∑ k : Fin n, γ k * dx k * dy k := by
  let E := EuclideanSpace ℝ (Fin n)
  let fstL := ContinuousLinearMap.fst ℝ E E
  let sndL := ContinuousLinearMap.snd ℝ E E
  have hnhds : ∀ᶠ z : E × E in 𝓝 (xStar, yStar), DifferentiableAt ℝ P.obj z.1 ∧
      (∀ i, DifferentiableAt ℝ (P.ineqCon i) z.1) ∧
      (∀ j, DifferentiableAt ℝ (P.eqCon j) z.1) := by
    have hc1 : ContinuousAt Prod.fst (xStar, yStar) := continuous_fst.continuousAt
    filter_upwards [hc1.eventually ((hf.eventually (by norm_num)).mono fun _ h ↦
        h.differentiableAt (by norm_num)),
      Filter.eventually_all.2 fun i ↦ hc1.eventually (((hIneq i).eventually (by norm_num)).mono
        fun _ h ↦ h.differentiableAt (by norm_num)),
      Filter.eventually_all.2 fun j ↦ hc1.eventually (((hEq j).eventually (by norm_num)).mono
        fun _ h ↦ h.differentiableAt (by norm_num))] with z hzf hzi hze
    exact ⟨hzf, hzi, hze⟩
  have hev : (fun z : E × E ↦
      fderiv ℝ (fun w ↦ (P.spRefNLP pen).lagrangian w (Sum.elim (-μ) γ) (Sum.elim lam νx)) z)
      =ᶠ[𝓝 (xStar, yStar)] fun z : E × E ↦
        ((fderiv ℝ (fun u ↦ P.spLagrangian u lam μ) z.1).comp fstL +
          (fderiv ℝ (penaltyFun pen) z.2).comp sndL) -
        (∑ k : Fin n, γ k • (z.2 k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstL) +
          z.1 k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL))) -
        (∑ k : Fin n, νx k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstL)) := by
    filter_upwards [hnhds] with z ⟨hzf, hzi, hze⟩
    have hobj_d : DifferentiableAt ℝ (P.spRefNLP pen).obj z :=
      (hzf.comp z differentiableAt_fst).add
        (((contDiff_penaltyFun hpen2).differentiable (by decide) z.2).comp z differentiableAt_snd)
    have heq_d : ∀ u, DifferentiableAt ℝ ((P.spRefNLP pen).eqCon u) z := by
      rintro (j | k)
      · exact (hze j).comp z differentiableAt_fst
      · exact (hasFDerivAt_coord_mul k z).differentiableAt
    have hineq_d : ∀ v, DifferentiableAt ℝ ((P.spRefNLP pen).ineqCon v) z := by
      rintro (i | k)
      · exact ((hzi i).neg).comp z differentiableAt_fst
      · exact (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp z differentiableAt_fst
    apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
    rw [(P.spRefNLP pen).fderiv_lagrangian _ _ hobj_d heq_d hineq_d,
      P.fderiv_spRefNLP_stationarity_apply μ γ lam νx hzf
        (fun k ↦ (hpen2 k).differentiable (by decide) (z.2 k)) u v]
    have hrhs : (((fderiv ℝ (fun u ↦ P.spLagrangian u lam μ) z.1).comp fstL +
          (fderiv ℝ (penaltyFun pen) z.2).comp sndL) -
        (∑ k : Fin n, γ k • (z.2 k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstL) +
          z.1 k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL))) -
        (∑ k : Fin n, νx k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstL))) (u, v) =
        (fderiv ℝ (fun u ↦ P.spLagrangian u lam μ) z.1) u +
          (∑ k : Fin n, deriv (pen k) (z.2 k) * v k) -
          (∑ k : Fin n, γ k * (z.2 k * u k + z.1 k * v k)) -
          (∑ k : Fin n, νx k * u k) := by
      rw [(hasFDerivAt_penaltyFun fun k ↦
        ((hpen2 k).differentiable (by decide) (z.2 k)).hasDerivAt).fderiv]
      simp only [fstL, sndL, sub_apply, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', FunLike.coe_sum,
        Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rfl
    rw [hrhs, P.fderiv_spLagrangian lam μ hzf hzi hze]
    let r := ∇ P.obj z.1 + (∑ i, lam i • ∇ (P.ineqCon i) z.1) + (∑ j, μ j • ∇ (P.eqCon j) z.1)
    have hlsp : (fderiv ℝ P.obj z.1 + (∑ i, lam i • fderiv ℝ (P.ineqCon i) z.1) +
        (∑ j, μ j • fderiv ℝ (P.eqCon j) z.1)) u = ∑ k : Fin n, r k * u k := by
      have hr : ⟪r, u⟫_ℝ = (fderiv ℝ P.obj z.1 + (∑ i, lam i • fderiv ℝ (P.ineqCon i) z.1) +
          (∑ j, μ j • fderiv ℝ (P.eqCon j) z.1)) u := by
        simp only [r, inner_add_left, sum_inner, real_inner_smul_left, add_apply, FunLike.coe_sum,
          Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          fderiv_apply_eq_inner_gradient]
      rw [← hr, PiLp.inner_apply]; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]
    rw [hlsp]
  rw [Optimization.NonlinearProgram.lagrangianSecondDeriv_apply, hev.fderiv_eq]
  have hd_sp : HasFDerivAt (fun z : E × E ↦
      (fderiv ℝ (fun u ↦ P.spLagrangian u lam μ) z.1).comp fstL)
      (((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip fstL).comp
        ((P.spLagrangianSecondDeriv xStar lam μ).comp fstL)) (xStar, yStar) :=
    ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip fstL).hasFDerivAt.comp (xStar, yStar) <|
      ((((P.contDiffAt_spLagrangian lam μ hf hIneq hEq).fderiv_right (m := 1)
        (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.comp (xStar, yStar)
          fstL.hasFDerivAt)
  have hd_pen : HasFDerivAt (fun z : E × E ↦ (fderiv ℝ (penaltyFun pen) z.2).comp sndL)
      (((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip sndL).comp
        ((∑ k : Fin n, deriv (deriv (pen k)) (yStar k) •
          (EuclideanSpace.proj (𝕜 := ℝ) k).smulRight
            (EuclideanSpace.proj (𝕜 := ℝ) k)).comp sndL)) (xStar, yStar) :=
    ((ContinuousLinearMap.compL ℝ (E × E) E ℝ).flip sndL).hasFDerivAt.comp (xStar, yStar)
      ((hasFDerivAt_penaltyFun_fderiv hpen2).comp (xStar, yStar) sndL.hasFDerivAt)
  have hd_cross : HasFDerivAt (fun z : E × E ↦ ∑ k : Fin n, γ k •
      (z.2 k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstL) +
        z.1 k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL)))
      (∑ k : Fin n, γ k • ((((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL).smulRight
          ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstL)) +
        (((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstL).smulRight
          ((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL)))) (xStar, yStar) :=
    HasFDerivAt.fun_sum fun k _ ↦ by
      have hc1 := (((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL).hasFDerivAt
        (x := (xStar, yStar))).smul_const ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstL)
      have hc2 := (((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstL).hasFDerivAt
        (x := (xStar, yStar))).smul_const ((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL)
      exact (hc1.add hc2).const_smul (γ k)
  have hd_const : HasFDerivAt (fun _ : E × E ↦
      ∑ k : Fin n, νx k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstL)) 0 (xStar, yStar) :=
    hasFDerivAt_const (𝕜 := ℝ) _ (xStar, yStar)
  have hd_tot := (((hd_sp.add hd_pen).sub hd_cross).sub hd_const).fderiv
  refine (DFunLike.congr_fun (DFunLike.congr_fun hd_tot (dx, dy)) (dx, dy)).trans ?_
  have hproj : ∀ (k : Fin n) (v : E), (EuclideanSpace.proj (𝕜 := ℝ) k) v = v k := fun _ _ ↦ rfl
  simp only [fstL, sndL, sub_apply, add_apply, sub_zero, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, Finset.mul_sum, hproj]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
  · exact Finset.sum_congr rfl fun k _ ↦ by change γ k * (dy k * dx k + dx k * dy k) = _; ring

private lemma lagrangianSecondDeriv_spCpNLP_eq_spRefNLP (P : SparseProgram n m p)
    {pen : Fin n → ℝ → ℝ} {xStar yStar : EuclideanSpace ℝ (Fin n)}
    (lam : Fin m → ℝ) (μ : Fin p → ℝ) (γ νx νy : Fin n → ℝ)
    (hf : ContDiffAt ℝ 2 P.obj xStar) (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) xStar)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) xStar) (hpen2 : ∀ k, ContDiff ℝ 2 (pen k)) :
    (P.spCpNLP pen).lagrangianSecondDeriv (xStar, yStar)
        (Sum.elim (-μ) γ) (Sum.elim lam (Sum.elim νx νy)) =
      (P.spRefNLP pen).lagrangianSecondDeriv (xStar, yStar)
        (Sum.elim (-μ) γ) (Sum.elim lam νx) := by
  let E := EuclideanSpace ℝ (Fin n)
  let sndL := ContinuousLinearMap.snd ℝ E E
  have hnhds : ∀ᶠ z : E × E in 𝓝 (xStar, yStar), DifferentiableAt ℝ P.obj z.1 ∧
      (∀ i, DifferentiableAt ℝ (P.ineqCon i) z.1) ∧
      (∀ j, DifferentiableAt ℝ (P.eqCon j) z.1) := by
    have hc1 : ContinuousAt Prod.fst (xStar, yStar) := continuous_fst.continuousAt
    filter_upwards [hc1.eventually ((hf.eventually (by norm_num)).mono fun _ h ↦
        h.differentiableAt (by norm_num)),
      Filter.eventually_all.2 fun i ↦ hc1.eventually (((hIneq i).eventually (by norm_num)).mono
        fun _ h ↦ h.differentiableAt (by norm_num)),
      Filter.eventually_all.2 fun j ↦ hc1.eventually (((hEq j).eventually (by norm_num)).mono
        fun _ h ↦ h.differentiableAt (by norm_num))] with z hzf hzi hze
    exact ⟨hzf, hzi, hze⟩
  have hev : (fun z : E × E ↦
      fderiv ℝ (fun w ↦ (P.spCpNLP pen).lagrangian w (Sum.elim (-μ) γ)
          (Sum.elim lam (Sum.elim νx νy))) z -
        fderiv ℝ (fun w ↦ (P.spRefNLP pen).lagrangian w (Sum.elim (-μ) γ)
          (Sum.elim lam νx)) z) =ᶠ[𝓝 (xStar, yStar)]
      fun _ ↦ -∑ k : Fin n, νy k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL) := by
    filter_upwards [hnhds] with z ⟨hzf, hzi, hze⟩
    have hobj_d : DifferentiableAt ℝ (P.spRefNLP pen).obj z :=
      (hzf.comp z differentiableAt_fst).add
        (((contDiff_penaltyFun hpen2).differentiable (by decide) z.2).comp z differentiableAt_snd)
    have heq_d : ∀ u, DifferentiableAt ℝ ((P.spRefNLP pen).eqCon u) z := by
      rintro (j | k)
      · exact (hze j).comp z differentiableAt_fst
      · exact (hasFDerivAt_coord_mul k z).differentiableAt
    have hineq_ref : ∀ v, DifferentiableAt ℝ ((P.spRefNLP pen).ineqCon v) z := by
      rintro (i | k)
      · exact ((hzi i).neg).comp z differentiableAt_fst
      · exact (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp z differentiableAt_fst
    have hineq_cp : ∀ v, DifferentiableAt ℝ ((P.spCpNLP pen).ineqCon v) z := by
      rintro (i | (k | k))
      · exact ((hzi i).neg).comp z differentiableAt_fst
      · exact (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp z differentiableAt_fst
      · exact (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp z differentiableAt_snd
    apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
    rw [sub_apply, (P.spCpNLP pen).fderiv_lagrangian _ _ hobj_d heq_d hineq_cp,
      (P.spRefNLP pen).fderiv_lagrangian _ _ hobj_d heq_d hineq_ref,
      P.fderiv_spCpNLP_stationarity_apply pen z.1 z.2 μ γ lam νx νy u v]
    have hrhs : (-∑ k : Fin n, νy k • ((EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL)) (u, v) =
        -∑ k : Fin n, νy k * v k := by simp [sndL]
    rw [hrhs]; ring
  have hobj_c2 : ContDiffAt ℝ 2 (P.spRefNLP pen).obj (xStar, yStar) :=
    hf.fst'.add (contDiff_penaltyFun hpen2).contDiffAt.snd'
  have heq_c2 : ∀ u, ContDiffAt ℝ 2 ((P.spRefNLP pen).eqCon u) (xStar, yStar) := by
    rintro (j | k)
    · exact (hEq j).fst'
    · exact (((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_fst).mul
        ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd)).contDiffAt
  have hineq_ref2 : ∀ v, ContDiffAt ℝ 2 ((P.spRefNLP pen).ineqCon v) (xStar, yStar) := by
    rintro (i | k)
    · exact ((hIneq i).neg).fst'
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_fst).contDiffAt
  have hineq_cp2 : ∀ v, ContDiffAt ℝ 2 ((P.spCpNLP pen).ineqCon v) (xStar, yStar) := by
    rintro (i | (k | k))
    · exact ((hIneq i).neg).fst'
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_fst).contDiffAt
    · exact ((EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd).contDiffAt
  have hd_cp : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun w ↦ (P.spCpNLP pen).lagrangian w
      (Sum.elim (-μ) γ) (Sum.elim lam (Sum.elim νx νy))) z) (xStar, yStar) :=
    (((P.spCpNLP pen).contDiffAt_lagrangian _ _ hobj_c2 heq_c2 hineq_cp2).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hd_ref : DifferentiableAt ℝ (fun z ↦ fderiv ℝ (fun w ↦ (P.spRefNLP pen).lagrangian w
      (Sum.elim (-μ) γ) (Sum.elim lam νx)) z) (xStar, yStar) :=
    (((P.spRefNLP pen).contDiffAt_lagrangian _ _ hobj_c2 heq_c2 hineq_ref2).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hsub0 : fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ (P.spCpNLP pen).lagrangian w (Sum.elim (-μ) γ)
      (Sum.elim lam (Sum.elim νx νy))) z - fderiv ℝ (fun w ↦ (P.spRefNLP pen).lagrangian w
      (Sum.elim (-μ) γ) (Sum.elim lam νx)) z) (xStar, yStar) = 0 := by
    rw [hev.fderiv_eq, fderiv_const_apply]
  exact sub_eq_zero.1 (((hd_cp.hasFDerivAt.sub hd_ref.hasFDerivAt).fderiv).symm.trans hsub0)

/-- **Equivalence of SP-SONC and standard SONC for `(SPOref)` and `(SPOcp)`**. -/
theorem sp_sonc_equivalence_tfae (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    (hpen : IsSparsePenaltyFamily ρ pen s) (hpen2 : ∀ k, ContDiff ℝ 2 (pen k))
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {μ : Fin p → ℝ}
    (hS : P.IsSPSStationaryWith xStar lam μ)
    (hf : ContDiffAt ℝ 2 P.obj xStar) (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) xStar)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) xStar) :
    List.TFAE
      [ P.HasSPSONC xStar lam μ,
        ∀ γ νx, (P.spRefNLP pen).IsKKTPoint (xStar, canonicalY s xStar)
          (Sum.elim (-μ) γ) (Sum.elim lam νx) →
          nlpHasSONCAt (P.spRefNLP pen) (xStar, canonicalY s xStar)
            (Sum.elim (-μ) γ) (Sum.elim lam νx),
        ∃ γ νx, (P.spRefNLP pen).IsKKTPoint (xStar, canonicalY s xStar)
          (Sum.elim (-μ) γ) (Sum.elim lam νx) ∧
          nlpHasSONCAt (P.spRefNLP pen) (xStar, canonicalY s xStar)
            (Sum.elim (-μ) γ) (Sum.elim lam νx),
        ∀ γ νx νy, (P.spCpNLP pen).IsKKTPoint (xStar, canonicalY s xStar)
          (Sum.elim (-μ) γ) (Sum.elim lam (Sum.elim νx νy)) →
          nlpHasSONCAt (P.spCpNLP pen) (xStar, canonicalY s xStar)
            (Sum.elim (-μ) γ) (Sum.elim lam (Sum.elim νx νy)),
        ∃ γ νx νy, (P.spCpNLP pen).IsKKTPoint (xStar, canonicalY s xStar)
          (Sum.elim (-μ) γ) (Sum.elim lam (Sum.elim νx νy)) ∧
          nlpHasSONCAt (P.spCpNLP pen) (xStar, canonicalY s xStar)
            (Sum.elim (-μ) γ) (Sum.elim lam (Sum.elim νx νy)) ] := by
  let yStar := canonicalY s xStar
  have hdiff_pen : ∀ k, Differentiable ℝ (pen k) := fun k ↦ (hpen2 k).differentiable (by decide)
  have hf1 := hf.differentiableAt (by norm_num)
  obtain ⟨γ₀, νx₀, hkkt_ref₀⟩ :=
    (P.isSPSStationaryWith_iff_exists_spRefNLP_isKKTPoint hpen hdiff_pen lam μ hf1).1 hS
  obtain ⟨γ₁, νx₁, νy₁, hkkt_cp₀⟩ :=
    (P.exists_spRefNLP_isKKTPoint_iff_exists_spCpNLP_isKKTPoint hpen hdiff_pen lam μ hf1).1
      ⟨γ₀, νx₀, hkkt_ref₀⟩
  have hcross_zero : ∀ {dx dy : EuclideanSpace ℝ (Fin n)} (γ : Fin n → ℝ),
      dx ∈ P.spCriticalCone xStar lam → (∀ k, xStar k ≠ 0 → dy k = 0) →
      ∑ k : Fin n, γ k * dx k * dy k = 0 := fun γ hdx hdy ↦
    Finset.sum_eq_zero fun k _ ↦ by
      by_cases hxk : xStar k = 0 <;> [rw [hdx.2.2.2 k hxk]; rw [hdy k hxk]] <;> ring
  have hpen_nn : ∀ dy : EuclideanSpace ℝ (Fin n),
      0 ≤ ∑ k : Fin n, deriv (deriv (pen k)) (yStar k) * (dy k) ^ 2 := fun dy ↦
    Finset.sum_nonneg fun k _ ↦
      mul_nonneg ((hpen k).second_deriv_nonneg (hpen2 k) (yStar k)) (sq_nonneg _)
  tfae_have 1 → 2 := fun hsonc γ νx _ ⟨dx, dy⟩ hd ↦ by
    rw [P.nlpCriticalCone_spRefNLP_eq hpen lam νx] at hd
    rw [P.pair_lagrangianSecondDeriv_formula lam μ γ νx hf hIneq hEq hpen2 dx dy,
      hcross_zero γ hd.1 hd.2]
    linarith [hsonc dx hd.1, hpen_nn dy]
  tfae_have 2 → 3 := fun hall ↦ ⟨γ₀, νx₀, hkkt_ref₀, hall γ₀ νx₀ hkkt_ref₀⟩
  tfae_have 3 → 1 := by
    rintro ⟨γ, νx, _, hsonc⟩ dx hdx
    have hq := hsonc (dx, 0)
      (by rw [P.nlpCriticalCone_spRefNLP_eq hpen]; exact ⟨hdx, fun _ _ ↦ rfl⟩)
    rw [P.pair_lagrangianSecondDeriv_formula lam μ γ νx hf hIneq hEq hpen2 dx 0] at hq
    simpa using hq
  tfae_have 1 → 4 := fun hsonc γ νx νy _ ⟨dx, dy⟩ hd ↦ by
    rw [P.nlpCriticalCone_spCpNLP_eq hpen lam νx νy] at hd
    rw [P.lagrangianSecondDeriv_spCpNLP_eq_spRefNLP lam μ γ νx νy hf hIneq hEq hpen2,
      P.pair_lagrangianSecondDeriv_formula lam μ γ νx hf hIneq hEq hpen2 dx dy,
      hcross_zero γ hd.1 hd.2]
    linarith [hsonc dx hd.1, hpen_nn dy]
  tfae_have 4 → 5 := fun hall ↦ ⟨γ₁, νx₁, νy₁, hkkt_cp₀, hall γ₁ νx₁ νy₁ hkkt_cp₀⟩
  tfae_have 5 → 1 := by
    rintro ⟨γ, νx, νy, _, hsonc⟩ dx hdx
    have hq := hsonc (dx, 0) (by rw [P.nlpCriticalCone_spCpNLP_eq hpen]; exact ⟨hdx, fun _ _ ↦ rfl⟩)
    rw [P.lagrangianSecondDeriv_spCpNLP_eq_spRefNLP lam μ γ νx νy hf hIneq hEq hpen2,
      P.pair_lagrangianSecondDeriv_formula lam μ γ νx hf hIneq hEq hpen2 dx 0] at hq
    simpa using hq
  tfae_finish

/-- **Equivalence of SP-SOSC and standard SOSC for `(SPOref)` and `(SPOcp)`** under positive
second derivatives `0 < deriv (deriv (pen k)) (s k)` for `k ∈ zeroIndices xStar` (in particular
whenever the diagonal Hessian $\nabla_{yy}^2 p^\rho(y^*)$ is positive definite). -/
theorem sp_sosc_equivalence_tfae (P : SparseProgram n m p)
    {ρ : ℝ} {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ}
    (hpen : IsSparsePenaltyFamily ρ pen s) (hpen2 : ∀ k, ContDiff ℝ 2 (pen k))
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {μ : Fin p → ℝ}
    (hS : P.IsSPSStationaryWith xStar lam μ)
    (hf : ContDiffAt ℝ 2 P.obj xStar) (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) xStar)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) xStar)
    (hpd : ∀ k ∈ zeroIndices xStar, 0 < deriv (deriv (pen k)) (s k)) :
    List.TFAE
      [ P.HasSPSOSC xStar lam μ,
        ∀ γ νx, (P.spRefNLP pen).IsKKTPoint (xStar, canonicalY s xStar)
          (Sum.elim (-μ) γ) (Sum.elim lam νx) →
          nlpHasSOSCAt (P.spRefNLP pen) (xStar, canonicalY s xStar)
            (Sum.elim (-μ) γ) (Sum.elim lam νx),
        ∃ γ νx, (P.spRefNLP pen).IsKKTPoint (xStar, canonicalY s xStar)
          (Sum.elim (-μ) γ) (Sum.elim lam νx) ∧
          nlpHasSOSCAt (P.spRefNLP pen) (xStar, canonicalY s xStar)
            (Sum.elim (-μ) γ) (Sum.elim lam νx),
        ∀ γ νx νy, (P.spCpNLP pen).IsKKTPoint (xStar, canonicalY s xStar)
          (Sum.elim (-μ) γ) (Sum.elim lam (Sum.elim νx νy)) →
          nlpHasSOSCAt (P.spCpNLP pen) (xStar, canonicalY s xStar)
            (Sum.elim (-μ) γ) (Sum.elim lam (Sum.elim νx νy)),
        ∃ γ νx νy, (P.spCpNLP pen).IsKKTPoint (xStar, canonicalY s xStar)
          (Sum.elim (-μ) γ) (Sum.elim lam (Sum.elim νx νy)) ∧
          nlpHasSOSCAt (P.spCpNLP pen) (xStar, canonicalY s xStar)
            (Sum.elim (-μ) γ) (Sum.elim lam (Sum.elim νx νy)) ] := by
  let yStar := canonicalY s xStar
  have hdiff_pen : ∀ k, Differentiable ℝ (pen k) := fun k ↦ (hpen2 k).differentiable (by decide)
  have hf1 := hf.differentiableAt (by norm_num)
  obtain ⟨γ₀, νx₀, hkkt_ref₀⟩ :=
    (P.isSPSStationaryWith_iff_exists_spRefNLP_isKKTPoint hpen hdiff_pen lam μ hf1).1 hS
  obtain ⟨γ₁, νx₁, νy₁, hkkt_cp₀⟩ :=
    (P.exists_spRefNLP_isKKTPoint_iff_exists_spCpNLP_isKKTPoint hpen hdiff_pen lam μ hf1).1
      ⟨γ₀, νx₀, hkkt_ref₀⟩
  have hpos_core : P.HasSPSOSC xStar lam μ → ∀ (dx dy : EuclideanSpace ℝ (Fin n)),
      dx ∈ P.spCriticalCone xStar lam → (∀ k : Fin n, xStar k ≠ 0 → dy k = 0) → (dx, dy) ≠ 0 →
      0 < P.spLagrangianSecondDeriv xStar lam μ dx dx +
        ∑ k : Fin n, deriv (deriv (pen k)) (yStar k) * (dy k) ^ 2 := by
    intro hsosc dx dy hdx hdy0 hne
    have hpen_nn : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ deriv (deriv (pen k)) (yStar k) * (dy k) ^ 2 := fun k _ ↦
      mul_nonneg ((hpen k).second_deriv_nonneg (hpen2 k) (yStar k)) (sq_nonneg _)
    by_cases hdx0 : dx = 0
    · subst hdx0
      have hdy_ne : dy ≠ 0 := fun h0 ↦ hne (Prod.ext rfl h0)
      obtain ⟨k₀, hk₀⟩ : ∃ k : Fin n, dy k ≠ 0 := by
        by_contra hall; push Not at hall; exact hdy_ne (by ext k; exact hall k)
      have hxk₀ : xStar k₀ = 0 := by_contra fun hxk ↦ hk₀ (hdy0 k₀ hxk)
      have hterm_pos : 0 < deriv (deriv (pen k₀)) (yStar k₀) * (dy k₀) ^ 2 := by
        rw [canonicalY_apply_of_eq_zero s hxk₀]; exact mul_pos (hpd k₀ hxk₀) (sq_pos_of_ne_zero hk₀)
      simpa using lt_of_lt_of_le hterm_pos (Finset.single_le_sum hpen_nn (Finset.mem_univ k₀))
    · linarith [hsosc dx hdx hdx0, Finset.sum_nonneg hpen_nn]
  have hcross_zero : ∀ {dx dy : EuclideanSpace ℝ (Fin n)} (γ : Fin n → ℝ),
      dx ∈ P.spCriticalCone xStar lam → (∀ k, xStar k ≠ 0 → dy k = 0) →
      ∑ k : Fin n, γ k * dx k * dy k = 0 := fun γ hdx hdy ↦
    Finset.sum_eq_zero fun k _ ↦ by
      by_cases hxk : xStar k = 0 <;> [rw [hdx.2.2.2 k hxk]; rw [hdy k hxk]] <;> ring
  tfae_have 1 → 2 := fun hsosc γ νx _ ⟨dx, dy⟩ hd hne ↦ by
    rw [P.nlpCriticalCone_spRefNLP_eq hpen lam νx] at hd
    rw [P.pair_lagrangianSecondDeriv_formula lam μ γ νx hf hIneq hEq hpen2 dx dy,
      hcross_zero γ hd.1 hd.2]
    linarith [hpos_core hsosc dx dy hd.1 hd.2 hne]
  tfae_have 2 → 3 := fun hall ↦ ⟨γ₀, νx₀, hkkt_ref₀, hall γ₀ νx₀ hkkt_ref₀⟩
  tfae_have 3 → 1 := by
    rintro ⟨γ, νx, _, hsosc⟩ dx hdx hdx_ne
    have hq := hsosc (dx, 0)
      (by rw [P.nlpCriticalCone_spRefNLP_eq hpen]; exact ⟨hdx, fun _ _ ↦ rfl⟩)
      (fun h0 ↦ hdx_ne (congr_arg Prod.fst h0))
    rw [P.pair_lagrangianSecondDeriv_formula lam μ γ νx hf hIneq hEq hpen2 dx 0] at hq
    simpa using hq
  tfae_have 1 → 4 := fun hsosc γ νx νy _ ⟨dx, dy⟩ hd hne ↦ by
    rw [P.nlpCriticalCone_spCpNLP_eq hpen lam νx νy] at hd
    rw [P.lagrangianSecondDeriv_spCpNLP_eq_spRefNLP lam μ γ νx νy hf hIneq hEq hpen2,
      P.pair_lagrangianSecondDeriv_formula lam μ γ νx hf hIneq hEq hpen2 dx dy,
      hcross_zero γ hd.1 hd.2]
    linarith [hpos_core hsosc dx dy hd.1 hd.2 hne]
  tfae_have 4 → 5 := fun hall ↦ ⟨γ₁, νx₁, νy₁, hkkt_cp₀, hall γ₁ νx₁ νy₁ hkkt_cp₀⟩
  tfae_have 5 → 1 := by
    rintro ⟨γ, νx, νy, _, hsosc⟩ dx hdx hdx_ne
    have hq := hsosc (dx, 0)
      (by rw [P.nlpCriticalCone_spCpNLP_eq hpen]; exact ⟨hdx, fun _ _ ↦ rfl⟩)
      (fun h0 ↦ hdx_ne (congr_arg Prod.fst h0))
    rw [P.lagrangianSecondDeriv_spCpNLP_eq_spRefNLP lam μ γ νx νy hf hIneq hEq hpen2,
      P.pair_lagrangianSecondDeriv_formula lam μ γ νx hf hIneq hEq hpen2 dx 0] at hq
    simpa using hq
  tfae_finish

/-- **Strict local optimality for `(SPO)` under SP-SOSC and strict complementarity**: for `0 < ρ`,
if `xStar` is S-stationary with multipliers `(lam, μ)`, `0 < lam i` on `P.activeIneq xStar`, and
`P.HasSPSOSC xStar lam μ` holds, then `xStar` is a strict local minimizer of `spoObj P.obj ρ` on
`P.feasibleSet`. -/
theorem isStrictLocalMinOn_spo_of_hasSPSOSC (P : SparseProgram n m p)
    {xStar : EuclideanSpace ℝ (Fin n)} {lam : Fin m → ℝ} {μ : Fin p → ℝ} {ρ : ℝ}
    (hρ : 0 < ρ) (hS : P.IsSPSStationaryWith xStar lam μ)
    (hstrict : ∀ i ∈ P.activeIneq xStar, 0 < lam i)
    (hf : ContDiffAt ℝ 2 P.obj xStar) (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) xStar)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) xStar) (hsosc : P.HasSPSOSC xStar lam μ) :
    Optimization.IsStrictLocalMinOn (spoObj P.obj ρ) P.feasibleSet xStar := by
  classical
  obtain ⟨_, γ, hkkt⟩ :=
    (P.isSPSStationaryWith_iff_exists_tightenedNLP_isKKTPoint xStar lam μ).1 hS
  have hEq_t : ∀ u, ContDiffAt ℝ 2 ((P.tightenedNLP xStar).eqCon u) xStar := by
    rintro (j | k)
    · exact hEq j
    · exact (EuclideanSpace.proj (𝕜 := ℝ) k.1).contDiff.contDiffAt
  have hsosc_t : nlpHasSOSCAt (P.tightenedNLP xStar) xStar (Sum.elim (-μ) γ) lam := by
    rw [nlpHasSOSCAt_iff, P.nlpCriticalCone_tightenedNLP,
      P.lagrangianSecondDeriv_tightenedNLP_eq lam μ γ hf hIneq hEq]
    exact hsosc
  have hstrict_t : (P.tightenedNLP xStar).HasStrictComplementarity xStar lam :=
    ((P.tightenedNLP xStar).hasStrictComplementarity_iff xStar lam).2 fun i hi ↦
      hstrict i (by simpa using hi)
  have hmin_t := (P.tightenedNLP xStar).isStrictLocalMinOn_of_ssosc hf hEq_t
    (fun i ↦ (hIneq i).neg) hkkt hstrict_t (hasSSOSC_of_nlpHasSOSCAt hsosc_t)
  have hpos_nhds : ∀ᶠ x in 𝓝 xStar, ∀ k : Fin n, xStar k ≠ 0 → 0 < x k :=
    Filter.eventually_all.2 fun k ↦ if hk : xStar k = 0 then
      Eventually.of_forall fun _ hne ↦ absurd hk hne else
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.continuousAt.eventually
        (Ioi_mem_nhds (lt_of_le_of_ne (hS.1.coord_nonneg k) (Ne.symm hk)))).mono fun _ h _ ↦ h
  have hstrict_pen : ∀ᶠ x in 𝓝 xStar, P.obj xStar - ρ < P.obj x :=
    hf.continuousAt.eventually (Ioi_mem_nhds (sub_lt_self (P.obj xStar) hρ))
  refine ⟨hS.1, ?_⟩
  filter_upwards [hmin_t.2, hpos_nhds, hstrict_pen] with x hx_t hpos hpen hx_feas hx_ne
  by_cases hsupp : ∀ k : Fin n, xStar k = 0 → x k = 0
  · have hxt : x ∈ (P.tightenedNLP xStar).feasibleSet := by
      rw [Optimization.NonlinearProgram.mem_feasibleSet_iff, P.isFeasible_tightenedNLP_iff]
      exact ⟨hx_feas.2.1, hsupp, hx_feas.1⟩
    have hl0 : EuclideanSpace.l0Norm x = EuclideanSpace.l0Norm xStar := by
      rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]; congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hxk hk0 ↦ hxk (hsupp k hk0), fun hk0 ↦ (hpos k hk0).ne'⟩
    have hlt := hx_t hxt hx_ne
    simp only [spoObj_apply, tightenedNLP_obj, hl0] at hlt ⊢; linarith
  · push Not at hsupp
    obtain ⟨k₀, hk₀_z, hk₀_nz⟩ := hsupp
    have hcard_lt : EuclideanSpace.l0Norm xStar < EuclideanSpace.l0Norm x := by
      rw [EuclideanSpace.l0Norm_def, EuclideanSpace.l0Norm_def]
      refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hsub ↦ ?_⟩
      · rw [Finset.mem_filter] at hk ⊢
        exact ⟨Finset.mem_univ k, (hpos k hk.2).ne'⟩
      · have hmem : k₀ ∈ Finset.univ.filter (fun k : Fin n ↦ x k ≠ 0) :=
          Finset.mem_filter.2 ⟨Finset.mem_univ k₀, hk₀_nz⟩
        exact (Finset.mem_filter.1 (hsub hmem)).2 hk₀_z
    have hge1 : (EuclideanSpace.l0Norm xStar : ℝ) + 1 ≤ (EuclideanSpace.l0Norm x : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hcard_lt
    simp only [spoObj_apply]
    nlinarith

end SecondOrder

end SparseProgram

/-! ### 6. Discrepancy and Sharpness Witnesses for `\label{Thm:SecOrdEquiv}` -/

section Erratum1Witnesses

/-- **Disproof of the literal $\nabla p^\rho(y^*)$ positive-definiteness phrasing**:
for every positive dimension `[NeZero n]`, any differentiable sparse penalty family `(pen, s)`,
and any point `xStar`, the diagonal matrix formed by the first derivatives
`deriv (pen k) (canonicalY s xStar k)` is never positive definite (every entry is `0` when
`xStar k = 0` and strictly negative when `xStar k ≠ 0`). -/
theorem not_posDef_diagonal_deriv_canonicalY {n : ℕ} [NeZero n] {ρ : ℝ}
    {pen : Fin n → ℝ → ℝ} {s : Fin n → ℝ} (hpen : IsSparsePenaltyFamily ρ pen s)
    (hdiff : ∀ k, Differentiable ℝ (pen k)) (xStar : EuclideanSpace ℝ (Fin n)) :
    ¬ (Matrix.diagonal (fun k ↦ deriv (pen k) (canonicalY s xStar k))).PosDef := by
  intro hpd
  let e₀ : Fin n → ℝ := Pi.single 0 1
  have he₀ : e₀ ≠ 0 := fun h0 ↦ by simpa [e₀] using congr_fun h0 0
  have hpos := hpd.dotProduct_mulVec_pos he₀
  have hcalc : star e₀ ⬝ᵥ Matrix.diagonal (fun k ↦ deriv (pen k) (canonicalY s xStar k)) *ᵥ e₀ =
      deriv (pen 0) (canonicalY s xStar 0) := by
    simp [e₀]
  rw [hcalc] at hpos
  by_cases h0 : xStar 0 = 0
  · rw [canonicalY_apply_of_eq_zero s h0,
      ((hpen 0).deriv_eq_zero_iff (hdiff 0) (s 0)).2 rfl] at hpos
    exact lt_irrefl 0 hpos
  · rw [canonicalY_apply_of_ne_zero s h0] at hpos
    exact (lt_trans hpos ((hpen 0).deriv_zero_neg (hdiff 0))).false

/-- Quartic univariate penalty component $p(y) = (y - 1)^4$: smooth ($C^\infty$) and satisfying
`(P.1)--(P.2)` at $\rho = 1, s = 1$, yet degenerate at its minimum with $p''(1) = 0$. -/
def quarticPenalty (y : ℝ) : ℝ := (y - 1) ^ 4

lemma quarticPenalty_def : quarticPenalty = fun y ↦ (y - 1) ^ 4 := rfl
@[simp, grind =] lemma quarticPenalty_apply (y : ℝ) : quarticPenalty y = (y - 1) ^ 4 := rfl

/-- First derivative of `quarticPenalty`. -/
theorem hasDerivAt_quarticPenalty (y : ℝ) :
    HasDerivAt quarticPenalty (4 * (y - 1) ^ 3) y :=
  (((hasDerivAt_id' y).sub_const 1).fun_pow 4).congr_deriv (by ring)

@[simp, grind =] theorem deriv_quarticPenalty (y : ℝ) :
    deriv quarticPenalty y = 4 * (y - 1) ^ 3 := (hasDerivAt_quarticPenalty y).deriv

/-- `quarticPenalty` is $C^\infty$ on $\mathbb{R}$. -/
theorem contDiff_quarticPenalty : ContDiff ℝ ⊤ quarticPenalty := by
  rw [quarticPenalty_def]; fun_prop

@[simp, grind =] theorem second_deriv_quarticPenalty (y : ℝ) :
    deriv (deriv quarticPenalty) y = 12 * (y - 1) ^ 2 := by
  rw [show deriv quarticPenalty = fun t ↦ 4 * (t - 1) ^ 3 from funext deriv_quarticPenalty]
  have h : HasDerivAt (fun t : ℝ ↦ 4 * (t - 1) ^ 3) (12 * (y - 1) ^ 2) y := by
    convert (((hasDerivAt_id' y).sub_const 1).fun_pow 3).const_mul 4 using 1; ring
  exact h.deriv

/-- `quarticPenalty` satisfies `(P.1)--(P.2)` at $\rho = 1, s = 1$. -/
theorem isSparsePenaltyComponent_quarticPenalty :
    IsSparsePenaltyComponent 1 quarticPenalty 1 := by
  have hdiff : Differentiable ℝ quarticPenalty :=
    fun y ↦ (hasDerivAt_quarticPenalty y).differentiableAt
  have hmono : Monotone (deriv quarticPenalty) := fun a b hab ↦ by
    rw [deriv_quarticPenalty, deriv_quarticPenalty]
    have hd : 4 * (b - 1) ^ 3 - 4 * (a - 1) ^ 3 =
        4 * (b - a) * (((b - 1) + (a - 1) / 2) ^ 2 + (3 / 4 : ℝ) * (a - 1) ^ 2) := by ring
    have hnn : 0 ≤ 4 * (b - a) *
        (((b - 1) + (a - 1) / 2) ^ 2 + (3 / 4 : ℝ) * (a - 1) ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hab))
        (add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _)))
    linarith
  refine ⟨hmono.convexOn_univ_of_deriv hdiff, zero_lt_one, fun t ht ↦ ?_,
    by norm_num [quarticPenalty]⟩
  simp only [quarticPenalty_apply, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow]
  rw [show (t - 1) ^ 4 = ((t - 1) ^ 2) ^ 2 by ring]
  exact sq_pos_of_ne_zero (pow_ne_zero 2 (sub_ne_zero.mpr ht))

/-- **Sharpness witness for the repaired Hessian hypothesis in `sp_sosc_equivalence_tfae`**:
using `quarticPenalty` (`ρ = 1, s = 1`, `C^∞`) on `P : SparseProgram 1 0 0` with objective
`(x 0 - 1)^2`, `xStar = 0` satisfies `IsSPSStationaryWith` and `HasSPSOSC`, KKT points exist
at `(0, canonicalY (fun _ ↦ 1) 0)` for both `(SPOref)` and `(SPOcp)`, yet because
`deriv (deriv quarticPenalty) 1 = 0`, SOSC fails at every KKT multiplier tuple for both
`spRefNLP` and `spCpNLP`. -/
theorem exists_hasSPSOSC_not_nlpHasSOSC_of_second_deriv_eq_zero :
    ∃ (P : SparseProgram 1 0 0) (xStar : EuclideanSpace ℝ (Fin 1)),
      P.IsSPSStationaryWith xStar Fin.elim0 Fin.elim0 ∧
      P.HasSPSOSC xStar Fin.elim0 Fin.elim0 ∧
      IsSparsePenaltyFamily (n := 1) 1 (fun _ ↦ quarticPenalty) (fun _ ↦ 1) ∧
      ContDiff ℝ 2 quarticPenalty ∧
      deriv (deriv quarticPenalty) (canonicalY (fun _ ↦ (1 : ℝ)) xStar 0) = 0 ∧
      (∃ γ νx, (P.spRefNLP (fun _ ↦ quarticPenalty)).IsKKTPoint
        (xStar, canonicalY (fun _ ↦ 1) xStar) (Sum.elim (-Fin.elim0) γ)
        (Sum.elim Fin.elim0 νx)) ∧
      (∀ γ νx, (P.spRefNLP (fun _ ↦ quarticPenalty)).IsKKTPoint
        (xStar, canonicalY (fun _ ↦ 1) xStar) (Sum.elim (-Fin.elim0) γ)
        (Sum.elim Fin.elim0 νx) →
        ¬ nlpHasSOSCAt (P.spRefNLP (fun _ ↦ quarticPenalty))
          (xStar, canonicalY (fun _ ↦ 1) xStar) (Sum.elim (-Fin.elim0) γ)
          (Sum.elim Fin.elim0 νx)) ∧
      (∃ γ νx νy, (P.spCpNLP (fun _ ↦ quarticPenalty)).IsKKTPoint
        (xStar, canonicalY (fun _ ↦ 1) xStar) (Sum.elim (-Fin.elim0) γ)
        (Sum.elim Fin.elim0 (Sum.elim νx νy))) ∧
      (∀ γ νx νy, (P.spCpNLP (fun _ ↦ quarticPenalty)).IsKKTPoint
        (xStar, canonicalY (fun _ ↦ 1) xStar) (Sum.elim (-Fin.elim0) γ)
        (Sum.elim Fin.elim0 (Sum.elim νx νy)) →
        ¬ nlpHasSOSCAt (P.spCpNLP (fun _ ↦ quarticPenalty))
          (xStar, canonicalY (fun _ ↦ 1) xStar) (Sum.elim (-Fin.elim0) γ)
          (Sum.elim Fin.elim0 (Sum.elim νx νy))) := by
  let P : SparseProgram 1 0 0 := ⟨fun x ↦ (x 0 - 1) ^ 2, Fin.elim0, Fin.elim0⟩
  let xStar : EuclideanSpace ℝ (Fin 1) := 0
  let pen : Fin 1 → ℝ → ℝ := fun _ ↦ quarticPenalty
  let s : Fin 1 → ℝ := fun _ ↦ 1
  have hpen : IsSparsePenaltyFamily (n := 1) 1 pen s :=
    fun _ ↦ isSparsePenaltyComponent_quarticPenalty
  have hpen2 : ∀ k : Fin 1, ContDiff ℝ 2 (pen k) :=
    fun _ ↦ contDiff_quarticPenalty.of_le le_top
  have hdiff_pen : ∀ k : Fin 1, Differentiable ℝ (pen k) :=
    fun k ↦ (hpen2 k).differentiable (by decide)
  have hf2 : ContDiffAt ℝ 2 P.obj xStar := by
    change ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 1) ^ 2) xStar
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.sub
      contDiff_const).pow 2).contDiffAt
  have hS : P.IsSPSStationaryWith xStar Fin.elim0 Fin.elim0 := by
    refine ⟨⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, fun k ↦ by simp [xStar]⟩,
      fun k hxk ↦ ?_, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    exfalso; apply hxk; fin_cases k; rfl
  have hsosc : P.HasSPSOSC xStar Fin.elim0 Fin.elim0 := fun d hd hd0 ↦ by
    exfalso; apply hd0; ext k; fin_cases k
    exact hd.2.2.2 0 (by simp [xStar])
  have hkkt_ref : ∃ γ νx, (P.spRefNLP pen).IsKKTPoint (xStar, canonicalY s xStar)
      (Sum.elim (-Fin.elim0) γ) (Sum.elim Fin.elim0 νx) :=
    (P.isSPSStationaryWith_iff_exists_spRefNLP_isKKTPoint hpen hdiff_pen Fin.elim0 Fin.elim0
      (hf2.differentiableAt (by norm_num))).1 hS
  have hkkt_cp : ∃ γ νx νy, (P.spCpNLP pen).IsKKTPoint (xStar, canonicalY s xStar)
      (Sum.elim (-Fin.elim0) γ) (Sum.elim Fin.elim0 (Sum.elim νx νy)) :=
    (P.exists_spRefNLP_isKKTPoint_iff_exists_spCpNLP_isKKTPoint hpen hdiff_pen Fin.elim0
      Fin.elim0 (hf2.differentiableAt (by norm_num))).1 hkkt_ref
  let dy : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have hdy_ne : ((0 : EuclideanSpace ℝ (Fin 1)), dy) ≠ 0 := by
    intro h0
    have h1 := congr_arg (fun z : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ z.2 0) h0
    simp [dy] at h1
  have h0_cone : (0 : EuclideanSpace ℝ (Fin 1)) ∈ P.spCriticalCone xStar Fin.elim0 :=
    ⟨fun j ↦ Fin.elim0 j, fun i _ _ ↦ Fin.elim0 i, fun i _ _ ↦ Fin.elim0 i, fun _ _ ↦ rfl⟩
  have hdy_z : ∀ k : Fin 1, xStar k ≠ 0 → dy k = 0 := fun k hk ↦ by
    fin_cases k; exact absurd rfl hk
  have hy0 : canonicalY (fun _ ↦ (1 : ℝ)) xStar 0 = 1 :=
    canonicalY_apply_of_eq_zero _ (show xStar 0 = 0 from rfl)
  refine ⟨P, xStar, hS, hsosc, hpen, contDiff_quarticPenalty.of_le le_top,
    by rw [second_deriv_quarticPenalty, hy0]; ring,
    hkkt_ref, fun γ νx _ hsosc_ref ↦ ?_, hkkt_cp, fun γ νx νy _ hsosc_cp ↦ ?_⟩
  · have hmem : ((0 : EuclideanSpace ℝ (Fin 1)), dy) ∈
        nlpCriticalCone (P.spRefNLP pen) (xStar, canonicalY s xStar) (Sum.elim Fin.elim0 νx) := by
      rw [P.nlpCriticalCone_spRefNLP_eq hpen Fin.elim0 νx]; exact ⟨h0_cone, hdy_z⟩
    have hpos := hsosc_ref (0, dy) hmem hdy_ne
    rw [P.pair_lagrangianSecondDeriv_formula Fin.elim0 Fin.elim0 γ νx hf2
      (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) hpen2 0 dy] at hpos
    simp only [pen] at hpos
    change 0 < _ + (∑ k : Fin 1, deriv (deriv quarticPenalty)
      (canonicalY (fun _ ↦ (1 : ℝ)) xStar k) * (dy k) ^ 2) - _ at hpos
    rw [Fin.sum_univ_one, second_deriv_quarticPenalty, hy0] at hpos
    simp [xStar] at hpos
  · have hmem : ((0 : EuclideanSpace ℝ (Fin 1)), dy) ∈
        nlpCriticalCone (P.spCpNLP pen) (xStar, canonicalY s xStar)
          (Sum.elim Fin.elim0 (Sum.elim νx νy)) := by
      rw [P.nlpCriticalCone_spCpNLP_eq hpen Fin.elim0 νx νy]; exact ⟨h0_cone, hdy_z⟩
    have hpos := hsosc_cp (0, dy) hmem hdy_ne
    rw [P.lagrangianSecondDeriv_spCpNLP_eq_spRefNLP Fin.elim0 Fin.elim0 γ νx νy hf2
        (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) hpen2,
      P.pair_lagrangianSecondDeriv_formula Fin.elim0 Fin.elim0 γ νx hf2
        (fun i ↦ Fin.elim0 i) (fun j ↦ Fin.elim0 j) hpen2 0 dy] at hpos
    simp only [pen] at hpos
    change 0 < _ + (∑ k : Fin 1, deriv (deriv quarticPenalty)
      (canonicalY (fun _ ↦ (1 : ℝ)) xStar k) * (dy k) ^ 2) - _ at hpos
    rw [Fin.sum_univ_one, second_deriv_quarticPenalty, hy0] at hpos
    simp [xStar] at hpos

end Erratum1Witnesses

end Papers.arxiv_2312_15706
