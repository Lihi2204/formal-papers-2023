module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiao Wangni, "Deep Nonparametric
   Convexified Filtering for Computational Photography, Image Synthesis and Adversarial
   Defense", arXiv:2309.06724 (v1), https://arxiv.org/abs/2309.06724v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.NullspaceStrongConvexity
public import PaperLib.Optimization.FirstOrder.SubspaceFactored
public import PaperLib.Optimization.FirstOrder.SubspaceQuasiNewton
public import PaperLib.Optimization.SelfConcordant.Defs
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Strong

/-!
# Nullspace Strong Convexity and Quasi-Newton Optimization (arXiv:2309.06724, Section 5)

Formalization of Section 5 ("Optimization perspectives") of Jianqiao Wangni, *Deep Nonparametric
Convexified Filtering for Computational Photography, Image Synthesis and Adversarial Defense*
(`arXiv:2309.06724v1`) under standard Lean axioms:

1. **Constant Nullspace Strong Convexity (CNSC)**:
   - Euclidean Hessian matrix representation `Optimization.hessianMat` (built on
     `TauCeti.hessianMatrix`), with projection invariance along subspace-factored objectives.
   - Literal text predicate `IsLiteralPaperCnsc` together with unsatisfiability proofs
     `literal_paper_cnsc_unsatisfiable` and `not_isLiteralPaperCnsc_of_ne_bot` for `m > 0`.
   - Repaired coordinate-free predicate `IsPaperCnsc` and Euclidean matrix predicate
     `IsPaperCnscFin`, equivalence with `Optimization.IsCnsc` (`isPaperCnsc_iff_isCnsc`,
     `isPaperCnscFin_iff_isCnsc`), reduction to full-space strong convexity on `Φ = ⊤`
     (`isPaperCnsc_top_iff`, `isPaperCnscFin_top_iff`), `TauCeti.IsPolyakLojasiewicz`, and
     `(1 - m / L)^k` linear convergence of gradient descent (`paper_cnsc_pl_and_gd_rate`,
     `paper_cnsc_existsUnique_minimizer_and_gd_rate`, `paper_cnsc_pl_and_gd_rate_fin`).
2. **Last-Layer Gradient Containment**:
   - Counterexample `lastLayerLoss_gradient_not_in_span_of_lambda_ne_zero` and repaired theorems
     `lastLayerProjectedLoss_subspaceFactored_and_gradient_mem` and
     `lastLayerLoss_subspaceFactored_and_gradient_mem`.
3. **Subspace Gradient and Hessian Invariance (Lemma 2)**:
   - Coordinate-free `paper_lemma2_subspace_grad_and_hessian` and Euclidean matrix
     `paper_lemma2_subspace_grad_and_hessian_fin`.
4. **Quasi-Newton Subproblem and Armijo Backtracking (`Optimization.SatisfiesArmijo`)**:
   - Counterexample `quasiNewtonDir_is_descent_not_ascent`, subproblem well-posedness and strict
     descent (`paper_quasiNewton_subproblem_descent`), geometric Armijo termination
     (`paper_armijo_geometric_termination`), and smooth stepsize bound
     (`paper_armijo_smooth_step_bound`).
5. **Closed-Loop BFGS Subspace Invariance and $\mathbb{R}^4$ Witnesses**:
   - Curvature necessity witness `bfgsUpdate_not_posDef_without_curvature`.
   - Open- and closed-loop BFGS invariance theorems `paper_bfgs_subspace_invariance`,
     `paper_cnsc_bfgs_subspace_invariance`, `paper_cnsc_quasiNewton_bfgs_step`, and
     `paper_cnsc_bfgs_closed_loop` (automatically deriving strict secant curvature
     `0 < o_t ⬝ᵥ s_t` from CNSC strong convexity along `Φ` and Armijo descent).
    - Companion rank-2 non-quadratic separation witness `paper_fin4_rank2_cnsc_witness` and
      closed-loop infinite-horizon BFGS trajectory witness `paper_cnsc_bfgs_trajectory_witness`
      are formalized in [NullspaceWitnesses.lean](NullspaceWitnesses.lean).

## Formalization Notes

See [README.md#formalization-notes](../../README.md#formalization-notes) for the three literal
statement discrepancies in Section 5 of
`iccv.tex` (`arXiv:2309.06724v1`) and their Lean counterexamples and repairs.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2309_06724

/-! ### 1. Euclidean Hessian Matrix and Constant Nullspace Strong Convexity -/

section ProjectionInvariance

private lemma differentiable_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf2 : ContDiff ℝ 2 f) :
    Differentiable ℝ (gradient f) :=
  ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.comp
    (hf2.fderiv_right (m := 1) le_rfl)).differentiable one_ne_zero

/-- For a `C²` subspace-factored objective `f` along `Φ`, `TauCeti.hessianOperator` is
invariant under orthogonal projection onto `Φ`:
`TauCeti.hessianOperator f (Φ.starProjection y) = TauCeti.hessianOperator f y`. -/
theorem hessianOp_starProjection_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] (hf2 : ContDiff ℝ 2 f)
    (hf : Optimization.IsSubspaceFactored f Φ) (y : E) :
    TauCeti.hessianOperator f (Φ.starProjection y) = TauCeti.hessianOperator f y := by
  set z : E := Φ.starProjection y
  set u : E := y - z
  have hu : u ∈ Φᗮ := Φ.sub_starProjection_mem_orthogonal y
  have hdiff : Differentiable ℝ f := hf2.differentiable (by norm_num)
  have hg_diff : Differentiable ℝ (gradient f) := differentiable_gradient hf2
  have hshift : (fun x : E ↦ gradient f (x + u)) = gradient f :=
    funext fun x ↦ hf.gradient_add_of_mem_orthogonal hdiff hu x
  have hadd : HasFDerivAt (fun x : E ↦ x + u) (ContinuousLinearMap.id ℝ E) z :=
    (hasFDerivAt_id z).add_const u
  have hzu : z + u = y := add_sub_cancel z y
  have hcomp := (hg_diff (z + u)).hasFDerivAt.comp z hadd
  change HasFDerivAt (fun x : E ↦ gradient f (x + u))
    ((fderiv ℝ (gradient f) (z + u)).comp (ContinuousLinearMap.id ℝ E)) z at hcomp
  rw [hzu, ContinuousLinearMap.comp_id, hshift] at hcomp
  rw [← TauCeti.fderiv_gradient, ← TauCeti.fderiv_gradient]
  exact hcomp.fderiv

/-- For a `C²` subspace-factored objective `f` along `Φ` on `EuclideanSpace ℝ ι`, the Hessian
matrix `Optimization.hessianMat` at `Φ.starProjection y` coincides with the Hessian matrix at `y`.
-/
theorem hessianMat_starProjection_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {Φ : Submodule ℝ (EuclideanSpace ℝ ι)}
    (hf2 : ContDiff ℝ 2 f) (hf : Optimization.IsSubspaceFactored f Φ)
    (y : EuclideanSpace ℝ ι) :
    Optimization.hessianMat f (Φ.starProjection y) = Optimization.hessianMat f y := by
  ext i j
  rw [Optimization.hessianMat_apply, Optimization.hessianMat_apply,
    ← TauCeti.inner_hessianOperator_left, ← TauCeti.inner_hessianOperator_left,
    hessianOp_starProjection_eq hf2 hf y]

end ProjectionInvariance

section CNSCDefinitions

/-- Literal formalization of the compiled Definition 1 condition on `EuclideanSpace ℝ (Fin K)`,
requiring both `m * ‖v‖ ^ 2 ≤ vᵀ H(y) v` and `H(y)ᵀ v = 0` for all `v ∈ Φ`. -/
def IsLiteralPaperCnsc {K : ℕ} (f : EuclideanSpace ℝ (Fin K) → ℝ)
    (Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K))) (m : ℝ) : Prop :=
  0 ≤ m ∧ ContDiff ℝ 2 f ∧
    (∃ f' : Φ → ℝ, ∀ y : EuclideanSpace ℝ (Fin K), f y = f' (Φ.orthogonalProjectionOnto y)) ∧
    ∀ y : EuclideanSpace ℝ (Fin K), ∀ v ∈ Φ,
      m * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Optimization.hessianMat f y *ᵥ v.ofLp) ∧
      (Optimization.hessianMat f y)ᵀ *ᵥ v.ofLp = 0

/-- Definitional unfolding of `IsLiteralPaperCnsc`. -/
theorem isLiteralPaperCnsc_def {K : ℕ} (f : EuclideanSpace ℝ (Fin K) → ℝ)
    (Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K))) (m : ℝ) :
    IsLiteralPaperCnsc f Φ m =
      (0 ≤ m ∧ ContDiff ℝ 2 f ∧
        (∃ f' : Φ → ℝ, ∀ y : EuclideanSpace ℝ (Fin K), f y = f' (Φ.orthogonalProjectionOnto y)) ∧
        ∀ y : EuclideanSpace ℝ (Fin K), ∀ v ∈ Φ,
          m * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Optimization.hessianMat f y *ᵥ v.ofLp) ∧
          (Optimization.hessianMat f y)ᵀ *ᵥ v.ofLp = 0) :=
  rfl

/-- Characterization of `IsLiteralPaperCnsc`. -/
@[simp, grind =]
theorem isLiteralPaperCnsc_iff {K : ℕ} (f : EuclideanSpace ℝ (Fin K) → ℝ)
    (Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K))) (m : ℝ) :
    IsLiteralPaperCnsc f Φ m ↔
      0 ≤ m ∧ ContDiff ℝ 2 f ∧
        (∃ f' : Φ → ℝ, ∀ y : EuclideanSpace ℝ (Fin K), f y = f' (Φ.orthogonalProjectionOnto y)) ∧
        ∀ y : EuclideanSpace ℝ (Fin K), ∀ v ∈ Φ,
          m * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Optimization.hessianMat f y *ᵥ v.ofLp) ∧
          (Optimization.hessianMat f y)ᵀ *ᵥ v.ofLp = 0 :=
  Iff.rfl

private lemma not_simultaneous_curv_and_null_on_subspace {ι : Type*} [Fintype ι]
    {Φ : Submodule ℝ (EuclideanSpace ℝ ι)} {v : EuclideanSpace ℝ ι} (hv : v ∈ Φ) (hv0 : v ≠ 0)
    {m : ℝ} (hm : 0 < m) (H : Matrix ι ι ℝ)
    (hcurv : ∀ w ∈ Φ, m * ‖w‖ ^ 2 ≤ w.ofLp ⬝ᵥ (H *ᵥ w.ofLp))
    (hnull : ∀ w ∈ Φ, Hᵀ *ᵥ w.ofLp = 0) : False := by
  have h1 : m * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) := hcurv v hv
  have h2 : Hᵀ *ᵥ v.ofLp = 0 := hnull v hv
  have hquad0 : v.ofLp ⬝ᵥ (H *ᵥ v.ofLp) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h2, zero_dotProduct]
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
  nlinarith

/-- Unsatisfiability of the literal Hessian conditions on `EuclideanSpace ℝ (Fin 2)` with
`Φ = span {e₀}`: for every `m > 0`, no symmetric matrix `H : Matrix (Fin 2) (Fin 2) ℝ` satisfies
both `∀ v ∈ Φ, m * ‖v‖ ^ 2 ≤ vᵀ H v` and `∀ v ∈ Φ, Hᵀ v = 0`. -/
theorem literal_paper_cnsc_unsatisfiable :
    let Φ : Submodule ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Submodule.span ℝ {EuclideanSpace.single (0 : Fin 2) (1 : ℝ)}
    ∀ m : ℝ, 0 < m →
      ¬ ∃ H : Matrix (Fin 2) (Fin 2) ℝ, H.IsSymm ∧
        (∀ v ∈ Φ, m * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (H *ᵥ v.ofLp)) ∧
        (∀ v ∈ Φ, Hᵀ *ᵥ v.ofLp = 0) := by
  intro Φ m hm ⟨H, _, hcurv, hnull⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he₀_mem : e₀ ∈ Φ := Submodule.subset_span (Set.mem_singleton e₀)
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    simp [e₀] at h
  exact not_simultaneous_curv_and_null_on_subspace he₀_mem he₀_ne hm H hcurv hnull

/-- For any nontrivial subspace `Φ ≠ ⊥` and modulus `m > 0`, no objective
`f : EuclideanSpace ℝ (Fin K) → ℝ` satisfies `IsLiteralPaperCnsc f Φ m`. -/
theorem not_isLiteralPaperCnsc_of_ne_bot {K : ℕ} (f : EuclideanSpace ℝ (Fin K) → ℝ)
    {Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K))} (hΦ : Φ ≠ ⊥) {m : ℝ} (hm : 0 < m) :
    ¬ IsLiteralPaperCnsc f Φ m := by
  intro hlit
  obtain ⟨_, _, _, hcond⟩ := (isLiteralPaperCnsc_iff f Φ m).mp hlit
  obtain ⟨v, hv, hv0⟩ := Φ.exists_mem_ne_zero_of_ne_bot hΦ
  exact not_simultaneous_curv_and_null_on_subspace hv hv0 hm (Optimization.hessianMat f 0)
    (fun w hw ↦ (hcond 0 w hw).1) (fun w hw ↦ (hcond 0 w hw).2)

/-- Repaired coordinate-free Constant Nullspace Strong Convexity (CNSC) on a real Hilbert space
`E`: `m ≥ 0`, `Φ ≤ ⊤`, `f` is `C²` and factored through `Φ.orthogonalProjectionOnto`, `f` is
`m`-strongly convex along `Φ`, and `TauCeti.hessianOperator f y` annihilates `Φᗮ`. -/
def IsPaperCnsc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (Φ : Submodule ℝ E) [Φ.HasOrthogonalProjection] (m : ℝ) : Prop :=
  0 ≤ m ∧ Φ ≤ ⊤ ∧ ContDiff ℝ 2 f ∧
    (∃ f' : Φ → ℝ, ∀ y : E, f y = f' (Φ.orthogonalProjectionOnto y)) ∧
    (∀ y : E, ∀ v ∈ Φ, m * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f y v⟫_ℝ) ∧
    (∀ y : E, ∀ u ∈ Φᗮ, TauCeti.hessianOperator f y u = 0)

/-- Definitional unfolding of `IsPaperCnsc`. -/
theorem isPaperCnsc_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (Φ : Submodule ℝ E) [Φ.HasOrthogonalProjection] (m : ℝ) :
    IsPaperCnsc f Φ m =
      (0 ≤ m ∧ Φ ≤ ⊤ ∧ ContDiff ℝ 2 f ∧
        (∃ f' : Φ → ℝ, ∀ y : E, f y = f' (Φ.orthogonalProjectionOnto y)) ∧
        (∀ y : E, ∀ v ∈ Φ, m * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f y v⟫_ℝ) ∧
        (∀ y : E, ∀ u ∈ Φᗮ, TauCeti.hessianOperator f y u = 0)) :=
  rfl

/-- Characterization of `IsPaperCnsc`. -/
@[simp, grind =]
theorem isPaperCnsc_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (Φ : Submodule ℝ E) [Φ.HasOrthogonalProjection] (m : ℝ) :
    IsPaperCnsc f Φ m ↔
      0 ≤ m ∧ Φ ≤ ⊤ ∧ ContDiff ℝ 2 f ∧
        (∃ f' : Φ → ℝ, ∀ y : E, f y = f' (Φ.orthogonalProjectionOnto y)) ∧
        (∀ y : E, ∀ v ∈ Φ, m * ‖v‖ ^ 2 ≤ ⟪v, TauCeti.hessianOperator f y v⟫_ℝ) ∧
        (∀ y : E, ∀ u ∈ Φᗮ, TauCeti.hessianOperator f y u = 0) :=
  Iff.rfl

/-- Repaired finite-dimensional Euclidean Constant Nullspace Strong Convexity (CNSC) with
explicit `Matrix (Fin K) (Fin K) ℝ` Hessian `Optimization.hessianMat f y`. -/
def IsPaperCnscFin {K : ℕ} (f : EuclideanSpace ℝ (Fin K) → ℝ)
    (Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K))) (m : ℝ) : Prop :=
  0 ≤ m ∧ Φ ≤ ⊤ ∧ ContDiff ℝ 2 f ∧
    (∃ f' : Φ → ℝ, ∀ y : EuclideanSpace ℝ (Fin K), f y = f' (Φ.orthogonalProjectionOnto y)) ∧
    (∀ y : EuclideanSpace ℝ (Fin K), ∀ v ∈ Φ,
      m * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Optimization.hessianMat f y *ᵥ v.ofLp)) ∧
    (∀ y : EuclideanSpace ℝ (Fin K), ∀ u ∈ Φᗮ,
      Optimization.hessianMat f y *ᵥ u.ofLp = 0 ∧
        (Optimization.hessianMat f y)ᵀ *ᵥ u.ofLp = 0)

/-- Definitional unfolding of `IsPaperCnscFin`. -/
theorem isPaperCnscFin_def {K : ℕ} (f : EuclideanSpace ℝ (Fin K) → ℝ)
    (Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K))) (m : ℝ) :
    IsPaperCnscFin f Φ m =
      (0 ≤ m ∧ Φ ≤ ⊤ ∧ ContDiff ℝ 2 f ∧
        (∃ f' : Φ → ℝ, ∀ y : EuclideanSpace ℝ (Fin K), f y = f' (Φ.orthogonalProjectionOnto y)) ∧
        (∀ y : EuclideanSpace ℝ (Fin K), ∀ v ∈ Φ,
          m * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Optimization.hessianMat f y *ᵥ v.ofLp)) ∧
        (∀ y : EuclideanSpace ℝ (Fin K), ∀ u ∈ Φᗮ,
          Optimization.hessianMat f y *ᵥ u.ofLp = 0 ∧
            (Optimization.hessianMat f y)ᵀ *ᵥ u.ofLp = 0)) :=
  rfl

/-- Characterization of `IsPaperCnscFin`. -/
@[simp, grind =]
theorem isPaperCnscFin_iff {K : ℕ} (f : EuclideanSpace ℝ (Fin K) → ℝ)
    (Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K))) (m : ℝ) :
    IsPaperCnscFin f Φ m ↔
      0 ≤ m ∧ Φ ≤ ⊤ ∧ ContDiff ℝ 2 f ∧
        (∃ f' : Φ → ℝ, ∀ y : EuclideanSpace ℝ (Fin K), f y = f' (Φ.orthogonalProjectionOnto y)) ∧
        (∀ y : EuclideanSpace ℝ (Fin K), ∀ v ∈ Φ,
          m * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ (Optimization.hessianMat f y *ᵥ v.ofLp)) ∧
        (∀ y : EuclideanSpace ℝ (Fin K), ∀ u ∈ Φᗮ,
          Optimization.hessianMat f y *ᵥ u.ofLp = 0 ∧
            (Optimization.hessianMat f y)ᵀ *ᵥ u.ofLp = 0) :=
  Iff.rfl

/-- Equivalence between the repaired Hilbert-space definition `IsPaperCnsc` and
`Optimization.IsCnsc`. -/
theorem isPaperCnsc_iff_isCnsc {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (Φ : Submodule ℝ E) [Φ.HasOrthogonalProjection] (m : ℝ) :
    IsPaperCnsc f Φ m ↔ Optimization.IsCnsc f Φ m := by
  rw [isPaperCnsc_iff, Optimization.isCnsc_iff]
  refine ⟨fun ⟨hm, _, hf2, hfact, hcurv, _⟩ ↦
      ⟨hm, hf2, (Optimization.isSubspaceFactored_iff_exists_onto f Φ).mpr hfact, hcurv⟩,
    fun ⟨hm, hf2, hsf, hcurv⟩ ↦ ?_⟩
  have hcnsc : Optimization.IsCnsc f Φ m :=
    (Optimization.isCnsc_iff).mpr ⟨hm, hf2, hsf, hcurv⟩
  exact ⟨hm, le_top, hf2, (Optimization.isSubspaceFactored_iff_exists_onto f Φ).mp hsf,
    hcurv, fun y u hu ↦ hcnsc.hessian_apply_eq_zero_of_mem_orthogonal y hu⟩

/-- Equivalence between the repaired finite-dimensional matrix definition `IsPaperCnscFin` and
`Optimization.IsCnsc`. -/
theorem isPaperCnscFin_iff_isCnsc {K : ℕ} (f : EuclideanSpace ℝ (Fin K) → ℝ)
    (Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K))) (m : ℝ) :
    IsPaperCnscFin f Φ m ↔ Optimization.IsCnsc f Φ m := by
  rw [isPaperCnscFin_iff, Optimization.isCnsc_iff]
  refine ⟨fun ⟨hm, _, hf2, hfact, hcurv, _⟩ ↦ ⟨hm, hf2,
      (Optimization.isSubspaceFactored_iff_exists_onto f Φ).mpr hfact, fun y v hv ↦ ?_⟩,
    fun ⟨hm, hf2, hsf, hcurv⟩ ↦ ?_⟩
  · rw [real_inner_comm, ← Optimization.dotProduct_hessianMat_mulVec_eq_inner_hessianOperator]
    exact hcurv y v hv
  · have hcnsc : Optimization.IsCnsc f Φ m :=
      (Optimization.isCnsc_iff).mpr ⟨hm, hf2, hsf, hcurv⟩
    refine ⟨hm, le_top, hf2, (Optimization.isSubspaceFactored_iff_exists_onto f Φ).mp hsf,
      fun y v hv ↦ ?_, fun y u hu ↦ ?_⟩
    · rw [Optimization.dotProduct_hessianMat_mulVec_eq_inner_hessianOperator, real_inner_comm]
      exact hcurv y v hv
    · have hHu : TauCeti.hessianOperator f y u = 0 :=
        hcnsc.hessian_apply_eq_zero_of_mem_orthogonal y hu
      have hmul : Optimization.hessianMat f y *ᵥ u.ofLp = 0 := by
        rw [Optimization.hessianMat_mulVec, hHu]
        rfl
      refine ⟨hmul, ?_⟩
      rw [(Optimization.isSymm_hessianMat hf2.contDiffAt).eq, hmul]

/-- Equivalence between `IsPaperCnscFin` and `IsPaperCnsc` on `EuclideanSpace ℝ (Fin K)`. -/
theorem isPaperCnscFin_iff_isPaperCnsc {K : ℕ} (f : EuclideanSpace ℝ (Fin K) → ℝ)
    (Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K))) (m : ℝ) :
    IsPaperCnscFin f Φ m ↔ IsPaperCnsc f Φ m :=
  (isPaperCnscFin_iff_isCnsc f Φ m).trans (isPaperCnsc_iff_isCnsc f Φ m).symm

/-- When `Φ = ⊤`, `IsPaperCnsc f ⊤ m` reduces to `0 ≤ m`, `ContDiff ℝ 2 f`, and full-space
`m`-strong convexity `StrongConvexOn Set.univ m f`. -/
theorem isPaperCnsc_top_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (m : ℝ) :
    IsPaperCnsc f (⊤ : Submodule ℝ E) m ↔
      0 ≤ m ∧ ContDiff ℝ 2 f ∧ StrongConvexOn Set.univ m f := by
  rw [isPaperCnsc_iff_isCnsc, Optimization.isCnsc_iff]
  refine ⟨fun ⟨hm, hf2, hsf, hcurv⟩ ↦ ⟨hm, hf2, convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩,
    fun ⟨hm, hf2, hsc⟩ ↦ ⟨hm, hf2,
      (Optimization.isSubspaceFactored_iff f (⊤ : Submodule ℝ E)).mpr fun y ↦ by
        rw [(⊤ : Submodule ℝ E).starProjection_eq_self_iff.mpr Submodule.mem_top],
      fun y v _ ↦ ?_⟩⟩
  · have hcnsc : Optimization.IsCnsc f (⊤ : Submodule ℝ E) m :=
      (Optimization.isCnsc_iff).mpr ⟨hm, hf2, hsf, hcurv⟩
    let xMid : E := a • x₁ + b • x₂
    have hsup : ∀ z : E,
        f xMid + ⟪gradient f xMid, z - xMid⟫_ℝ + m / 2 * ‖z - xMid‖ ^ 2 ≤ f z := fun z ↦ by
      have h := hcnsc.sub_ge_inner_add_half_norm_sq xMid z
      rw [(⊤ : Submodule ℝ E).starProjection_eq_self_iff.mpr Submodule.mem_top] at h
      exact h
    have h1 := mul_le_mul_of_nonneg_left (hsup x₁) ha
    have h2 := mul_le_mul_of_nonneg_left (hsup x₂) hb
    have hdx1 : x₁ - xMid = b • (x₁ - x₂) := by
      have ha' : 1 - a = b := sub_eq_of_eq_add' hab.symm
      calc
        x₁ - (a • x₁ + b • x₂) = (1 - a) • x₁ - b • x₂ := by module
        _ = b • (x₁ - x₂) := by rw [ha', smul_sub]
    have hdx2 : x₂ - xMid = -a • (x₁ - x₂) := by
      have hb' : 1 - b = a := sub_eq_of_eq_add hab.symm
      calc
        x₂ - (a • x₁ + b • x₂) = (1 - b) • x₂ - a • x₁ := by module
        _ = -a • (x₁ - x₂) := by rw [hb']; module
    have hinner :
        a * ⟪gradient f xMid, x₁ - xMid⟫_ℝ + b * ⟪gradient f xMid, x₂ - xMid⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hdx1, hdx2]
      have hvec : a • (b • (x₁ - x₂)) + b • (-a • (x₁ - x₂)) = 0 := by module
      rw [hvec, inner_zero_right]
    have hquad :
        a * (m / 2 * ‖x₁ - xMid‖ ^ 2) + b * (m / 2 * ‖x₂ - xMid‖ ^ 2) =
          a * b * (m / 2 * ‖x₁ - x₂‖ ^ 2) := by
      rw [hdx1, hdx2, norm_smul, norm_smul, norm_neg, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb]
      calc
        a * (m / 2 * (b * ‖x₁ - x₂‖) ^ 2) + b * (m / 2 * (a * ‖x₁ - x₂‖) ^ 2)
            = (a + b) * (a * b * (m / 2 * ‖x₁ - x₂‖ ^ 2)) := by ring
        _ = a * b * (m / 2 * ‖x₁ - x₂‖ ^ 2) := by rw [hab, one_mul]
    have hmid_eq :
        a * (f xMid + ⟪gradient f xMid, x₁ - xMid⟫_ℝ + m / 2 * ‖x₁ - xMid‖ ^ 2) +
          b * (f xMid + ⟪gradient f xMid, x₂ - xMid⟫_ℝ + m / 2 * ‖x₂ - xMid‖ ^ 2) =
          f xMid + a * b * (m / 2 * ‖x₁ - x₂‖ ^ 2) := by
      calc
        a * (f xMid + ⟪gradient f xMid, x₁ - xMid⟫_ℝ + m / 2 * ‖x₁ - xMid‖ ^ 2) +
            b * (f xMid + ⟪gradient f xMid, x₂ - xMid⟫_ℝ + m / 2 * ‖x₂ - xMid‖ ^ 2)
            = (a + b) * f xMid +
                (a * ⟪gradient f xMid, x₁ - xMid⟫_ℝ + b * ⟪gradient f xMid, x₂ - xMid⟫_ℝ) +
                (a * (m / 2 * ‖x₁ - xMid‖ ^ 2) + b * (m / 2 * ‖x₂ - xMid‖ ^ 2)) := by ring
        _ = f xMid + a * b * (m / 2 * ‖x₁ - x₂‖ ^ 2) := by
          rw [hab, one_mul, hinner, hquad, add_zero]
    simp only [smul_eq_mul]
    linarith
  · have hdiff : Differentiable ℝ f := hf2.differentiable (by norm_num)
    have hH : HasFDerivAt (gradient f) (TauCeti.hessianOperator f y) y :=
      hf2.contDiffAt.hasFDerivAt_gradient
    have hline : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    have hderiv :
        HasDerivAt (fun t : ℝ ↦ gradient f (y + t • v)) (TauCeti.hessianOperator f y v) 0 := by
      simpa [Function.comp_def] using hH.comp_hasDerivAt_of_eq 0 hline (by simp)
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ • (gradient f (y + t • v) - gradient f y))
        (𝓝[≠] 0) (𝓝 (TauCeti.hessianOperator f y v)) := by
      simpa only [zero_add, zero_smul, add_zero] using hderiv.tendsto_slope_zero
    have hsub_ne : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun x hx ↦ ne_of_gt hx
    have hlim_gt : Tendsto
        (fun t : ℝ ↦ ⟪v, t⁻¹ • (gradient f (y + t • v) - gradient f y)⟫_ℝ)
        (𝓝[>] 0) (𝓝 ⟪v, TauCeti.hessianOperator f y v⟫_ℝ) :=
      (innerSL ℝ v).continuous.continuousAt.tendsto.comp
        (hlim.mono_left (nhdsWithin_mono 0 hsub_ne))
    have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0,
        m * ‖v‖ ^ 2 ≤ ⟪v, t⁻¹ • (gradient f (y + t • v) - gradient f y)⟫_ℝ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have ht0 : (0 : ℝ) < t := ht
      have h1 := hsc.add_inner_add_half_le_of_hasFDerivAt
        (hdiff y).hasGradientAt.hasFDerivAt (y + t • v)
      have h2 := hsc.add_inner_add_half_le_of_hasFDerivAt
        (hdiff (y + t • v)).hasGradientAt.hasFDerivAt y
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le] at h1
      have hsub : y - (y + t • v) = (-t) • v := by module
      rw [hsub, real_inner_smul_right, norm_smul, norm_neg, Real.norm_of_nonneg ht0.le] at h2
      have hsec : m * t ^ 2 * ‖v‖ ^ 2 ≤
          t * ⟪v, gradient f (y + t • v) - gradient f y⟫_ℝ := by
        rw [real_inner_comm] at h1
        rw [real_inner_comm] at h2
        rw [inner_sub_right]
        linarith [show m / 2 * (t * ‖v‖) ^ 2 + m / 2 * (t * ‖v‖) ^ 2 =
          m * t ^ 2 * ‖v‖ ^ 2 by ring]
      rw [real_inner_smul_right]
      have ht_sq : 0 < t ^ 2 := sq_pos_of_pos ht0
      refine le_of_mul_le_mul_right ?_ ht_sq
      calc
        m * ‖v‖ ^ 2 * t ^ 2 = m * t ^ 2 * ‖v‖ ^ 2 := by ring
        _ ≤ t * ⟪v, gradient f (y + t • v) - gradient f y⟫_ℝ := hsec
        _ = t⁻¹ * ⟪v, gradient f (y + t • v) - gradient f y⟫_ℝ * t ^ 2 := by
          field_simp [ht0.ne']
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim_gt hbound

/-- When `Φ = ⊤` on `EuclideanSpace ℝ (Fin K)`, `IsPaperCnscFin f ⊤ m` reduces to `0 ≤ m`,
`ContDiff ℝ 2 f`, and full-space `m`-strong convexity `StrongConvexOn Set.univ m f`. -/
theorem isPaperCnscFin_top_iff {K : ℕ} (f : EuclideanSpace ℝ (Fin K) → ℝ) (m : ℝ) :
    IsPaperCnscFin f (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin K))) m ↔
      0 ≤ m ∧ ContDiff ℝ 2 f ∧ StrongConvexOn Set.univ m f :=
  (isPaperCnscFin_iff_isPaperCnsc f ⊤ m).trans (isPaperCnsc_top_iff f m)

/-- Global `TauCeti.IsPolyakLojasiewicz` property, `(1 - m / L) ^ k` linear convergence of gradient
descent, subspace iterate contraction, and orthogonal-complement trajectory invariance under
`IsPaperCnsc` (`m > 0`) and `L`-smoothness. -/
theorem paper_cnsc_pl_and_gd_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {Φ : Submodule ℝ E} [Φ.HasOrthogonalProjection] {m L : ℝ}
    (hf : IsPaperCnsc f Φ m) (hm : 0 < m) (hL : Optimization.IsLSmooth f L)
    {yStar : E} (hyMin : IsMinOn f Set.univ yStar) :
    TauCeti.IsPolyakLojasiewicz m (f yStar) f (gradient f) ∧
      (∀ y : E, 2 * m * (f y - f yStar) ≤ ‖gradient f y‖ ^ 2) ∧
      (∀ y₀ : E, ∀ k : ℕ,
        f (Optimization.constStepGdIter f (1 / L) y₀ k) - f yStar ≤
          (1 - m / L) ^ k * (f y₀ - f yStar)) ∧
      (∀ y₀ : E, ∀ k : ℕ,
        ‖Φ.starProjection (Optimization.constStepGdIter f (1 / L) y₀ k - yStar)‖ ^ 2 ≤
          2 / m * (1 - m / L) ^ k * (f y₀ - f yStar)) ∧
      (∀ y₀ : E, ∀ k : ℕ,
        Φᗮ.starProjection (Optimization.constStepGdIter f (1 / L) y₀ k) =
          Φᗮ.starProjection y₀) := by
  have hcnsc : Optimization.IsCnsc f Φ m := (isPaperCnsc_iff_isCnsc f Φ m).mp hf
  exact ⟨hcnsc.isPolyakLojasiewicz hm hyMin, hcnsc.pl_ineq hm hyMin,
    hcnsc.constStepGdIter_sub_isMinOn_le hm hL hyMin,
    hcnsc.norm_starProjection_constStepGdIter_sub_sq_le hm hL hyMin,
    hcnsc.starProjection_orthogonal_constStepGdIter (1 / L)⟩

/-- Existence and uniqueness of the projected global minimizer `zStar ∈ Φ`, global
`TauCeti.IsPolyakLojasiewicz`, and `(1 - m / L) ^ k` linear convergence of gradient descent under
`IsPaperCnsc` (`m > 0`) on a closed subspace `Φ` (`[CompleteSpace Φ]`). -/
theorem paper_cnsc_existsUnique_minimizer_and_gd_rate {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] [CompleteSpace Φ] {m L : ℝ}
    (hf : IsPaperCnsc f Φ m) (hm : 0 < m) (hL : Optimization.IsLSmooth f L) :
    ∃! zStar : E, zStar ∈ Φ ∧ IsMinOn f Set.univ zStar ∧
      TauCeti.IsPolyakLojasiewicz m (f zStar) f (gradient f) ∧
      (∀ y : E, 2 * m * (f y - f zStar) ≤ ‖gradient f y‖ ^ 2) ∧
      (∀ y₀ : E, ∀ k : ℕ,
        f (Optimization.constStepGdIter f (1 / L) y₀ k) - f zStar ≤
          (1 - m / L) ^ k * (f y₀ - f zStar)) := by
  have hcnsc : Optimization.IsCnsc f Φ m := (isPaperCnsc_iff_isCnsc f Φ m).mp hf
  obtain ⟨zStar, ⟨hzΦ, hzMin⟩, hzUniq⟩ := hcnsc.existsUnique_projected_isMinOn hm
  refine ⟨zStar, ⟨hzΦ, hzMin, hcnsc.isPolyakLojasiewicz hm hzMin, hcnsc.pl_ineq hm hzMin,
    hcnsc.constStepGdIter_sub_isMinOn_le hm hL hzMin⟩,
    fun z' ⟨hz'Φ, hz'Min, _⟩ ↦ hzUniq z' ⟨hz'Φ, hz'Min⟩⟩

/-- Finite-dimensional Euclidean global `TauCeti.IsPolyakLojasiewicz`, unique projected minimizer,
and `(1 - m / L) ^ k` linear convergence of gradient descent under `IsPaperCnscFin`. -/
theorem paper_cnsc_pl_and_gd_rate_fin {K : ℕ} {f : EuclideanSpace ℝ (Fin K) → ℝ}
    {Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K))} {m L : ℝ}
    (hf : IsPaperCnscFin f Φ m) (hm : 0 < m) (hL : Optimization.IsLSmooth f L) :
    ∃! zStar : EuclideanSpace ℝ (Fin K), zStar ∈ Φ ∧ IsMinOn f Set.univ zStar ∧
      TauCeti.IsPolyakLojasiewicz m (f zStar) f (gradient f) ∧
      (∀ y : EuclideanSpace ℝ (Fin K), 2 * m * (f y - f zStar) ≤ ‖gradient f y‖ ^ 2) ∧
      (∀ y₀ : EuclideanSpace ℝ (Fin K), ∀ k : ℕ,
        f (Optimization.constStepGdIter f (1 / L) y₀ k) - f zStar ≤
          (1 - m / L) ^ k * (f y₀ - f zStar)) :=
  paper_cnsc_existsUnique_minimizer_and_gd_rate
    ((isPaperCnscFin_iff_isPaperCnsc f Φ m).mp hf) hm hL

end CNSCDefinitions

/-! ### 2. Last-Layer Gradient Containment Example -/

section LastLayerExample

/-- Last-layer squared loss `L(y) = (σ (⟪θl, y⟫_ℝ + c) - Is) ^ 2 + lam * ‖y‖ ^ 2`. -/
def lastLayerLoss {K : ℕ} (σ : ℝ → ℝ) (θl : EuclideanSpace ℝ (Fin K)) (c Is lam : ℝ)
    (y : EuclideanSpace ℝ (Fin K)) : ℝ :=
  (σ (⟪θl, y⟫_ℝ + c) - Is) ^ 2 + lam * ‖y‖ ^ 2

/-- Definitional unfolding of `lastLayerLoss`. -/
theorem lastLayerLoss_def {K : ℕ} (σ : ℝ → ℝ) (θl : EuclideanSpace ℝ (Fin K)) (c Is lam : ℝ)
    (y : EuclideanSpace ℝ (Fin K)) :
    lastLayerLoss σ θl c Is lam y = (σ (⟪θl, y⟫_ℝ + c) - Is) ^ 2 + lam * ‖y‖ ^ 2 :=
  rfl

/-- Evaluation lemma for `lastLayerLoss`. -/
@[simp, grind =]
theorem lastLayerLoss_apply {K : ℕ} (σ : ℝ → ℝ) (θl : EuclideanSpace ℝ (Fin K)) (c Is lam : ℝ)
    (y : EuclideanSpace ℝ (Fin K)) :
    lastLayerLoss σ θl c Is lam y = (σ (⟪θl, y⟫_ℝ + c) - Is) ^ 2 + lam * ‖y‖ ^ 2 :=
  rfl

/-- Subspace-projected last-layer loss replacing the ambient penalty `lam * ‖y‖ ^ 2` by
`lam * ‖(Submodule.span ℝ {θl}).starProjection y‖ ^ 2`. -/
def lastLayerProjectedLoss {K : ℕ} (σ : ℝ → ℝ) (θl : EuclideanSpace ℝ (Fin K))
    (c Is lam : ℝ) (y : EuclideanSpace ℝ (Fin K)) : ℝ :=
  (σ (⟪θl, y⟫_ℝ + c) - Is) ^ 2 + lam * ‖(Submodule.span ℝ {θl}).starProjection y‖ ^ 2

/-- Definitional unfolding of `lastLayerProjectedLoss`. -/
theorem lastLayerProjectedLoss_def {K : ℕ} (σ : ℝ → ℝ) (θl : EuclideanSpace ℝ (Fin K))
    (c Is lam : ℝ) (y : EuclideanSpace ℝ (Fin K)) :
    lastLayerProjectedLoss σ θl c Is lam y =
      (σ (⟪θl, y⟫_ℝ + c) - Is) ^ 2 + lam * ‖(Submodule.span ℝ {θl}).starProjection y‖ ^ 2 :=
  rfl

/-- Evaluation lemma for `lastLayerProjectedLoss`. -/
@[simp, grind =]
theorem lastLayerProjectedLoss_apply {K : ℕ} (σ : ℝ → ℝ) (θl : EuclideanSpace ℝ (Fin K))
    (c Is lam : ℝ) (y : EuclideanSpace ℝ (Fin K)) :
    lastLayerProjectedLoss σ θl c Is lam y =
      (σ (⟪θl, y⟫_ℝ + c) - Is) ^ 2 + lam * ‖(Submodule.span ℝ {θl}).starProjection y‖ ^ 2 :=
  rfl

/-- When `lam = 0`, `lastLayerLoss` coincides with `lastLayerProjectedLoss`. -/
theorem lastLayerLoss_zero_eq_lastLayerProjectedLoss {K : ℕ} (σ : ℝ → ℝ)
    (θl : EuclideanSpace ℝ (Fin K)) (c Is : ℝ) :
    lastLayerLoss σ θl c Is 0 = lastLayerProjectedLoss σ θl c Is 0 := by
  ext y
  simp [lastLayerLoss_apply, lastLayerProjectedLoss_apply]

/-- Counterexample to gradient containment for `lastLayerLoss` when `lam ≠ 0`: on
`EuclideanSpace ℝ (Fin 2)` with `σ = id`, `θl = single 0 1`, `c = 0`, `Is = 0`, at
`y = single 1 1 ∉ span {θl}`, we have `gradient (lastLayerLoss id θl 0 0 lam) y = (2 * lam) • y`,
which lies outside `Submodule.span ℝ {θl}`. -/
theorem lastLayerLoss_gradient_not_in_span_of_lambda_ne_zero :
    let θl : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    y ∉ Submodule.span ℝ {θl} ∧
      ∀ lam : ℝ, lam ≠ 0 →
        gradient (lastLayerLoss id θl 0 0 lam) y = (2 * lam) • y ∧
          gradient (lastLayerLoss id θl 0 0 lam) y ∉ Submodule.span ℝ {θl} := by
  intro θl y
  have hy_not_mem : y ∉ Submodule.span ℝ {θl} := by
    intro hmem
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have h1 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) ha
    simp [θl, y] at h1
  refine ⟨hy_not_mem, fun lam hlam ↦ ?_⟩
  let c0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hc0_y : c0 y = 0 := by simp [c0, y]
  have hfd_sq :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (c0 z) ^ 2)
        (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) y := by
    convert c0.hasFDerivAt.pow 2 using 1
    ext v
    simp [hc0_y]
  have hfd_norm :
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (2 * lam) / 2 * ‖z‖ ^ 2 + 0)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 * lam) • y)) y :=
    hasGradientAt_iff_hasFDerivAt.mp (TauCeti.hasGradientAt_mul_norm_sq_add (2 * lam) 0 y)
  have hfun_eq :
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ (c0 z) ^ 2 + ((2 * lam) / 2 * ‖z‖ ^ 2 + 0)) =
        lastLayerLoss id θl 0 0 lam := by
    ext z
    have hinner : ⟪θl, z⟫_ℝ = c0 z := by
      simp [θl, c0, EuclideanSpace.inner_single_left]
    simp only [lastLayerLoss_apply, id_eq, add_zero, hinner]
    ring
  have hgrad_loss : HasGradientAt (lastLayerLoss id θl 0 0 lam) ((2 * lam) • y) y := by
    have hsum := hfd_sq.add hfd_norm
    rw [zero_add] at hsum
    exact hasGradientAt_iff_hasFDerivAt.mpr
      (hsum.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ (congrFun hfun_eq z).symm))
  have hgrad_eq : gradient (lastLayerLoss id θl 0 0 lam) y = (2 * lam) • y :=
    hgrad_loss.gradient
  refine ⟨hgrad_eq, fun hmem ↦ ?_⟩
  rw [hgrad_eq] at hmem
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
  have h1 : lam = 0 := by
    simpa [θl, y] using congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) ha
  exact hlam h1

/-- Repaired last-layer theorem for `lastLayerProjectedLoss` with arbitrary `lam : ℝ`: for any
`ContDiff ℝ 2 σ`, `lastLayerProjectedLoss σ θl c Is lam` is subspace-factored along
`Φ = Submodule.span ℝ {θl}`, has `gradient ... y ∈ Φ` everywhere, and its Hessian annihilates `Φᗮ`.
-/
theorem lastLayerProjectedLoss_subspaceFactored_and_gradient_mem {K : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 2 σ) (θl : EuclideanSpace ℝ (Fin K)) (c Is lam : ℝ) :
    let Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K)) := Submodule.span ℝ {θl}
    let L : EuclideanSpace ℝ (Fin K) → ℝ := lastLayerProjectedLoss σ θl c Is lam
    Optimization.IsSubspaceFactored L Φ ∧
      ContDiff ℝ 2 L ∧
      (∀ y : EuclideanSpace ℝ (Fin K), gradient L y ∈ Φ) ∧
      (∀ y u : EuclideanSpace ℝ (Fin K), u ∈ Φᗮ →
        TauCeti.hessianOperator L y u = 0 ∧
        Optimization.hessianMat L y *ᵥ u.ofLp = 0 ∧
        (Optimization.hessianMat L y)ᵀ *ᵥ u.ofLp = 0) := by
  intro Φ L
  have hθl_mem : θl ∈ Φ := Submodule.subset_span (Set.mem_singleton θl)
  have hsf : Optimization.IsSubspaceFactored L Φ := by
    rw [Optimization.isSubspaceFactored_iff]
    intro y
    have hinner : ⟪θl, Φ.starProjection y⟫_ℝ = ⟪θl, y⟫_ℝ := by
      rw [← Φ.inner_starProjection_left_eq_right θl y, Φ.starProjection_eq_self_iff.mpr hθl_mem]
    have hidem : Φ.starProjection (Φ.starProjection y) = Φ.starProjection y :=
      Φ.starProjection_eq_self_iff.mpr (Φ.starProjection_apply_mem y)
    simp only [L, lastLayerProjectedLoss_apply, hinner]
    rw [hidem]
  have hL2 : ContDiff ℝ 2 L := by
    have hlin : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin K) ↦ ⟪θl, y⟫_ℝ + c) :=
      (innerSL ℝ θl).contDiff.add contDiff_const
    have hterm1 :
        ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin K) ↦ (σ (⟪θl, y⟫_ℝ + c) - Is) ^ 2) :=
      ((hσ.comp hlin).sub contDiff_const).pow 2
    have hterm2 :
        ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin K) ↦ lam * ‖Φ.starProjection y‖ ^ 2) := by
      have hnorm : (fun y : EuclideanSpace ℝ (Fin K) ↦ lam * ‖Φ.starProjection y‖ ^ 2) =
          fun y ↦ lam * ⟪Φ.starProjection y, Φ.starProjection y⟫_ℝ :=
        funext fun y ↦ by rw [real_inner_self_eq_norm_sq]
      rw [hnorm]
      exact contDiff_const.mul (Φ.starProjection.contDiff.inner ℝ Φ.starProjection.contDiff)
    exact hterm1.add hterm2
  have hdiff : Differentiable ℝ L := hL2.differentiable (by norm_num)
  refine ⟨hsf, hL2, fun y ↦ hsf.gradient_mem (hdiff y), fun y u hu ↦ ?_⟩
  have hHu : TauCeti.hessianOperator L y u = 0 :=
    hsf.hessianOperator_apply_eq_zero_of_mem_orthogonal hL2 hu y
  have hmul : Optimization.hessianMat L y *ᵥ u.ofLp = 0 := by
    rw [Optimization.hessianMat_mulVec, hHu]
    rfl
  refine ⟨hHu, hmul, ?_⟩
  rw [(Optimization.isSymm_hessianMat hL2.contDiffAt).eq, hmul]

/-- Repaired last-layer theorem when `lam = 0`: for any `ContDiff ℝ 2 σ`,
`lastLayerLoss σ θl c Is 0` is subspace-factored along `Φ = Submodule.span ℝ {θl}`, has
`gradient ... y ∈ Φ` everywhere, and its Hessian annihilates `Φᗮ`. -/
theorem lastLayerLoss_subspaceFactored_and_gradient_mem {K : ℕ} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 2 σ) (θl : EuclideanSpace ℝ (Fin K)) (c Is : ℝ) :
    let Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K)) := Submodule.span ℝ {θl}
    let L : EuclideanSpace ℝ (Fin K) → ℝ := lastLayerLoss σ θl c Is 0
    Optimization.IsSubspaceFactored L Φ ∧
      ContDiff ℝ 2 L ∧
      (∀ y : EuclideanSpace ℝ (Fin K), gradient L y ∈ Φ) ∧
      (∀ y u : EuclideanSpace ℝ (Fin K), u ∈ Φᗮ →
        TauCeti.hessianOperator L y u = 0 ∧
        Optimization.hessianMat L y *ᵥ u.ofLp = 0 ∧
        (Optimization.hessianMat L y)ᵀ *ᵥ u.ofLp = 0) := by
  rw [lastLayerLoss_zero_eq_lastLayerProjectedLoss]
  exact lastLayerProjectedLoss_subspaceFactored_and_gradient_mem hσ θl c Is 0

end LastLayerExample

/-! ### 3. Subspace Gradient and Hessian Invariance -/

section SubspaceGradientAndHessian

/-- Coordinate-free real Hilbert-space subspace gradient and Hessian invariance: if `f` is `C²` and
factors through `Φ.orthogonalProjectionOnto`, then for every `y : E`, `gradient f y ∈ Φ`,
`TauCeti.hessianOperator f y w ∈ Φ` for all `w : E`, `TauCeti.hessianOperator f y u = 0` for
all `u ∈ Φᗮ`, and
`TauCeti.hessianOperator f y = Φ.starProjection ∘L TauCeti.hessianOperator f y ∘L Φ.starProjection`.
-/
theorem paper_lemma2_subspace_grad_and_hessian {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {Φ : Submodule ℝ E}
    [Φ.HasOrthogonalProjection] (hf2 : ContDiff ℝ 2 f)
    (hfact : ∃ f' : Φ → ℝ, ∀ y : E, f y = f' (Φ.orthogonalProjectionOnto y)) :
    Optimization.IsSubspaceFactored f Φ ∧
      (∀ y : E, gradient f y ∈ Φ) ∧
      (∀ y w : E, TauCeti.hessianOperator f y w ∈ Φ) ∧
      (∀ y u : E, u ∈ Φᗮ → TauCeti.hessianOperator f y u = 0) ∧
      (∀ y : E, TauCeti.hessianOperator f y =
        Φ.starProjection ∘L TauCeti.hessianOperator f y ∘L Φ.starProjection) := by
  have hsf : Optimization.IsSubspaceFactored f Φ :=
    (Optimization.isSubspaceFactored_iff_exists_onto f Φ).mpr hfact
  have hdiff : Differentiable ℝ f := hf2.differentiable (by norm_num)
  exact ⟨hsf, fun y ↦ hsf.gradient_mem (hdiff y),
    fun y w ↦ hsf.hessianOperator_apply_mem hf2 y w,
    fun y u hu ↦ hsf.hessianOperator_apply_eq_zero_of_mem_orthogonal hf2 hu y,
    fun y ↦ hsf.hessianOperator_comp_starProjection hf2 y⟩

/-- Finite-dimensional Euclidean subspace gradient and Hessian matrix invariance: if
`f : EuclideanSpace ℝ (Fin K) → ℝ` is `C²` and factors through `Φ.orthogonalProjectionOnto`, then
for every `y`, `gradient f y ∈ Φ`, `Optimization.hessianMat f y` maps into `Φ` and annihilates
`Φᗮ`, and `Optimization.hessianMat f y = subspaceProjMatrix Φ * Optimization.hessianMat f y *`
`subspaceProjMatrix Φ`. -/
theorem paper_lemma2_subspace_grad_and_hessian_fin {K : ℕ}
    {f : EuclideanSpace ℝ (Fin K) → ℝ} {Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K))}
    (hf2 : ContDiff ℝ 2 f)
    (hfact : ∃ f' : Φ → ℝ,
      ∀ y : EuclideanSpace ℝ (Fin K), f y = f' (Φ.orthogonalProjectionOnto y)) :
    Optimization.IsSubspaceFactored f Φ ∧
      (∀ y : EuclideanSpace ℝ (Fin K), gradient f y ∈ Φ) ∧
      (∀ y v : EuclideanSpace ℝ (Fin K),
        WithLp.toLp 2 (Optimization.hessianMat f y *ᵥ v.ofLp) ∈ Φ) ∧
      (∀ y u : EuclideanSpace ℝ (Fin K), u ∈ Φᗮ →
        Optimization.hessianMat f y *ᵥ u.ofLp = 0 ∧
        (Optimization.hessianMat f y)ᵀ *ᵥ u.ofLp = 0) ∧
      (∀ y : EuclideanSpace ℝ (Fin K),
        Optimization.hessianMat f y =
          Optimization.subspaceProjMatrix Φ * Optimization.hessianMat f y *
            Optimization.subspaceProjMatrix Φ) := by
  obtain ⟨hsf, hgrad, hHmem, hHorth, hsand⟩ :=
    paper_lemma2_subspace_grad_and_hessian hf2 hfact
  refine ⟨hsf, hgrad, fun y v ↦ ?_, fun y u hu ↦ ?_, fun y ↦ ?_⟩
  · have hmem : TauCeti.hessianOperator f y v ∈ Φ := hHmem y v
    have heq : WithLp.toLp 2 (Optimization.hessianMat f y *ᵥ v.ofLp) =
        TauCeti.hessianOperator f y v := by
      rw [Optimization.hessianMat_mulVec]
    rwa [heq]
  · have hmul : Optimization.hessianMat f y *ᵥ u.ofLp = 0 := by
      rw [Optimization.hessianMat_mulVec, hHorth y u hu]
      rfl
    refine ⟨hmul, ?_⟩
    rw [(Optimization.isSymm_hessianMat hf2.contDiffAt).eq, hmul]
  · ext i j
    have hcol :
        (Optimization.hessianMat f y) *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp =
          (Optimization.subspaceProjMatrix Φ * Optimization.hessianMat f y *
            Optimization.subspaceProjMatrix Φ) *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp := by
      set ej : EuclideanSpace ℝ (Fin K) := EuclideanSpace.single j 1
      have h1 : TauCeti.hessianOperator f y ej =
          Φ.starProjection (TauCeti.hessianOperator f y (Φ.starProjection ej)) :=
        DFunLike.congr_fun (hsand y) ej
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Optimization.subspaceProjMatrix_mulVec,
        ← Matrix.mulVec_mulVec, Optimization.hessianMat_mulVec,
        Optimization.subspaceProjMatrix_mulVec, Optimization.hessianMat_mulVec, ← h1]
    have hcol_i := congrFun hcol i
    have hsingle : (EuclideanSpace.single j (1 : ℝ)).ofLp = Pi.single j (1 : ℝ) := rfl
    simpa only [hsingle, Matrix.mulVec_single, MulOpposite.op_one, one_smul,
      Matrix.col_apply] using hcol_i

end SubspaceGradientAndHessian

/-! ### 4. Quasi-Newton Quadratic Subproblem and Armijo Line Search -/

section QuasiNewtonAndArmijo

/-- Counterexample showing that the quasi-Newton subproblem minimizer is a strict descent
direction rather than an ascent direction, and that true ascent directions violate
`Optimization.SatisfiesArmijo` for all sufficiently small stepsizes: on `EuclideanSpace ℝ (Fin 2)`
with `B = 1` and `p = single 0 1 ≠ 0`, `dStar = -single 0 1` is the unique minimizer of
`quasiNewtonQuad f y p 1` and satisfies `⟪p, dStar⟫_ℝ = -1 < 0`, while for any `f` differentiable at
`y` with `gradient f y = p`, any `d` with `0 < ⟪p, d⟫_ℝ`, and any `0 < ξ < 1`, there exists
`α₀ > 0` such that `¬ Optimization.SatisfiesArmijo (fun s : ℝ ↦ f (y + s • d)) ξ α` for all
`0 < α < α₀`. -/
theorem quasiNewtonDir_is_descent_not_ascent :
    let p : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let dStar : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 1
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    p ≠ 0 ∧
      (∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (y : EuclideanSpace ℝ (Fin 2)),
        IsMinOn (Optimization.quasiNewtonQuad f y p B) Set.univ dStar ∧
          ∀ d : EuclideanSpace ℝ (Fin 2),
            IsMinOn (Optimization.quasiNewtonQuad f y p B) Set.univ d → d = dStar) ∧
      ⟪p, dStar⟫_ℝ = -1 ∧ ⟪p, dStar⟫_ℝ < 0 ∧
      (∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (y d : EuclideanSpace ℝ (Fin 2)),
        DifferentiableAt ℝ f y → gradient f y = p → 0 < ⟪p, d⟫_ℝ →
        ∀ ξ : ℝ, 0 < ξ → ξ < 1 →
          ∃ α₀ : ℝ, 0 < α₀ ∧
            ∀ α : ℝ, 0 < α → α < α₀ →
              ¬ Optimization.SatisfiesArmijo (fun s : ℝ ↦ f (y + s • d)) ξ α) := by
  intro p dStar B
  have hp0 : p ≠ 0 := fun h0 ↦ by
    have h := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0
    simp [p] at h
  have hB_symm : ∀ u v : EuclideanSpace ℝ (Fin 2), ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ := fun _ _ ↦ rfl
  have hB_mem : ∀ v ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      B v ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) := fun _ _ ↦ Submodule.mem_top
  have hB_coerc : ∀ v ∈ (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin 2))),
      (1 : ℝ) * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ := fun v _ ↦ by
    simp [B]
  have hexp : ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (y d : EuclideanSpace ℝ (Fin 2)),
      Optimization.quasiNewtonQuad f y p B d =
        Optimization.quasiNewtonQuad f y p B dStar + 1 / 2 * ‖d - dStar‖ ^ 2 := by
    intro f y d
    have hd_eq : d - dStar = d + p := sub_neg_eq_add d p
    simp only [Optimization.quasiNewtonQuad_apply, B, ContinuousLinearMap.id_apply, hd_eq,
      norm_add_sq_real, real_inner_comm d p]
    simp only [dStar, p, inner_neg_right, inner_neg_left, neg_neg, real_inner_self_eq_norm_sq]
    ring
  have hmin : ∀ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (y : EuclideanSpace ℝ (Fin 2)),
      IsMinOn (Optimization.quasiNewtonQuad f y p B) Set.univ dStar ∧
        ∀ d : EuclideanSpace ℝ (Fin 2),
          IsMinOn (Optimization.quasiNewtonQuad f y p B) Set.univ d → d = dStar := by
    intro f y
    obtain ⟨dOpt, ⟨_, hBdOpt, hminOpt, _⟩, _⟩ :=
      Optimization.existsUnique_isMinOn_quasiNewtonQuad f y (Φ := ⊤) Submodule.mem_top
        hB_symm hB_mem zero_lt_one hB_coerc
    have hdOpt_eq : dOpt = dStar := by simpa [B, dStar, p] using hBdOpt
    rw [hdOpt_eq] at hminOpt
    refine ⟨hminOpt, fun d hd ↦ ?_⟩
    have hmin_d : Optimization.quasiNewtonQuad f y p B d ≤
        Optimization.quasiNewtonQuad f y p B dStar := hd (Set.mem_univ dStar)
    have h1 := hexp f y d
    have hnorm0 : ‖d - dStar‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnorm0 (sq_nonneg _))))
  have hinner_eq : ⟪p, dStar⟫_ℝ = -1 := by
    simp [p, dStar, inner_neg_right]
  refine ⟨hp0, hmin, hinner_eq, by linarith, fun f y d hdiff hgrad hasc ξ _ hξ1 ↦ ?_⟩
  have hline : HasDerivAt (fun t : ℝ ↦ y + t • d) d 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add y
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (y + t • d)) ⟪p, d⟫_ℝ 0 := by
    simpa [Function.comp_def, innerSL_apply_apply, hgrad] using
      hdiff.hasGradientAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (y + t • d) - f y))
      (𝓝[≠] 0) (𝓝 ⟪p, d⟫_ℝ) := by
    simpa [smul_eq_mul] using hderiv.tendsto_slope_zero
  have hstrict : ξ * ⟪p, d⟫_ℝ < ⟪p, d⟫_ℝ := by nlinarith
  have hev : ∀ᶠ t : ℝ in 𝓝[≠] 0, ξ * ⟪p, d⟫_ℝ < t⁻¹ * (f (y + t • d) - f y) :=
    hlim.eventually (Ioi_mem_nhds hstrict)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨α₀, hα₀, hball⟩ := hev
  refine ⟨α₀, hα₀, fun α hα_pos hα_lt harm ↦ ?_⟩
  have hdist : dist α 0 < α₀ := by
    simpa [Real.dist_eq, abs_of_pos hα_pos] using hα_lt
  have hlt := hball hdist hα_pos.ne'
  have hmul : α * (ξ * ⟪p, d⟫_ℝ) < α * (α⁻¹ * (f (y + α • d) - f y)) :=
    mul_lt_mul_of_pos_left hlt hα_pos
  rw [mul_inv_cancel_left₀ hα_pos.ne'] at hmul
  rw [Optimization.satisfiesArmijo_line_iff hdiff, hgrad] at harm
  linarith [harm.2]

/-- Well-posedness, quadratic optimality, and strict descent of the subspace-constrained
quasi-Newton quadratic subproblem `Optimization.quasiNewtonQuad`. -/
theorem paper_quasiNewton_subproblem_descent {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : E → ℝ) (y : E) {Φ : Submodule ℝ E} [CompleteSpace Φ]
    {p : E} (hp : p ∈ Φ) (hp0 : p ≠ 0) {B : E →L[ℝ] E}
    (hB_symm : ∀ u v : E, ⟪B u, v⟫_ℝ = ⟪u, B v⟫_ℝ)
    (hB_mem : ∀ v ∈ Φ, B v ∈ Φ) {cMin : ℝ} (hc : 0 < cMin)
    (hB_coerc : ∀ v ∈ Φ, cMin * ‖v‖ ^ 2 ≤ ⟪v, B v⟫_ℝ) :
    ∃! dStar : E, dStar ∈ Φ ∧ B dStar = -p ∧
      IsMinOn (Optimization.quasiNewtonQuad f y p B) (Φ : Set E) dStar ∧
      (∀ d ∈ Φ,
        Optimization.quasiNewtonQuad f y p B dStar + cMin / 2 * ‖d - dStar‖ ^ 2 ≤
          Optimization.quasiNewtonQuad f y p B d) ∧
      ⟪p, dStar⟫_ℝ ≤ -cMin * ‖dStar‖ ^ 2 ∧ ⟪p, dStar⟫_ℝ < 0 := by
  obtain ⟨dStar, ⟨hdΦ, hBd, hmin, hgrowth⟩, hdUniq⟩ :=
    Optimization.existsUnique_isMinOn_quasiNewtonQuad f y hp hB_symm hB_mem hc hB_coerc
  obtain ⟨hdesc_le, hdesc_lt⟩ :=
    Optimization.inner_grad_quasiNewtonDir_lt_zero hp0 hdΦ hBd hc hB_coerc
  refine ⟨dStar, ⟨hdΦ, hBd, hmin, hgrowth, hdesc_le, hdesc_le.trans_lt hdesc_lt⟩,
    fun d' ⟨hd'Φ, hBd', hmin', hgrowth', _⟩ ↦ hdUniq d' ⟨hd'Φ, hBd', hmin', hgrowth'⟩⟩

/-- Finite termination of geometric Armijo backtracking along any strict descent direction
`⟪gradient f y, d⟫_ℝ < 0` for trials `{α₀ * b ^ c}` (`α₀ > 0`, `0 < b < 1`, `ξ < 1`), returning
`Optimization.SatisfiesArmijo (fun s : ℝ ↦ f (y + s • d)) ξ (α₀ * b ^ c)`. -/
theorem paper_armijo_geometric_termination {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {y d : E}
    (hdiff : DifferentiableAt ℝ f y) (hdesc : ⟪gradient f y, d⟫_ℝ < 0)
    {ξ b α₀ : ℝ} (hξ : ξ < 1) (hb0 : 0 < b) (hb1 : b < 1) (hα0 : 0 < α₀) :
    ∃ c : ℕ, Optimization.SatisfiesArmijo (fun s : ℝ ↦ f (y + s • d)) ξ (α₀ * b ^ c) :=
  Optimization.exists_armijo_geometric_step hdiff hdesc hξ hb0 hb1 hα0

/-- Accepted stepsize lower bound for `Optimization.SatisfiesArmijo` under global `L`-smoothness:
every `0 < α ≤ 2 * (1 - ξ) * (-⟪gradient f y, d⟫_ℝ) / (L * ‖d‖ ^ 2)` satisfies
`Optimization.SatisfiesArmijo (fun s : ℝ ↦ f (y + s • d)) ξ α`. -/
theorem paper_armijo_smooth_step_bound {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {L : ℝ}
    (hL : Optimization.IsLSmooth f L) {y d : E} (hd : d ≠ 0) {ξ α : ℝ} (hα0 : 0 < α)
    (hα_le : α ≤ 2 * (1 - ξ) * (-⟪gradient f y, d⟫_ℝ) / (L * ‖d‖ ^ 2)) :
    Optimization.SatisfiesArmijo (fun s : ℝ ↦ f (y + s • d)) ξ α :=
  Optimization.armijo_step_bound_of_isLSmooth hL hd hα0 hα_le

end QuasiNewtonAndArmijo

/-! ### 5. Closed-Loop BFGS Subspace Invariance and Rank-2 CNSC Witnesses -/

section BFGSAndWitness

/-- Counterexample showing that the primal BFGS update does not preserve positive definiteness
without the curvature condition `0 < o₀ ⬝ᵥ s₀`: on `Fin 2` with `B₀ = 1`, `s₀ = ![1, 0]`, and
`o₀ = ![-1, 0]`, we have `o₀ ⬝ᵥ s₀ = -1 ≤ 0` and `¬ (Optimization.bfgsUpdate B₀ s₀ o₀).PosDef`. -/
theorem bfgsUpdate_not_posDef_without_curvature :
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let s₀ : Fin 2 → ℝ := ![1, 0]
    let o₀ : Fin 2 → ℝ := ![-1, 0]
    B₀.PosDef ∧ s₀ ≠ 0 ∧ o₀ ⬝ᵥ s₀ = -1 ∧ o₀ ⬝ᵥ s₀ ≤ 0 ∧
      ¬ (Optimization.bfgsUpdate B₀ s₀ o₀).PosDef := by
  intro B₀ s₀ o₀
  have hs0 : s₀ ≠ 0 := fun h0 ↦ by
    have h := congr_fun h0 0
    simp [s₀] at h
  have hss : s₀ ⬝ᵥ s₀ = 1 := by
    simp [s₀, dotProduct, Fin.sum_univ_two]
  have hos : o₀ ⬝ᵥ s₀ = -1 := by
    simp [o₀, s₀, dotProduct, Fin.sum_univ_two]
  refine ⟨Matrix.PosDef.one, hs0, hos, by linarith, fun hpos ↦ ?_⟩
  have hquad_pos : 0 < star s₀ ⬝ᵥ (Optimization.bfgsUpdate B₀ s₀ o₀ *ᵥ s₀) :=
    hpos.dotProduct_mulVec_pos hs0
  have hquad_val : star s₀ ⬝ᵥ (Optimization.bfgsUpdate B₀ s₀ o₀ *ᵥ s₀) = -1 := by
    rw [star_trivial, Optimization.dotProduct_bfgsUpdate_mulVec_self]
    simp only [B₀, Matrix.one_mulVec, hss, hos]
    norm_num
  linarith

/-- Multi-step primal BFGS subspace invariance: starting from `B₀ = β • 1` (`0 < β`), if each
step `y (t + 1) = y t + α t • d t` satisfies `d t ∈ Φ`, `o t ∈ Φ`, and
`0 < (o t).ofLp ⬝ᵥ (y (t + 1) - y t).ofLp`, then for every `t : ℕ`:
1. `B t` is positive definite;
2. `B (t + 1)` satisfies the secant equation `B (t + 1) *ᵥ (y (t + 1) - y t).ofLp = (o t).ofLp`;
3. `B t` commutes with `Optimization.subspaceProjMatrix Φ`;
4. `B t *ᵥ u.ofLp = β • u.ofLp` for all `u ∈ Φᗮ`;
5. `Φᗮ.starProjection (y t) = Φᗮ.starProjection (y 0)` and `y t - y 0 ∈ Φ`. -/
theorem paper_bfgs_subspace_invariance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Φ : Submodule ℝ (EuclideanSpace ℝ ι)} {β : ℝ} (hβ : 0 < β)
    (y : ℕ → EuclideanSpace ℝ ι) (α : ℕ → ℝ) (d o : ℕ → EuclideanSpace ℝ ι)
    (hstep : ∀ t, y (t + 1) = y t + α t • d t)
    (hd : ∀ t, d t ∈ Φ) (ho : ∀ t, o t ∈ Φ)
    (hcurv : ∀ t, 0 < (o t).ofLp ⬝ᵥ (y (t + 1) - y t).ofLp) (t : ℕ) :
    let Bseq := Optimization.bfgsIterMat (β • (1 : Matrix ι ι ℝ))
      (fun k ↦ (y (k + 1) - y k).ofLp) (fun k ↦ (o k).ofLp)
    (Bseq t).PosDef ∧
      Bseq (t + 1) *ᵥ (y (t + 1) - y t).ofLp = (o t).ofLp ∧
      Bseq t * Optimization.subspaceProjMatrix Φ = Optimization.subspaceProjMatrix Φ * Bseq t ∧
      (∀ u ∈ Φᗮ, Bseq t *ᵥ u.ofLp = β • u.ofLp) ∧
      Φᗮ.starProjection (y t) = Φᗮ.starProjection (y 0) ∧
      y t - y 0 ∈ Φ := by
  intro Bseq
  obtain ⟨hBt_pos, hBt_comm, hBt_orth, hy_orth⟩ :=
    Optimization.bfgsIter_subspace_invariant hβ y α d o hstep hd ho hcurv t
  have hst_mem : y (t + 1) - y t ∈ Φ := by
    have hst_eq : y (t + 1) - y t = α t • d t := by rw [hstep t]; module
    rw [hst_eq]
    exact Φ.smul_mem (α t) (hd t)
  have hupd := Optimization.posDef_bfgsUpdate_subspace hBt_pos hBt_comm hst_mem (ho t) (hcurv t)
  have hy_sub_mem : y t - y 0 ∈ Φ := by
    have horth_zero : Φᗮ.starProjection (y t - y 0) = 0 := by
      rw [map_sub, hy_orth, sub_self]
    rw [Φ.starProjection_orthogonal_val, sub_eq_zero] at horth_zero
    rw [horth_zero]
    exact Φ.starProjection_apply_mem (y t - y 0)
  refine ⟨hBt_pos, ?_, hBt_comm, hBt_orth, hy_orth, hy_sub_mem⟩
  dsimp only [Bseq]
  rw [Optimization.bfgsIterMat_succ]
  exact hupd.2.1

/-- Multi-step primal BFGS subspace invariance for gradient differences
`o t = gradient f (y (t + 1)) - gradient f (y t)` of a CNSC objective `IsPaperCnscFin f Φ m`. -/
theorem paper_cnsc_bfgs_subspace_invariance {K : ℕ} {f : EuclideanSpace ℝ (Fin K) → ℝ}
    {Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K))} {m β : ℝ}
    (hf : IsPaperCnscFin f Φ m) (hβ : 0 < β)
    (y : ℕ → EuclideanSpace ℝ (Fin K)) (α : ℕ → ℝ) (d : ℕ → EuclideanSpace ℝ (Fin K))
    (hstep : ∀ t, y (t + 1) = y t + α t • d t) (hd : ∀ t, d t ∈ Φ)
    (hcurv : ∀ t, 0 < (gradient f (y (t + 1)) - gradient f (y t)).ofLp ⬝ᵥ
      (y (t + 1) - y t).ofLp) (t : ℕ) :
    let o : ℕ → EuclideanSpace ℝ (Fin K) := fun k ↦ gradient f (y (k + 1)) - gradient f (y k)
    let Bseq := Optimization.bfgsIterMat (β • (1 : Matrix (Fin K) (Fin K) ℝ))
      (fun k ↦ (y (k + 1) - y k).ofLp) (fun k ↦ (o k).ofLp)
    (Bseq t).PosDef ∧
      Bseq (t + 1) *ᵥ (y (t + 1) - y t).ofLp = (o t).ofLp ∧
      Bseq t * Optimization.subspaceProjMatrix Φ = Optimization.subspaceProjMatrix Φ * Bseq t ∧
      (∀ u ∈ Φᗮ, Bseq t *ᵥ u.ofLp = β • u.ofLp) ∧
      Φᗮ.starProjection (y t) = Φᗮ.starProjection (y 0) ∧
      y t - y 0 ∈ Φ := by
  have hcnsc : Optimization.IsCnsc f Φ m := (isPaperCnscFin_iff_isCnsc f Φ m).mp hf
  have ho : ∀ k, gradient f (y (k + 1)) - gradient f (y k) ∈ Φ := fun k ↦
    Φ.sub_mem (hcnsc.gradient_mem (y (k + 1))) (hcnsc.gradient_mem (y k))
  exact paper_bfgs_subspace_invariance hβ y α d
    (fun k ↦ gradient f (y (k + 1)) - gradient f (y k)) hstep hd ho hcurv t

/-- Automatic secant curvature condition from CNSC strong convexity (`0 < m`) along `Φ`:
for any nonzero displacement `y₁ - y₀ ∈ Φ`,
`m * ‖y₁ - y₀‖ ^ 2 ≤ (gradient f y₁ - gradient f y₀).ofLp ⬝ᵥ (y₁ - y₀).ofLp` and hence
`0 < (gradient f y₁ - gradient f y₀).ofLp ⬝ᵥ (y₁ - y₀).ofLp`. -/
theorem IsPaperCnscFin.inner_grad_sub_pos {K : ℕ} {f : EuclideanSpace ℝ (Fin K) → ℝ}
    {Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K))} {m : ℝ}
    (hf : IsPaperCnscFin f Φ m) (hm : 0 < m)
    {y₀ y₁ : EuclideanSpace ℝ (Fin K)} (hmem : y₁ - y₀ ∈ Φ) (hne : y₁ ≠ y₀) :
    m * ‖y₁ - y₀‖ ^ 2 ≤ (gradient f y₁ - gradient f y₀).ofLp ⬝ᵥ (y₁ - y₀).ofLp ∧
      0 < (gradient f y₁ - gradient f y₀).ofLp ⬝ᵥ (y₁ - y₀).ofLp := by
  have hcnsc : Optimization.IsCnsc f Φ m := (isPaperCnscFin_iff_isCnsc f Φ m).mp hf
  set s : EuclideanSpace ℝ (Fin K) := y₁ - y₀
  have hproj : Φ.starProjection s = s := Φ.starProjection_eq_self_iff.mpr hmem
  have h1 := hcnsc.sub_ge_inner_add_half_norm_sq y₀ y₁
  have h2 := hcnsc.sub_ge_inner_add_half_norm_sq y₁ y₀
  have hsub2 : y₀ - y₁ = -s := by simp [s]
  rw [show y₁ - y₀ = s from rfl, hproj] at h1
  rw [hsub2, map_neg, norm_neg, hproj, inner_neg_right] at h2
  have hdot : (gradient f y₁ - gradient f y₀).ofLp ⬝ᵥ s.ofLp =
      ⟪gradient f y₁ - gradient f y₀, s⟫_ℝ := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    exact dotProduct_comm _ _
  have hinner_ge : m * ‖s‖ ^ 2 ≤ ⟪gradient f y₁ - gradient f y₀, s⟫_ℝ := by
    rw [inner_sub_left]
    linarith
  have hs_ne : s ≠ 0 := sub_ne_zero.mpr hne
  have hs_sq : 0 < ‖s‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hs_ne)
  rw [hdot]
  exact ⟨hinner_ge, lt_of_lt_of_le (mul_pos hm hs_sq) hinner_ge⟩

/-- **Single-Step Closed-Loop Quasi-Newton + Armijo + BFGS Theorem** under `IsPaperCnscFin`:
given `B.PosDef` commuting with `subspaceProjMatrix Φ` and `gradient f y ≠ 0`, solving the
quadratic subproblem
`Optimization.quasiNewtonQuad f y (gradient f y) (Matrix.toEuclideanCLM (𝕜 := ℝ) B)`,
performing geometric Armijo backtracking (`Optimization.SatisfiesArmijo`), and updating `B` by
primal BFGS automatically yields `dStar ∈ Φ`, `⟪gradient f y, dStar⟫_ℝ < 0`,
`f yNext < f y`, `0 < o ⬝ᵥ (yNext - y)` from CNSC, `BNext.PosDef`, the secant equation, and
projection commutation. -/
theorem paper_cnsc_quasiNewton_bfgs_step {K : ℕ} {f : EuclideanSpace ℝ (Fin K) → ℝ}
    {Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K))} {m : ℝ}
    (hf : IsPaperCnscFin f Φ m) (hm : 0 < m)
    {y : EuclideanSpace ℝ (Fin K)} (hp0 : gradient f y ≠ 0)
    {B : Matrix (Fin K) (Fin K) ℝ} (hB : B.PosDef)
    (hcomm : B * Optimization.subspaceProjMatrix Φ = Optimization.subspaceProjMatrix Φ * B)
    {ξ b α₀ : ℝ} (hξ0 : 0 < ξ) (hξ1 : ξ < 1) (hb0 : 0 < b) (hb1 : b < 1) (hα0 : 0 < α₀) :
    ∃ (dStar : EuclideanSpace ℝ (Fin K)) (c : ℕ),
      let α : ℝ := α₀ * b ^ c
      let yNext : EuclideanSpace ℝ (Fin K) := y + α • dStar
      let o : EuclideanSpace ℝ (Fin K) := gradient f yNext - gradient f y
      let BNext : Matrix (Fin K) (Fin K) ℝ := Optimization.bfgsUpdate B (yNext - y).ofLp o.ofLp
      dStar ∈ Φ ∧
        B *ᵥ dStar.ofLp = -(gradient f y).ofLp ∧
        IsMinOn (Optimization.quasiNewtonQuad f y (gradient f y)
          (Matrix.toEuclideanCLM (𝕜 := ℝ) B)) (Φ : Set (EuclideanSpace ℝ (Fin K))) dStar ∧
        ⟪gradient f y, dStar⟫_ℝ < 0 ∧
        Optimization.SatisfiesArmijo (fun s : ℝ ↦ f (y + s • dStar)) ξ α ∧
        f yNext < f y ∧
        o ∈ Φ ∧
        0 < o.ofLp ⬝ᵥ (yNext - y).ofLp ∧
        BNext.PosDef ∧
        BNext *ᵥ (yNext - y).ofLp = o.ofLp ∧
        BNext * Optimization.subspaceProjMatrix Φ =
          Optimization.subspaceProjMatrix Φ * BNext ∧
        ∀ u ∈ Φᗮ, BNext *ᵥ u.ofLp = B *ᵥ u.ofLp := by
  have hcnsc : Optimization.IsCnsc f Φ m := (isPaperCnscFin_iff_isCnsc f Φ m).mp hf
  obtain ⟨dStar, hdΦ, hBd, hmin, hdesc, _⟩ :=
    Optimization.existsUnique_quasiNewtonDir_matrix f y (hcnsc.gradient_mem y) hB hcomm
  have hdesc_lt : ⟪gradient f y, dStar⟫_ℝ < 0 := hdesc hp0
  obtain ⟨c, harm⟩ := paper_armijo_geometric_termination (hcnsc.differentiable y) hdesc_lt
    hξ1 hb0 hb1 hα0
  refine ⟨dStar, c, ?_⟩
  intro α yNext o BNext
  have hα_pos : 0 < α := harm.1
  have hd_ne : dStar ≠ 0 := fun h0 ↦ by
    rw [h0, inner_zero_right] at hdesc_lt
    exact lt_irrefl 0 hdesc_lt
  have hy_sub : yNext - y = α • dStar := by dsimp [yNext]; module
  have hy_ne : yNext ≠ y := sub_ne_zero.mp (hy_sub ▸ smul_ne_zero hα_pos.ne' hd_ne)
  have hy_mem : yNext - y ∈ Φ := hy_sub ▸ Φ.smul_mem α hdΦ
  have hcurv : 0 < o.ofLp ⬝ᵥ (yNext - y).ofLp := (hf.inner_grad_sub_pos hm hy_mem hy_ne).2
  have ho_mem : o ∈ Φ := Φ.sub_mem (hcnsc.gradient_mem yNext) (hcnsc.gradient_mem y)
  have hupd := Optimization.posDef_bfgsUpdate_subspace hB hcomm hy_mem ho_mem hcurv
  have harm_ineq := (Optimization.satisfiesArmijo_line_iff (hcnsc.differentiable y) ξ α).mp harm
  have hf_lt : f yNext < f y := by
    have hneg : ξ * α * ⟪gradient f y, dStar⟫_ℝ < 0 :=
      mul_neg_of_pos_of_neg (mul_pos hξ0 hα_pos) hdesc_lt
    exact harm_ineq.2.trans_lt (add_lt_of_neg_right (f y) hneg)
  exact ⟨hdΦ, hBd, hmin, hdesc_lt, harm, hf_lt, ho_mem, hcurv, hupd.1, hupd.2.1,
    hupd.2.2.1, hupd.2.2.2⟩

/-- **Full Closed-Loop Quasi-Newton + Armijo + BFGS Trajectory Theorem** under `IsPaperCnscFin`:
when `(y, B, α, d)` couples subproblem minimization (`IsMinOn (quasiNewtonQuad f (y t) (gradient f
(y t)) (Matrix.toEuclideanCLM (𝕜 := ℝ) (B t))) Φ (d t)`), Armijo backtracking
(`Optimization.SatisfiesArmijo`), and primal BFGS updates from `B 0 = β • 1` (`0 < β`),
positive definiteness `(B t).PosDef`, the Newton equation `B t *ᵥ (d t).ofLp = -(gradient f
(y t)).ofLp`, strict secant curvature `0 < o_t ⬝ᵥ s_t`, secant consistency, projection
commutation, orthogonal-complement preservation `B t *ᵥ u.ofLp = β • u.ofLp`, strict objective
descent `f (y (t + 1)) < f (y t)`, and `y t - y 0 ∈ Φ` are ALL proved by induction for every
`t : ℕ`. -/
theorem paper_cnsc_bfgs_closed_loop {K : ℕ} {f : EuclideanSpace ℝ (Fin K) → ℝ}
    {Φ : Submodule ℝ (EuclideanSpace ℝ (Fin K))} {m β : ℝ}
    (hf : IsPaperCnscFin f Φ m) (hm : 0 < m) (hβ : 0 < β)
    (y : ℕ → EuclideanSpace ℝ (Fin K)) (B : ℕ → Matrix (Fin K) (Fin K) ℝ)
    (α : ℕ → ℝ) (d : ℕ → EuclideanSpace ℝ (Fin K)) {ξ : ℝ} (hξ : 0 < ξ)
    (hB0 : B 0 = β • (1 : Matrix (Fin K) (Fin K) ℝ))
    (hBstep : ∀ t, B (t + 1) =
      Optimization.bfgsUpdate (B t) (y (t + 1) - y t).ofLp
        (gradient f (y (t + 1)) - gradient f (y t)).ofLp)
    (hd_min : ∀ t, d t ∈ Φ ∧
      IsMinOn (Optimization.quasiNewtonQuad f (y t) (gradient f (y t))
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (B t)))
        (Φ : Set (EuclideanSpace ℝ (Fin K))) (d t))
    (hstep : ∀ t, y (t + 1) = y t + α t • d t)
    (harm : ∀ t, Optimization.SatisfiesArmijo (fun s : ℝ ↦ f (y t + s • d t)) ξ (α t))
    (hnonstat : ∀ t, gradient f (y t) ≠ 0) (t : ℕ) :
    let o : ℕ → EuclideanSpace ℝ (Fin K) := fun k ↦ gradient f (y (k + 1)) - gradient f (y k)
    (B t).PosDef ∧
      B t *ᵥ (d t).ofLp = -(gradient f (y t)).ofLp ∧
      0 < (o t).ofLp ⬝ᵥ (y (t + 1) - y t).ofLp ∧
      B (t + 1) *ᵥ (y (t + 1) - y t).ofLp = (o t).ofLp ∧
      B t * Optimization.subspaceProjMatrix Φ = Optimization.subspaceProjMatrix Φ * B t ∧
      (∀ u ∈ Φᗮ, B t *ᵥ u.ofLp = β • u.ofLp) ∧
      f (y (t + 1)) < f (y t) ∧
      Φᗮ.starProjection (y t) = Φᗮ.starProjection (y 0) ∧
      y t - y 0 ∈ Φ := by
  have hcnsc : Optimization.IsCnsc f Φ m := (isPaperCnscFin_iff_isCnsc f Φ m).mp hf
  have hstep_advance : ∀ k : ℕ, (B k).PosDef →
      B k * Optimization.subspaceProjMatrix Φ = Optimization.subspaceProjMatrix Φ * B k →
      (∀ u ∈ Φᗮ, B k *ᵥ u.ofLp = β • u.ofLp) →
      Φᗮ.starProjection (y k) = Φᗮ.starProjection (y 0) →
      B k *ᵥ (d k).ofLp = -(gradient f (y k)).ofLp ∧
        0 < (gradient f (y (k + 1)) - gradient f (y k)).ofLp ⬝ᵥ (y (k + 1) - y k).ofLp ∧
        B (k + 1) *ᵥ (y (k + 1) - y k).ofLp =
          (gradient f (y (k + 1)) - gradient f (y k)).ofLp ∧
        f (y (k + 1)) < f (y k) ∧
        (B (k + 1)).PosDef ∧
        B (k + 1) * Optimization.subspaceProjMatrix Φ =
          Optimization.subspaceProjMatrix Φ * B (k + 1) ∧
        (∀ u ∈ Φᗮ, B (k + 1) *ᵥ u.ofLp = β • u.ofLp) ∧
        Φᗮ.starProjection (y (k + 1)) = Φᗮ.starProjection (y 0) := by
    intro k hBk_pos hBk_comm hBk_orth hyk_orth
    obtain ⟨dStar, _, hBdStar, _, hdescStar, hdUniq⟩ :=
      Optimization.existsUnique_quasiNewtonDir_matrix f (y k) (hcnsc.gradient_mem (y k))
        hBk_pos hBk_comm
    have hdk_eq : d k = dStar := hdUniq (d k) (hd_min k).1 (hd_min k).2
    have hBd : B k *ᵥ (d k).ofLp = -(gradient f (y k)).ofLp := hdk_eq ▸ hBdStar
    have hdesc_lt : ⟪gradient f (y k), d k⟫_ℝ < 0 := hdk_eq ▸ hdescStar (hnonstat k)
    have hd_ne : d k ≠ 0 := fun h0 ↦ by
      rw [h0, inner_zero_right] at hdesc_lt
      exact lt_irrefl 0 hdesc_lt
    have harm_k := (Optimization.satisfiesArmijo_line_iff
      (hcnsc.differentiable (y k)) ξ (α k)).mp (harm k)
    have hα_pos : 0 < α k := harm_k.1
    have hy_sub : y (k + 1) - y k = α k • d k := by rw [hstep k]; module
    have hy_ne : y (k + 1) ≠ y k := sub_ne_zero.mp (hy_sub ▸ smul_ne_zero hα_pos.ne' hd_ne)
    have hy_mem : y (k + 1) - y k ∈ Φ := hy_sub ▸ Φ.smul_mem (α k) (hd_min k).1
    have hcurv :
        0 < (gradient f (y (k + 1)) - gradient f (y k)).ofLp ⬝ᵥ (y (k + 1) - y k).ofLp :=
      (hf.inner_grad_sub_pos hm hy_mem hy_ne).2
    have ho_mem : gradient f (y (k + 1)) - gradient f (y k) ∈ Φ :=
      Φ.sub_mem (hcnsc.gradient_mem (y (k + 1))) (hcnsc.gradient_mem (y k))
    have hupd := Optimization.posDef_bfgsUpdate_subspace hBk_pos hBk_comm hy_mem ho_mem hcurv
    have hf_lt : f (y (k + 1)) < f (y k) := by
      have hneg : ξ * α k * ⟪gradient f (y k), d k⟫_ℝ < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hξ hα_pos) hdesc_lt
      have hstep_ineq : f (y k + α k • d k) < f (y k) :=
        harm_k.2.trans_lt (add_lt_of_neg_right (f (y k)) hneg)
      rwa [← hstep k] at hstep_ineq
    refine ⟨hBd, hcurv, ?_, hf_lt, ?_, ?_, ?_, ?_⟩
    · rw [hBstep k]; exact hupd.2.1
    · rw [hBstep k]; exact hupd.1
    · rw [hBstep k]; exact hupd.2.2.1
    · intro u hu; rw [hBstep k]; exact (hupd.2.2.2 u hu).trans (hBk_orth u hu)
    · rw [hstep k, map_add, map_smul, Φ.starProjection_orthogonal_apply_eq_zero (hd_min k).1,
        smul_zero, add_zero, hyk_orth]
  have hinv : ∀ k : ℕ,
      (B k).PosDef ∧
        B k * Optimization.subspaceProjMatrix Φ = Optimization.subspaceProjMatrix Φ * B k ∧
        (∀ u ∈ Φᗮ, B k *ᵥ u.ofLp = β • u.ofLp) ∧
        Φᗮ.starProjection (y k) = Φᗮ.starProjection (y 0) := by
    intro k
    induction k with
    | zero =>
      refine ⟨hB0 ▸ Matrix.PosDef.one.smul hβ, ?_, fun u _ ↦ ?_, rfl⟩
      · rw [hB0]; simp
      · rw [hB0, Matrix.smul_mulVec, Matrix.one_mulVec]
    | succ k ih =>
      have hadv := hstep_advance k ih.1 ih.2.1 ih.2.2.1 ih.2.2.2
      exact ⟨hadv.2.2.2.2.1, hadv.2.2.2.2.2.1, hadv.2.2.2.2.2.2.1, hadv.2.2.2.2.2.2.2⟩
  obtain ⟨hBt_pos, hBt_comm, hBt_orth, hyt_orth⟩ := hinv t
  have hadv := hstep_advance t hBt_pos hBt_comm hBt_orth hyt_orth
  have hy_sub_mem : y t - y 0 ∈ Φ := by
    have horth_zero : Φᗮ.starProjection (y t - y 0) = 0 := by
      rw [map_sub, hyt_orth, sub_self]
    rw [Φ.starProjection_orthogonal_val, sub_eq_zero] at horth_zero
    rw [horth_zero]
    exact Φ.starProjection_apply_mem (y t - y 0)
  exact ⟨hBt_pos, hadv.1, hadv.2.1, hadv.2.2.1, hBt_comm, hBt_orth, hadv.2.2.2.1, hyt_orth,
    hy_sub_mem⟩

end BFGSAndWitness

end Papers.arxiv_2309_06724
