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

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2312_15706.PenaltyConvergence
public import Papers.arxiv_2312_15706.Reformulation

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv

/-!
# Sparse Portfolio Optimization and Polyhedral Application Helpers

Formalization of the polyhedral/affine constraint-qualification helpers, zero-objective local
optimality helper, and Sparse Portfolio Optimization model, mixed-integer equivalence, quadratic
program reformulation, spectral positive definiteness, second-order sufficiency, and piecewise
Huber penalty analysis in Section 7.1 (`\label{Sec:Numerics}`, `\eqref{SPPF}`--`\eqref{PsqSPPF}`,
`\eqref{PortfolioQuadProg}`) of Christian Kanzow and Felix Weiß, *An Exact Penalty Approach for
General $\ell_0$-Sparse Optimization Problems* (`arXiv:2312.15706`,
`main_penalty.tex`):

1. **Affine SP-RCPLD & zero-objective local optimality**: general polyhedral / constant-gradient
   sufficient condition `SparseProgram.hasSPRCPLD_of_const_grad` (implying `HasASRegularity`) and
   `SparseProgram.isLocalMinOn_spo_of_obj_eq_zero`.
2. **Sparse Portfolio Optimization (Section 7.1, `\eqref{SPPF}`--`\eqref{PortfolioQuadProg}`)**:
   - `sppfProgram`, constancy of the $\ell_1$-norm on the feasible simplex, global-minimum
     equivalence with the mixed-integer formulation `\eqref{MIPSPPF}` (`mipSppfObj`,
     `mipSppfFeasible`), and `HasSPRCPLD`/`HasASRegularity` from polyhedral constraints.
   - Exact quadratic reformulation (`portfolioQHat`, `portfolioQuadA`, `portfolioQuadB`,
     `\eqref{PortfolioQuadProg}`), spectral lower bound via `Matrix.IsHermitian.minEigenvalue`,
     positive definiteness of `portfolioQHat` for $|\alpha| < \sqrt{2 \lambda_{\min}}$, uniqueness
     of global minimizers of `Pen(α)`, and second-order sufficiency (`HasSPSOSC` and SOSC for
     `spRefNLP`/`spCpNLP` and `penalizedNLP`).
   - Erratum 4 (`litPortfolioHuber` vs `portfolioHuberPenalty`, L2885--2890): discontinuity,
     non-convexity, and failure of `(P.1)--(P.2)` for the literal `\rho \pm \varepsilon`
     breakpoints at `\rho = 1, \varepsilon = 0.1`, together with the $C^1$ `(P.1)--(P.2)`
     verification for the repaired `\sqrt{2\rho} \pm \varepsilon` breakpoints.

## Main declarations

- `SparseProgram.hasSPRCPLD_of_const_grad`, `SparseProgram.hasASRegularity_of_const_grad`,
  `SparseProgram.isLocalMinOn_spo_of_obj_eq_zero`.
- `sppfProgram`, `l1Norm_eq_one_of_sppfProgram_isFeasible`, `mipSppfObj`, `mipSppfFeasible`,
  `indicatorZ`, `isMinOn_spo_sppfProgram_iff_mipSppf`, `hasSPRCPLD_sppfProgram`,
  `hasASRegularity_sppfProgram`, `portfolioQHat`,
  `portfolioQHat_posDef_of_abs_lt`, `portfolioQHat_posDef`,
  `existsUnique_isQPPrimalOpt_portfolioQuad`, `hasSPSOSC_sppfProgram_of_posDef`,
  `nlpHasSOSCAt_spRef_spCp_sppfProgram_of_posDef`,
  `penalizedNLP_lagrangianSecondDeriv_sppfProgram_pos`,
  `litPortfolioHuber`, `not_continuousAt_litPortfolioHuber`, `not_convexOn_litPortfolioHuber`,
  `not_exists_isSparsePenaltyComponent_litPortfolioHuber`, `portfolioHuberPenalty`,
  `contDiff_portfolioHuberPenalty`, `isSparsePenaltyComponent_portfolioHuberPenalty`.

## Source correspondence

Anchored to `main_penalty.tex` (`\label{Sec:Numerics}`, Sec. 7.1,
`\eqref{SPPF}`, `\eqref{MIPSPPF}`, `\eqref{PsqSPPF}`, `\eqref{PortfolioQuadProg}`, L2753--2890).

## Formalization Notes

- Sec. 7.1.2 (L2885--2890): the piecewise Huber-type penalty writes breakpoints
  `\rho \pm \varepsilon` instead of `\sqrt{2\rho} \pm \varepsilon`; for
  `\rho = 1, \varepsilon = 0.1`, the literal formula has a jump discontinuity at `y = 1.1` and fails
  convexity and `(P.1)--(P.2)` (`not_continuousAt_litPortfolioHuber`,
  `not_convexOn_litPortfolioHuber`,
  `not_exists_isSparsePenaltyComponent_litPortfolioHuber`), whereas the repaired breakpoints
  `\sqrt{2\rho} \pm \varepsilon` satisfy `ContDiff ℝ 1` and `IsSparsePenaltyComponent`
  (`contDiff_portfolioHuberPenalty`, `isSparsePenaltyComponent_portfolioHuberPenalty`).
-/

@[expose] public section

open Filter Set Matrix
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace Papers.arxiv_2312_15706

/-! ### 1. Shared Calculus Helpers, Affine SP-RCPLD, and Zero-Objective Minima -/

section GeneralHelpers

variable {n m p : ℕ}

private lemma toEuclLin_apply {k : ℕ} (Q : Matrix (Fin k) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.toEuclideanLin Q).toContinuousLinearMap x = WithLp.toLp 2 (Q *ᵥ x.ofLp) := rfl

private lemma gradient_inner_const_left_sub (v : EuclideanSpace ℝ (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪v, z⟫_ℝ - c) x = v := by
  have h : HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪v, z⟫_ℝ - c) v x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) v).hasFDerivAt.sub_const c
  exact h.gradient

private lemma gradient_c_sub_inner_left (c : ℝ) (v x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ c - ⟪v, z⟫_ℝ) x = -v := by
  have hf : (fun z : EuclideanSpace ℝ (Fin n) ↦ c - ⟪v, z⟫_ℝ) =
      fun z ↦ c + ⟪-v, z⟫_ℝ := funext fun z ↦ by simp [sub_eq_add_neg]
  have h : HasGradientAt (fun z : EuclideanSpace ℝ (Fin n) ↦ c + ⟪-v, z⟫_ℝ) (-v) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (-v)).hasFDerivAt.const_add c
  rw [hf]
  exact h.gradient

private lemma gradient_coord_sub (k : Fin n) (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k - c) x = EuclideanSpace.single k (1 : ℝ) := by
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ z k - c) =
      fun z ↦ ⟪EuclideanSpace.single k (1 : ℝ), z⟫_ℝ - c := funext fun z ↦ by
    simp [EuclideanSpace.inner_single_left]
  rw [heq]; exact gradient_inner_const_left_sub _ c x

private lemma inner_allOnesVec (x : EuclideanSpace ℝ (Fin n)) :
    ⟪allOnesVec n, x⟫_ℝ = ∑ i : Fin n, x i := by
  simp [PiLp.inner_apply]

private lemma euclidean_inner_eq_dotProduct' (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = u.ofLp ⬝ᵥ v.ofLp := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private lemma dotProduct_mulVec_symm {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (x y : Fin n → ℝ) : x ⬝ᵥ (Q *ᵥ y) = y ⬝ᵥ (Q *ᵥ x) := by
  calc x ⬝ᵥ (Q *ᵥ y) = (x ᵥ* Q) ⬝ᵥ y := dotProduct_mulVec x Q y
    _ = (Qᵀ *ᵥ x) ⬝ᵥ y := by rw [← mulVec_transpose]
    _ = (Q *ᵥ x) ⬝ᵥ y := by
        have hqt : Qᵀ = Q := by
          ext i j; simpa [Matrix.conjTranspose] using congr_fun (congr_fun hQ.eq i) j
        rw [hqt]
    _ = y ⬝ᵥ (Q *ᵥ x) := dotProduct_comm _ _

private noncomputable def quadFormFDerivMap (Q : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] StrongDual ℝ (EuclideanSpace ℝ (Fin n)) :=
  ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).toContinuousLinearMap).comp
    ((Matrix.toEuclideanLin Q).toContinuousLinearMap +
      (Matrix.toEuclideanLin Qᵀ).toContinuousLinearMap)

private lemma quadFormFDerivMap_apply (Q : Matrix (Fin n) (Fin n) ℝ)
    (x dx : EuclideanSpace ℝ (Fin n)) :
    quadFormFDerivMap Q x dx = dx.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) + x.ofLp ⬝ᵥ (Q *ᵥ dx.ofLp) := by
  simp only [quadFormFDerivMap, ContinuousLinearMap.comp_apply, add_apply, toEuclLin_apply]
  change InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (WithLp.toLp 2 (Q *ᵥ x.ofLp) + WithLp.toLp 2 (Qᵀ *ᵥ x.ofLp)) dx = _
  rw [InnerProductSpace.toDual_apply_apply, inner_add_left,
    euclidean_inner_eq_dotProduct', euclidean_inner_eq_dotProduct',
    WithLp.ofLp_toLp, WithLp.ofLp_toLp, mulVec_transpose, ← dotProduct_mulVec,
    dotProduct_comm (Q *ᵥ x.ofLp) dx.ofLp]

private lemma hasFDerivAt_quadForm (Q : Matrix (Fin n) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp))
      (quadFormFDerivMap Q x) x := by
  let L := (Matrix.toEuclideanLin Q).toContinuousLinearMap
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp)) =
      fun z ↦ ⟪z, L z⟫_ℝ := funext fun z ↦ by
    rw [euclidean_inner_eq_dotProduct', toEuclLin_apply, WithLp.ofLp_toLp]
  rw [heq]
  have hc := ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).hasFDerivAt
    (x, L x)).comp x ((hasFDerivAt_id x).prodMk L.hasFDerivAt)
  refine hc.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro dx
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, IsBoundedBilinearMap.deriv_apply]
  rw [quadFormFDerivMap_apply, euclidean_inner_eq_dotProduct', euclidean_inner_eq_dotProduct']
  have hLx : (L x).ofLp = Q *ᵥ x.ofLp := rfl
  have hLdx : (L dx).ofLp = Q *ᵥ dx.ofLp := rfl
  rw [hLx, hLdx, add_comm]

private lemma contDiff_quadForm (Q : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp)) := by
  let L := (Matrix.toEuclideanLin Q).toContinuousLinearMap
  have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp)) =
      fun z ↦ ⟪z, L z⟫_ℝ := funext fun z ↦ by
    rw [euclidean_inner_eq_dotProduct', toEuclLin_apply, WithLp.ofLp_toLp]
  rw [heq]
  exact (isBoundedBilinearMap_inner (𝕜 := ℝ)
    (E := EuclideanSpace ℝ (Fin n))).contDiff.comp (contDiff_id.prodMk L.contDiff)

private lemma second_fderiv_quadForm (Q : Matrix (Fin n) (Fin n) ℝ)
    (x d₁ d₂ : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp)) y)
        x d₁ d₂ =
      d₂.ofLp ⬝ᵥ (Q *ᵥ d₁.ofLp) + d₁.ofLp ⬝ᵥ (Q *ᵥ d₂.ofLp) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp)) y) =
      ⇑(quadFormFDerivMap Q) := funext fun y ↦ (hasFDerivAt_quadForm Q y).fderiv
  rw [heq, (quadFormFDerivMap Q).hasFDerivAt.fderiv, quadFormFDerivMap_apply]

/-- **Polyhedral / constant-gradient sufficient condition for SP-RCPLD**: if every constraint
gradient $\nabla g_i$ and $\nabla h_j$ of `P` is constant on `EuclideanSpace ℝ (Fin n)`, then
`P.HasSPRCPLD xStar` holds at every `xStar`. -/
theorem SparseProgram.hasSPRCPLD_of_const_grad (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hIneq : ∀ i x, ∇ (P.ineqCon i) x = ∇ (P.ineqCon i) xStar)
    (hEq : ∀ j x, ∇ (P.eqCon j) x = ∇ (P.eqCon j) xStar) : P.HasSPRCPLD xStar := by
  rw [P.hasSPRCPLD_iff]
  refine ⟨Set.univ, Filter.univ_mem, fun x _ ↦ ?_, fun I₁ I₂ _ _ J _ hpos x _ ↦ ?_⟩
  · have hfun : Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) x)
        (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ)) =
        Sum.elim (fun j : Fin p ↦ ∇ (P.eqCon j) xStar)
          (fun k : {k : Fin n // xStar k = 0} ↦ EuclideanSpace.single k.1 (1 : ℝ)) := by
      funext u; cases u with | inl j => exact hEq j x | inr _ => rfl
    rw [hfun]
  · rw [Optimization.isPosLinearDependent_iff] at hpos
    rcases hpos with ⟨μ, lam, _, hne, hsum⟩
    intro hli
    rw [Fintype.linearIndependent_iff] at hli
    have hsum_x : ∑ w : (↥I₁ ⊕ ↥I₂) ⊕ ↥J, Sum.elim μ lam w •
        Sum.elim (Sum.elim (fun j : ↥I₁ ↦ ∇ (P.eqCon j.1) x)
          (fun k : ↥I₂ ↦ EuclideanSpace.single k.1.1 (1 : ℝ)))
          (fun i : ↥J ↦ ∇ (P.ineqCon i.1) x) w = 0 := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
      have h1 : ∑ j : ↥I₁, μ (Sum.inl j) • ∇ (P.eqCon j.1) x =
          ∑ j : ↥I₁, μ (Sum.inl j) • ∇ (P.eqCon j.1) xStar :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hEq j.1 x]
      have h2 : ∑ i : ↥J, lam i • ∇ (P.ineqCon i.1) x =
          ∑ i : ↥J, lam i • ∇ (P.ineqCon i.1) xStar :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hIneq i.1 x]
      rw [Fintype.sum_sum_type] at hsum
      simp only [Sum.elim_inl, Sum.elim_inr] at hsum ⊢
      rw [h1, h2]; exact hsum
    have hz := hli (Sum.elim μ lam) hsum_x
    rcases hne with hμ | hlam
    · exact hμ (funext fun u ↦ hz (Sum.inl u))
    · exact hlam (funext fun i ↦ hz (Sum.inr i))

/-- Constant-gradient $C^1$ sparse programs automatically satisfy `HasASRegularity`. -/
theorem SparseProgram.hasASRegularity_of_const_grad (P : SparseProgram n m p)
    (xStar : EuclideanSpace ℝ (Fin n))
    (hIneqC : ∀ i, ContDiffAt ℝ 1 (P.ineqCon i) xStar)
    (hEqC : ∀ j, ContDiffAt ℝ 1 (P.eqCon j) xStar)
    (hIneq : ∀ i x, ∇ (P.ineqCon i) x = ∇ (P.ineqCon i) xStar)
    (hEq : ∀ j x, ∇ (P.eqCon j) x = ∇ (P.eqCon j) xStar) : P.HasASRegularity xStar :=
  (P.hasSPRCPLD_of_const_grad xStar hIneq hEq).hasASRegularity_of_contDiffAt hEqC hIneqC

/-- **Zero-objective local optimality (Sec. 7.2, L2920--2922)**: whenever `P.obj ≡ 0` and
`0 ≤ ρ`, every feasible point of `P` is already a local minimizer of `spoObj P.obj ρ`. -/
theorem SparseProgram.isLocalMinOn_spo_of_obj_eq_zero (P : SparseProgram n m p)
    (hobj : ∀ x, P.obj x = 0) {ρ : ℝ} (hρ : 0 ≤ ρ) {x : EuclideanSpace ℝ (Fin n)} :
    IsLocalMinOn (spoObj P.obj ρ) P.feasibleSet x := by
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [eventually_l0Norm_ge x] with z hge _
  simp only [spoObj_apply, hobj, zero_add]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hge) hρ

end GeneralHelpers

/-! ### 2. Sparse Portfolio Optimization (Section 7.1, L2753--2890) -/

section SparsePortfolio

section PortfolioModel

variable {n : ℕ}

/-- Sparse portfolio optimization problem `\eqref{SPPF}` (L2761--2768):
$\min_x x^\top Q x + \rho \|x\|_0$ subject to $e^\top x = 1$, $\mu^\top x \ge s$, and
$0 \le x \le u$. -/
noncomputable def sppfProgram (Q : Matrix (Fin n) (Fin n) ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (s : ℝ) (u : Fin n → ℝ) : SparseProgram n (n + 1) 1 where
  obj := fun x ↦ x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp)
  ineqCon := Fin.cases (fun x ↦ s - ⟪μ, x⟫_ℝ) (fun i x ↦ x i - u i)
  eqCon := fun _ x ↦ ⟪allOnesVec n, x⟫_ℝ - 1

@[simp, grind =] lemma sppfProgram_obj (Q : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (s : ℝ) (u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (sppfProgram Q μ s u).obj x = x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) := rfl

@[simp, grind =] lemma sppfProgram_ineqCon_zero (Q : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (s : ℝ) (u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (sppfProgram Q μ s u).ineqCon 0 x = s - ⟪μ, x⟫_ℝ := rfl

@[simp, grind =] lemma sppfProgram_ineqCon_succ (Q : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (s : ℝ) (u : Fin n → ℝ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (sppfProgram Q μ s u).ineqCon i.succ x = x i - u i := rfl

@[simp, grind =] lemma sppfProgram_eqCon (Q : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (s : ℝ) (u : Fin n → ℝ) (j : Fin 1)
    (x : EuclideanSpace ℝ (Fin n)) :
    (sppfProgram Q μ s u).eqCon j x = ⟪allOnesVec n, x⟫_ℝ - 1 := rfl

/-- Explicit feasibility characterization of `sppfProgram Q μ s u`. -/
theorem isFeasible_sppfProgram_iff (Q : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (s : ℝ) (u : Fin n → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (sppfProgram Q μ s u).IsFeasible x ↔
      s ≤ ⟪μ, x⟫_ℝ ∧ (∀ i, x i ≤ u i) ∧ (∑ i : Fin n, x i = 1) ∧ (∀ i, 0 ≤ x i) := by
  rw [SparseProgram.isFeasible_iff, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [sppfProgram_ineqCon_zero, sppfProgram_ineqCon_succ, sppfProgram_eqCon,
    inner_allOnesVec, sub_nonpos, sub_eq_zero]
  tauto

/-- **Remark (L2772--2774)**: on `(sppfProgram Q μ s u).feasibleSet`, the $\ell_1$-norm equals
the constant `1`, so adding an $\ell_1$-penalty does not alter the set of minimizers. -/
theorem l1Norm_eq_one_of_sppfProgram_isFeasible {Q : Matrix (Fin n) (Fin n) ℝ}
    {μ : EuclideanSpace ℝ (Fin n)} {s : ℝ} {u : Fin n → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : (sppfProgram Q μ s u).IsFeasible x) :
    ∑ i : Fin n, |x i| = 1 := by
  obtain ⟨_, _, hsum, hx_nn⟩ := (isFeasible_sppfProgram_iff Q μ s u x).mp hx
  rw [Finset.sum_congr rfl fun i _ ↦ abs_of_nonneg (hx_nn i), hsum]

/-- Minimizers of `f(x) + ρ ‖x‖₁` coincide with minimizers of `f(x)` over the portfolio
simplex `(sppfProgram Q μ s u).feasibleSet`. -/
theorem isMinOn_add_l1Norm_iff_of_sppfProgram (f : EuclideanSpace ℝ (Fin n) → ℝ) (ρ : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (μ : EuclideanSpace ℝ (Fin n)) (s : ℝ) (u : Fin n → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : (sppfProgram Q μ s u).IsFeasible x) :
    IsMinOn (fun z ↦ f z + ρ * ∑ i : Fin n, |z i|) (sppfProgram Q μ s u).feasibleSet x ↔
      IsMinOn f (sppfProgram Q μ s u).feasibleSet x := by
  have h1 := l1Norm_eq_one_of_sppfProgram_isFeasible hx
  refine ⟨fun hmin z hz ↦ ?_, fun hmin z hz ↦ ?_⟩
  · have hle := hmin hz
    have h2 := l1Norm_eq_one_of_sppfProgram_isFeasible hz
    change f x + ρ * ∑ i : Fin n, |x i| ≤ f z + ρ * ∑ i : Fin n, |z i| at hle
    rw [h1, h2] at hle
    exact le_of_add_le_add_right hle
  · have h2 := l1Norm_eq_one_of_sppfProgram_isFeasible hz
    change f x + ρ * ∑ i : Fin n, |x i| ≤ f z + ρ * ∑ i : Fin n, |z i|
    rw [h1, h2]
    exact add_le_add (hmin hz) le_rfl

/-- Objective of the mixed-integer quadratic program `\eqref{MIPSPPF}` (L2778--2780). -/
def mipSppfObj (Q : Matrix (Fin n) (Fin n) ℝ) (ρ : ℝ)
    (w : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) : ℝ :=
  w.1.ofLp ⬝ᵥ (Q *ᵥ w.1.ofLp) + ρ * ∑ i : Fin n, w.2 i

/-- Feasible set of the mixed-integer quadratic program `\eqref{MIPSPPF}` (L2778--2780). -/
def mipSppfFeasible (μ : EuclideanSpace ℝ (Fin n)) (s : ℝ) (u : Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × (Fin n → ℝ)) :=
  {w | (∑ i : Fin n, w.1 i = 1) ∧ s ≤ ⟪μ, w.1⟫_ℝ ∧
    (∀ i, 0 ≤ w.1 i ∧ w.1 i ≤ u i * w.2 i) ∧ (∀ i, w.2 i = 0 ∨ w.2 i = 1)}

/-- Canonical binary support indicator $z(x) \in \{0, 1\}^n$ with $z_i = 1$ iff $x_i \ne 0$. -/
noncomputable def indicatorZ (x : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  fun i ↦ by classical exact if x i = 0 then 0 else 1

@[simp, grind =] lemma indicatorZ_apply_of_eq_zero {x : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hx : x i = 0) : indicatorZ x i = 0 := by classical simp [indicatorZ, hx]

@[simp, grind =] lemma indicatorZ_apply_of_ne_zero {x : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hx : x i ≠ 0) : indicatorZ x i = 1 := by classical simp [indicatorZ, hx]

private lemma sum_indicatorZ_eq_l0Norm (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, indicatorZ x i = (EuclideanSpace.l0Norm x : ℝ) := by
  classical
  rw [EuclideanSpace.l0Norm_def, Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hx : x i = 0 <;> simp [hx]

/-- Global-minimum equivalence between `(SPPF)` and `(MIPSPPF)` (L2776--2780): for `0 ≤ u` and
`0 ≤ ρ`, `xStar` is a feasible global minimizer of `(SPPF)` iff `(xStar, indicatorZ xStar)` is a
feasible global minimizer of `(MIPSPPF)`. -/
theorem isMinOn_spo_sppfProgram_iff_mipSppf {Q : Matrix (Fin n) (Fin n) ℝ}
    {μ : EuclideanSpace ℝ (Fin n)} {s ρ : ℝ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hρ : 0 ≤ ρ) (xStar : EuclideanSpace ℝ (Fin n)) :
    ((sppfProgram Q μ s u).IsFeasible xStar ∧
      IsMinOn (spoObj (sppfProgram Q μ s u).obj ρ) (sppfProgram Q μ s u).feasibleSet xStar) ↔
      ((xStar, indicatorZ xStar) ∈ mipSppfFeasible μ s u ∧
        IsMinOn (mipSppfObj Q ρ) (mipSppfFeasible μ s u) (xStar, indicatorZ xStar)) := by
  have hobj_eq : ∀ x : EuclideanSpace ℝ (Fin n),
      mipSppfObj Q ρ (x, indicatorZ x) = spoObj (sppfProgram Q μ s u).obj ρ x := fun x ↦ by
    simp only [mipSppfObj, spoObj_apply, sppfProgram_obj, sum_indicatorZ_eq_l0Norm]
  have hfeas_ind : ∀ {x : EuclideanSpace ℝ (Fin n)},
      (sppfProgram Q μ s u).IsFeasible x → (x, indicatorZ x) ∈ mipSppfFeasible μ s u := by
    intro x hx
    obtain ⟨hs, hxu, hsum, hx0⟩ := (isFeasible_sppfProgram_iff Q μ s u x).mp hx
    refine ⟨hsum, hs, fun i ↦ ⟨hx0 i, ?_⟩, fun i ↦ ?_⟩
    · by_cases hxi : x i = 0
      · simp [hxi]
      · simp [hxi, hxu i]
    · by_cases hxi : x i = 0 <;> simp [hxi]
  have hfeas_proj : ∀ {x : EuclideanSpace ℝ (Fin n)} {z : Fin n → ℝ},
      (x, z) ∈ mipSppfFeasible μ s u → (sppfProgram Q μ s u).IsFeasible x := by
    rintro x z ⟨hsum, hs, hbound, hz01⟩
    dsimp only at hbound hz01
    refine (isFeasible_sppfProgram_iff Q μ s u x).mpr ⟨hs, fun i ↦ ?_, hsum, fun i ↦ (hbound i).1⟩
    rcases hz01 i with h0 | h1
    · have := (hbound i).2; rw [h0, mul_zero] at this; exact this.trans (hu i)
    · have := (hbound i).2; rwa [h1, mul_one] at this
  constructor
  · rintro ⟨hxStar, hmin⟩
    refine ⟨hfeas_ind hxStar, ?_⟩
    rintro ⟨x, z⟩ hxzm
    have hx_feas : (sppfProgram Q μ s u).IsFeasible x := hfeas_proj hxzm
    rcases hxzm with ⟨_, _, hbound, hz01⟩
    dsimp only at hbound hz01
    have hle_z : ∀ i : Fin n, indicatorZ x i ≤ z i := fun i ↦ by
      by_cases hxi : x i = 0
      · rw [indicatorZ_apply_of_eq_zero hxi]
        rcases hz01 i with h0 | h1
        · rw [h0]
        · rw [h1]; norm_num
      · rw [indicatorZ_apply_of_ne_zero hxi]
        have hx_pos : 0 < x i := lt_of_le_of_ne (hbound i).1 (Ne.symm hxi)
        rcases hz01 i with h0 | h1
        · exfalso; have hle0 := (hbound i).2; rw [h0, mul_zero] at hle0; linarith
        · rw [h1]
    calc mipSppfObj Q ρ (xStar, indicatorZ xStar)
        = spoObj (sppfProgram Q μ s u).obj ρ xStar := hobj_eq xStar
      _ ≤ spoObj (sppfProgram Q μ s u).obj ρ x := hmin hx_feas
      _ = mipSppfObj Q ρ (x, indicatorZ x) := (hobj_eq x).symm
      _ ≤ mipSppfObj Q ρ (x, z) := by
          simp only [mipSppfObj]
          gcongr with i _; exact hle_z i
  · rintro ⟨hmem, hmin⟩
    refine ⟨hfeas_proj hmem, fun x hx ↦ ?_⟩
    calc spoObj (sppfProgram Q μ s u).obj ρ xStar
        = mipSppfObj Q ρ (xStar, indicatorZ xStar) := (hobj_eq xStar).symm
      _ ≤ mipSppfObj Q ρ (x, indicatorZ x) := hmin (hfeas_ind hx)
      _ = spoObj (sppfProgram Q μ s u).obj ρ x := hobj_eq x

/-- Any global minimizer `(xStar, zStar)` of `(MIPSPPF)` projects to a global minimizer `xStar`
of `(SPPF)` (and when `0 < ρ`, `zStar = indicatorZ xStar`). -/
theorem isMinOn_spo_sppfProgram_of_isMinOn_mipSppf {Q : Matrix (Fin n) (Fin n) ℝ}
    {μ : EuclideanSpace ℝ (Fin n)} {s ρ : ℝ} {u : Fin n → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hρ : 0 ≤ ρ) {xStar : EuclideanSpace ℝ (Fin n)} {zStar : Fin n → ℝ}
    (hw_mem : (xStar, zStar) ∈ mipSppfFeasible μ s u)
    (hw_min : IsMinOn (mipSppfObj Q ρ) (mipSppfFeasible μ s u) (xStar, zStar)) :
    (sppfProgram Q μ s u).IsFeasible xStar ∧
      IsMinOn (spoObj (sppfProgram Q μ s u).obj ρ) (sppfProgram Q μ s u).feasibleSet xStar ∧
      (0 < ρ → zStar = indicatorZ xStar) := by
  rcases hw_mem with ⟨hsum, hs, hbound, hz01⟩
  dsimp only at hbound hz01
  have hxStar : (sppfProgram Q μ s u).IsFeasible xStar :=
    (isFeasible_sppfProgram_iff Q μ s u xStar).mpr ⟨hs, fun i ↦ by
      rcases hz01 i with h0 | h1
      · have := (hbound i).2; rw [h0, mul_zero] at this; exact this.trans (hu i)
      · have := (hbound i).2; rwa [h1, mul_one] at this,
      hsum, fun i ↦ (hbound i).1⟩
  have hle_z : ∀ i : Fin n, indicatorZ xStar i ≤ zStar i := fun i ↦ by
    by_cases hxi : xStar i = 0
    · rw [indicatorZ_apply_of_eq_zero hxi]
      rcases hz01 i with h0 | h1
      · rw [h0]
      · rw [h1]; norm_num
    · rw [indicatorZ_apply_of_ne_zero hxi]
      have hx_pos : 0 < xStar i := lt_of_le_of_ne (hbound i).1 (Ne.symm hxi)
      rcases hz01 i with h0 | h1
      · exfalso; have := (hbound i).2; rw [h0, mul_zero] at this; linarith
      · rw [h1]
  have hind_mem : (xStar, indicatorZ xStar) ∈ mipSppfFeasible μ s u := by
    obtain ⟨hs', hxu', hsum', hx0'⟩ := (isFeasible_sppfProgram_iff Q μ s u xStar).mp hxStar
    refine ⟨hsum', hs', fun i ↦ ⟨hx0' i, ?_⟩, fun i ↦ ?_⟩
    · by_cases hxi : xStar i = 0 <;> simp [hxi, hxu' i]
    · by_cases hxi : xStar i = 0 <;> simp [hxi]
  have hsum_le : ∑ i : Fin n, indicatorZ xStar i ≤ ∑ i : Fin n, zStar i :=
    Finset.sum_le_sum fun i _ ↦ hle_z i
  have hw_le_ind : mipSppfObj Q ρ (xStar, zStar) ≤ mipSppfObj Q ρ (xStar, indicatorZ xStar) :=
    hw_min hind_mem
  have hobj_z_eq : mipSppfObj Q ρ (xStar, zStar) = mipSppfObj Q ρ (xStar, indicatorZ xStar) :=
    le_antisymm hw_le_ind (by
      simp only [mipSppfObj]
      linarith [mul_le_mul_of_nonneg_left hsum_le hρ])
  have hspo_min : IsMinOn (spoObj (sppfProgram Q μ s u).obj ρ)
      (sppfProgram Q μ s u).feasibleSet xStar :=
    ((isMinOn_spo_sppfProgram_iff_mipSppf hu hρ xStar).mpr
      ⟨hind_mem, fun w hw ↦ hobj_z_eq ▸ hw_min hw⟩).2
  refine ⟨hxStar, hspo_min, fun hρ_pos ↦ funext fun i ↦ ?_⟩
  · have hsum_eq : ∑ j : Fin n, indicatorZ xStar j = ∑ j : Fin n, zStar j := by
      simp only [mipSppfObj] at hobj_z_eq
      exact (mul_right_inj' hρ_pos.ne').mp (by linarith)
    have hdiff_nn : ∀ j ∈ (Finset.univ : Finset (Fin n)), 0 ≤ zStar j - indicatorZ xStar j :=
      fun j _ ↦ sub_nonneg.mpr (hle_z j)
    have hsum0 : ∑ j : Fin n, (zStar j - indicatorZ xStar j) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hi0 := (Finset.sum_eq_zero_iff_of_nonneg hdiff_nn).mp hsum0 i (Finset.mem_univ i)
    linarith

private lemma sppfProgram_contDiff (Q : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (s : ℝ) (u : Fin n → ℝ) :
    ContDiff ℝ ⊤ (sppfProgram Q μ s u).obj ∧
      (∀ i, ContDiff ℝ ⊤ ((sppfProgram Q μ s u).ineqCon i)) ∧
      (∀ j, ContDiff ℝ ⊤ ((sppfProgram Q μ s u).eqCon j)) := by
  refine ⟨contDiff_quadForm Q, fun i ↦ ?_, fun j ↦ ?_⟩
  · refine Fin.cases ?_ (fun k ↦ ?_) i
    · change ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin n) ↦ s - ⟪μ, z⟫_ℝ)
      exact contDiff_const.sub (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) μ).contDiff
    · change ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k - u k)
      exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.sub contDiff_const
  · change ContDiff ℝ ⊤ (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪allOnesVec n, z⟫_ℝ - 1)
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (allOnesVec n)).contDiff.sub contDiff_const

/-- **Polyhedrality gives SP-RCPLD (L2786)**: every `sppfProgram Q μ s u` satisfies
`HasSPRCPLD` at every `xStar : EuclideanSpace ℝ (Fin n)`. -/
theorem hasSPRCPLD_sppfProgram (Q : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (s : ℝ) (u : Fin n → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    (sppfProgram Q μ s u).HasSPRCPLD xStar := by
  refine (sppfProgram Q μ s u).hasSPRCPLD_of_const_grad xStar (fun i x ↦ ?_) (fun j x ↦ ?_)
  · refine Fin.cases ?_ (fun k ↦ ?_) i
    · exact (gradient_c_sub_inner_left s μ x).trans (gradient_c_sub_inner_left s μ xStar).symm
    · exact (gradient_coord_sub k (u k) x).trans (gradient_coord_sub k (u k) xStar).symm
  · exact (gradient_inner_const_left_sub (allOnesVec n) 1 x).trans
      (gradient_inner_const_left_sub (allOnesVec n) 1 xStar).symm

/-- **Polyhedrality gives AS-regularity (L2786)**: every `sppfProgram Q μ s u` satisfies
`HasASRegularity` at every `xStar : EuclideanSpace ℝ (Fin n)`. -/
theorem hasASRegularity_sppfProgram (Q : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (s : ℝ) (u : Fin n → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    (sppfProgram Q μ s u).HasASRegularity xStar :=
  (hasSPRCPLD_sppfProgram Q μ s u xStar).hasASRegularity_of_contDiffAt
    (fun j ↦ ((sppfProgram_contDiff Q μ s u).2.2 j).of_le le_top |>.contDiffAt)
    (fun i ↦ ((sppfProgram_contDiff Q μ s u).2.1 i).of_le le_top |>.contDiffAt)

end PortfolioModel

section PortfolioQP

variable {n : ℕ}

/-- Block Hessian $\hat{Q} = \frac{1}{2} \begin{pmatrix} 2Q & \alpha I \\ \alpha I & I
\end{pmatrix}$ from `\eqref{PortfolioQuadProg}` (L2805--2809). -/
noncomputable def portfolioQHat (Q : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  (1 / 2 : ℝ) • Matrix.fromBlocks ((2 : ℝ) • Q) (α • 1) (α • 1) 1

lemma portfolioQHat_def (Q : Matrix (Fin n) (Fin n) ℝ) (α : ℝ) :
    portfolioQHat Q α =
      (1 / 2 : ℝ) • Matrix.fromBlocks ((2 : ℝ) • Q) (α • 1) (α • 1) 1 := rfl

lemma portfolioQHat_isHermitian {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) (α : ℝ) :
    (portfolioQHat Q α).IsHermitian := by
  rw [portfolioQHat_def]
  have hb : (Matrix.fromBlocks ((2 : ℝ) • Q) (α • (1 : Matrix (Fin n) (Fin n) ℝ))
      (α • 1) 1).IsHermitian := by
    refine Matrix.IsHermitian.fromBlocks ?_ ?_ Matrix.isHermitian_one
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hQ.eq]
    · rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, hb.eq]

private lemma dotProduct_mulVec_portfolioQHat (Q : Matrix (Fin n) (Fin n) ℝ) (α : ℝ)
    (x y : Fin n → ℝ) :
    Sum.elim x y ⬝ᵥ (portfolioQHat Q α *ᵥ Sum.elim x y) =
      (x ⬝ᵥ (Q *ᵥ x) - (α ^ 2 / 2) * (x ⬝ᵥ x)) +
        (1 / 2 : ℝ) * ((y + α • x) ⬝ᵥ (y + α • x)) := by
  have hmul : Matrix.fromBlocks ((2 : ℝ) • Q) (α • (1 : Matrix (Fin n) (Fin n) ℝ)) (α • 1) 1 *ᵥ
      Sum.elim x y =
      Sum.elim (((2 : ℝ) • Q) *ᵥ x + (α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ y)
        ((α • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ x + 1 *ᵥ y) := by
    simpa [Sum.elim_comp_inl_inr] using
      Matrix.fromBlocks_mulVec ((2 : ℝ) • Q) (α • (1 : Matrix (Fin n) (Fin n) ℝ))
        (α • (1 : Matrix (Fin n) (Fin n) ℝ)) 1 (Sum.elim x y)
  have hdot_elim : ∀ a b c d : Fin n → ℝ, Sum.elim a b ⬝ᵥ Sum.elim c d = a ⬝ᵥ c + b ⬝ᵥ d :=
    fun a b c d ↦ by simp [dotProduct, Fintype.sum_sum_type]
  simp only [portfolioQHat_def, smul_mulVec, hmul, dotProduct_smul, smul_eq_mul, hdot_elim]
  simp only [one_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, add_dotProduct,
    smul_dotProduct, dotProduct_comm y x]
  ring

/-- Linear objective vector `(0, -\sqrt{2\rho} e)` in `\eqref{PortfolioQuadProg}`. -/
noncomputable def portfolioQuadG (n : ℕ) (ρ : ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim 0 (fun _ ↦ -Real.sqrt (2 * ρ))

/-- Constraint matrix for the polyhedral feasible set of `\eqref{PortfolioQuadProg}`:
`e^T x ≤ 1`, `-e^T x ≤ -1`, `-μ^T x ≤ -s`, `-x ≤ 0`, `x ≤ u`, and `-y ≤ 0`. -/
noncomputable def portfolioQuadA (μ : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin 3 ⊕ Fin n ⊕ Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl r0, Sum.inl j => if r0 = 0 then 1 else if r0 = 1 then -1 else -μ j
    | Sum.inl _, Sum.inr _ => 0
    | Sum.inr (Sum.inl k), Sum.inl j => if j = k then -1 else 0
    | Sum.inr (Sum.inl _), Sum.inr _ => 0
    | Sum.inr (Sum.inr (Sum.inl k)), Sum.inl j => if j = k then 1 else 0
    | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr _ => 0
    | Sum.inr (Sum.inr (Sum.inr _)), Sum.inl _ => 0
    | Sum.inr (Sum.inr (Sum.inr k)), Sum.inr j => if j = k then -1 else 0

/-- Right-hand side vector for `portfolioQuadA`. -/
def portfolioQuadB (s : ℝ) (u : Fin n → ℝ) : Fin 3 ⊕ Fin n ⊕ Fin n ⊕ Fin n → ℝ :=
  Sum.elim ![1, -1, -s] (Sum.elim 0 (Sum.elim u 0))

/-- Equivalence between `Optimization.IsQPFeasible (portfolioQuadA μ) (portfolioQuadB s u)` and
feasibility for `(sppfProgram Q μ s u).penalizedNLP pen α`. -/
theorem isQPFeasible_portfolioQuad_iff (Q : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (s : ℝ) (u : Fin n → ℝ) (pen : Fin n → ℝ → ℝ) (α : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    Optimization.IsQPFeasible (portfolioQuadA μ) (portfolioQuadB s u) (Sum.elim x.ofLp y.ofLp) ↔
      ((sppfProgram Q μ s u).penalizedNLP pen α).IsFeasible (x, y) := by
  rw [Optimization.isQPFeasible_iff, SparseProgram.isFeasible_penalizedNLP_iff,
    SparseProgram.mem_feasibleSet_iff, isFeasible_sppfProgram_iff]
  simp only [Sum.forall]
  have hfin3 : ∀ P : Fin 3 → Prop, (∀ r : Fin 3, P r) ↔ P 0 ∧ P 1 ∧ P 2 := fun P ↦
    ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ r ↦ by fin_cases r <;> assumption⟩
  rw [hfin3]
  have h0 : (portfolioQuadA μ *ᵥ Sum.elim x.ofLp y.ofLp) (Sum.inl 0) = ∑ j : Fin n, x j := by
    simp [portfolioQuadA, mulVec, dotProduct]
  have h1 : (portfolioQuadA μ *ᵥ Sum.elim x.ofLp y.ofLp) (Sum.inl 1) = -∑ j : Fin n, x j := by
    simp [portfolioQuadA, mulVec, dotProduct, Finset.sum_neg_distrib]
  have h2 : (portfolioQuadA μ *ᵥ Sum.elim x.ofLp y.ofLp) (Sum.inl 2) = -⟪μ, x⟫_ℝ := by
    simp [portfolioQuadA, mulVec, dotProduct, PiLp.inner_apply, Finset.sum_neg_distrib, mul_comm]
  have h3 : ∀ k : Fin n,
      (portfolioQuadA μ *ᵥ Sum.elim x.ofLp y.ofLp) (Sum.inr (Sum.inl k)) = -x k := fun k ↦ by
    simp [portfolioQuadA, mulVec, dotProduct]
  have h4 : ∀ k : Fin n,
      (portfolioQuadA μ *ᵥ Sum.elim x.ofLp y.ofLp) (Sum.inr (Sum.inr (Sum.inl k))) = x k :=
    fun k ↦ by simp [portfolioQuadA, mulVec, dotProduct]
  have h5 : ∀ k : Fin n,
      (portfolioQuadA μ *ᵥ Sum.elim x.ofLp y.ofLp) (Sum.inr (Sum.inr (Sum.inr k))) = -y k :=
    fun k ↦ by simp [portfolioQuadA, mulVec, dotProduct]
  have hb0 : (![1, -1, -s] : Fin 3 → ℝ) 0 = 1 := rfl
  have hb1 : (![1, -1, -s] : Fin 3 → ℝ) 1 = -1 := rfl
  have hb2 : (![1, -1, -s] : Fin 3 → ℝ) 2 = -s := rfl
  simp only [h0, h1, h2, h3, h4, h5, portfolioQuadB, Sum.elim_inl, Sum.elim_inr,
    hb0, hb1, hb2, Pi.zero_apply, neg_nonpos]
  constructor
  · rintro ⟨⟨hle, hge, hs⟩, hx_nn, hxu, hy_nn⟩
    exact ⟨⟨by linarith, hxu, by linarith, hx_nn⟩, hy_nn⟩
  · rintro ⟨⟨hs, hxu, hsum, hx_nn⟩, hy_nn⟩
    exact ⟨⟨hsum.le, by linarith, by linarith⟩, hx_nn, hxu, hy_nn⟩

/-- Exact objective identity linking `(sppfProgram Q μ s u).penalizedNLP` (with `quadPenaltyB ρ`)
to `Optimization.qpObj ((2 : ℝ) • portfolioQHat Q α) (portfolioQuadG n ρ)`
(`\eqref{PortfolioQuadProg}`, L2796--2809). -/
theorem penalizedNLP_sppfProgram_obj_eq_qpObj (Q : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (s : ℝ) (u : Fin n → ℝ) (ρ α : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ((sppfProgram Q μ s u).penalizedNLP (fun _ ↦ quadPenaltyB ρ) α).obj (x, y) =
      Optimization.qpObj ((2 : ℝ) • portfolioQHat Q α) (portfolioQuadG n ρ)
          (Sum.elim x.ofLp y.ofLp) +
        (n : ℝ) * (Real.sqrt (2 * ρ)) ^ 2 / 2 := by
  have hquad : Sum.elim x.ofLp y.ofLp ⬝ᵥ
      (((2 : ℝ) • portfolioQHat Q α) *ᵥ Sum.elim x.ofLp y.ofLp) =
      2 * (x.ofLp ⬝ᵥ (Q *ᵥ x.ofLp) + α * ⟪x, y⟫_ℝ + (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ y.ofLp)) := by
    rw [smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_mulVec_portfolioQHat]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm y.ofLp x.ofLp, euclidean_inner_eq_dotProduct']
    ring
  have hlin : portfolioQuadG n ρ ⬝ᵥ Sum.elim x.ofLp y.ofLp =
      -Real.sqrt (2 * ρ) * ∑ i : Fin n, y i := by
    simp [portfolioQuadG, dotProduct, Finset.mul_sum]
  have hpen : penaltyFun (fun _ ↦ quadPenaltyB ρ) y =
      (1 / 2 : ℝ) * (y.ofLp ⬝ᵥ y.ofLp) - Real.sqrt (2 * ρ) * ∑ i : Fin n, y i +
        (n : ℝ) * (Real.sqrt (2 * ρ)) ^ 2 / 2 := by
    simp only [penaltyFun_apply, quadPenaltyB_apply, dotProduct]
    have hexp : ∀ i : Fin n, (1 / 2 : ℝ) * (y i - Real.sqrt (2 * ρ)) ^ 2 =
        (1 / 2 : ℝ) * (y i * y i) - Real.sqrt (2 * ρ) * y i +
          (Real.sqrt (2 * ρ)) ^ 2 / 2 := fun i ↦ by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [SparseProgram.penalizedNLP_obj, sppfProgram_obj, Optimization.qpObj_def, hlin, hquad, hpen]
  ring

/-- Corollary of `penalizedNLP_sppfProgram_obj_eq_qpObj` for `0 ≤ ρ`: the constant shift equals
`n * ρ`. -/
theorem penalizedNLP_sppfProgram_obj_eq_qpObj_of_nonneg (Q : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (s : ℝ) (u : Fin n → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (α : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ((sppfProgram Q μ s u).penalizedNLP (fun _ ↦ quadPenaltyB ρ) α).obj (x, y) =
      Optimization.qpObj ((2 : ℝ) • portfolioQHat Q α) (portfolioQuadG n ρ)
          (Sum.elim x.ofLp y.ofLp) +
        (n : ℝ) * ρ := by
  rw [penalizedNLP_sppfProgram_obj_eq_qpObj, Real.sq_sqrt (by linarith)]
  ring

private lemma dotProduct_self_nonneg (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_pos_of_ne_zero {v : Fin n → ℝ} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have hpos : 0 < v i * v i := mul_self_pos.mpr hi
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j))
    (Finset.mem_univ i))

/-- General quadratic-form positive definiteness of `portfolioQHat Q α` from a Rayleigh lower
bound `c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x)` with `α ^ 2 / 2 < c`. -/
theorem portfolioQHat_posDef_of_rayleigh {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    {α c : ℝ} (hc : α ^ 2 / 2 < c) (hray : ∀ x : Fin n → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q *ᵥ x)) :
    (portfolioQHat Q α).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (portfolioQHat_isHermitian hQ α) fun z hz ↦ ?_
  let x : Fin n → ℝ := z ∘ Sum.inl
  let y : Fin n → ℝ := z ∘ Sum.inr
  have hz_eq : z = Sum.elim x y := (Sum.elim_comp_inl_inr z).symm
  rw [hz_eq, star_trivial, dotProduct_mulVec_portfolioQHat]
  have hy_nn : 0 ≤ (1 / 2 : ℝ) * ((y + α • x) ⬝ᵥ (y + α • x)) :=
    mul_nonneg (by norm_num) (dotProduct_self_nonneg _)
  by_cases hx0 : x = 0
  · have hy0 : y ≠ 0 := fun hy ↦ hz (by rw [hz_eq, hx0, hy]; ext (i | i) <;> rfl)
    have hy_pos : 0 < y ⬝ᵥ y := dotProduct_self_pos_of_ne_zero hy0
    simp only [hx0, mulVec_zero, dotProduct_zero, smul_zero, add_zero, mul_zero,
      sub_zero, zero_add]
    exact mul_pos (by norm_num) hy_pos
  · have hx_pos : 0 < x ⬝ᵥ x := dotProduct_self_pos_of_ne_zero hx0
    have hlt : α ^ 2 / 2 * (x ⬝ᵥ x) < x ⬝ᵥ (Q *ᵥ x) :=
      lt_of_lt_of_le (mul_lt_mul_of_pos_right hc hx_pos) (hray x)
    linarith

/-- **Positive definiteness of `portfolioQHat` (L2810--2812)**: if `Q` is Hermitian in positive
dimension `[NeZero n]` and $|\alpha| < \sqrt{2 \lambda_{\min}(Q)}$, then `portfolioQHat Q α` is
positive definite (and hence `(2 : ℝ) • portfolioQHat Q α` is also positive definite). -/
theorem portfolioQHat_posDef_of_abs_lt [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsHermitian) {α : ℝ} (hα : |α| < Real.sqrt (2 * hQ.minEigenvalue)) :
    (portfolioQHat Q α).PosDef := by
  have hsqrt_pos : 0 < Real.sqrt (2 * hQ.minEigenvalue) := lt_of_le_of_lt (abs_nonneg α) hα
  have h2l_nn : 0 ≤ 2 * hQ.minEigenvalue := (Real.sqrt_pos.mp hsqrt_pos).le
  have hsq : α ^ 2 < 2 * hQ.minEigenvalue := by
    calc α ^ 2 = |α| ^ 2 := (sq_abs α).symm
      _ < (Real.sqrt (2 * hQ.minEigenvalue)) ^ 2 :=
          sq_lt_sq' (by linarith [abs_nonneg α]) hα
      _ = 2 * hQ.minEigenvalue := Real.sq_sqrt h2l_nn
  exact portfolioQHat_posDef_of_rayleigh hQ (by linarith) hQ.minEigenvalue_mul_dotProduct_le

/-- Positive-parameter specialization of `portfolioQHat_posDef_of_abs_lt` matching L2810
($0 \le \alpha < \sqrt{2\lambda_{\min}}$). -/
theorem portfolioQHat_posDef [NeZero n] {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    {α : ℝ} (hα0 : 0 ≤ α) (hα : α < Real.sqrt (2 * hQ.minEigenvalue)) :
    (portfolioQHat Q α).PosDef :=
  portfolioQHat_posDef_of_abs_lt hQ (by rwa [abs_of_nonneg hα0])

/-- **Unique solvability of `\eqref{PortfolioQuadProg}` and `Pen(α)` (L2812--2814)**: when
$|\alpha| < \sqrt{2 \lambda_{\min}(Q)}$ and the portfolio problem is feasible,
`\eqref{PortfolioQuadProg}` has a unique primal optimal solution and
`(sppfProgram Q μ s u).penalizedNLP (fun _ ↦ quadPenaltyB ρ) α` has a unique global
minimizer. -/
theorem existsUnique_isQPPrimalOpt_portfolioQuad [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) (μ : EuclideanSpace ℝ (Fin n))
    (s ρ : ℝ) (u : Fin n → ℝ) {α : ℝ} (hα : |α| < Real.sqrt (2 * hQ.minEigenvalue))
    (hfeas : ∃ x₀ : EuclideanSpace ℝ (Fin n), (sppfProgram Q μ s u).IsFeasible x₀) :
    (∃! w : Fin n ⊕ Fin n → ℝ,
        Optimization.IsQPPrimalOpt ((2 : ℝ) • portfolioQHat Q α) (portfolioQuadG n ρ)
          (portfolioQuadA μ) (portfolioQuadB s u) w) ∧
      (∃! z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        z ∈ ((sppfProgram Q μ s u).penalizedNLP (fun _ ↦ quadPenaltyB ρ) α).feasibleSet ∧
        IsMinOn ((sppfProgram Q μ s u).penalizedNLP (fun _ ↦ quadPenaltyB ρ) α).obj
          ((sppfProgram Q μ s u).penalizedNLP (fun _ ↦ quadPenaltyB ρ) α).feasibleSet z) := by
  have hpd_base := portfolioQHat_posDef_of_abs_lt hQ hα
  have hpd : ((2 : ℝ) • portfolioQHat Q α).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
        (portfolioQHat_isHermitian hQ α).eq]
    · rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact mul_pos two_pos (by simpa [star_trivial] using hpd_base.dotProduct_mulVec_pos hz)
  obtain ⟨x₀, hx₀⟩ := hfeas
  have hfeas_qp : ∃ p₀ : Fin n ⊕ Fin n → ℝ,
      Optimization.IsQPFeasible (portfolioQuadA μ) (portfolioQuadB s u) p₀ :=
    ⟨Sum.elim x₀.ofLp 0,
      (isQPFeasible_portfolioQuad_iff Q μ s u (fun _ ↦ quadPenaltyB ρ) α x₀ 0).mpr
        ((SparseProgram.isFeasible_penalizedNLP_iff _ (fun _ ↦ quadPenaltyB ρ) α _).mpr
          ⟨hx₀, fun _ ↦ le_rfl⟩)⟩
  obtain ⟨wStar, hwStar, hw_uniq⟩ :=
    Optimization.existsUnique_isQPPrimalOpt_of_posDef hpd (portfolioQuadG n ρ)
      (portfolioQuadA μ) (portfolioQuadB s u) hfeas_qp
  let xStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (wStar ∘ Sum.inl)
  let yStar : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (wStar ∘ Sum.inr)
  have hw_eq : Sum.elim xStar.ofLp yStar.ofLp = wStar := by ext (i | i) <;> rfl
  have hzStar_feas : (xStar, yStar) ∈
      ((sppfProgram Q μ s u).penalizedNLP (fun _ ↦ quadPenaltyB ρ) α).feasibleSet :=
    (isQPFeasible_portfolioQuad_iff Q μ s u _ α xStar yStar).mp (hw_eq.symm ▸ hwStar.1)
  have hzStar_min :
      IsMinOn ((sppfProgram Q μ s u).penalizedNLP (fun _ ↦ quadPenaltyB ρ) α).obj
        ((sppfProgram Q μ s u).penalizedNLP (fun _ ↦ quadPenaltyB ρ) α).feasibleSet
        (xStar, yStar) := by
    intro ⟨x, y⟩ hxy
    have hqp : Optimization.IsQPFeasible (portfolioQuadA μ) (portfolioQuadB s u)
        (Sum.elim x.ofLp y.ofLp) :=
      (isQPFeasible_portfolioQuad_iff Q μ s u _ α x y).mpr hxy
    have hle := hw_eq ▸ hwStar.2 (Sum.elim x.ofLp y.ofLp) hqp
    change ((sppfProgram Q μ s u).penalizedNLP (fun _ ↦ quadPenaltyB ρ) α).obj (xStar, yStar) ≤
      ((sppfProgram Q μ s u).penalizedNLP (fun _ ↦ quadPenaltyB ρ) α).obj (x, y)
    rw [penalizedNLP_sppfProgram_obj_eq_qpObj, penalizedNLP_sppfProgram_obj_eq_qpObj]
    linarith
  refine ⟨⟨wStar, hwStar, hw_uniq⟩, ⟨(xStar, yStar), ⟨hzStar_feas, hzStar_min⟩, ?_⟩⟩
  rintro ⟨x, y⟩ ⟨hxy_feas, hxy_min⟩
  have hxy_opt : Optimization.IsQPPrimalOpt ((2 : ℝ) • portfolioQHat Q α) (portfolioQuadG n ρ)
      (portfolioQuadA μ) (portfolioQuadB s u) (Sum.elim x.ofLp y.ofLp) := by
    refine ⟨(isQPFeasible_portfolioQuad_iff Q μ s u _ α x y).mpr hxy_feas, fun q hq ↦ ?_⟩
    let qx : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (q ∘ Sum.inl)
    let qy : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (q ∘ Sum.inr)
    have hq_eq : Sum.elim qx.ofLp qy.ofLp = q := by ext (i | i) <;> rfl
    have hq_feas :=
      (isQPFeasible_portfolioQuad_iff Q μ s u (fun _ ↦ quadPenaltyB ρ) α qx qy).mp
        (hq_eq.symm ▸ hq)
    have hle := hxy_min hq_feas
    change ((sppfProgram Q μ s u).penalizedNLP (fun _ ↦ quadPenaltyB ρ) α).obj (x, y) ≤
      ((sppfProgram Q μ s u).penalizedNLP (fun _ ↦ quadPenaltyB ρ) α).obj (qx, qy) at hle
    rw [penalizedNLP_sppfProgram_obj_eq_qpObj, penalizedNLP_sppfProgram_obj_eq_qpObj, hq_eq] at hle
    linarith
  have heq := hw_uniq _ hxy_opt
  ext i
  · exact congr_fun heq (Sum.inl i)
  · exact congr_fun heq (Sum.inr i)

/-- **Second-order sufficiency for `(SPPF)` (L2816)**: if `Q` is positive definite, then
`spLagrangianSecondDeriv` of `sppfProgram` equals `2 * (d₁.ofLp ⬝ᵥ (Q *ᵥ d₂.ofLp))`, so
`HasSPSOSC` holds at every `(xStar, lam, μL)`. -/
theorem hasSPSOSC_sppfProgram_of_posDef {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) (s : ℝ) (u : Fin n → ℝ)
    (xStar : EuclideanSpace ℝ (Fin n)) (lam : Fin (n + 1) → ℝ) (μL : Fin 1 → ℝ) :
    (sppfProgram Q μ s u).HasSPSOSC xStar lam μL := by
  let P := sppfProgram Q μ s u
  have hlag_eq : ∀ d₁ d₂ : EuclideanSpace ℝ (Fin n),
      P.spLagrangianSecondDeriv xStar lam μL d₁ d₂ = 2 * (d₁.ofLp ⬝ᵥ (Q *ᵥ d₂.ofLp)) := by
    intro d₁ d₂
    have hlin : (fun y : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ (fun z ↦ P.spLagrangian z lam μL) y -
          fderiv ℝ P.obj y) =
        fun _ ↦ (∑ i : Fin (n + 1), lam i • fderiv ℝ (P.ineqCon i) xStar) +
          (∑ j : Fin 1, μL j • fderiv ℝ (P.eqCon j) xStar) := funext fun y ↦ by
      have hc := sppfProgram_contDiff Q μ s u
      rw [P.fderiv_spLagrangian lam μL ((hc.1.of_le le_top).differentiable one_ne_zero y)
        (fun i ↦ ((hc.2.1 i).of_le le_top).differentiable one_ne_zero y)
        (fun j ↦ ((hc.2.2 j).of_le le_top).differentiable one_ne_zero y)]
      have hfd_i : ∀ i : Fin (n + 1), fderiv ℝ (P.ineqCon i) y = fderiv ℝ (P.ineqCon i) xStar :=
        fun i ↦ Fin.cases (by
          have hfd (w : EuclideanSpace ℝ (Fin n)) :
              fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ s - ⟪μ, z⟫_ℝ) w =
                -InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) μ :=
            (((hasFDerivAt_const s w).fun_sub
              (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) μ).hasFDerivAt).congr_fderiv
                (zero_sub _)).fderiv
          exact (hfd y).trans (hfd xStar).symm) (fun k ↦ by
          have hfd (w : EuclideanSpace ℝ (Fin n)) :
              fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ z k - u k) w =
                EuclideanSpace.proj (𝕜 := ℝ) k :=
            ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.sub_const (u k) (x := w)).fderiv
          exact (hfd y).trans (hfd xStar).symm) i
      have hfd_j : ∀ j : Fin 1, fderiv ℝ (P.eqCon j) y = fderiv ℝ (P.eqCon j) xStar := fun _ ↦ by
        have hfd (w : EuclideanSpace ℝ (Fin n)) :
            fderiv ℝ (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪allOnesVec n, z⟫_ℝ - 1) w =
              InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (allOnesVec n) :=
          ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
            (allOnesVec n)).hasFDerivAt.sub_const 1 (x := w)).fderiv
        exact (hfd y).trans (hfd xStar).symm
      simp_rw [hfd_i, hfd_j]; abel
    have hdiff_lag : DifferentiableAt ℝ
        (fun y ↦ fderiv ℝ (fun z ↦ P.spLagrangian z lam μL) y) xStar := by
      have hc := sppfProgram_contDiff Q μ s u
      exact ((P.contDiffAt_spLagrangian lam μL
        (hc.1.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt
        (fun i ↦ ((hc.2.1 i).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt)
        (fun j ↦ ((hc.2.2 j).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt)).fderiv_right
          (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hdiff_obj : DifferentiableAt ℝ (fun y ↦ fderiv ℝ P.obj y) xStar :=
      (((contDiff_quadForm Q).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt.fderiv_right
        (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hsub0 : fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ P.spLagrangian z lam μL) y -
        fderiv ℝ P.obj y) xStar = 0 := by rw [hlin, fderiv_const_apply]
    have heq2 : P.spLagrangianSecondDeriv xStar lam μL = fderiv ℝ (fderiv ℝ P.obj) xStar :=
      sub_eq_zero.mp (((hdiff_lag.hasFDerivAt.sub hdiff_obj.hasFDerivAt).fderiv).symm.trans hsub0)
    dsimp only [P] at heq2
    rw [heq2, show (sppfProgram Q μ s u).obj =
        fun z : EuclideanSpace ℝ (Fin n) ↦ z.ofLp ⬝ᵥ (Q *ᵥ z.ofLp) from rfl,
      second_fderiv_quadForm, dotProduct_mulVec_symm hQ.1]
    ring
  intro d _ hd0
  rw [hlag_eq d d]
  have hd_ofLp : d.ofLp ≠ 0 := fun h0 ↦ hd0 (by ext i; exact congr_fun h0 i)
  have hpos : 0 < d.ofLp ⬝ᵥ (Q *ᵥ d.ofLp) := by simpa using hQ.dotProduct_mulVec_pos hd_ofLp
  linarith

/-- **SOSC for `(SPOref)` and `(SPOcp)` of `sppfProgram` (L2816)**: when `Q` is positive
definite and `0 < ρ`, at any S-stationary point `xStar` (i.e. at any KKT point
`(xStar, canonicalY s xStar)`), standard SOSC holds for both `spRefNLP` and `spCpNLP` with
`quadPenaltyB ρ`. -/
theorem nlpHasSOSCAt_spRef_spCp_sppfProgram_of_posDef {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) (μ : EuclideanSpace ℝ (Fin n)) (s : ℝ) (u : Fin n → ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {xStar : EuclideanSpace ℝ (Fin n)} {lam : Fin (n + 1) → ℝ}
    {μL : Fin 1 → ℝ} (hS : (sppfProgram Q μ s u).IsSPSStationaryWith xStar lam μL) :
    let P := sppfProgram Q μ s u
    let pen : Fin n → ℝ → ℝ := fun _ ↦ quadPenaltyB ρ
    let yStar := canonicalY (fun _ ↦ Real.sqrt (2 * ρ)) xStar
    (∀ γ νx, (P.spRefNLP pen).IsKKTPoint (xStar, yStar) (Sum.elim (-μL) γ) (Sum.elim lam νx) →
      nlpHasSOSCAt (P.spRefNLP pen) (xStar, yStar) (Sum.elim (-μL) γ) (Sum.elim lam νx)) ∧
    (∀ γ νx νy, (P.spCpNLP pen).IsKKTPoint (xStar, yStar)
        (Sum.elim (-μL) γ) (Sum.elim lam (Sum.elim νx νy)) →
      nlpHasSOSCAt (P.spCpNLP pen) (xStar, yStar)
        (Sum.elim (-μL) γ) (Sum.elim lam (Sum.elim νx νy))) := by
  let P := sppfProgram Q μ s u
  let pen : Fin n → ℝ → ℝ := fun _ ↦ quadPenaltyB ρ
  let sVec : Fin n → ℝ := fun _ ↦ Real.sqrt (2 * ρ)
  have hpen : IsSparsePenaltyFamily ρ pen sVec := fun _ ↦ isSparsePenaltyComponent_quadPenaltyB hρ
  have hpen2 : ∀ k : Fin n, ContDiff ℝ 2 (pen k) := fun _ ↦ (contDiff_quadPenaltyB ρ).of_le le_top
  have hc := sppfProgram_contDiff Q μ s u
  have htfae := P.sp_sosc_equivalence_tfae hpen hpen2 hS (hc.1.of_le le_top).contDiffAt
    (fun i ↦ ((hc.2.1 i).of_le le_top).contDiffAt)
    (fun j ↦ ((hc.2.2 j).of_le le_top).contDiffAt)
    fun k _ ↦ by simp [pen, second_deriv_quadPenaltyB]
  have hsosc := hasSPSOSC_sppfProgram_of_posDef hQ μ s u xStar lam μL
  exact ⟨(htfae.out 1 2).mp hsosc, (htfae.out 1 4).mp hsosc⟩

/-- **Full-Hessian SOSC for `Pen(α)` of `sppfProgram` (`\eqref{eqn:PSQSOSC2}`, L2810--2816)**:
when `Q.IsHermitian` in `[NeZero n]` and $|\alpha| < \sqrt{2 \lambda_{\min}(Q)}$, the second
derivative of the Lagrangian of `P.penalizedNLP (fun _ ↦ quadPenaltyB ρ) α` equals
$2 (dx, dy)^\top \hat{Q} (dx, dy)$ and is strictly positive on every nonzero direction
`(dx, dy)`. -/
theorem penalizedNLP_lagrangianSecondDeriv_sppfProgram_pos [NeZero n]
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian) (μ : EuclideanSpace ℝ (Fin n))
    (s ρ : ℝ) (u : Fin n → ℝ) {α : ℝ} (hα : |α| < Real.sqrt (2 * hQ.minEigenvalue))
    (x y : EuclideanSpace ℝ (Fin n)) (μL : Fin 1 → ℝ)
    (lam : Fin (n + 1) → ℝ) (νx νy : Fin n → ℝ)
    (dx dy : EuclideanSpace ℝ (Fin n)) (hne : (dx, dy) ≠ 0) :
    0 < ((sppfProgram Q μ s u).penalizedNLP (fun _ ↦ quadPenaltyB ρ) α).lagrangianSecondDeriv
        (x, y) (-μL) (Sum.elim lam (Sum.elim νx νy)) (dx, dy) (dx, dy) := by
  let P := sppfProgram Q μ s u
  let pen : Fin n → ℝ → ℝ := fun _ ↦ quadPenaltyB ρ
  let Qnlp := P.penalizedNLP pen α
  let E := EuclideanSpace ℝ (Fin n)
  let fstL := ContinuousLinearMap.fst ℝ E E
  let sndL := ContinuousLinearMap.snd ℝ E E
  let toDualL := (InnerProductSpace.toDual ℝ E).toContinuousLinearMap
  let compL := ContinuousLinearMap.compL ℝ (E × E) E ℝ
  have hc := sppfProgram_contDiff Q μ s u
  have hobj_cd : ContDiff ℝ ⊤ Qnlp.obj :=
    ((hc.1.comp contDiff_fst).add
      ((contDiff_penaltyFun fun _ ↦ contDiff_quadPenaltyB ρ).comp contDiff_snd)).add
      (contDiff_const.mul
        ((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).contDiff.comp
          (contDiff_fst.prodMk contDiff_snd)))
  have heq_cd : ∀ j : Fin 1, ContDiff ℝ ⊤ (Qnlp.eqCon j) :=
    fun j ↦ (hc.2.2 j).comp contDiff_fst
  have hineq_cd : ∀ v : Fin (n + 1) ⊕ Fin n ⊕ Fin n, ContDiff ℝ ⊤ (Qnlp.ineqCon v) := by
    rintro (i | (k | k))
    · exact (hc.2.1 i).neg.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_fst
    · exact (EuclideanSpace.proj (𝕜 := ℝ) k).contDiff.comp contDiff_snd
  have h2eq : ∀ j : Fin 1, fderiv ℝ (fderiv ℝ (Qnlp.eqCon j)) (x, y) = 0 := fun _ ↦ by
    have hfd : fderiv ℝ (Qnlp.eqCon 0) =
        fun _ : E × E ↦ (toDualL (allOnesVec n)).comp fstL := funext fun z ↦ by
      change fderiv ℝ (fun w : E × E ↦ ⟪allOnesVec n, w.1⟫_ℝ - 1) z = _
      exact (((InnerProductSpace.toDual ℝ E (allOnesVec n)).hasFDerivAt.comp z
        fstL.hasFDerivAt).sub_const 1).fderiv
    change fderiv ℝ (fderiv ℝ (Qnlp.eqCon 0)) (x, y) = 0
    rw [hfd, fderiv_const_apply]
  have h2ineq : ∀ v : Fin (n + 1) ⊕ Fin n ⊕ Fin n,
      fderiv ℝ (fderiv ℝ (Qnlp.ineqCon v)) (x, y) = 0 := by
    rintro (i | (k | k))
    · refine Fin.cases ?_ (fun k ↦ ?_) i
      · have hfd : fderiv ℝ (Qnlp.ineqCon (Sum.inl 0)) =
            fun _ : E × E ↦ (toDualL μ).comp fstL := funext fun z ↦ by
          have heq0 : (fun w : E × E ↦ Qnlp.ineqCon (Sum.inl 0) w) =
              fun w ↦ ⟪μ, w.1⟫_ℝ - s := funext fun w ↦ by
            change -(s - ⟪μ, w.1⟫_ℝ) = ⟪μ, w.1⟫_ℝ - s; ring
          rw [show fderiv ℝ (Qnlp.ineqCon (Sum.inl 0)) z =
              fderiv ℝ (fun w : E × E ↦ ⟪μ, w.1⟫_ℝ - s) z from congrFun (congrArg _ heq0) z]
          exact (((InnerProductSpace.toDual ℝ E μ).hasFDerivAt.comp z
            fstL.hasFDerivAt).sub_const s).fderiv
        rw [hfd, fderiv_const_apply]
      · have hfd : fderiv ℝ (Qnlp.ineqCon (Sum.inl k.succ)) =
            fun _ : E × E ↦ -((EuclideanSpace.proj (𝕜 := ℝ) k).comp fstL) := funext fun z ↦ by
          change fderiv ℝ (fun w : E × E ↦ -(w.1 k - u k)) z = _
          exact (((((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z
            fstL.hasFDerivAt).sub_const (u k)).neg)).fderiv
        rw [hfd, fderiv_const_apply]
    · have hfd : fderiv ℝ (Qnlp.ineqCon (Sum.inr (Sum.inl k))) =
          fun _ : E × E ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).comp fstL := funext fun z ↦ by
        change fderiv ℝ (fun w : E × E ↦ w.1 k) z = _
        exact ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z fstL.hasFDerivAt).fderiv
      rw [hfd, fderiv_const_apply]
    · have hfd : fderiv ℝ (Qnlp.ineqCon (Sum.inr (Sum.inr k))) =
          fun _ : E × E ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL := funext fun z ↦ by
        change fderiv ℝ (fun w : E × E ↦ w.2 k) z = _
        exact ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z sndL.hasFDerivAt).fderiv
      rw [hfd, fderiv_const_apply]
  have hlag_eq := Qnlp.lagrangianSecondDeriv_eq_sub (-μL) (Sum.elim lam (Sum.elim νx νy))
    ((hobj_cd.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt (x := (x, y)))
    (fun j ↦ ((heq_cd j).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt (x := (x, y)))
    (fun v ↦ ((hineq_cd v).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).contDiffAt (x := (x, y)))
  simp only [h2eq, h2ineq, smul_zero, Finset.sum_const_zero, sub_zero] at hlag_eq
  let H : (E × E) →L[ℝ] StrongDual ℝ (E × E) :=
    ((compL.flip fstL).comp ((quadFormFDerivMap Q).comp fstL) +
      (compL.flip sndL).comp (toDualL.comp sndL)) +
      α • ((compL.flip fstL).comp (toDualL.comp sndL) +
        (compL.flip sndL).comp (toDualL.comp fstL))
  let C : StrongDual ℝ (E × E) :=
    (∑ k : Fin n, Real.sqrt (2 * ρ) • EuclideanSpace.proj (𝕜 := ℝ) k).comp sndL
  have hobj_fd : fderiv ℝ Qnlp.obj = fun z : E × E ↦ H z - C := funext fun z ↦ by
    have h1 := (hasFDerivAt_quadForm Q z.1).comp z fstL.hasFDerivAt
    have h2 := (hasFDerivAt_penaltyFun fun k ↦ hasDerivAt_quadPenaltyB ρ (z.2 k)).comp z
      sndL.hasFDerivAt
    have h3 : HasFDerivAt (fun w : E × E ↦ α * ⟪w.1, w.2⟫_ℝ)
        (α • ((toDualL z.2).comp fstL + (toDualL z.1).comp sndL)) z := by
      refine (((isBoundedBilinearMap_inner (𝕜 := ℝ) (E := E)).hasFDerivAt
        (z.1, z.2)).const_mul α).congr_fderiv ?_
      apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
      simp only [smul_apply, add_apply, ContinuousLinearMap.comp_apply,
        IsBoundedBilinearMap.deriv_apply, smul_eq_mul]
      change α * (⟪z.1, v⟫_ℝ + ⟪u, z.2⟫_ℝ) =
        α * (⟪z.2, u⟫_ℝ + ⟪z.1, v⟫_ℝ)
      rw [real_inner_comm u z.2, add_comm]
    have h123 : HasFDerivAt Qnlp.obj
        (((quadFormFDerivMap Q z.1).comp fstL +
          (∑ i : Fin n, (z.2 i - Real.sqrt (2 * ρ)) • EuclideanSpace.proj (𝕜 := ℝ) i).comp sndL) +
          α • ((toDualL z.2).comp fstL + (toDualL z.1).comp sndL)) z :=
      (h1.fun_add h2).fun_add h3
    rw [h123.fderiv]
    apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
    have hpen_val : (∑ k : Fin n, (z.2 k - Real.sqrt (2 * ρ)) •
        EuclideanSpace.proj (𝕜 := ℝ) k) v =
        ⟪z.2, v⟫_ℝ - (∑ k : Fin n, Real.sqrt (2 * ρ) •
          EuclideanSpace.proj (𝕜 := ℝ) k) v := by
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
        smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
      change ∑ k : Fin n, (z.2 k - Real.sqrt (2 * ρ)) * v k =
        (∑ k : Fin n, v k * z.2 k) - ∑ k : Fin n, Real.sqrt (2 * ρ) * v k
      simp only [sub_mul, Finset.sum_sub_distrib]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    dsimp only [H, C, fstL, sndL, toDualL, compL]
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    change (quadFormFDerivMap Q z.1 u + (∑ k : Fin n, (z.2 k - Real.sqrt (2 * ρ)) •
        EuclideanSpace.proj (𝕜 := ℝ) k) v) + α * (⟪z.2, u⟫_ℝ + ⟪z.1, v⟫_ℝ) =
      ((quadFormFDerivMap Q z.1 u + ⟪z.2, v⟫_ℝ) + α * (⟪z.2, u⟫_ℝ + ⟪z.1, v⟫_ℝ)) -
        (∑ k : Fin n, Real.sqrt (2 * ρ) • EuclideanSpace.proj (𝕜 := ℝ) k) v
    rw [hpen_val]; ring
  have h2obj : fderiv ℝ (fderiv ℝ Qnlp.obj) (x, y) = H := by
    rw [hobj_fd]; exact (H.hasFDerivAt.sub_const C).fderiv
  have hval : Qnlp.lagrangianSecondDeriv (x, y) (-μL) (Sum.elim lam (Sum.elim νx νy))
      (dx, dy) (dx, dy) =
      2 * (Sum.elim dx.ofLp dy.ofLp ⬝ᵥ (portfolioQHat Q α *ᵥ Sum.elim dx.ofLp dy.ofLp)) := by
    rw [hlag_eq, h2obj]
    dsimp only [H, fstL, sndL, toDualL, compL]
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    rw [quadFormFDerivMap_apply]
    change (dx.ofLp ⬝ᵥ (Q *ᵥ dx.ofLp) + dx.ofLp ⬝ᵥ (Q *ᵥ dx.ofLp) + ⟪dy, dy⟫_ℝ) +
      α * (⟪dy, dx⟫_ℝ + ⟪dx, dy⟫_ℝ) = _
    rw [dotProduct_mulVec_portfolioQHat]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      dotProduct_comm dy.ofLp dx.ofLp, euclidean_inner_eq_dotProduct']
    ring
  rw [hval]
  have hz_ne : Sum.elim dx.ofLp dy.ofLp ≠ 0 := fun h0 ↦ hne <| Prod.ext
    (by ext i; exact congr_fun h0 (Sum.inl i)) (by ext i; exact congr_fun h0 (Sum.inr i))
  have hpos := (portfolioQHat_posDef_of_abs_lt hQ hα).dotProduct_mulVec_pos hz_ne
  simp only [star_trivial] at hpos
  linarith

end PortfolioQP

section PortfolioHuber

/-- Literal piecewise Huber-type penalty from Section 7.1.2 (L2885--2890) with breakpoints
`ρ ± ε` around a quadratic branch centered at `√(2ρ)`. -/
noncomputable def litPortfolioHuber (ρ ε y : ℝ) : ℝ :=
  (ρ / (ε * Real.sqrt (2 * ρ) - (1 / 2 : ℝ) * ε ^ 2)) *
    if y > ρ + ε then ε * (y - Real.sqrt (2 * ρ) - ε) + (1 / 2 : ℝ) * ε ^ 2
    else if ρ - ε ≤ y then (1 / 2 : ℝ) * (y - Real.sqrt (2 * ρ)) ^ 2
    else -ε * (y - Real.sqrt (2 * ρ) + ε) + (1 / 2 : ℝ) * ε ^ 2

/-- **Erratum 4 (`Sec. 7.1.2`, L2885--2890)**: at `ρ = 1, ε = 1 / 10`, the literal piecewise
Huber formula `litPortfolioHuber 1 (1 / 10)` has a strict jump discontinuity at the right
breakpoint `y = 11 / 10`. -/
theorem not_continuousAt_litPortfolioHuber :
    ¬ ContinuousAt (litPortfolioHuber 1 (1 / 10)) (11 / 10) := by
  intro hcont
  let ξ : ℝ := 1 / ((1 / 10 : ℝ) * Real.sqrt 2 - (1 / 2 : ℝ) * (1 / 10) ^ 2)
  have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hξ_pos : 0 < ξ := div_pos one_pos (by nlinarith)
  let seq : ℕ → ℝ := fun k ↦ 11 / 10 + 1 / ((k : ℝ) + 1)
  have hseq_tend : Tendsto seq atTop (𝓝 (11 / 10 : ℝ)) := by
    simpa [seq] using (tendsto_const_nhds (x := (11 / 10 : ℝ))).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hval_lim : Tendsto (fun k ↦ litPortfolioHuber 1 (1 / 10) (seq k)) atTop
      (𝓝 (ξ * ((1 / 10 : ℝ) * (1 - Real.sqrt 2) + (1 / 2 : ℝ) * (1 / 10) ^ 2))) := by
    have hfun : (fun k ↦ litPortfolioHuber 1 (1 / 10) (seq k)) =
        fun k ↦ ξ * ((1 / 10 : ℝ) * (seq k - Real.sqrt 2 - 1 / 10) +
          (1 / 2 : ℝ) * (1 / 10) ^ 2) := funext fun k ↦ by
      have hgt : seq k > 1 + 1 / 10 := by
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        dsimp only [seq]; linarith
      simp only [litPortfolioHuber, ite_eq_left hgt]
      norm_num [ξ]
    rw [hfun]
    have hlim := (((hseq_tend.sub (tendsto_const_nhds (x := Real.sqrt 2))).sub
      (tendsto_const_nhds (x := (1 / 10 : ℝ)))).const_mul (1 / 10 : ℝ) |>.add
      (tendsto_const_nhds (x := (1 / 2 : ℝ) * (1 / 10) ^ 2))).const_mul ξ
    convert hlim using 2; ring
  have hval_at : litPortfolioHuber 1 (1 / 10) (11 / 10) =
      ξ * ((1 / 2 : ℝ) * (11 / 10 - Real.sqrt 2) ^ 2) := by
    have h1 : ¬ ((11 / 10 : ℝ) > 1 + 1 / 10) := by norm_num
    have h2 : (1 : ℝ) - 1 / 10 ≤ 11 / 10 := by norm_num
    simp only [litPortfolioHuber, ite_eq_right h1, ite_eq_left h2]
    norm_num [ξ]
  have heq := tendsto_nhds_unique (hcont.tendsto.comp hseq_tend) hval_lim
  rw [hval_at] at heq
  have hgap : (1 / 2 : ℝ) * (1 - Real.sqrt 2) ^ 2 = 0 := by
    have hcancel := mul_left_cancel₀ hξ_pos.ne' heq
    linarith
  have hsq_pos : 0 < (1 - Real.sqrt 2) ^ 2 := sq_pos_of_ne_zero (by linarith)
  linarith

/-- Discontinuity of `litPortfolioHuber 1 (1 / 10)` implies it is not convex on `ℝ`. -/
theorem not_convexOn_litPortfolioHuber :
    ¬ ConvexOn ℝ Set.univ (litPortfolioHuber 1 (1 / 10)) := fun hconv ↦
  not_continuousAt_litPortfolioHuber (ConvexOn.locallyLipschitz hconv).continuous.continuousAt

/-- Consequently, `litPortfolioHuber 1 (1 / 10)` fails `(P.1)--(P.2)` for every `s : ℝ`. -/
theorem not_exists_isSparsePenaltyComponent_litPortfolioHuber :
    ¬ ∃ s : ℝ, IsSparsePenaltyComponent 1 (litPortfolioHuber 1 (1 / 10)) s :=
  fun ⟨_, hs⟩ ↦ not_continuousAt_litPortfolioHuber hs.continuous.continuousAt

/-- Repaired piecewise Huber-type penalty (Sec. 7.1.2, L2885--2890) with breakpoints
`√(2ρ) ± ε` matching the inner quadratic center `√(2ρ)`. -/
noncomputable def portfolioHuberPenalty (ρ ε y : ℝ) : ℝ :=
  (ρ / (ε * Real.sqrt (2 * ρ) - (1 / 2 : ℝ) * ε ^ 2)) *
    if y > Real.sqrt (2 * ρ) + ε then ε * (y - Real.sqrt (2 * ρ) - ε) + (1 / 2 : ℝ) * ε ^ 2
    else if Real.sqrt (2 * ρ) - ε ≤ y then (1 / 2 : ℝ) * (y - Real.sqrt (2 * ρ)) ^ 2
    else -ε * (y - Real.sqrt (2 * ρ) + ε) + (1 / 2 : ℝ) * ε ^ 2

private noncomputable def portfolioHuberCore (ε u : ℝ) : ℝ :=
  if u > ε then ε * (u - ε) + (1 / 2 : ℝ) * ε ^ 2
  else if -ε ≤ u then (1 / 2 : ℝ) * u ^ 2
  else -ε * (u + ε) + (1 / 2 : ℝ) * ε ^ 2

private lemma portfolioHuberCore_neg {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    portfolioHuberCore ε (-u) = portfolioHuberCore ε u := by
  dsimp only [portfolioHuberCore]
  rcases lt_trichotomy u (-ε) with hlt | heq | hgt
  · have h1 : -u > ε := by linarith
    have h2 : ¬ u > ε := by linarith
    have h3 : ¬ -ε ≤ u := by linarith
    rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]; ring
  · rw [heq]
    have h1 : ¬ (-(-ε) > ε) := by linarith
    have h2 : -ε ≤ -(-ε) := by linarith
    have h3 : ¬ (-ε > ε) := by linarith
    have h4 : -ε ≤ -ε := le_rfl
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4]; ring
  · rcases lt_trichotomy u ε with hlt' | heq' | hgt'
    · have h1 : ¬ -u > ε := by linarith
      have h2 : -ε ≤ -u := by linarith
      have h3 : ¬ u > ε := by linarith
      have h4 : -ε ≤ u := by linarith
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4]; ring
    · rw [heq']
      have h1 : ¬ -ε > ε := by linarith
      have h2 : -ε ≤ -ε := le_rfl
      have h3 : ¬ ε > ε := lt_irrefl ε
      have h4 : -ε ≤ ε := by linarith
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4]; ring
    · have h1 : ¬ -u > ε := by linarith
      have h2 : ¬ -ε ≤ -u := by linarith
      rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hgt']; ring

private lemma hasDerivAt_portfolioHuberCore_nonneg {ε : ℝ} (hε : 0 < ε) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (portfolioHuberCore ε) (min u ε) u := by
  rcases lt_trichotomy u ε with hlt | heq | hgt
  · have hev : portfolioHuberCore ε =ᶠ[𝓝 u] fun v ↦ (1 / 2 : ℝ) * v ^ 2 := by
      filter_upwards [(isOpen_Ioo (a := -ε) (b := ε)).mem_nhds ⟨by linarith, hlt⟩] with v hv
      simp only [portfolioHuberCore, ite_eq_right (not_lt.mpr hv.2.le), ite_eq_left hv.1.le]
    rw [min_eq_left hlt.le]
    exact ((((hasDerivAt_id' u).fun_pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)).congr_of_eventuallyEq hev
  · subst heq
    rw [min_self, hasDerivAt_iff_tendsto_slope_zero, ← tendsto_sub_nhds_zero_iff]
    have hval : portfolioHuberCore u u = (1 / 2 : ℝ) * u ^ 2 := by
      simp [portfolioHuberCore, show -u ≤ u by linarith]
    refine squeeze_zero_norm' ?_ (by simpa only [abs_zero] using
      (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (0 : ℝ) hε),
      self_mem_nhdsWithin] with h hball (hh : h ≠ 0)
    have hlt_eps : |h| < u := by simpa [Real.norm_eq_abs] using hball
    have hnonneg : -u ≤ u + h := by linarith [(abs_lt.mp hlt_eps).1]
    have hdiff : |portfolioHuberCore u (u + h) - portfolioHuberCore u u - u * h| ≤ |h| ^ 2 := by
      rw [hval]
      by_cases hgt0 : u + h > u
      · simp only [portfolioHuberCore, ite_eq_left hgt0]
        rw [show u * (u + h - u) + (1 / 2 : ℝ) * u ^ 2 - (1 / 2 : ℝ) * u ^ 2 - u * h = 0 by ring,
          abs_zero]
        exact sq_nonneg _
      · simp only [portfolioHuberCore, ite_eq_right hgt0, ite_eq_left hnonneg]
        rw [show (1 / 2 : ℝ) * (u + h) ^ 2 - (1 / 2 : ℝ) * u ^ 2 - u * h =
          (1 / 2 : ℝ) * h ^ 2 by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_pow]
        nlinarith [sq_nonneg (|h|)]
    rw [Real.norm_eq_abs, smul_eq_mul,
      show h⁻¹ * (portfolioHuberCore u (u + h) - portfolioHuberCore u u) - u =
        h⁻¹ * (portfolioHuberCore u (u + h) - portfolioHuberCore u u - u * h) by field_simp [hh],
      abs_mul, abs_inv]
    calc |h|⁻¹ * |portfolioHuberCore u (u + h) - portfolioHuberCore u u - u * h|
        ≤ |h|⁻¹ * |h| ^ 2 := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by field_simp [abs_ne_zero.mpr hh]
  · have hev : portfolioHuberCore ε =ᶠ[𝓝 u] fun v ↦ ε * (v - ε) + (1 / 2 : ℝ) * ε ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with v (hv : ε < v)
      simp only [portfolioHuberCore, ite_eq_left hv]
    rw [min_eq_right hgt.le]
    exact (((((hasDerivAt_id' u).sub_const ε).const_mul ε).add_const
      ((1 / 2 : ℝ) * ε ^ 2)).congr_deriv (by ring)).congr_of_eventuallyEq hev

private lemma hasDerivAt_portfolioHuberCore {ε : ℝ} (hε : 0 < ε) (u : ℝ) :
    HasDerivAt (portfolioHuberCore ε) (max (-ε) (min u ε)) u := by
  rcases le_or_gt 0 u with hu | hu
  · rw [max_eq_right (le_trans (by linarith) (le_min hu hε.le))]
    exact hasDerivAt_portfolioHuberCore_nonneg hε hu
  · have hcomp := (hasDerivAt_portfolioHuberCore_nonneg hε (by linarith : 0 ≤ -u)).comp_of_eq
      u (hasDerivAt_id' u).fun_neg rfl
    have hev : portfolioHuberCore ε =ᶠ[𝓝 u] fun v ↦ portfolioHuberCore ε (-v) :=
      Eventually.of_forall fun v ↦ (portfolioHuberCore_neg hε v).symm
    have hd_eq : min (-u) ε * -1 = max (-ε) (min u ε) := by
      rcases le_or_gt (-u) ε with hle | hgt
      · rw [min_eq_left hle, min_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [min_eq_right hgt.le, min_eq_left (by linarith), max_eq_left (by linarith)]; ring
    simpa [hd_eq] using hcomp.congr_of_eventuallyEq hev

/-- Repaired Huber-type penalty scaling identity linking `portfolioHuberPenalty ρ ε` to
`huberPenaltyWith` from `Defs.lean` when `0 < ρ` and `0 < ε`. -/
theorem portfolioHuberPenalty_eq_huberPenaltyWith {ρ ε : ℝ} (hρ : 0 < ρ) (hε : 0 < ε) (y : ℝ) :
    portfolioHuberPenalty ρ ε y =
      huberPenaltyWith (ε / Real.sqrt (2 * ρ)) ρ (y / Real.sqrt (2 * ρ)) := by
  set s : ℝ := Real.sqrt (2 * ρ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 2 * ρ := Real.sq_sqrt (by linarith)
  have habs_iff : |y / s - 1| ≤ ε / s ↔ s - ε ≤ y ∧ y ≤ s + ε := by
    rw [show y / s - 1 = (y - s) / s by field_simp [hs_pos.ne'], abs_div,
      abs_of_pos hs_pos, div_le_div_iff_of_pos_right hs_pos, abs_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  simp only [portfolioHuberPenalty, huberPenaltyWith_apply]
  have hfactor : ρ / (ε / s * (1 - ε / s / 2)) =
      (ρ / (ε * s - (1 / 2 : ℝ) * ε ^ 2)) * s ^ 2 := by
    field_simp [hs_pos.ne']
  by_cases hgt : y > s + ε
  · have hnot : ¬ |y / s - 1| ≤ ε / s := fun h ↦ by linarith [(habs_iff.mp h).2]
    have hy_gt : 0 < y / s - 1 := sub_pos.mpr ((one_lt_div hs_pos).mpr (by linarith))
    rw [ite_eq_left hgt, ite_eq_right hnot, abs_of_pos hy_gt, hfactor, mul_assoc]
    congr 1; field_simp [hs_pos.ne']; ring
  · rw [ite_eq_right hgt]
    by_cases hge : s - ε ≤ y
    · have hle : y ≤ s + ε := not_lt.mp hgt
      have habs : |y / s - 1| ≤ ε / s := habs_iff.mpr ⟨hge, hle⟩
      rw [ite_eq_left hge, ite_eq_left habs, hfactor, mul_assoc]
      congr 1; field_simp [hs_pos.ne']; ring
    · have hnot : ¬ |y / s - 1| ≤ ε / s := fun h ↦ hge (habs_iff.mp h).1
      have hy_lt : y / s - 1 < 0 := sub_neg.mpr ((div_lt_one hs_pos).mpr (by linarith))
      rw [ite_eq_right hge, ite_eq_right hnot, abs_of_neg hy_lt, hfactor, mul_assoc]
      congr 1; field_simp [hs_pos.ne']; ring

/-- First derivative (`HasDerivAt`) of `portfolioHuberPenalty ρ ε` for `0 < ε`. -/
theorem hasDerivAt_portfolioHuberPenalty (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    HasDerivAt (portfolioHuberPenalty ρ ε)
      ((ρ / (ε * Real.sqrt (2 * ρ) - (1 / 2 : ℝ) * ε ^ 2)) *
        max (-ε) (min (y - Real.sqrt (2 * ρ)) ε)) y := by
  have heq : portfolioHuberPenalty ρ ε = fun t ↦
      (ρ / (ε * Real.sqrt (2 * ρ) - (1 / 2 : ℝ) * ε ^ 2)) *
        portfolioHuberCore ε (t - Real.sqrt (2 * ρ)) := funext fun t ↦ by
    dsimp only [portfolioHuberPenalty, portfolioHuberCore]
    congr 1
    by_cases h1 : t > Real.sqrt (2 * ρ) + ε
    · have h1' : t - Real.sqrt (2 * ρ) > ε := by linarith
      rw [ite_eq_left h1, ite_eq_left h1']
    · have h1' : ¬ t - Real.sqrt (2 * ρ) > ε := by linarith
      rw [ite_eq_right h1, ite_eq_right h1']
      by_cases h2 : Real.sqrt (2 * ρ) - ε ≤ t
      · have h2' : -ε ≤ t - Real.sqrt (2 * ρ) := by linarith
        rw [ite_eq_left h2, ite_eq_left h2']
      · have h2' : ¬ -ε ≤ t - Real.sqrt (2 * ρ) := by linarith
        rw [ite_eq_right h2, ite_eq_right h2']
  rw [heq]
  have hc := (hasDerivAt_portfolioHuberCore hε (y - Real.sqrt (2 * ρ))).comp y
    ((hasDerivAt_id' y).sub_const (Real.sqrt (2 * ρ)))
  simpa using hc.const_mul (ρ / (ε * Real.sqrt (2 * ρ) - (1 / 2 : ℝ) * ε ^ 2))

/-- `portfolioHuberPenalty ρ ε` is `ContDiff ℝ 1` whenever `0 < ε`. -/
theorem contDiff_portfolioHuberPenalty (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 1 (portfolioHuberPenalty ρ ε) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun y ↦ (hasDerivAt_portfolioHuberPenalty ρ hε y).differentiableAt, ?_⟩
  rw [show deriv (portfolioHuberPenalty ρ ε) = fun y ↦
      (ρ / (ε * Real.sqrt (2 * ρ) - (1 / 2 : ℝ) * ε ^ 2)) *
        max (-ε) (min (y - Real.sqrt (2 * ρ)) ε) from
    funext fun y ↦ (hasDerivAt_portfolioHuberPenalty ρ hε y).deriv]
  fun_prop

/-- Verification of `(P.1)--(P.2)` for `portfolioHuberPenalty ρ ε` at `s = √(2ρ)` when `0 < ρ`
and `0 < ε < √(2ρ)`. -/
theorem isSparsePenaltyComponent_portfolioHuberPenalty {ρ ε : ℝ} (hρ : 0 < ρ)
    (hε0 : 0 < ε) (hε_lt : ε < Real.sqrt (2 * ρ)) :
    IsSparsePenaltyComponent ρ (portfolioHuberPenalty ρ ε) (Real.sqrt (2 * ρ)) := by
  set s : ℝ := Real.sqrt (2 * ρ)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hbase := isSparsePenaltyComponent_huberPenaltyWith (div_pos hε0 hs_pos)
    ((div_lt_one hs_pos).mpr hε_lt) hρ
  have hfun : portfolioHuberPenalty ρ ε = fun y ↦ huberPenaltyWith (ε / s) ρ (y / s) :=
    funext (portfolioHuberPenalty_eq_huberPenaltyWith hρ hε0)
  rw [hfun]
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, hs_pos, fun t ht ↦ ?_, ?_⟩
  · simp only [smul_eq_mul]
    rw [show (a * x + b * y) / s = a * (x / s) + b * (y / s) by ring]
    exact hbase.convexOn.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  · change huberPenaltyWith (ε / s) ρ (s / s) < huberPenaltyWith (ε / s) ρ (t / s)
    rw [div_self hs_pos.ne']
    exact hbase.lt_of_ne fun heq ↦ ht (by
      calc t = (t / s) * s := (div_mul_cancel₀ t hs_pos.ne').symm
        _ = 1 * s := by rw [heq]
        _ = s := one_mul s)
  · change huberPenaltyWith (ε / s) ρ (0 / s) - huberPenaltyWith (ε / s) ρ (s / s) = ρ
    rw [zero_div, div_self hs_pos.ne']
    exact hbase.zero_sub_min_eq

end PortfolioHuber

end SparsePortfolio

end Papers.arxiv_2312_15706
