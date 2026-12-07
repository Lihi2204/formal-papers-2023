/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orazio Pinti, Assad A. Oberai, "A few-shot
   graph Laplacian-based approach for improving the accuracy of low-fidelity data",
   arXiv:2304.04862 (v1), https://arxiv.org/abs/2304.04862. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04862.Defs
public import Papers.arxiv_2304_04862.Gradient
public import Mathlib.Analysis.Matrix.Spectrum

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hessian Analysis and Positive-Definiteness of the Bi-Fidelity Objective

Second Fréchet derivatives, Schwarz symmetry, coordinate Hessian matrix, frozen unit-residual
projections, quadratic-form lower bounds, and positive-definiteness of the Hessian of the
bi-fidelity objective functional $\mathsf{J}(\bm{\alpha})$ from Pinti and Oberai
(`arXiv:2304.04862v1`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_04862.normalizedGraphLaplacian_pp_posSemidef`,
  `Papers.arxiv_2304_04862.symNormalizedGraphLaplacian_posSemidef`,
  `Papers.arxiv_2304_04862.eigenvalue_nonneg_of_posSemidef`: PSD of symmetric normalized graph
  Laplacians ($p = q$, incl. $p = q = 1/2$) and eigenvalue nonnegativity.
- `Papers.arxiv_2304_04862.influenceFunctionHessCLM`,
  `Papers.arxiv_2304_04862.biFidelityPointHessCLM`,
  `Papers.arxiv_2304_04862.totalObjectiveHessCLM`, `Papers.arxiv_2304_04862.hessianMatrix`:
  bilinear second Fréchet differentials and coordinate Hessian matrix $H_{pquv}$.
- `Papers.arxiv_2304_04862.residualUnitDir`, `Papers.arxiv_2304_04862.projectedPointHessCLM`,
  `Papers.arxiv_2304_04862.projectedPointHessMatrix`: unit residual direction and Hessian of
  the projected bi-fidelity point $z^i$.
- `Papers.arxiv_2304_04862.hessianMatrix_eq_projectedPoint`,
  `Papers.arxiv_2304_04862.hasDerivAt_totalObjectiveGradEntry_coord`,
  `Papers.arxiv_2304_04862.deriv_totalObjectiveGradEntry_coord`,
  `Papers.arxiv_2304_04862.dotProduct_hessianMatrix_mulVec`,
  `Papers.arxiv_2304_04862.dotProduct_hessianMatrix_mulVec_ge_ip`: exact coordinate and
  quadratic-form Hessian identities and Rayleigh-quotient lower bound.
- `Papers.arxiv_2304_04862.minResidualHessEig`,
  `Papers.arxiv_2304_04862.hessianMatrix_posDef_of_nonneg`,
  `Papers.arxiv_2304_04862.hessianMatrix_posDef_of_neg`,
  `Papers.arxiv_2304_04862.hessianMatrix_posDef`: Hessian positive-definiteness (Property 2).

## Source correspondence

Compiled `templateArxiv.tex` (`arXiv:2304.04862v1`):
- Section 4, Property 2 (line 224): positive-definiteness of the Hessian of $\mathsf{J}$ in
  the limit of small data misfit.
- Appendix B (`appx_hessian`, lines 573--615): `eq:hessian_data` (line 580), definition of
  $z^i$ (line 584), `eq:hessian_data2` (line 590), `eq:hessian_ip` (line 598), and the two-case
  positive-definiteness proof for $\zeta \ge 0$ and $\zeta < 0$ (lines 602--615).

## Formalization Notes

- In Appendix B, line 579 prints $\partial^2 \mathsf{J}_{\mathrm{data}} /
  (\partial\alpha_{pq}\partial\alpha_{uv})$ as a typographical slip for the total objective
  $\partial^2 \mathsf{J} / (\partial\alpha_{pq}\partial\alpha_{uv})$, as confirmed by line 576
  and the presence of the regularization term $\frac{\omega}{K}(1 + \lambda_v/\tau)^2
  \delta_{pu}\delta_{qv}$ in line 580.
- In Appendix B, line 584 writes $z^i \equiv \frac{\bm{w}^i - \bm{u}^i}{\|\bm{w}^i - \bm{u}^i\|}
  \cdot \bm{w}^i$ and differentiates $\bm{w}^i$ along the unit residual direction evaluated at
  the differentiation point $\bm{\alpha}$ (line 580); `projectedPointHessCLM` makes this frozen
  unit direction explicit via `residualUnitDir` (with $0$ when $\bm{w}^i = \bm{u}^i$).
-/

public section

namespace Papers.arxiv_2304_04862

/-! ### 1. Positive Semidefiniteness of Symmetric Graph Laplacians -/

/-- For symmetric entrywise-nonnegative weights $\bm{W}$ and equal exponents $p = q$, the
normalized graph Laplacian $\bm{L} = \bm{D}^{-p}(\bm{D} - \bm{W})\bm{D}^{-p}$ is positive
semidefinite. -/
theorem normalizedGraphLaplacian_pp_posSemidef {NBar : ℕ}
    {W : Matrix (Fin NBar) (Fin NBar) ℝ} (hnonneg : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm)
    (p : ℝ) : (normalizedGraphLaplacian W p p).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨Matrix.isHermitian_iff_isSymm.mpr (normalizedGraphLaplacian_isSymm hsymm p), fun x ↦ ?_⟩
  let Dneg : Matrix (Fin NBar) (Fin NBar) ℝ := Matrix.diagonal fun i ↦ (degreeVec W i) ^ (-p)
  have hDnegSymm : Dneg.IsSymm := Matrix.isSymm_diagonal _
  have hL : normalizedGraphLaplacian W p p = Dneg * unnormalizedGraphLaplacian W * Dneg := by
    ext i j; simp [normalizedGraphLaplacian_def, unnormalizedGraphLaplacian_def, Dneg]
  have hquad : star x ⬝ᵥ (normalizedGraphLaplacian W p p).mulVec x =
      (Dneg.mulVec x) ⬝ᵥ (unnormalizedGraphLaplacian W).mulVec (Dneg.mulVec x) := by
    rw [star_trivial, hL, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec]
    congr 1; ext k; simp only [Matrix.vecMul, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hDnegSymm.apply k i, mul_comm]
  rw [hquad]; simpa only [star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (unnormalizedGraphLaplacian_posSemidef hnonneg hsymm)).2 (Dneg.mulVec x)

/-- For symmetric entrywise-nonnegative weights $\bm{W}$, the symmetric normalized graph
Laplacian $\bm{L}_{\mathrm{sym}} = \bm{D}^{-1/2}(\bm{D} - \bm{W})\bm{D}^{-1/2}$ ($p = q = 1/2$)
is positive semidefinite. -/
theorem symNormalizedGraphLaplacian_posSemidef {NBar : ℕ}
    {W : Matrix (Fin NBar) (Fin NBar) ℝ} (hnonneg : ∀ i j, 0 ≤ W i j) (hsymm : W.IsSymm) :
    (symNormalizedGraphLaplacian W).PosSemidef := by
  rw [symNormalizedGraphLaplacian_def]
  exact normalizedGraphLaplacian_pp_posSemidef hnonneg hsymm _

/-- Every eigenvalue corresponding to a unit eigenvector of a positive semidefinite real matrix
is nonnegative. -/
theorem eigenvalue_nonneg_of_posSemidef {NBar : ℕ} {L : Matrix (Fin NBar) (Fin NBar) ℝ}
    (hL : L.PosSemidef) {φ : Fin NBar → ℝ} {lam : ℝ}
    (heig : L.mulVec φ = lam • φ) (hnorm : φ ⬝ᵥ φ = 1) : 0 ≤ lam := by
  have hnonneg : 0 ≤ star φ ⬝ᵥ L.mulVec φ :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hL).2 φ
  rw [star_trivial, heig, dotProduct_smul, smul_eq_mul, hnorm, mul_one] at hnonneg; exact hnonneg

/-! ### 2. Bilinear Second Fréchet Differentials and Schwarz Symmetry -/

/-- Bilinear second Fréchet differential of `influenceFunction Φ · j i` at `α`. -/
noncomputable def influenceFunctionHessCLM {NBar N K : ℕ}
    (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) (j : Fin N) (i : Fin NBar) :
    (Fin N → Fin K → ℝ) →L[ℝ] (Fin N → Fin K → ℝ) →L[ℝ] ℝ :=
  (influenceFunctionDerivCLM Φ α j i).smulRight
      (auxFunctionCLM Φ j i - ∑ k : Fin N, influenceFunction Φ α k i • auxFunctionCLM Φ k i) -
    influenceFunction Φ α j i •
      ∑ k : Fin N, (influenceFunctionDerivCLM Φ α k i).smulRight (auxFunctionCLM Φ k i)

/-- Definitional expansion of `influenceFunctionHessCLM`. -/
lemma influenceFunctionHessCLM_def {NBar N K : ℕ}
    (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) (j : Fin N) (i : Fin NBar) :
    influenceFunctionHessCLM Φ α j i =
      (influenceFunctionDerivCLM Φ α j i).smulRight
          (auxFunctionCLM Φ j i -
            ∑ k : Fin N, influenceFunction Φ α k i • auxFunctionCLM Φ k i) -
        influenceFunction Φ α j i •
          ∑ k : Fin N, (influenceFunctionDerivCLM Φ α k i).smulRight (auxFunctionCLM Φ k i) := by
  rw [influenceFunctionHessCLM]

/-- Bilinear evaluation of `influenceFunctionHessCLM`. -/
@[simp, grind =]
lemma influenceFunctionHessCLM_apply {NBar N K : ℕ}
    (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) (j : Fin N) (i : Fin NBar)
    (h₁ h₂ : Fin N → Fin K → ℝ) :
    influenceFunctionHessCLM Φ α j i h₁ h₂ =
      influenceFunctionDerivCLM Φ α j i h₁ *
        (auxFunction Φ h₂ j i - ∑ k : Fin N, influenceFunction Φ α k i * auxFunction Φ h₂ k i) -
      influenceFunction Φ α j i *
        ∑ k : Fin N, influenceFunctionDerivCLM Φ α k i h₁ * auxFunction Φ h₂ k i := by
  simp [influenceFunctionHessCLM_def]

/-- For $N \ge 1$, Fréchet derivative of `influenceFunctionDerivCLM Φ · j i` at `α`. -/
theorem hasFDerivAt_influenceFunctionDerivCLM {NBar N K : ℕ} [NeZero N]
    (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) (j : Fin N) (i : Fin NBar) :
    HasFDerivAt (fun x ↦ influenceFunctionDerivCLM Φ x j i)
      (influenceFunctionHessCLM Φ α j i) α := by
  have hsum : HasFDerivAt
      (fun x ↦ ∑ k : Fin N, influenceFunction Φ x k i • auxFunctionCLM Φ k i)
      (∑ k : Fin N, (influenceFunctionDerivCLM Φ α k i).smulRight (auxFunctionCLM Φ k i)) α :=
    HasFDerivAt.congr_of_eventuallyEq
      (HasFDerivAt.sum (u := Finset.univ) fun k _ ↦
        (hasFDerivAt_influenceFunction Φ α k i).smul_const (auxFunctionCLM Φ k i))
      (Filter.Eventually.of_forall fun x ↦ by simp)
  have hdiff : HasFDerivAt
      (fun x ↦ auxFunctionCLM Φ j i -
        ∑ k : Fin N, influenceFunction Φ x k i • auxFunctionCLM Φ k i)
      (0 - ∑ k : Fin N, (influenceFunctionDerivCLM Φ α k i).smulRight (auxFunctionCLM Φ k i)) α :=
    (hasFDerivAt_const (auxFunctionCLM Φ j i) α).sub hsum
  have hprod : HasFDerivAt (fun x ↦ influenceFunctionDerivCLM Φ x j i) _ α :=
    HasFDerivAt.congr_of_eventuallyEq
      ((hasFDerivAt_influenceFunction Φ α j i).smul hdiff)
      (Filter.Eventually.of_forall fun x ↦ influenceFunctionDerivCLM_def Φ x j i)
  refine HasFDerivAt.congr_fderiv hprod ?_
  ext h₁ h₂
  simp only [influenceFunctionHessCLM_apply, add_apply, smul_apply, sub_apply, zero_apply,
    ContinuousLinearMap.smulRight_apply, sum_apply, auxFunctionCLM_apply, smul_eq_mul]
  ring

/-- Bilinear second Fréchet differential of `biFidelityPoint uBar uHigh hN Φ · i` at `α`. -/
noncomputable def biFidelityPointHessCLM {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) (i : Fin NBar) :
    (Fin N → Fin K → ℝ) →L[ℝ] (Fin N → Fin K → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
  ∑ j : Fin N,
    ((ContinuousLinearMap.smulRightL ℝ (Fin N → Fin K → ℝ) (EuclideanSpace ℝ (Fin D))).flip
      (uHigh j - uBar (Fin.castLE hN j))).comp (influenceFunctionHessCLM Φ α j i)

/-- Definitional expansion of `biFidelityPointHessCLM`. -/
lemma biFidelityPointHessCLM_def {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) (i : Fin NBar) :
    biFidelityPointHessCLM uBar uHigh hN Φ α i = ∑ j : Fin N,
      ((ContinuousLinearMap.smulRightL ℝ (Fin N → Fin K → ℝ) (EuclideanSpace ℝ (Fin D))).flip
        (uHigh j - uBar (Fin.castLE hN j))).comp (influenceFunctionHessCLM Φ α j i) := by
  rw [biFidelityPointHessCLM]

/-- Bilinear evaluation of `biFidelityPointHessCLM`. -/
@[simp, grind =]
lemma biFidelityPointHessCLM_apply {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) (i : Fin NBar)
    (h₁ h₂ : Fin N → Fin K → ℝ) :
    biFidelityPointHessCLM uBar uHigh hN Φ α i h₁ h₂ =
      ∑ j : Fin N, influenceFunctionHessCLM Φ α j i h₁ h₂ •
        (uHigh j - uBar (Fin.castLE hN j)) := by
  simp only [biFidelityPointHessCLM_def, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply]

/-- For $N \ge 1$, Fréchet derivative of `biFidelityPointDerivCLM uBar uHigh hN Φ · i` at `α`. -/
theorem hasFDerivAt_biFidelityPointDerivCLM {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) (i : Fin NBar) :
    HasFDerivAt (fun x ↦ biFidelityPointDerivCLM uBar uHigh hN Φ x i)
      (biFidelityPointHessCLM uBar uHigh hN Φ α i) α := by
  have hsum : HasFDerivAt
      (fun x ↦ ∑ j : Fin N,
        ((ContinuousLinearMap.smulRightL ℝ (Fin N → Fin K → ℝ) (EuclideanSpace ℝ (Fin D))).flip
          (uHigh j - uBar (Fin.castLE hN j))) (influenceFunctionDerivCLM Φ x j i))
      (biFidelityPointHessCLM uBar uHigh hN Φ α i) α := by
    rw [biFidelityPointHessCLM_def]
    exact HasFDerivAt.congr_of_eventuallyEq
      (HasFDerivAt.sum (u := Finset.univ) fun j _ ↦
        (((ContinuousLinearMap.smulRightL ℝ (Fin N → Fin K → ℝ) (EuclideanSpace ℝ (Fin D))).flip
          (uHigh j - uBar (Fin.castLE hN j))).hasFDerivAt).comp α
            (hasFDerivAt_influenceFunctionDerivCLM Φ α j i))
      (Filter.Eventually.of_forall fun x ↦ by simp)
  refine HasFDerivAt.congr_of_eventuallyEq hsum ?_
  refine Filter.Eventually.of_forall fun x ↦ ?_
  dsimp only; rw [biFidelityPointDerivCLM_def]; exact Finset.sum_congr rfl fun j _ ↦ rfl

/-- Bilinear second Fréchet differential of the total objective $\mathsf{J}(\bm{\alpha})$
(Appendix B, eq. (23)):
$$(h_1, h_2) \mapsto \frac{2}{N} \Big[
  \sum_{i=1}^{N} \langle \bm{w}^i - \bm{u}^i, D^2 \bm{w}^i[h_1, h_2] \rangle +
  \sum_{i=1}^{N} \langle D\bm{w}^i[h_1], D\bm{w}^i[h_2] \rangle +
  \frac{\omega}{K} \sum_{u=1}^{N} \sum_{v=1}^{K}
    \left(1 + \frac{\lambda_v}{\tau}\right)^2 (h_1)_{uv} (h_2)_{uv} \Big].$$ -/
noncomputable def totalObjectiveHessCLM {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) :
    (Fin N → Fin K → ℝ) →L[ℝ] (Fin N → Fin K → ℝ) →L[ℝ] ℝ :=
  (2 / (N : ℝ)) •
    (∑ i : Fin N,
      ((ContinuousLinearMap.compL ℝ (Fin N → Fin K → ℝ) (EuclideanSpace ℝ (Fin D)) ℝ)
        (innerSL ℝ (biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i))).comp
        (biFidelityPointHessCLM uBar uHigh hN Φ α (Fin.castLE hN i)) +
    ∑ i : Fin N,
      ((ContinuousLinearMap.compL ℝ (Fin N → Fin K → ℝ) (EuclideanSpace ℝ (Fin D)) ℝ).flip
        (biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i))).comp
        ((isBoundedBilinearMap_inner (𝕜 := ℝ)
          (E := EuclideanSpace ℝ (Fin D))).toContinuousLinearMap.comp
          (biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i))) +
    (ω / (K : ℝ)) • ∑ u : Fin N, ∑ v : Fin K,
      ((1 + lam v / τ) ^ 2) •
        (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) v).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin K → ℝ) u)).smulRight
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) v).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin K → ℝ) u))))

/-- Definitional expansion of `totalObjectiveHessCLM`. -/
lemma totalObjectiveHessCLM_def {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) :
    totalObjectiveHessCLM uBar uHigh hN τ ω lam Φ α =
      (2 / (N : ℝ)) •
        (∑ i : Fin N,
          ((ContinuousLinearMap.compL ℝ (Fin N → Fin K → ℝ) (EuclideanSpace ℝ (Fin D)) ℝ)
            (innerSL ℝ (biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i))).comp
            (biFidelityPointHessCLM uBar uHigh hN Φ α (Fin.castLE hN i)) +
        ∑ i : Fin N,
          ((ContinuousLinearMap.compL ℝ (Fin N → Fin K → ℝ) (EuclideanSpace ℝ (Fin D)) ℝ).flip
            (biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i))).comp
            ((isBoundedBilinearMap_inner (𝕜 := ℝ)
              (E := EuclideanSpace ℝ (Fin D))).toContinuousLinearMap.comp
              (biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i))) +
        (ω / (K : ℝ)) • ∑ u : Fin N, ∑ v : Fin K,
          ((1 + lam v / τ) ^ 2) •
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) v).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin K → ℝ) u)).smulRight
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) v).comp
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin K → ℝ) u)))) := by
  rw [totalObjectiveHessCLM]

/-- Bilinear evaluation of `totalObjectiveHessCLM`. -/
@[simp, grind =]
lemma totalObjectiveHessCLM_apply {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α h₁ h₂ : Fin N → Fin K → ℝ) :
    totalObjectiveHessCLM uBar uHigh hN τ ω lam Φ α h₁ h₂ =
      (2 / (N : ℝ)) *
        (∑ i : Fin N,
          inner ℝ (biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i)
            (biFidelityPointHessCLM uBar uHigh hN Φ α (Fin.castLE hN i) h₁ h₂) +
        ∑ i : Fin N,
          inner ℝ (biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i) h₁)
            (biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i) h₂) +
        (ω / (K : ℝ)) * ∑ u : Fin N, ∑ v : Fin K,
          (1 + lam v / τ) ^ 2 * h₁ u v * h₂ u v) := by
  simp only [totalObjectiveHessCLM_def, smul_apply, add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, innerSL_apply_apply,
    IsBoundedBilinearMap.toContinuousLinearMap_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  congr 3
  refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- For $N \ge 1$, Fréchet derivative of `totalObjectiveDerivCLM uBar uHigh hN τ ω lam Φ` at
`α`. -/
theorem hasFDerivAt_totalObjectiveDerivCLM {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) :
    HasFDerivAt (fun x ↦ totalObjectiveDerivCLM uBar uHigh hN τ ω lam Φ x)
      (totalObjectiveHessCLM uBar uHigh hN τ ω lam Φ α) α := by
  let inn : EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) →L[ℝ] ℝ :=
    (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin D))).toContinuousLinearMap
  have hdata_i (i : Fin N) : HasFDerivAt
      (fun x ↦ (inn (biFidelityPoint uBar uHigh hN Φ x (Fin.castLE hN i) - uHigh i)).comp
        (biFidelityPointDerivCLM uBar uHigh hN Φ x (Fin.castLE hN i)))
      (((ContinuousLinearMap.compL ℝ (Fin N → Fin K → ℝ) (EuclideanSpace ℝ (Fin D)) ℝ)
        (inn (biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i))).comp
        (biFidelityPointHessCLM uBar uHigh hN Φ α (Fin.castLE hN i)) +
      ((ContinuousLinearMap.compL ℝ (Fin N → Fin K → ℝ) (EuclideanSpace ℝ (Fin D)) ℝ).flip
        (biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i))).comp
        (inn.comp (biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i)))) α :=
    (inn.hasFDerivAt.comp α
      ((hasFDerivAt_biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i)).sub_const
        (uHigh i))).clm_comp
      (hasFDerivAt_biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i))
  have hdata : HasFDerivAt (fun x ↦ dataMisfitDerivCLM uBar uHigh hN Φ x) _ α :=
    HasFDerivAt.congr_of_eventuallyEq
      ((HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hdata_i i).const_smul (2 / (N : ℝ)))
      (Filter.Eventually.of_forall fun x ↦ by
        ext h
        simp only [dataMisfitDerivCLM_def, Pi.smul_apply, Finset.sum_apply, smul_apply,
          sum_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
          IsBoundedBilinearMap.toContinuousLinearMap_apply, inn])
  let proj (u : Fin N) (v : Fin K) : (Fin N → Fin K → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) v).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin K → ℝ) u)
  have hreg_uv (u : Fin N) (v : Fin K) : HasFDerivAt
      (fun x : Fin N → Fin K → ℝ ↦
        (((2 * x u v / ((K : ℝ) * (N : ℝ))) * (1 + lam v / τ) ^ 2 : ℝ) • proj u v))
      (((2 / ((K : ℝ) * (N : ℝ))) * (1 + lam v / τ) ^ 2) •
        (proj u v).smulRight (proj u v)) α := by
    have hcoeff : HasFDerivAt
        (fun x : Fin N → Fin K → ℝ ↦
          ((2 / ((K : ℝ) * (N : ℝ))) * (1 + lam v / τ) ^ 2) * proj u v x)
        (((2 / ((K : ℝ) * (N : ℝ))) * (1 + lam v / τ) ^ 2) • proj u v) α :=
      (proj u v).hasFDerivAt.const_mul ((2 / ((K : ℝ) * (N : ℝ))) * (1 + lam v / τ) ^ 2)
    have hreg_uv1 : HasFDerivAt
        (fun x : Fin N → Fin K → ℝ ↦
          (((2 * x u v / ((K : ℝ) * (N : ℝ))) * (1 + lam v / τ) ^ 2 : ℝ) • proj u v)) _ α :=
      HasFDerivAt.congr_of_eventuallyEq (hcoeff.smul_const (proj u v))
        (Filter.Eventually.of_forall fun x ↦ by
          dsimp only [proj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
          congr 1
          ring)
    refine HasFDerivAt.congr_fderiv hreg_uv1 ?_
    ext h₁ h₂
    simp only [smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  have hreg : HasFDerivAt (fun x ↦ spectralRegDerivCLM τ lam x) _ α :=
    HasFDerivAt.congr_of_eventuallyEq
      (HasFDerivAt.sum (u := Finset.univ) fun u _ ↦
        HasFDerivAt.sum (u := Finset.univ) fun v _ ↦ hreg_uv u v)
      (Filter.Eventually.of_forall fun x ↦ by simp [spectralRegDerivCLM_def, proj])
  have htot : HasFDerivAt (fun x ↦ totalObjectiveDerivCLM uBar uHigh hN τ ω lam Φ x) _ α :=
    HasFDerivAt.congr_of_eventuallyEq
      (hdata.add (hreg.const_smul ω))
      (Filter.Eventually.of_forall fun x ↦ totalObjectiveDerivCLM_def uBar uHigh hN τ ω lam Φ x)
  refine HasFDerivAt.congr_fderiv htot ?_
  ext h₁ h₂
  simp only [totalObjectiveHessCLM_apply, smul_apply, add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply,
    ContinuousLinearMap.flip_apply, IsBoundedBilinearMap.toContinuousLinearMap_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, inn, proj]
  rw [mul_add (2 / (N : ℝ)), Finset.mul_sum]
  congr 1
  · rw [← Finset.sum_add_distrib, Finset.mul_sum]
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring

/-- Schwarz symmetry of `totalObjectiveHessCLM` for $N \ge 1$. -/
theorem totalObjectiveHessCLM_symm {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α h₁ h₂ : Fin N → Fin K → ℝ) :
    totalObjectiveHessCLM uBar uHigh hN τ ω lam Φ α h₁ h₂ =
      totalObjectiveHessCLM uBar uHigh hN τ ω lam Φ α h₂ h₁ :=
  second_derivative_symmetric
    (fun y ↦ ((hasFDerivAt_dataMisfitLoss uBar uHigh hN Φ y).add
      ((hasFDerivAt_spectralRegLoss τ lam y).const_mul ω)).congr_fderiv
        (totalObjectiveDerivCLM_def uBar uHigh hN τ ω lam Φ y).symm)
    (hasFDerivAt_totalObjectiveDerivCLM uBar uHigh hN τ ω lam Φ α) h₁ h₂

/-! ### 3. Coordinate Hessian Matrix and Frozen Unit-Residual Projections -/

/-- Coordinate Hessian matrix $H_{(p,q),(u,v)} = \partial^2 \mathsf{J} /
(\partial\alpha_{pq} \partial\alpha_{uv})$ indexed by `Fin N × Fin K` (Appendix B, eq.
(23)). -/
noncomputable def hessianMatrix {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) :
    Matrix (Fin N × Fin K) (Fin N × Fin K) ℝ :=
  Matrix.of fun a b ↦
    totalObjectiveHessCLM uBar uHigh hN τ ω lam Φ α (basisMatrix a.1 a.2) (basisMatrix b.1 b.2)

/-- Definitional expansion of `hessianMatrix`. -/
lemma hessianMatrix_def {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) :
    hessianMatrix uBar uHigh hN τ ω lam Φ α = Matrix.of fun a b ↦
      totalObjectiveHessCLM uBar uHigh hN τ ω lam Φ α
        (basisMatrix a.1 a.2) (basisMatrix b.1 b.2) := by rw [hessianMatrix]

/-- Entrywise evaluation of `hessianMatrix`. -/
@[simp, grind =]
lemma hessianMatrix_apply {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (a b : Fin N × Fin K) :
    hessianMatrix uBar uHigh hN τ ω lam Φ α a b =
      totalObjectiveHessCLM uBar uHigh hN τ ω lam Φ α
        (basisMatrix a.1 a.2) (basisMatrix b.1 b.2) := by rw [hessianMatrix_def, Matrix.of_apply]

/-- For $N \ge 1$, the coordinate Hessian matrix `hessianMatrix` is symmetric. -/
theorem hessianMatrix_isSymm {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) :
    (hessianMatrix uBar uHigh hN τ ω lam Φ α).IsSymm := by
  ext a b; simp only [Matrix.transpose_apply, hessianMatrix_apply]
  exact totalObjectiveHessCLM_symm uBar uHigh hN τ ω lam Φ α
    (basisMatrix b.1 b.2) (basisMatrix a.1 a.2)

/-- For $N \ge 1$, the coordinate Hessian matrix `hessianMatrix` is Hermitian. -/
theorem hessianMatrix_isHermitian {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) :
    (hessianMatrix uBar uHigh hN τ ω lam Φ α).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (hessianMatrix_isSymm uBar uHigh hN τ ω lam Φ α)

/-- Unit residual direction $(\bm{w}^i(\bm{\alpha}_0) - \bm{u}^i) /
\|\bm{w}^i(\bm{\alpha}_0) - \bm{u}^i\|_2$ (or $0$ when the residual vanishes). -/
noncomputable def residualUnitDir {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α₀ : Fin N → Fin K → ℝ) (i : Fin N) :
    EuclideanSpace ℝ (Fin D) :=
  let r := biFidelityPoint uBar uHigh hN Φ α₀ (Fin.castLE hN i) - uHigh i
  if r = 0 then 0 else ‖r‖⁻¹ • r

/-- Definitional expansion of `residualUnitDir`. -/
lemma residualUnitDir_def {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α₀ : Fin N → Fin K → ℝ) (i : Fin N) :
    residualUnitDir uBar uHigh hN Φ α₀ i =
      let r := biFidelityPoint uBar uHigh hN Φ α₀ (Fin.castLE hN i) - uHigh i
      if r = 0 then 0 else ‖r‖⁻¹ • r := by rw [residualUnitDir]

/-- Scaling `residualUnitDir` by the residual norm recovers the residual vector
unconditionally. -/
private lemma norm_smul_residualUnitDir {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α₀ : Fin N → Fin K → ℝ) (i : Fin N) :
    ‖biFidelityPoint uBar uHigh hN Φ α₀ (Fin.castLE hN i) - uHigh i‖ •
      residualUnitDir uBar uHigh hN Φ α₀ i =
      biFidelityPoint uBar uHigh hN Φ α₀ (Fin.castLE hN i) - uHigh i := by
  rw [residualUnitDir_def]; dsimp only
  set r := biFidelityPoint uBar uHigh hN Φ α₀ (Fin.castLE hN i) - uHigh i
  by_cases hr : r = 0
  · simp [hr]
  · simp only [hr, ↓reduceIte, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hr), one_smul]

/-- Bilinear second Fréchet differential of the projected bi-fidelity point $z^i$ along the
frozen unit residual direction at $\bm{\alpha}_0$ (Appendix B, line 584). -/
noncomputable def projectedPointHessCLM {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α₀ α : Fin N → Fin K → ℝ) (i : Fin N) :
    (Fin N → Fin K → ℝ) →L[ℝ] (Fin N → Fin K → ℝ) →L[ℝ] ℝ :=
  ((ContinuousLinearMap.compL ℝ (Fin N → Fin K → ℝ) (EuclideanSpace ℝ (Fin D)) ℝ)
    (innerSL ℝ (residualUnitDir uBar uHigh hN Φ α₀ i))).comp
    (biFidelityPointHessCLM uBar uHigh hN Φ α (Fin.castLE hN i))

/-- Definitional expansion of `projectedPointHessCLM`. -/
lemma projectedPointHessCLM_def {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α₀ α : Fin N → Fin K → ℝ) (i : Fin N) :
    projectedPointHessCLM uBar uHigh hN Φ α₀ α i =
      ((ContinuousLinearMap.compL ℝ (Fin N → Fin K → ℝ) (EuclideanSpace ℝ (Fin D)) ℝ)
        (innerSL ℝ (residualUnitDir uBar uHigh hN Φ α₀ i))).comp
        (biFidelityPointHessCLM uBar uHigh hN Φ α (Fin.castLE hN i)) := by
  rw [projectedPointHessCLM]

/-- Bilinear evaluation of `projectedPointHessCLM`. -/
@[simp, grind =]
lemma projectedPointHessCLM_apply {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α₀ α : Fin N → Fin K → ℝ) (i : Fin N)
    (h₁ h₂ : Fin N → Fin K → ℝ) :
    projectedPointHessCLM uBar uHigh hN Φ α₀ α i h₁ h₂ =
      inner ℝ (residualUnitDir uBar uHigh hN Φ α₀ i)
        (biFidelityPointHessCLM uBar uHigh hN Φ α (Fin.castLE hN i) h₁ h₂) := by
  simp only [projectedPointHessCLM_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, innerSL_apply_apply]

/-- Coordinate Hessian matrix $\partial^2 z^i / (\partial\alpha_{pq} \partial\alpha_{uv})$
indexed by `Fin N × Fin K` (Appendix B, eqs. (23)--(25)). -/
noncomputable def projectedPointHessMatrix {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α₀ α : Fin N → Fin K → ℝ) (i : Fin N) :
    Matrix (Fin N × Fin K) (Fin N × Fin K) ℝ :=
  Matrix.of fun a b ↦
    projectedPointHessCLM uBar uHigh hN Φ α₀ α i (basisMatrix a.1 a.2) (basisMatrix b.1 b.2)

/-- Definitional expansion of `projectedPointHessMatrix`. -/
lemma projectedPointHessMatrix_def {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α₀ α : Fin N → Fin K → ℝ) (i : Fin N) :
    projectedPointHessMatrix uBar uHigh hN Φ α₀ α i = Matrix.of fun a b ↦
      projectedPointHessCLM uBar uHigh hN Φ α₀ α i
        (basisMatrix a.1 a.2) (basisMatrix b.1 b.2) := by rw [projectedPointHessMatrix]

/-- Entrywise evaluation of `projectedPointHessMatrix`. -/
@[simp, grind =]
lemma projectedPointHessMatrix_apply {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α₀ α : Fin N → Fin K → ℝ) (i : Fin N)
    (a b : Fin N × Fin K) :
    projectedPointHessMatrix uBar uHigh hN Φ α₀ α i a b =
      projectedPointHessCLM uBar uHigh hN Φ α₀ α i
        (basisMatrix a.1 a.2) (basisMatrix b.1 b.2) := by
  rw [projectedPointHessMatrix_def, Matrix.of_apply]

/-- For $N \ge 1$, `projectedPointHessCLM` is the second Fréchet derivative of the projected
bi-fidelity point $\bm{\beta} \mapsto \langle \bm{r}_0^i / \|\bm{r}_0^i\|, \bm{w}^i(\bm{\beta})
\rangle$. -/
theorem projectedPointHessMatrix_hasFDerivAt {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α₀ α : Fin N → Fin K → ℝ) (i : Fin N) :
    HasFDerivAt
      (fun β ↦ (innerSL ℝ (residualUnitDir uBar uHigh hN Φ α₀ i)).comp
        (biFidelityPointDerivCLM uBar uHigh hN Φ β (Fin.castLE hN i)))
      (projectedPointHessCLM uBar uHigh hN Φ α₀ α i) α := by
  rw [projectedPointHessCLM_def]
  exact (((ContinuousLinearMap.compL ℝ (Fin N → Fin K → ℝ) (EuclideanSpace ℝ (Fin D)) ℝ)
    (innerSL ℝ (residualUnitDir uBar uHigh hN Φ α₀ i))).hasFDerivAt).comp α
      (hasFDerivAt_biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i))

/-- For $N \ge 1$, `projectedPointHessMatrix` is symmetric and hence Hermitian (Appendix B, line
594). -/
theorem projectedPointHessMatrix_isHermitian {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α₀ α : Fin N → Fin K → ℝ) (i : Fin N) :
    (projectedPointHessMatrix uBar uHigh hN Φ α₀ α i).IsHermitian := by
  have h1 (β : Fin N → Fin K → ℝ) :
      HasFDerivAt
        (fun x ↦ inner ℝ (residualUnitDir uBar uHigh hN Φ α₀ i)
          (biFidelityPoint uBar uHigh hN Φ x (Fin.castLE hN i)))
        ((innerSL ℝ (residualUnitDir uBar uHigh hN Φ α₀ i)).comp
          (biFidelityPointDerivCLM uBar uHigh hN Φ β (Fin.castLE hN i))) β :=
    (innerSL ℝ (residualUnitDir uBar uHigh hN Φ α₀ i)).hasFDerivAt.comp β
      (hasFDerivAt_biFidelityPoint uBar uHigh hN Φ β (Fin.castLE hN i))
  have hsymm : (projectedPointHessMatrix uBar uHigh hN Φ α₀ α i).IsSymm := by
    ext a b; simp only [Matrix.transpose_apply, projectedPointHessMatrix_apply]
    exact second_derivative_symmetric h1
      (projectedPointHessMatrix_hasFDerivAt uBar uHigh hN Φ α₀ α i)
      (basisMatrix b.1 b.2) (basisMatrix a.1 a.2)
  exact Matrix.isHermitian_iff_isSymm.mpr hsymm

/-- Unflatten a vectorized perturbation `x : Fin N × Fin K → ℝ` into an $N \times K$ parameter
matrix. -/
def unflattenVec {N K : ℕ} (x : Fin N × Fin K → ℝ) : Fin N → Fin K → ℝ := fun u v ↦ x (u, v)

/-- Definitional expansion of `unflattenVec`. -/
lemma unflattenVec_def {N K : ℕ} (x : Fin N × Fin K → ℝ) :
    unflattenVec x = fun u v ↦ x (u, v) := by ext u v; rw [unflattenVec]

/-- Entrywise evaluation of `unflattenVec`. -/
@[simp, grind =]
lemma unflattenVec_apply {N K : ℕ} (x : Fin N × Fin K → ℝ) (u : Fin N) (v : Fin K) :
    unflattenVec x u v = x (u, v) := by rw [unflattenVec]

/-! ### 4. Exact Coordinate and Quadratic-Form Hessian Identities -/

/-- Exact coordinate entry identity for the Hessian matrix (Appendix B, eq. (23)):
$$H_{pquv} = \frac{2}{N} \Big[
  \sum_{i=1}^{N} \|\bm{w}^i - \bm{u}^i\|
    \frac{\partial^2 z^i}{\partial\alpha_{pq}\partial\alpha_{uv}} +
  \sum_{i=1}^{N} \frac{\partial\bm{w}^i}{\partial\alpha_{pq}} \cdot
    \frac{\partial\bm{w}^i}{\partial\alpha_{uv}} +
  \frac{\omega}{K} \left(1 + \frac{\lambda_v}{\tau}\right)^2 \delta_{pu} \delta_{qv} \Big].$$ -/
theorem hessianMatrix_eq_projectedPoint {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (p u : Fin N) (q v : Fin K) :
    hessianMatrix uBar uHigh hN τ ω lam Φ α (p, q) (u, v) =
      (2 / (N : ℝ)) *
        (∑ i : Fin N,
          ‖biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i‖ *
            projectedPointHessMatrix uBar uHigh hN Φ α α i (p, q) (u, v) +
        ∑ i : Fin N,
          inner ℝ
            (biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i) (basisMatrix p q))
            (biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i) (basisMatrix u v)) +
        (ω / (K : ℝ)) * (1 + lam v / τ) ^ 2 *
          (if p = u then 1 else 0) * (if q = v then 1 else 0)) := by
  rw [hessianMatrix_apply, totalObjectiveHessCLM_apply]
  congr 1; congr 1
  · congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [projectedPointHessMatrix_apply, projectedPointHessCLM_apply, ← real_inner_smul_left,
      norm_smul_residualUnitDir]
  · have hkron :
        (∑ a : Fin N, ∑ b : Fin K,
          (1 + lam b / τ) ^ 2 * basisMatrix p q a b * basisMatrix u v a b) =
        (1 + lam v / τ) ^ 2 * (if p = u then 1 else 0) * (if q = v then 1 else 0) := by
      rw [Finset.sum_eq_single p
        (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [basisMatrix_apply, ha]) (by simp),
        Finset.sum_eq_single q (fun b _ hb ↦ by simp [basisMatrix_apply, hb]) (by simp)]
      by_cases hpu : p = u <;> by_cases hqv : q = v <;> simp [basisMatrix_apply, hpu, hqv]
    rw [hkron]; ring

/-- For $N \ge 1$, the coordinate partial derivative of the $(p, q)$-th gradient entry
$\partial \mathsf{J} / \partial \alpha_{pq}$ with respect to $\alpha_{uv}$ is
`hessianMatrix ... (p, q) (u, v)` (Appendix B, eq. (23)). -/
theorem hasDerivAt_totalObjectiveGradEntry_coord {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (p u : Fin N) (q v : Fin K) (t₀ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ totalObjectiveGradEntry uBar uHigh hN τ ω lam Φ (α + t • basisMatrix u v) p q)
      (hessianMatrix uBar uHigh hN τ ω lam Φ (α + t₀ • basisMatrix u v) (p, q) (u, v)) t₀ := by
  have heval : HasFDerivAt
      (fun x : Fin N → Fin K → ℝ ↦
        totalObjectiveDerivCLM uBar uHigh hN τ ω lam Φ x (basisMatrix p q))
      ((ContinuousLinearMap.apply ℝ ℝ (basisMatrix p q)).comp
        (totalObjectiveHessCLM uBar uHigh hN τ ω lam Φ (α + t₀ • basisMatrix u v)))
      (α + t₀ • basisMatrix u v) :=
    (ContinuousLinearMap.apply ℝ ℝ (basisMatrix p q)).hasFDerivAt.comp
      (α + t₀ • basisMatrix u v)
      (hasFDerivAt_totalObjectiveDerivCLM uBar uHigh hN τ ω lam Φ (α + t₀ • basisMatrix u v))
  have hline : HasDerivAt (fun t : ℝ ↦ α + t • basisMatrix u v) (basisMatrix u v) t₀ := by
    simpa using ((hasDerivAt_id t₀).smul_const (basisMatrix u v)).const_add α
  have hcomp := heval.comp_hasDerivAt t₀ hline
  dsimp only [Function.comp_def] at hcomp
  have hcongr : (fun t : ℝ ↦
      totalObjectiveDerivCLM uBar uHigh hN τ ω lam Φ (α + t • basisMatrix u v) (basisMatrix p q)) =
      fun t : ℝ ↦
        totalObjectiveGradEntry uBar uHigh hN τ ω lam Φ (α + t • basisMatrix u v) p q := by
    ext t; exact totalObjectiveDerivCLM_basisMatrix uBar uHigh hN τ ω lam Φ _ p q
  rw [hcongr] at hcomp
  convert hcomp using 1
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, hessianMatrix_apply]
  exact totalObjectiveHessCLM_symm uBar uHigh hN τ ω lam Φ (α + t₀ • basisMatrix u v)
    (basisMatrix p q) (basisMatrix u v)

/-- Explicit `deriv` formula for the second coordinate partial derivative of $\mathsf{J}$
(Appendix B, eq. (23)). -/
theorem deriv_totalObjectiveGradEntry_coord {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (p u : Fin N) (q v : Fin K) (t₀ : ℝ) :
    deriv
        (fun t : ℝ ↦ totalObjectiveGradEntry uBar uHigh hN τ ω lam Φ (α + t • basisMatrix u v) p q)
        t₀ =
      hessianMatrix uBar uHigh hN τ ω lam Φ (α + t₀ • basisMatrix u v) (p, q) (u, v) :=
  (hasDerivAt_totalObjectiveGradEntry_coord uBar uHigh hN τ ω lam Φ α p u q v t₀).deriv

/-- Expansion of a continuous bilinear form in the elementary coordinate basis `basisMatrix`. -/
private lemma clm2_unflattenVec {N K : ℕ}
    (B : (Fin N → Fin K → ℝ) →L[ℝ] (Fin N → Fin K → ℝ) →L[ℝ] ℝ)
    (x : Fin N × Fin K → ℝ) :
    x ⬝ᵥ (Matrix.of fun a b ↦ B (basisMatrix a.1 a.2) (basisMatrix b.1 b.2)).mulVec x =
      B (unflattenVec x) (unflattenVec x) := by
  have hdecomp : unflattenVec x = ∑ a : Fin N × Fin K, x a • basisMatrix a.1 a.2 := by
    ext u v; simp only [unflattenVec_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      basisMatrix_apply]
    rw [Finset.sum_eq_single (u, v)
      (fun a _ ha ↦ by
        have hne : ¬(u = a.1 ∧ v = a.2) := fun h ↦ ha (Prod.ext h.1.symm h.2.symm)
        simp [hne]) (by simp)]
    simp
  conv_rhs => rw [hdecomp]
  simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, map_sum, map_smul,
    sum_apply, smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

/-- Quadratic form of the coordinate Hessian matrix equals `totalObjectiveHessCLM` on the
unflattened perturbation (Appendix B, eq. (24)). -/
theorem dotProduct_hessianMatrix_mulVec {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (x : Fin N × Fin K → ℝ) :
    x ⬝ᵥ (hessianMatrix uBar uHigh hN τ ω lam Φ α).mulVec x =
      totalObjectiveHessCLM uBar uHigh hN τ ω lam Φ α (unflattenVec x) (unflattenVec x) := by
  rw [hessianMatrix_def]; exact clm2_unflattenVec _ x

/-! ### 5. Rayleigh-Quotient Eigenvalue Bound and Positive-Definiteness (Property 2) -/

/-- Rayleigh-quotient lower bound for a real Hermitian matrix: if every eigenvalue of $A$ is at
least $\zeta$, then $\zeta (x \cdot x) \le x \cdot A x$ for every vector $x$. -/
theorem dotProduct_mulVec_ge_of_le_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {ζ : ℝ}
    (hζ : ∀ k : ι, ζ ≤ hA.eigenvalues k) (x : ι → ℝ) :
    ζ * (x ⬝ᵥ x) ≤ x ⬝ᵥ A.mulVec x := by
  let U : Matrix ι ι ℝ := hA.eigenvectorUnitary
  have hstarU : star U * U = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have hconj : star U * A * U = Matrix.diagonal hA.eigenvalues := by
    have h0 := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply] at h0; simpa [U] using h0
  have hdiag : star U * (A - ζ • (1 : Matrix ι ι ℝ)) * U =
      Matrix.diagonal fun k ↦ hA.eigenvalues k - ζ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hconj,
      hstarU]
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hpsd_diag : (Matrix.diagonal fun k ↦ hA.eigenvalues k - ζ).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun k ↦ sub_nonneg.mpr (hζ k)
  rw [← hdiag] at hpsd_diag
  have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    ((Matrix.IsUnit.posSemidef_star_left_conjugate_iff Unitary.isUnit_coe).mp hpsd_diag)).2 x
  rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, sub_nonneg] at hquad
  exact hquad

/-- Minimum eigenvalue $\zeta$ across all projected residual Hessian matrices
$\partial^2 z^i / (\partial\alpha_{pq}\partial\alpha_{uv})$ for $i = 1, \dots, N$ (Appendix B,
line 594). -/
noncomputable def minResidualHessEig {NBar N K D : ℕ} [NeZero N] [NeZero K]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × (Fin N × Fin K) ↦
    (projectedPointHessMatrix_isHermitian uBar uHigh hN Φ α α p.1).eigenvalues p.2

/-- Definitional expansion of `minResidualHessEig`. -/
lemma minResidualHessEig_def {NBar N K D : ℕ} [NeZero N] [NeZero K]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) :
    minResidualHessEig uBar uHigh hN Φ α =
      Finset.univ.inf' Finset.univ_nonempty fun p : Fin N × (Fin N × Fin K) ↦
        (projectedPointHessMatrix_isHermitian uBar uHigh hN Φ α α p.1).eigenvalues p.2 := by
  rw [minResidualHessEig]

/-- `minResidualHessEig` bounds every eigenvalue of every `projectedPointHessMatrix` from
below. -/
theorem minResidualHessEig_le {NBar N K D : ℕ} [NeZero N] [NeZero K]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ)
    (i : Fin N) (k : Fin N × Fin K) :
    minResidualHessEig uBar uHigh hN Φ α ≤
      (projectedPointHessMatrix_isHermitian uBar uHigh hN Φ α α i).eigenvalues k := by
  rw [minResidualHessEig_def]; exact Finset.inf'_le _ (Finset.mem_univ (i, k))

/-- Lower bound on the Hessian quadratic form (Appendix B, eq. (25)): for $N \ge 1$,
$\tau > 0$, $\omega \ge 0$, $\lambda_q \ge 0$, and uniform eigenvalue lower bound $\zeta$,
$$\tilde{\bm{\alpha}}^\top H \tilde{\bm{\alpha}} \ge \frac{2}{N} \Big[
  \zeta \Big(\sum_{i=1}^{N} \|\bm{w}^i - \bm{u}^i\|\Big) \|\tilde{\bm{\alpha}}\|_F^2 +
  \sum_{i=1}^{N} \Big\| \sum_{pq} \frac{\partial\bm{w}^i}{\partial\alpha_{pq}}
    \tilde{\alpha}_{pq} \Big\|^2 +
  \frac{\omega}{K} \|\tilde{\bm{\alpha}}\|_F^2 \Big].$$ -/
theorem dotProduct_hessianMatrix_mulVec_ge_ip {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) {τ ω : ℝ} (hτ : 0 < τ) (hω : 0 ≤ ω) {lam : Fin K → ℝ}
    (hlam : ∀ q : Fin K, 0 ≤ lam q) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ)
    {ζ : ℝ}
    (hζ : ∀ (i : Fin N) (k : Fin N × Fin K),
      ζ ≤ (projectedPointHessMatrix_isHermitian uBar uHigh hN Φ α α i).eigenvalues k)
    (x : Fin N × Fin K → ℝ) :
    (2 / (N : ℝ)) *
      (ζ * (∑ i : Fin N, ‖biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i‖) *
        (x ⬝ᵥ x) +
      ∑ i : Fin N,
        ‖biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i) (unflattenVec x)‖ ^ 2 +
      (ω / (K : ℝ)) * (x ⬝ᵥ x)) ≤
    x ⬝ᵥ (hessianMatrix uBar uHigh hN τ ω lam Φ α).mulVec x := by
  rw [dotProduct_hessianMatrix_mulVec, totalObjectiveHessCLM_apply]
  refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add ?_ ?_) ?_) (by positivity)
  · have hsum_eq :
        ζ * (∑ i : Fin N, ‖biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i‖) *
          (x ⬝ᵥ x) =
        ∑ i : Fin N,
          ‖biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i‖ *
            (ζ * (x ⬝ᵥ x)) := by
      rw [Finset.mul_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum_eq]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hinner :
        ‖biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i‖ *
          (x ⬝ᵥ (projectedPointHessMatrix uBar uHigh hN Φ α α i).mulVec x) =
        inner ℝ (biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i)
          (((biFidelityPointHessCLM uBar uHigh hN Φ α (Fin.castLE hN i)) (unflattenVec x))
            (unflattenVec x)) := by
      rw [projectedPointHessMatrix_def, clm2_unflattenVec, projectedPointHessCLM_apply,
        ← real_inner_smul_left, norm_smul_residualUnitDir]
    rw [← hinner]
    exact mul_le_mul_of_nonneg_left (dotProduct_mulVec_ge_of_le_eigenvalues
      (projectedPointHessMatrix_isHermitian uBar uHigh hN Φ α α i) (hζ i) x) (norm_nonneg _)
  · exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ (real_inner_self_eq_norm_sq _).symm)
  · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hdot_eq : x ⬝ᵥ x = ∑ u : Fin N, ∑ v : Fin K, 1 * (unflattenVec x u v) ^ 2 := by
      simp only [dotProduct, Fintype.sum_prod_type, unflattenVec_apply, one_mul, sq]
    rw [hdot_eq]; refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    have hge1 : (1 : ℝ) ≤ 1 + lam v / τ := by linarith [div_nonneg (hlam v) hτ.le]
    have hmul : 1 * (unflattenVec x u v) ^ 2 ≤ (1 + lam v / τ) ^ 2 * (unflattenVec x u v) ^ 2 :=
      mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    linarith [show (1 + lam v / τ) ^ 2 * (unflattenVec x u v) ^ 2 =
      (1 + lam v / τ) ^ 2 * unflattenVec x u v * unflattenVec x u v by ring]

private lemma dotProduct_self_nonneg {ι : Type*} [Fintype ι] (x : ι → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun a _ ↦ mul_self_nonneg (x a)

private lemma posDef_of_isHermitian_and_dotProduct_ge {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {c : ℝ} (hc : 0 < c)
    (hbound : ∀ x : ι → ℝ, c * (x ⬝ᵥ x) ≤ x ⬝ᵥ A.mulVec x) : A.PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hA, fun x hx ↦ ?_⟩
  have hdot_pos : 0 < x ⬝ᵥ x := by
    by_contra hle; push Not at hle
    have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ mul_self_nonneg (x a)).mp
      (le_antisymm hle (dotProduct_self_nonneg x))
    exact hx (funext fun a ↦ mul_self_eq_zero.mp (hsum0 a (Finset.mem_univ a)))
  rw [star_trivial]; exact (mul_pos hc hdot_pos).trans_le (hbound x)

/-- Positive-definiteness of the Hessian when $\zeta \ge 0$ (Appendix B, lines 602--607): no
upper bound on the data misfit is required, and
$\tilde{\bm{\alpha}}^\top H \tilde{\bm{\alpha}} \ge \frac{2\omega}{N K}
\|\tilde{\bm{\alpha}}\|_F^2$. -/
theorem hessianMatrix_posDef_of_nonneg {NBar N K D : ℕ} [NeZero N] [NeZero K]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) {τ ω : ℝ} (hτ : 0 < τ) (hω : 0 < ω) {lam : Fin K → ℝ}
    (hlam : ∀ q : Fin K, 0 ≤ lam q) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ)
    {ζ : ℝ} (hζ0 : 0 ≤ ζ)
    (hζ : ∀ (i : Fin N) (k : Fin N × Fin K),
      ζ ≤ (projectedPointHessMatrix_isHermitian uBar uHigh hN Φ α α i).eigenvalues k) :
    (∀ x : Fin N × Fin K → ℝ,
      (2 * ω / ((N : ℝ) * (K : ℝ))) * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (hessianMatrix uBar uHigh hN τ ω lam Φ α).mulVec x) ∧
    (hessianMatrix uBar uHigh hN τ ω lam Φ α).PosDef := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hbound : ∀ x : Fin N × Fin K → ℝ,
      (2 * ω / ((N : ℝ) * (K : ℝ))) * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (hessianMatrix uBar uHigh hN τ ω lam Φ α).mulVec x := by
    intro x
    have ht1 : 0 ≤ ζ *
        (∑ i : Fin N, ‖biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i‖) *
        (x ⬝ᵥ x) + ∑ i : Fin N,
          ‖biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i) (unflattenVec x)‖ ^ 2 :=
      add_nonneg (mul_nonneg (mul_nonneg hζ0 (Finset.sum_nonneg fun i _ ↦ norm_nonneg _))
        (dotProduct_self_nonneg x)) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    have hip := dotProduct_hessianMatrix_mulVec_ge_ip uBar uHigh hN hτ hω.le hlam Φ α hζ x
    have hscale : (2 / (N : ℝ)) * ((ω / (K : ℝ)) * (x ⬝ᵥ x)) =
        (2 * ω / ((N : ℝ) * (K : ℝ))) * (x ⬝ᵥ x) := by ring
    nlinarith [div_pos zero_lt_two hNpos]
  exact ⟨hbound, posDef_of_isHermitian_and_dotProduct_ge
    (hessianMatrix_isHermitian uBar uHigh hN τ ω lam Φ α)
    (div_pos (mul_pos zero_lt_two hω) (mul_pos hNpos hKpos)) hbound⟩

/-- Positive-definiteness of the Hessian when $\zeta < 0$ and the total residual norm satisfies
$\sum_{i=1}^{N} \|\bm{w}^i - \bm{u}^i\| \le \frac{\omega}{2 |\zeta| K}$ (Appendix B, lines
608--614): $\tilde{\bm{\alpha}}^\top H \tilde{\bm{\alpha}} \ge \frac{\omega}{N K}
\|\tilde{\bm{\alpha}}\|_F^2$. -/
theorem hessianMatrix_posDef_of_neg {NBar N K D : ℕ} [NeZero N] [NeZero K]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) {τ ω : ℝ} (hτ : 0 < τ) (hω : 0 < ω) {lam : Fin K → ℝ}
    (hlam : ∀ q : Fin K, 0 ≤ lam q) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ)
    {ζ : ℝ} (hζneg : ζ < 0)
    (hζ : ∀ (i : Fin N) (k : Fin N × Fin K),
      ζ ≤ (projectedPointHessMatrix_isHermitian uBar uHigh hN Φ α α i).eigenvalues k)
    (hmisfit : ∑ i : Fin N, ‖biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i‖ ≤
      ω / (2 * |ζ| * (K : ℝ))) :
    (∀ x : Fin N × Fin K → ℝ,
      (ω / ((N : ℝ) * (K : ℝ))) * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (hessianMatrix uBar uHigh hN τ ω lam Φ α).mulVec x) ∧
    (hessianMatrix uBar uHigh hN τ ω lam Φ α).PosDef := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (NeZero.pos K)
  have hden_pos : 0 < 2 * |ζ| * (K : ℝ) := by
    have : 0 < |ζ| := abs_pos.mpr hζneg.ne; positivity
  have hzeta_misfit :
      -(ω / (2 * (K : ℝ))) ≤
        ζ * ∑ i : Fin N, ‖biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i‖ := by
    have hmul := (le_div_iff₀ hden_pos).mp hmisfit
    rw [abs_of_neg hζneg] at hmul
    have hmul' : (-ζ * ∑ i : Fin N,
        ‖biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i‖) * (2 * (K : ℝ)) ≤ ω := by
      linarith
    linarith [(le_div_iff₀ (mul_pos zero_lt_two hKpos)).mpr hmul']
  have hbound : ∀ x : Fin N × Fin K → ℝ,
      (ω / ((N : ℝ) * (K : ℝ))) * (x ⬝ᵥ x) ≤
        x ⬝ᵥ (hessianMatrix uBar uHigh hN τ ω lam Φ α).mulVec x := by
    intro x
    have ht1 := add_le_add (mul_le_mul_of_nonneg_right hzeta_misfit (dotProduct_self_nonneg x))
      (Finset.sum_nonneg (s := Finset.univ) fun i _ ↦ sq_nonneg
        (‖biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i) (unflattenVec x)‖))
    have hip := dotProduct_hessianMatrix_mulVec_ge_ip uBar uHigh hN hτ hω.le hlam Φ α hζ x
    have hscale : (2 / (N : ℝ)) * (-(ω / (2 * (K : ℝ))) * (x ⬝ᵥ x) +
        (ω / (K : ℝ)) * (x ⬝ᵥ x)) = (ω / ((N : ℝ) * (K : ℝ))) * (x ⬝ᵥ x) := by
      field_simp [hNpos.ne', hKpos.ne']; ring
    nlinarith [div_pos zero_lt_two hNpos]
  exact ⟨hbound, posDef_of_isHermitian_and_dotProduct_ge
    (hessianMatrix_isHermitian uBar uHigh hN τ ω lam Φ α)
    (div_pos hω (mul_pos hNpos hKpos)) hbound⟩

/-- Property 2 (unified positive-definiteness of the Hessian, Section 4 line 224 and Appendix B
lines 594--615): for $N, K \ge 1$, $\tau > 0$, $\omega > 0$, and $\lambda_q \ge 0$, if the data
misfit satisfies $\sum_{i=1}^{N} \|\bm{w}^i - \bm{u}^i\| \le \frac{\omega}{2|\zeta| K}$
whenever $\zeta = \min_{i,k} \lambda_k(\partial^2 z^i) < 0$, then the Hessian matrix
`hessianMatrix` is positive definite. -/
theorem hessianMatrix_posDef {NBar N K D : ℕ} [NeZero N] [NeZero K]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) {τ ω : ℝ} (hτ : 0 < τ) (hω : 0 < ω) {lam : Fin K → ℝ}
    (hlam : ∀ q : Fin K, 0 ≤ lam q) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ)
    (hmisfit : minResidualHessEig uBar uHigh hN Φ α < 0 →
      ∑ i : Fin N, ‖biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i‖ ≤
        ω / (2 * |minResidualHessEig uBar uHigh hN Φ α| * (K : ℝ))) :
    (hessianMatrix uBar uHigh hN τ ω lam Φ α).PosDef := by
  by_cases hζ : minResidualHessEig uBar uHigh hN Φ α < 0
  · exact (hessianMatrix_posDef_of_neg uBar uHigh hN hτ hω hlam Φ α hζ
      (minResidualHessEig_le uBar uHigh hN Φ α) (hmisfit hζ)).2
  · exact (hessianMatrix_posDef_of_nonneg uBar uHigh hN hτ hω hlam Φ α
      (not_lt.mp hζ) (minResidualHessEig_le uBar uHigh hN Φ α)).2

end Papers.arxiv_2304_04862
