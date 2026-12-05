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
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Analytical Gradient of the Bi-Fidelity Objective Function

Smoothness ($C^\omega$), Fréchet derivatives, and explicit coordinate partial derivatives for the
auxiliary functions $v_i^{(j)}$, softmax influence functions $\psi_i^{(j)}$, bi-fidelity point
map $\bm{w}^i$, data misfit loss $\mathsf{J}_{\mathrm{data}}$, spectral and graph Laplacian
regularization losses $\mathsf{J}_{\mathrm{reg}}$, and total objective $\mathsf{J}$ from Pinti
and Oberai (`arXiv:2304.04862v1`). All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2304_04862.basisMatrix`: elementary coordinate matrix $E_{uv}$.
- `Papers.arxiv_2304_04862.auxFunctionCLM`,
  `Papers.arxiv_2304_04862.influenceFunctionDerivCLM`,
  `Papers.arxiv_2304_04862.biFidelityPointDerivCLM`: differentials of $v_i^{(j)}$,
  $\psi_i^{(j)}$, and $\bm{w}^i$.
- `Papers.arxiv_2304_04862.dataMisfitGradEntry`,
  `Papers.arxiv_2304_04862.dataMisfitDerivCLM`,
  `Papers.arxiv_2304_04862.hasFDerivAt_dataMisfitLoss`,
  `Papers.arxiv_2304_04862.deriv_dataMisfitLoss_coord`: $\nabla\mathsf{J}_{\mathrm{data}}$.
- `Papers.arxiv_2304_04862.regGradEntry`, `Papers.arxiv_2304_04862.spectralRegDerivCLM`,
  `Papers.arxiv_2304_04862.hasFDerivAt_regLoss`,
  `Papers.arxiv_2304_04862.deriv_regLoss_coord`: $\nabla\mathsf{J}_{\mathrm{reg}}$.
- `Papers.arxiv_2304_04862.totalObjectiveGradEntry`,
  `Papers.arxiv_2304_04862.totalObjectiveDerivCLM`,
  `Papers.arxiv_2304_04862.hasFDerivAt_totalObjective`,
  `Papers.arxiv_2304_04862.deriv_totalObjective_coord`: total gradient (Property 1).

## Source correspondence

Compiled `templateArxiv.tex` (`arXiv:2304.04862v1`):
- Section 4, Property 1 (line 222): explicit gradient of $\mathsf{J}(\bm{\alpha})$.
- Appendix A (`appx_gradient`, lines 539--571): `eq:grad_data` (line 548), softmax derivative
  (line 554), `eq:grad_reg` (lines 558, 564), and `eq:grad_tot` (line 570).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_04862

/-! ### 1. Coordinate Basis Matrix and Auxiliary Function Derivatives -/

/-- Elementary basis matrix $E_{uv} \in \mathbb{R}^{N \times K}$ with $(j, m)$-entry
$\delta_{ju}\delta_{mv}$. -/
def basisMatrix {N K : ℕ} (u : Fin N) (v : Fin K) : Fin N → Fin K → ℝ :=
  fun j m ↦ if j = u ∧ m = v then 1 else 0

/-- Definitional expansion of `basisMatrix`. -/
lemma basisMatrix_def {N K : ℕ} (u : Fin N) (v : Fin K) :
    basisMatrix u v = fun j m ↦ if j = u ∧ m = v then 1 else 0 := by ext j m; rw [basisMatrix]

/-- Entrywise evaluation of `basisMatrix`. -/
@[simp, grind =]
lemma basisMatrix_apply {N K : ℕ} (u : Fin N) (v : Fin K) (j : Fin N) (m : Fin K) :
    basisMatrix u v j m = if j = u ∧ m = v then 1 else 0 := by rw [basisMatrix]

/-- Continuous linear map $h \mapsto v_i^{(j)}(h)$ representing the differential of
`auxFunction Φ · j i`. -/
noncomputable def auxFunctionCLM {NBar N K : ℕ} (Φ : Fin K → Fin NBar → ℝ)
    (j : Fin N) (i : Fin NBar) : (Fin N → Fin K → ℝ) →L[ℝ] ℝ :=
  ∑ m : Fin K, Φ m i •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) m).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin K → ℝ) j))

/-- Definitional expansion of `auxFunctionCLM`. -/
lemma auxFunctionCLM_def {NBar N K : ℕ} (Φ : Fin K → Fin NBar → ℝ)
    (j : Fin N) (i : Fin NBar) :
    auxFunctionCLM Φ j i = ∑ m : Fin K, Φ m i •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) m).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin K → ℝ) j)) := by
  rw [auxFunctionCLM]

/-- Evaluation of `auxFunctionCLM` equals `auxFunction`. -/
@[simp, grind =]
lemma auxFunctionCLM_apply {NBar N K : ℕ} (Φ : Fin K → Fin NBar → ℝ)
    (j : Fin N) (i : Fin NBar) (h : Fin N → Fin K → ℝ) :
    auxFunctionCLM Φ j i h = auxFunction Φ h j i := by
  simp only [auxFunctionCLM_def, auxFunction_def, sum_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _

private lemma auxFunction_basisMatrix {NBar N K : ℕ} (Φ : Fin K → Fin NBar → ℝ)
    (u : Fin N) (v : Fin K) (j : Fin N) (i : Fin NBar) :
    auxFunction Φ (basisMatrix u v) j i = if j = u then Φ v i else 0 := by
  rw [auxFunction_def]; by_cases hju : j = u <;> simp [hju, basisMatrix_apply]

private lemma clm_eq_sum_basisMatrix {N K : ℕ} (L : (Fin N → Fin K → ℝ) →L[ℝ] ℝ)
    (h : Fin N → Fin K → ℝ) :
    L h = ∑ u : Fin N, ∑ v : Fin K, L (basisMatrix u v) * h u v := by
  have hdecomp : h = ∑ u : Fin N, ∑ v : Fin K, h u v • basisMatrix u v := by
    ext j m
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, basisMatrix_apply]
    rw [Finset.sum_eq_single j (fun u _ hu ↦ Finset.sum_eq_zero fun v _ ↦ by simp [hu.symm])
      (by simp), Finset.sum_eq_single m (fun v _ hv ↦ by simp [hv.symm]) (by simp)]
    simp
  conv_lhs => rw [hdecomp]
  simp only [map_sum, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ mul_comm _ _

private lemma hasDerivAt_coordLine {N K : ℕ} (α d : Fin N → Fin K → ℝ) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ α + t • d) d t₀ := by
  simpa using ((hasDerivAt_id t₀).smul_const d).const_add α

private lemma hasDerivAt_coord_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {N K : ℕ} {f : (Fin N → Fin K → ℝ) → E}
    {f' : (Fin N → Fin K → ℝ) →L[ℝ] E} {α : Fin N → Fin K → ℝ}
    {u : Fin N} {v : Fin K} {t₀ : ℝ} {g : E}
    (hf : HasFDerivAt f f' (α + t₀ • basisMatrix u v)) (hg : f' (basisMatrix u v) = g) :
    HasDerivAt (fun t : ℝ ↦ f (α + t • basisMatrix u v)) g t₀ := by
  have hcomp := hf.comp_hasDerivAt t₀ (hasDerivAt_coordLine α (basisMatrix u v) t₀)
  simpa only [Function.comp_def, hg] using hcomp

/-- For every smoothness order $n \in \mathbb{N}\cup\{\infty,\omega\}$, `auxFunction Φ · j i` is
$C^n$. -/
theorem contDiff_auxFunction {NBar N K : ℕ} {n : WithTop ℕ∞} (Φ : Fin K → Fin NBar → ℝ)
    (j : Fin N) (i : Fin NBar) : ContDiff ℝ n (fun α ↦ auxFunction Φ α j i) := by
  have heq : (fun α ↦ auxFunction Φ α j i) = auxFunctionCLM Φ j i :=
    funext fun α ↦ (auxFunctionCLM_apply Φ j i α).symm
  rw [heq]; exact (auxFunctionCLM Φ j i).contDiff

/-- Fréchet derivative of `auxFunction Φ · j i` at `α`. -/
theorem hasFDerivAt_auxFunction {NBar N K : ℕ} (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (j : Fin N) (i : Fin NBar) :
    HasFDerivAt (fun x ↦ auxFunction Φ x j i) (auxFunctionCLM Φ j i) α :=
  (auxFunctionCLM Φ j i).hasFDerivAt.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun x ↦ (auxFunctionCLM_apply Φ j i x).symm)

/-- Coordinate partial derivative of $v_i^{(j)}$ with respect to $\alpha_{uv}$ (Appendix A, eq.
(26)): $\partial v_i^{(j)} / \partial \alpha_{uv} = \phi_i^{(v)} \delta_{ju}$. -/
theorem hasDerivAt_auxFunction_coord {NBar N K : ℕ} (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (u : Fin N) (v : Fin K) (j : Fin N) (i : Fin NBar) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ auxFunction Φ (α + t • basisMatrix u v) j i)
      (if j = u then Φ v i else 0) t₀ :=
  hasDerivAt_coord_of_hasFDerivAt (hasFDerivAt_auxFunction Φ (α + t₀ • basisMatrix u v) j i)
    (by rw [auxFunctionCLM_apply, auxFunction_basisMatrix])

/-! ### 2. Softmax Influence Function and Bi-Fidelity Transformation Derivatives -/

/-- Fréchet differential of `influenceFunction Φ · j i` at `α`:
$$h \mapsto \psi_i^{(j)}(\bm{\alpha})\left(v_i^{(j)}(h) -
  \sum_{k=1}^{N} \psi_i^{(k)}(\bm{\alpha}) v_i^{(k)}(h)\right).$$ -/
noncomputable def influenceFunctionDerivCLM {NBar N K : ℕ}
    (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) (j : Fin N) (i : Fin NBar) :
    (Fin N → Fin K → ℝ) →L[ℝ] ℝ :=
  influenceFunction Φ α j i •
    (auxFunctionCLM Φ j i - ∑ k : Fin N, influenceFunction Φ α k i • auxFunctionCLM Φ k i)

/-- Definitional expansion of `influenceFunctionDerivCLM`. -/
lemma influenceFunctionDerivCLM_def {NBar N K : ℕ}
    (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) (j : Fin N) (i : Fin NBar) :
    influenceFunctionDerivCLM Φ α j i = influenceFunction Φ α j i •
      (auxFunctionCLM Φ j i - ∑ k : Fin N, influenceFunction Φ α k i • auxFunctionCLM Φ k i) := by
  rw [influenceFunctionDerivCLM]

/-- Evaluation of `influenceFunctionDerivCLM`. -/
@[simp, grind =]
lemma influenceFunctionDerivCLM_apply {NBar N K : ℕ}
    (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) (j : Fin N) (i : Fin NBar)
    (h : Fin N → Fin K → ℝ) :
    influenceFunctionDerivCLM Φ α j i h =
      influenceFunction Φ α j i *
        (auxFunction Φ h j i - ∑ k : Fin N, influenceFunction Φ α k i * auxFunction Φ h k i) := by
  simp [influenceFunctionDerivCLM_def]

/-- For $N \ge 1$, the softmax influence function `influenceFunction Φ · j i` is $C^n$ for all
$n \in \mathbb{N}\cup\{\infty,\omega\}$. -/
theorem contDiff_influenceFunction {NBar N K : ℕ} [NeZero N] {n : WithTop ℕ∞}
    (Φ : Fin K → Fin NBar → ℝ) (j : Fin N) (i : Fin NBar) :
    ContDiff ℝ n (fun α ↦ influenceFunction Φ α j i) := by
  have heq : (fun α ↦ influenceFunction Φ α j i) =
      (fun α ↦ Real.exp (auxFunction Φ α j i)) /
        (fun α ↦ ∑ k : Fin N, Real.exp (auxFunction Φ α k i)) :=
    funext fun α ↦ influenceFunction_eq_exp_div Φ α j i
  rw [heq]
  exact ContDiff.div (contDiff_auxFunction Φ j i).exp
    (ContDiff.sum fun k _ ↦ (contDiff_auxFunction Φ k i).exp)
    fun α ↦ (Finset.sum_exp_pos Finset.univ_nonempty _).ne'

/-- For $N \ge 1$, Fréchet derivative of `influenceFunction Φ · j i` at `α`. -/
theorem hasFDerivAt_influenceFunction {NBar N K : ℕ} [NeZero N]
    (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) (j : Fin N) (i : Fin NBar) :
    HasFDerivAt (fun x ↦ influenceFunction Φ x j i) (influenceFunctionDerivCLM Φ α j i) α := by
  let den : (Fin N → Fin K → ℝ) → ℝ := fun x ↦ ∑ k : Fin N, Real.exp (auxFunction Φ x k i)
  have hden :
      HasFDerivAt den (∑ k : Fin N, Real.exp (auxFunction Φ α k i) • auxFunctionCLM Φ k i) α :=
    HasFDerivAt.congr_of_eventuallyEq
      (HasFDerivAt.sum (u := Finset.univ) fun k _ ↦ (hasFDerivAt_auxFunction Φ α k i).exp)
      (Filter.Eventually.of_forall fun x ↦ by simp [den])
  have hden_pos : 0 < den α := Finset.sum_exp_pos Finset.univ_nonempty _
  have hdiv : HasFDerivAt (fun x ↦ influenceFunction Φ x j i) _ α :=
    HasFDerivAt.congr_of_eventuallyEq
      ((hasFDerivAt_auxFunction Φ α j i).exp.mul
        ((hasDerivAt_inv hden_pos.ne').comp_hasFDerivAt α hden))
      (Filter.Eventually.of_forall fun x ↦ by
        dsimp only; rw [influenceFunction_eq_exp_div, div_eq_mul_inv]; rfl)
  refine HasFDerivAt.congr_fderiv hdiv ?_
  ext h
  simp only [influenceFunctionDerivCLM_apply, add_apply, smul_apply, sum_apply,
    auxFunctionCLM_apply, smul_eq_mul, influenceFunction_eq_exp_div, Function.comp_apply, den]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  field_simp [hden_pos.ne']
  simp only [Finset.sum_mul]; ring

/-- Evaluation of `influenceFunctionDerivCLM` along `basisMatrix u v`:
$\phi_i^{(v)} \psi_i^{(j)} (\delta_{ju} - \psi_i^{(u)})$. -/
theorem influenceFunctionDerivCLM_basisMatrix {NBar N K : ℕ}
    (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ)
    (u : Fin N) (v : Fin K) (j : Fin N) (i : Fin NBar) :
    influenceFunctionDerivCLM Φ α j i (basisMatrix u v) =
      Φ v i * influenceFunction Φ α j i *
        ((if j = u then 1 else 0) - influenceFunction Φ α u i) := by
  rw [influenceFunctionDerivCLM_apply]; simp only [auxFunction_basisMatrix]
  have hsum : (∑ k : Fin N, influenceFunction Φ α k i * (if k = u then Φ v i else 0)) =
      influenceFunction Φ α u i * Φ v i := by simp
  rw [hsum]
  by_cases hju : j = u <;> simp only [hju, ↓reduceIte] <;> ring

/-- Coordinate partial derivative of $\psi_i^{(j)}$ with respect to $\alpha_{uv}$ (Appendix A,
eq. (25)): $\partial \psi_i^{(j)} / \partial \alpha_{uv} = \phi_i^{(v)} \psi_i^{(j)}
(\delta_{ju} - \psi_i^{(u)})$. -/
theorem hasDerivAt_influenceFunction_coord {NBar N K : ℕ} [NeZero N]
    (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ)
    (u : Fin N) (v : Fin K) (j : Fin N) (i : Fin NBar) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ influenceFunction Φ (α + t • basisMatrix u v) j i)
      (Φ v i * influenceFunction Φ (α + t₀ • basisMatrix u v) j i *
        ((if j = u then 1 else 0) - influenceFunction Φ (α + t₀ • basisMatrix u v) u i)) t₀ :=
  hasDerivAt_coord_of_hasFDerivAt (hasFDerivAt_influenceFunction Φ (α + t₀ • basisMatrix u v) j i)
    (influenceFunctionDerivCLM_basisMatrix Φ (α + t₀ • basisMatrix u v) u v j i)

/-- Fréchet differential of `biFidelityPoint uBar uHigh hN Φ · i` at `α`:
$$h \mapsto \sum_{j=1}^{N} D\psi_i^{(j)}(\bm{\alpha})[h]\,(\bm{u}^j - \bar{\bm{u}}^j).$$ -/
noncomputable def biFidelityPointDerivCLM {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) (i : Fin NBar) :
    (Fin N → Fin K → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
  ∑ j : Fin N,
    (influenceFunctionDerivCLM Φ α j i).smulRight (uHigh j - uBar (Fin.castLE hN j))

/-- Definitional expansion of `biFidelityPointDerivCLM`. -/
lemma biFidelityPointDerivCLM_def {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) (i : Fin NBar) :
    biFidelityPointDerivCLM uBar uHigh hN Φ α i = ∑ j : Fin N,
      (influenceFunctionDerivCLM Φ α j i).smulRight (uHigh j - uBar (Fin.castLE hN j)) := by
  rw [biFidelityPointDerivCLM]

/-- Evaluation of `biFidelityPointDerivCLM`. -/
@[simp, grind =]
lemma biFidelityPointDerivCLM_apply {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) (i : Fin NBar)
    (h : Fin N → Fin K → ℝ) :
    biFidelityPointDerivCLM uBar uHigh hN Φ α i h = ∑ j : Fin N,
      influenceFunctionDerivCLM Φ α j i h • (uHigh j - uBar (Fin.castLE hN j)) := by
  simp [biFidelityPointDerivCLM_def]

/-- For $N \ge 1$, the bi-fidelity point map `biFidelityPoint uBar uHigh hN Φ · i` is $C^n$ for
all $n \in \mathbb{N}\cup\{\infty,\omega\}$. -/
theorem contDiff_biFidelityPoint {NBar N K D : ℕ} [NeZero N] {n : WithTop ℕ∞}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (i : Fin NBar) :
    ContDiff ℝ n (fun α ↦ biFidelityPoint uBar uHigh hN Φ α i) := by
  have heq : (fun α ↦ biFidelityPoint uBar uHigh hN Φ α i) =
      fun α ↦ uBar i + ∑ j : Fin N,
        influenceFunction Φ α j i • (uHigh j - uBar (Fin.castLE hN j)) :=
    funext fun α ↦ biFidelityPoint_def uBar uHigh hN Φ α i
  rw [heq]
  exact ContDiff.add contDiff_const (ContDiff.sum fun j _ ↦
    ContDiff.smul_const (contDiff_influenceFunction Φ j i) _)

/-- For $N \ge 1$, Fréchet derivative of `biFidelityPoint uBar uHigh hN Φ · i` at `α`. -/
theorem hasFDerivAt_biFidelityPoint {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) (i : Fin NBar) :
    HasFDerivAt (fun x ↦ biFidelityPoint uBar uHigh hN Φ x i)
      (biFidelityPointDerivCLM uBar uHigh hN Φ α i) α := by
  have hs := HasFDerivAt.const_add (uBar i) (HasFDerivAt.sum (u := Finset.univ) fun j _ ↦
    (hasFDerivAt_influenceFunction Φ α j i).smul_const (uHigh j - uBar (Fin.castLE hN j)))
  rw [← biFidelityPointDerivCLM_def] at hs
  exact HasFDerivAt.congr_of_eventuallyEq hs
    (Filter.Eventually.of_forall fun x ↦ by simp [biFidelityPoint_def])

/-- Evaluation of `biFidelityPointDerivCLM` along `basisMatrix u v`. -/
theorem biFidelityPointDerivCLM_basisMatrix {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ)
    (i : Fin NBar) (u : Fin N) (v : Fin K) :
    biFidelityPointDerivCLM uBar uHigh hN Φ α i (basisMatrix u v) =
      ∑ j : Fin N, (Φ v i * influenceFunction Φ α j i *
        ((if j = u then 1 else 0) - influenceFunction Φ α u i)) •
        (uHigh j - uBar (Fin.castLE hN j)) := by
  rw [biFidelityPointDerivCLM_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [influenceFunctionDerivCLM_basisMatrix]

/-- Coordinate partial derivative of $\bm{w}^i$ with respect to $\alpha_{uv}$. -/
theorem hasDerivAt_biFidelityPoint_coord {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ)
    (u : Fin N) (v : Fin K) (i : Fin NBar) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ biFidelityPoint uBar uHigh hN Φ (α + t • basisMatrix u v) i)
      (∑ j : Fin N,
        (Φ v i * influenceFunction Φ (α + t₀ • basisMatrix u v) j i *
          ((if j = u then 1 else 0) - influenceFunction Φ (α + t₀ • basisMatrix u v) u i)) •
          (uHigh j - uBar (Fin.castLE hN j))) t₀ :=
  hasDerivAt_coord_of_hasFDerivAt
    (hasFDerivAt_biFidelityPoint uBar uHigh hN Φ (α + t₀ • basisMatrix u v) i)
    (biFidelityPointDerivCLM_basisMatrix uBar uHigh hN Φ (α + t₀ • basisMatrix u v) i u v)

/-! ### 3. Data Misfit Loss Gradient (`eq:grad_data`) -/

/-- Exact $(u, v)$-entry of the gradient of $\mathsf{J}_{\mathrm{data}}$ (Appendix A, eq.
(24)): $\frac{2}{N} \sum_{i,j=1}^N (\bm{w}^i - \bm{u}^i)\cdot(\bm{u}^j - \bar{\bm{u}}^j)
\phi_i^{(v)} \psi_i^{(j)}(\delta_{ju} - \psi_i^{(u)})$. -/
noncomputable def dataMisfitGradEntry {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ)
    (u : Fin N) (v : Fin K) : ℝ :=
  (2 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
    inner ℝ (biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i)
      (uHigh j - uBar (Fin.castLE hN j)) *
      Φ v (Fin.castLE hN i) * influenceFunction Φ α j (Fin.castLE hN i) *
      ((if j = u then 1 else 0) - influenceFunction Φ α u (Fin.castLE hN i))

/-- Definitional expansion of `dataMisfitGradEntry`. -/
lemma dataMisfitGradEntry_def {NBar N K D : ℕ} (uBar : Fin NBar → EuclideanSpace ℝ (Fin D))
    (uHigh : Fin N → EuclideanSpace ℝ (Fin D)) (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) :
    dataMisfitGradEntry uBar uHigh hN Φ α = fun u v ↦ (2 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
      inner ℝ (biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i)
        (uHigh j - uBar (Fin.castLE hN j)) * Φ v (Fin.castLE hN i) *
        influenceFunction Φ α j (Fin.castLE hN i) *
        ((if j = u then 1 else 0) - influenceFunction Φ α u (Fin.castLE hN i)) := by
  ext u v; rw [dataMisfitGradEntry]

/-- Entrywise evaluation of `dataMisfitGradEntry`. -/
@[simp, grind =]
lemma dataMisfitGradEntry_apply {NBar N K D : ℕ} (uBar : Fin NBar → EuclideanSpace ℝ (Fin D))
    (uHigh : Fin N → EuclideanSpace ℝ (Fin D)) (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (u : Fin N) (v : Fin K) :
    dataMisfitGradEntry uBar uHigh hN Φ α u v = (2 / (N : ℝ)) * ∑ i : Fin N, ∑ j : Fin N,
      inner ℝ (biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i)
        (uHigh j - uBar (Fin.castLE hN j)) * Φ v (Fin.castLE hN i) *
        influenceFunction Φ α j (Fin.castLE hN i) *
        ((if j = u then 1 else 0) - influenceFunction Φ α u (Fin.castLE hN i)) := by
  rw [dataMisfitGradEntry]

/-- Fréchet differential of `dataMisfitLoss uBar uHigh hN Φ` at `α`. -/
noncomputable def dataMisfitDerivCLM {NBar N K D : ℕ} (uBar : Fin NBar → EuclideanSpace ℝ (Fin D))
    (uHigh : Fin N → EuclideanSpace ℝ (Fin D)) (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) : (Fin N → Fin K → ℝ) →L[ℝ] ℝ :=
  (2 / (N : ℝ)) • ∑ i : Fin N,
    (innerSL ℝ (biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i)).comp
      (biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i))

/-- Definitional expansion of `dataMisfitDerivCLM`. -/
lemma dataMisfitDerivCLM_def {NBar N K D : ℕ} (uBar : Fin NBar → EuclideanSpace ℝ (Fin D))
    (uHigh : Fin N → EuclideanSpace ℝ (Fin D)) (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) :
    dataMisfitDerivCLM uBar uHigh hN Φ α = (2 / (N : ℝ)) • ∑ i : Fin N,
      (innerSL ℝ (biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i)).comp
        (biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i)) := by
  rw [dataMisfitDerivCLM]

/-- Evaluation of `dataMisfitDerivCLM`. -/
@[simp, grind =]
lemma dataMisfitDerivCLM_apply {NBar N K D : ℕ} (uBar : Fin NBar → EuclideanSpace ℝ (Fin D))
    (uHigh : Fin N → EuclideanSpace ℝ (Fin D)) (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ)
    (α h : Fin N → Fin K → ℝ) :
    dataMisfitDerivCLM uBar uHigh hN Φ α h = (2 / (N : ℝ)) * ∑ i : Fin N,
      inner ℝ (biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i)
        (biFidelityPointDerivCLM uBar uHigh hN Φ α (Fin.castLE hN i) h) := by
  simp only [dataMisfitDerivCLM_def, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul]

/-- For $N \ge 1$, the data misfit loss `dataMisfitLoss uBar uHigh hN Φ` is $C^n$ for all
$n \in \mathbb{N}\cup\{\infty,\omega\}$. -/
theorem contDiff_dataMisfitLoss {NBar N K D : ℕ} [NeZero N] {n : WithTop ℕ∞}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) :
    ContDiff ℝ n (dataMisfitLoss uBar uHigh hN Φ) := by
  have heq : dataMisfitLoss uBar uHigh hN Φ = fun α ↦ (1 / (N : ℝ)) * ∑ i : Fin N,
      ‖biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i) - uHigh i‖ ^ 2 :=
    funext fun α ↦ dataMisfitLoss_def uBar uHigh hN Φ α
  rw [heq]
  refine ContDiff.const_smul (1 / (N : ℝ)) (ContDiff.sum fun i _ ↦
    ContDiff.norm_sq (𝕜 := ℝ) (ContDiff.sub
      (contDiff_biFidelityPoint uBar uHigh hN Φ (Fin.castLE hN i)) contDiff_const))

/-- For $N \ge 1$, Fréchet derivative of `dataMisfitLoss uBar uHigh hN Φ` at `α`. -/
theorem hasFDerivAt_dataMisfitLoss {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ) :
    HasFDerivAt (dataMisfitLoss uBar uHigh hN Φ)
      (dataMisfitDerivCLM uBar uHigh hN Φ α) α := by
  have hsum : HasFDerivAt (dataMisfitLoss uBar uHigh hN Φ) _ α :=
    HasFDerivAt.congr_of_eventuallyEq
      ((HasFDerivAt.sum (u := Finset.univ) fun i _ ↦
        ((hasFDerivAt_biFidelityPoint uBar uHigh hN Φ α (Fin.castLE hN i)).sub_const
          (uHigh i)).norm_sq).const_mul (1 / (N : ℝ)))
      (Filter.Eventually.of_forall fun x ↦ by simp [dataMisfitLoss_def])
  refine HasFDerivAt.congr_fderiv hsum ?_
  ext h
  simp only [dataMisfitDerivCLM_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [← Finset.mul_sum]; ring

/-- Evaluation of `dataMisfitDerivCLM` along `basisMatrix u v` equals `dataMisfitGradEntry`. -/
theorem dataMisfitDerivCLM_basisMatrix {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ)
    (u : Fin N) (v : Fin K) :
    dataMisfitDerivCLM uBar uHigh hN Φ α (basisMatrix u v) =
      dataMisfitGradEntry uBar uHigh hN Φ α u v := by
  rw [dataMisfitDerivCLM_apply, dataMisfitGradEntry_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [biFidelityPointDerivCLM_basisMatrix, inner_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right]; ring

/-- Coordinate expansion of `dataMisfitDerivCLM` in terms of `dataMisfitGradEntry`. -/
theorem dataMisfitDerivCLM_eq_sum {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α h : Fin N → Fin K → ℝ) :
    dataMisfitDerivCLM uBar uHigh hN Φ α h =
      ∑ u : Fin N, ∑ v : Fin K, dataMisfitGradEntry uBar uHigh hN Φ α u v * h u v := by
  rw [clm_eq_sum_basisMatrix (dataMisfitDerivCLM uBar uHigh hN Φ α) h]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
    rw [dataMisfitDerivCLM_basisMatrix]

/-- For $N \ge 1$, coordinate partial derivative of $\mathsf{J}_{\mathrm{data}}$ with respect to
$\alpha_{uv}$ (Appendix A, eq. (24)). -/
theorem hasDerivAt_dataMisfitLoss_coord {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ)
    (u : Fin N) (v : Fin K) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ dataMisfitLoss uBar uHigh hN Φ (α + t • basisMatrix u v))
      (dataMisfitGradEntry uBar uHigh hN Φ (α + t₀ • basisMatrix u v) u v) t₀ :=
  hasDerivAt_coord_of_hasFDerivAt
    (hasFDerivAt_dataMisfitLoss uBar uHigh hN Φ (α + t₀ • basisMatrix u v))
    (dataMisfitDerivCLM_basisMatrix uBar uHigh hN Φ (α + t₀ • basisMatrix u v) u v)

/-- Explicit `deriv` formula for the coordinate partial derivative of
$\mathsf{J}_{\mathrm{data}}$ (Appendix A, eq. (24)). -/
theorem deriv_dataMisfitLoss_coord {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (Φ : Fin K → Fin NBar → ℝ) (α : Fin N → Fin K → ℝ)
    (u : Fin N) (v : Fin K) (t₀ : ℝ) :
    deriv (fun t : ℝ ↦ dataMisfitLoss uBar uHigh hN Φ (α + t • basisMatrix u v)) t₀ =
      dataMisfitGradEntry uBar uHigh hN Φ (α + t₀ • basisMatrix u v) u v :=
  (hasDerivAt_dataMisfitLoss_coord uBar uHigh hN Φ α u v t₀).deriv

/-! ### 4. Spectral and Laplacian Regularization Gradients (`eq:grad_reg`) -/

/-- Exact $(u, v)$-entry of the gradient of $\mathsf{J}_{\mathrm{reg}}$ (Appendix A, eq. (27)):
$\frac{2 \alpha_{uv}}{K N} \left(1 + \frac{\lambda_v}{\tau}\right)^2$. -/
noncomputable def regGradEntry {N K : ℕ} (τ : ℝ) (lam : Fin K → ℝ)
    (α : Fin N → Fin K → ℝ) (u : Fin N) (v : Fin K) : ℝ :=
  (2 * α u v / ((K : ℝ) * (N : ℝ))) * (1 + lam v / τ) ^ 2

/-- Definitional expansion of `regGradEntry`. -/
lemma regGradEntry_def {N K : ℕ} (τ : ℝ) (lam : Fin K → ℝ) (α : Fin N → Fin K → ℝ) :
    regGradEntry τ lam α = fun u v ↦ (2 * α u v / ((K : ℝ) * (N : ℝ))) * (1 + lam v / τ) ^ 2 := by
  ext u v; rw [regGradEntry]

/-- Entrywise evaluation of `regGradEntry`. -/
@[simp, grind =]
lemma regGradEntry_apply {N K : ℕ} (τ : ℝ) (lam : Fin K → ℝ)
    (α : Fin N → Fin K → ℝ) (u : Fin N) (v : Fin K) :
    regGradEntry τ lam α u v = (2 * α u v / ((K : ℝ) * (N : ℝ))) * (1 + lam v / τ) ^ 2 := by
  rw [regGradEntry]

/-- Fréchet differential of `spectralRegLoss τ lam` at `α`. -/
noncomputable def spectralRegDerivCLM {N K : ℕ} (τ : ℝ) (lam : Fin K → ℝ)
    (α : Fin N → Fin K → ℝ) : (Fin N → Fin K → ℝ) →L[ℝ] ℝ :=
  ∑ u : Fin N, ∑ v : Fin K, regGradEntry τ lam α u v •
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) v).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin K → ℝ) u))

/-- Definitional expansion of `spectralRegDerivCLM`. -/
lemma spectralRegDerivCLM_def {N K : ℕ} (τ : ℝ) (lam : Fin K → ℝ) (α : Fin N → Fin K → ℝ) :
    spectralRegDerivCLM τ lam α = ∑ u : Fin N, ∑ v : Fin K, regGradEntry τ lam α u v •
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) v).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin K → ℝ) u)) := by
  rw [spectralRegDerivCLM]

/-- Evaluation of `spectralRegDerivCLM`. -/
@[simp, grind =]
lemma spectralRegDerivCLM_apply {N K : ℕ} (τ : ℝ) (lam : Fin K → ℝ)
    (α h : Fin N → Fin K → ℝ) :
    spectralRegDerivCLM τ lam α h =
      ∑ u : Fin N, ∑ v : Fin K, regGradEntry τ lam α u v * h u v := by
  simp [spectralRegDerivCLM_def]

/-- The diagonal spectral regularization loss `spectralRegLoss τ lam` is $C^n$ for all
$n \in \mathbb{N}\cup\{\infty,\omega\}$. -/
theorem contDiff_spectralRegLoss {N K : ℕ} {n : WithTop ℕ∞} (τ : ℝ) (lam : Fin K → ℝ) :
    ContDiff ℝ n (spectralRegLoss (N := N) τ lam) := by
  have heq : spectralRegLoss (N := N) τ lam = fun α ↦
      (1 / ((K : ℝ) * (N : ℝ))) *
        ∑ j : Fin N, ∑ m : Fin K, α j m ^ 2 * (1 + lam m / τ) ^ 2 :=
    funext fun α ↦ spectralRegLoss_def τ lam α
  rw [heq]
  refine ContDiff.const_smul (1 / ((K : ℝ) * (N : ℝ)))
    (ContDiff.sum fun j _ ↦ ContDiff.sum fun m _ ↦ ContDiff.mul (ContDiff.pow ?_ 2)
      contDiff_const)
  exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) m).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin K → ℝ) j)).contDiff

/-- Fréchet derivative of `spectralRegLoss τ lam` at `α`. -/
theorem hasFDerivAt_spectralRegLoss {N K : ℕ} (τ : ℝ) (lam : Fin K → ℝ)
    (α : Fin N → Fin K → ℝ) :
    HasFDerivAt (spectralRegLoss τ lam) (spectralRegDerivCLM τ lam α) α := by
  let p (j : Fin N) (m : Fin K) : (Fin N → Fin K → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K ↦ ℝ) m).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ Fin K → ℝ) j)
  have hinner (j : Fin N) : HasFDerivAt
      (fun x : Fin N → Fin K → ℝ ↦ ∑ m : Fin K, x j m ^ 2 * (1 + lam m / τ) ^ 2) _ α :=
    HasFDerivAt.congr_of_eventuallyEq
      (HasFDerivAt.sum (u := Finset.univ) fun m _ ↦
        ((p j m).hasFDerivAt.pow 2).mul_const ((1 + lam m / τ) ^ 2))
      (Filter.Eventually.of_forall fun x ↦ by simp [p])
  have hsum : HasFDerivAt (spectralRegLoss τ lam) _ α :=
    HasFDerivAt.congr_of_eventuallyEq
      ((HasFDerivAt.sum (u := Finset.univ) fun j _ ↦ hinner j).const_mul
        (1 / ((K : ℝ) * (N : ℝ))))
      (Filter.Eventually.of_forall fun x ↦ by simp [spectralRegLoss_def])
  refine HasFDerivAt.congr_fderiv hsum ?_
  ext h
  simp only [spectralRegDerivCLM_apply, regGradEntry_apply, smul_apply, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, nsmul_eq_mul, p]
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring

/-- Evaluation of `spectralRegDerivCLM` along `basisMatrix u v` equals `regGradEntry`. -/
theorem spectralRegDerivCLM_basisMatrix {N K : ℕ} (τ : ℝ) (lam : Fin K → ℝ)
    (α : Fin N → Fin K → ℝ) (u : Fin N) (v : Fin K) :
    spectralRegDerivCLM τ lam α (basisMatrix u v) = regGradEntry τ lam α u v := by
  simp [spectralRegDerivCLM_apply, basisMatrix_apply, ite_and, mul_ite]

/-- Coordinate partial derivative of `spectralRegLoss` with respect to $\alpha_{uv}$. -/
theorem hasDerivAt_spectralRegLoss_coord {N K : ℕ} (τ : ℝ) (lam : Fin K → ℝ)
    (α : Fin N → Fin K → ℝ) (u : Fin N) (v : Fin K) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ spectralRegLoss τ lam (α + t • basisMatrix u v))
      (regGradEntry τ lam (α + t₀ • basisMatrix u v) u v) t₀ :=
  hasDerivAt_coord_of_hasFDerivAt (hasFDerivAt_spectralRegLoss τ lam (α + t₀ • basisMatrix u v))
    (spectralRegDerivCLM_basisMatrix τ lam (α + t₀ • basisMatrix u v) u v)

/-- Explicit `deriv` formula for the coordinate partial derivative of `spectralRegLoss`. -/
theorem deriv_spectralRegLoss_coord {N K : ℕ} (τ : ℝ) (lam : Fin K → ℝ)
    (α : Fin N → Fin K → ℝ) (u : Fin N) (v : Fin K) (t₀ : ℝ) :
    deriv (fun t : ℝ ↦ spectralRegLoss τ lam (α + t • basisMatrix u v)) t₀ =
      regGradEntry τ lam (α + t₀ • basisMatrix u v) u v :=
  (hasDerivAt_spectralRegLoss_coord τ lam α u v t₀).deriv

/-- Unconditionally, the Laplacian regularization loss `regLoss L τ Φ` is $C^n$ for all
$n \in \mathbb{N}\cup\{\infty,\omega\}$. -/
theorem contDiff_regLoss {NBar N K : ℕ} {n : WithTop ℕ∞}
    (L : Matrix (Fin NBar) (Fin NBar) ℝ) (τ : ℝ) (Φ : Fin K → Fin NBar → ℝ) :
    ContDiff ℝ n (regLoss (N := N) L τ Φ) := by
  let B := (L + τ • (1 : Matrix (Fin NBar) (Fin NBar) ℝ)) ^ 2
  have heq : regLoss (N := N) L τ Φ = fun α ↦
      (1 / (τ ^ 2 * (K : ℝ) * (N : ℝ))) * ∑ j : Fin N, ∑ a : Fin NBar,
        auxFunction Φ α j a * ∑ b : Fin NBar, B a b * auxFunction Φ α j b := by
    ext α; simp only [regLoss_def, dotProduct, Matrix.mulVec, B]
  rw [heq]
  exact ContDiff.const_smul (1 / (τ ^ 2 * (K : ℝ) * (N : ℝ)))
    (ContDiff.sum fun j _ ↦ ContDiff.sum fun a _ ↦ ContDiff.mul (contDiff_auxFunction Φ j a)
      (ContDiff.sum fun b _ ↦ ContDiff.const_smul (B a b) (contDiff_auxFunction Φ j b)))

/-- Under orthonormal eigenbasis assumptions for a symmetric Laplacian `L` and $\tau \ne 0$,
Fréchet derivative of `regLoss L τ Φ` at `α`. -/
theorem hasFDerivAt_regLoss {NBar N K : ℕ}
    {L : Matrix (Fin NBar) (Fin NBar) ℝ} (hsymm : L.IsSymm) {τ : ℝ} (hτ : τ ≠ 0)
    {Φ : Fin K → Fin NBar → ℝ} {lam : Fin K → ℝ}
    (heig : ∀ m : Fin K, L.mulVec (Φ m) = lam m • Φ m)
    (horth : ∀ m₁ m₂ : Fin K, m₁ ≠ m₂ → Φ m₁ ⬝ᵥ Φ m₂ = 0)
    (hnorm : ∀ m : Fin K, Φ m ⬝ᵥ Φ m = 1) (α : Fin N → Fin K → ℝ) :
    HasFDerivAt (regLoss L τ Φ) (spectralRegDerivCLM τ lam α) α := by
  have heq : regLoss (N := N) L τ Φ = spectralRegLoss τ lam :=
    funext fun x ↦ regLoss_eq_spectralRegLoss hsymm hτ heig horth hnorm x
  rw [heq]; exact hasFDerivAt_spectralRegLoss τ lam α

/-- Under orthonormal eigenbasis assumptions for a symmetric Laplacian `L` and $\tau \ne 0$,
coordinate partial derivative of $\mathsf{J}_{\mathrm{reg}}$ with respect to $\alpha_{uv}$
(Appendix A, eq. (27)). -/
theorem hasDerivAt_regLoss_coord {NBar N K : ℕ}
    {L : Matrix (Fin NBar) (Fin NBar) ℝ} (hsymm : L.IsSymm) {τ : ℝ} (hτ : τ ≠ 0)
    {Φ : Fin K → Fin NBar → ℝ} {lam : Fin K → ℝ}
    (heig : ∀ m : Fin K, L.mulVec (Φ m) = lam m • Φ m)
    (horth : ∀ m₁ m₂ : Fin K, m₁ ≠ m₂ → Φ m₁ ⬝ᵥ Φ m₂ = 0)
    (hnorm : ∀ m : Fin K, Φ m ⬝ᵥ Φ m = 1)
    (α : Fin N → Fin K → ℝ) (u : Fin N) (v : Fin K) (t₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ regLoss L τ Φ (α + t • basisMatrix u v))
      (regGradEntry τ lam (α + t₀ • basisMatrix u v) u v) t₀ := by
  have heq : regLoss (N := N) L τ Φ = spectralRegLoss τ lam :=
    funext fun x ↦ regLoss_eq_spectralRegLoss hsymm hτ heig horth hnorm x
  simp_rw [heq]; exact hasDerivAt_spectralRegLoss_coord τ lam α u v t₀

/-- Explicit `deriv` formula for the coordinate partial derivative of `regLoss` (Appendix A,
eq. (27)). -/
theorem deriv_regLoss_coord {NBar N K : ℕ}
    {L : Matrix (Fin NBar) (Fin NBar) ℝ} (hsymm : L.IsSymm) {τ : ℝ} (hτ : τ ≠ 0)
    {Φ : Fin K → Fin NBar → ℝ} {lam : Fin K → ℝ}
    (heig : ∀ m : Fin K, L.mulVec (Φ m) = lam m • Φ m)
    (horth : ∀ m₁ m₂ : Fin K, m₁ ≠ m₂ → Φ m₁ ⬝ᵥ Φ m₂ = 0)
    (hnorm : ∀ m : Fin K, Φ m ⬝ᵥ Φ m = 1)
    (α : Fin N → Fin K → ℝ) (u : Fin N) (v : Fin K) (t₀ : ℝ) :
    deriv (fun t : ℝ ↦ regLoss L τ Φ (α + t • basisMatrix u v)) t₀ =
      regGradEntry τ lam (α + t₀ • basisMatrix u v) u v :=
  (hasDerivAt_regLoss_coord hsymm hτ heig horth hnorm α u v t₀).deriv

/-! ### 5. Total Objective Gradient (Property 1 and `eq:grad_tot`) -/

/-- Exact $(u, v)$-entry of the total gradient $\partial \mathsf{J} / \partial \alpha_{uv}$
(Property 1, Appendix A, eq. (28)): $\frac{\partial \mathsf{J}_{\mathrm{data}}}{\partial
\alpha_{uv}} + \omega \frac{\partial \mathsf{J}_{\mathrm{reg}}}{\partial \alpha_{uv}}$. -/
noncomputable def totalObjectiveGradEntry {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (u : Fin N) (v : Fin K) : ℝ :=
  dataMisfitGradEntry uBar uHigh hN Φ α u v + ω * regGradEntry τ lam α u v

/-- Definitional expansion of `totalObjectiveGradEntry`. -/
lemma totalObjectiveGradEntry_def {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) :
    totalObjectiveGradEntry uBar uHigh hN τ ω lam Φ α = fun u v ↦
      dataMisfitGradEntry uBar uHigh hN Φ α u v + ω * regGradEntry τ lam α u v := by
  ext u v; rw [totalObjectiveGradEntry]

/-- Entrywise evaluation of `totalObjectiveGradEntry`. -/
@[simp, grind =]
lemma totalObjectiveGradEntry_apply {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (u : Fin N) (v : Fin K) :
    totalObjectiveGradEntry uBar uHigh hN τ ω lam Φ α u v =
      dataMisfitGradEntry uBar uHigh hN Φ α u v + ω * regGradEntry τ lam α u v := by
  rw [totalObjectiveGradEntry]

/-- Fréchet differential of `totalObjective uBar uHigh hN L τ ω Φ` at `α`. -/
noncomputable def totalObjectiveDerivCLM {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) : (Fin N → Fin K → ℝ) →L[ℝ] ℝ :=
  dataMisfitDerivCLM uBar uHigh hN Φ α + ω • spectralRegDerivCLM τ lam α

/-- Definitional expansion of `totalObjectiveDerivCLM`. -/
lemma totalObjectiveDerivCLM_def {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) :
    totalObjectiveDerivCLM uBar uHigh hN τ ω lam Φ α =
      dataMisfitDerivCLM uBar uHigh hN Φ α + ω • spectralRegDerivCLM τ lam α := by
  rw [totalObjectiveDerivCLM]

/-- Evaluation of `totalObjectiveDerivCLM`. -/
@[simp, grind =]
lemma totalObjectiveDerivCLM_apply {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α h : Fin N → Fin K → ℝ) :
    totalObjectiveDerivCLM uBar uHigh hN τ ω lam Φ α h =
      dataMisfitDerivCLM uBar uHigh hN Φ α h + ω * spectralRegDerivCLM τ lam α h := by
  simp [totalObjectiveDerivCLM_def]

/-- For $N \ge 1$, the total objective `totalObjective uBar uHigh hN L τ ω Φ` is $C^n$ for all
$n \in \mathbb{N}\cup\{\infty,\omega\}$. -/
theorem contDiff_totalObjective {NBar N K D : ℕ} [NeZero N] {n : WithTop ℕ∞}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (L : Matrix (Fin NBar) (Fin NBar) ℝ) (τ ω : ℝ)
    (Φ : Fin K → Fin NBar → ℝ) :
    ContDiff ℝ n (totalObjective uBar uHigh hN L τ ω Φ) := by
  have heq : totalObjective uBar uHigh hN L τ ω Φ = fun α ↦
      dataMisfitLoss uBar uHigh hN Φ α + ω * regLoss L τ Φ α :=
    funext fun α ↦ totalObjective_def uBar uHigh hN L τ ω Φ α
  rw [heq]
  exact ContDiff.add (contDiff_dataMisfitLoss uBar uHigh hN Φ)
    (ContDiff.const_smul ω (contDiff_regLoss L τ Φ))

/-- Property 1 (Fréchet form): for $N \ge 1$, symmetric graph Laplacian `L`, $\tau \ne 0$, and
orthonormal eigenbasis $(\Phi, \lambda)$, the Fréchet derivative of `totalObjective` at `α` is
`totalObjectiveDerivCLM`. -/
theorem hasFDerivAt_totalObjective {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) {L : Matrix (Fin NBar) (Fin NBar) ℝ} (hsymm : L.IsSymm)
    {τ : ℝ} (hτ : τ ≠ 0) (ω : ℝ) {Φ : Fin K → Fin NBar → ℝ} {lam : Fin K → ℝ}
    (heig : ∀ m : Fin K, L.mulVec (Φ m) = lam m • Φ m)
    (horth : ∀ m₁ m₂ : Fin K, m₁ ≠ m₂ → Φ m₁ ⬝ᵥ Φ m₂ = 0)
    (hnorm : ∀ m : Fin K, Φ m ⬝ᵥ Φ m = 1) (α : Fin N → Fin K → ℝ) :
    HasFDerivAt (totalObjective uBar uHigh hN L τ ω Φ)
      (totalObjectiveDerivCLM uBar uHigh hN τ ω lam Φ α) α := by
  have hsum := HasFDerivAt.congr_of_eventuallyEq
    ((hasFDerivAt_dataMisfitLoss uBar uHigh hN Φ α).add
      ((hasFDerivAt_regLoss hsymm hτ heig horth hnorm α).const_mul ω))
    (Filter.Eventually.of_forall fun x ↦ totalObjective_def uBar uHigh hN L τ ω Φ x)
  refine HasFDerivAt.congr_fderiv hsum ?_
  ext h; simp [totalObjectiveDerivCLM_apply]

/-- Evaluation of `totalObjectiveDerivCLM` along `basisMatrix u v` equals
`totalObjectiveGradEntry`. -/
theorem totalObjectiveDerivCLM_basisMatrix {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α : Fin N → Fin K → ℝ) (u : Fin N) (v : Fin K) :
    totalObjectiveDerivCLM uBar uHigh hN τ ω lam Φ α (basisMatrix u v) =
      totalObjectiveGradEntry uBar uHigh hN τ ω lam Φ α u v := by
  rw [totalObjectiveDerivCLM_apply, dataMisfitDerivCLM_basisMatrix,
    spectralRegDerivCLM_basisMatrix, totalObjectiveGradEntry_apply]

/-- Coordinate expansion of `totalObjectiveDerivCLM` in terms of `totalObjectiveGradEntry`. -/
theorem totalObjectiveDerivCLM_eq_sum {NBar N K D : ℕ}
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) (τ ω : ℝ) (lam : Fin K → ℝ) (Φ : Fin K → Fin NBar → ℝ)
    (α h : Fin N → Fin K → ℝ) :
    totalObjectiveDerivCLM uBar uHigh hN τ ω lam Φ α h = ∑ u : Fin N, ∑ v : Fin K,
      totalObjectiveGradEntry uBar uHigh hN τ ω lam Φ α u v * h u v := by
  rw [clm_eq_sum_basisMatrix (totalObjectiveDerivCLM uBar uHigh hN τ ω lam Φ α) h]
  exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
    rw [totalObjectiveDerivCLM_basisMatrix]

/-- Property 1 (coordinate partial derivative, Appendix A, eq. (28)): for $N \ge 1$, symmetric
graph Laplacian `L`, $\tau \ne 0$, and orthonormal eigenbasis $(\Phi, \lambda)$,
$$\frac{\partial \mathsf{J}}{\partial \alpha_{uv}} =
  \frac{2}{N}\sum_{i,j=1}^{N}(\bm{w}^i - \bm{u}^i)\cdot(\bm{u}^j - \bar{\bm{u}}^j)
    \phi_i^{(v)}\psi_i^{(j)}(\delta_{ju}-\psi_i^{(u)}) +
  \frac{2\omega\alpha_{uv}}{K N}\left(1 + \frac{\lambda_v}{\tau}\right)^2.$$ -/
theorem hasDerivAt_totalObjective_coord {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) {L : Matrix (Fin NBar) (Fin NBar) ℝ} (hsymm : L.IsSymm)
    {τ : ℝ} (hτ : τ ≠ 0) (ω : ℝ) {Φ : Fin K → Fin NBar → ℝ} {lam : Fin K → ℝ}
    (heig : ∀ m : Fin K, L.mulVec (Φ m) = lam m • Φ m)
    (horth : ∀ m₁ m₂ : Fin K, m₁ ≠ m₂ → Φ m₁ ⬝ᵥ Φ m₂ = 0)
    (hnorm : ∀ m : Fin K, Φ m ⬝ᵥ Φ m = 1) (α : Fin N → Fin K → ℝ)
    (u : Fin N) (v : Fin K) (t₀ : ℝ) :
    HasDerivAt (fun t ↦ totalObjective uBar uHigh hN L τ ω Φ (α + t • basisMatrix u v))
      (totalObjectiveGradEntry uBar uHigh hN τ ω lam Φ (α + t₀ • basisMatrix u v) u v) t₀ :=
  hasDerivAt_coord_of_hasFDerivAt (hasFDerivAt_totalObjective uBar uHigh hN hsymm hτ ω heig horth
    hnorm (α + t₀ • basisMatrix u v)) (totalObjectiveDerivCLM_basisMatrix uBar uHigh hN τ ω lam
    Φ (α + t₀ • basisMatrix u v) u v)

/-- Explicit `deriv` formula for Property 1 (Appendix A, eq. (28)). -/
theorem deriv_totalObjective_coord {NBar N K D : ℕ} [NeZero N]
    (uBar : Fin NBar → EuclideanSpace ℝ (Fin D)) (uHigh : Fin N → EuclideanSpace ℝ (Fin D))
    (hN : N ≤ NBar) {L : Matrix (Fin NBar) (Fin NBar) ℝ} (hsymm : L.IsSymm)
    {τ : ℝ} (hτ : τ ≠ 0) (ω : ℝ) {Φ : Fin K → Fin NBar → ℝ} {lam : Fin K → ℝ}
    (heig : ∀ m : Fin K, L.mulVec (Φ m) = lam m • Φ m)
    (horth : ∀ m₁ m₂ : Fin K, m₁ ≠ m₂ → Φ m₁ ⬝ᵥ Φ m₂ = 0)
    (hnorm : ∀ m : Fin K, Φ m ⬝ᵥ Φ m = 1) (α : Fin N → Fin K → ℝ)
    (u : Fin N) (v : Fin K) (t₀ : ℝ) :
    deriv (fun t : ℝ ↦ totalObjective uBar uHigh hN L τ ω Φ (α + t • basisMatrix u v)) t₀ =
      totalObjectiveGradEntry uBar uHigh hN τ ω lam Φ (α + t₀ • basisMatrix u v) u v :=
  (hasDerivAt_totalObjective_coord uBar uHigh hN hsymm hτ ω heig horth hnorm α u v t₀).deriv

end Papers.arxiv_2304_04862
