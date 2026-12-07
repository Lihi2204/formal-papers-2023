module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Duan, Yongqiang Cai, "A Minimal
   Control Family of Dynamical Systems for Universal Approximation", arXiv:2312.12903 (v2),
   https://arxiv.org/abs/2312.12903. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Papers.arxiv_2312_12903.Defs
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Candidate Flow Maps for Control-Family Universal Approximation

Formalization of Section 3.1 (`\label{sec:proof}`, "Candidate flow maps") of Yifei Duan and
Yongqiang Cai, *A Minimal Control Family of Dynamical Systems for Universal Approximation*
(`arXiv:2312.12903v2`, `root.tex`, lines 268–541):

1. Explicit flow-map formulas for linear, constant, and $\pm\mathrm{ReLU}$ vector fields
   (Table 1), together with linear conjugation and translation laws
   (Eqs. (13)–(14)).
2. Real matrix logarithms for conjugates, positive diagonals, positive-determinant $\pm 1$
   diagonals, and elementary transvections (Remark 1), yielding the
   exact characterization $\mathcal{H}(\mathcal{F}_0) = \{x \mapsto Wx + b \mid \det(W) > 0\}$
   (Lemma 1).
3. Exact representation on compact domains of arbitrary positive-slope coordinatewise leaky-ReLU
   maps $\sigma_{\boldsymbol{\alpha}}$ in $\mathcal{H}(\mathcal{F}_1)$ for $d \ge 2$
   (Lemma 2).
4. Exact representation on compact domains of invertible two-piecewise linear maps $T^{(j)}$ in
   $\mathcal{H}(\mathcal{F}_1)$ for $d \ge 2$ under $\max(1, \alpha)|a w_j| < 1$
   (Lemma 3), together with an explicit counterexample showing why the
   hypothesis uses $w_j$ rather than $w_d$ when $j \neq d$.

## Main declarations

* `flowMap_linear`, `flowMap_affine`, `flowMap_const`, `flowMap_reluVec`, `flowMap_neg_reluVec`:
  explicit autonomous flow maps from Table 1 (`root.tex:288-305`).
* `flowMap_conj`, `flowMap_translate`: conjugation and translation identities for flow maps
  (`root.tex:282-287`, Eqs. (13)–(14)).
* `linear_mem_flowHypothesisSpace_linear_of_exp`, `linear_conj_of_exp`,
  `posDiagonal_mem_flowHypothesisSpace_linear`, `signDiagonal_mem_flowHypothesisSpace_linear`,
  `transvection_mem_flowHypothesisSpace_linear`: real matrix logarithm cases
  (`root.tex:313-343`, Remark 1).
* `affine_mem_flowHypothesisSpace_linear`, `det_pos_of_mem_flowHypothesisSpace_linear`,
  `mem_flowHypothesisSpace_linear_iff`: characterization of $\mathcal{H}(\mathcal{F}_0)$
  (`root.tex:344-355`, Lemma 1).
* `singleLeakyRelu`, `vecLeakyRelu_approx_reluControlFamily`: compact-domain realization of
  positive-slope coordinatewise leaky-ReLU in $\mathcal{H}(\mathcal{F}_1)$
  (`root.tex:365-444`, Lemma 2).
* `twoPiecewiseLinear`, `twoPiecewiseLinear_approx_reluControlFamily`: compact-domain realization
  of invertible two-piecewise linear maps in $\mathcal{H}(\mathcal{F}_1)$
  (`root.tex:447-540`, Lemma 3).
* `not_twoPiecewiseLinear_approx_with_last_index`: counterexample to the un-repaired $w_d$ index
  bound when $j \neq d$.

## Source correspondence

* `root.tex` (`arXiv:2312.12903v2`):
  - Eqs. (13)–(14) (`root.tex:282-287`): `flowMap_conj`, `flowMap_translate`.
  - Table 1 (`root.tex:288-305`): `flowMap_linear`, `flowMap_const`,
    `flowMap_reluVec`, `flowMap_neg_reluVec`.
  - Remark 1 (`root.tex:313-343`):
    `linear_mem_flowHypothesisSpace_linear_of_exp`, `linear_conj_of_exp`,
    `posDiagonal_mem_flowHypothesisSpace_linear`, `signDiagonal_mem_flowHypothesisSpace_linear`,
    `transvection_mem_flowHypothesisSpace_linear`.
  - Lemma 1 (`root.tex:344-355`):
    `affine_mem_flowHypothesisSpace_linear`, `det_pos_of_mem_flowHypothesisSpace_linear`,
    `mem_flowHypothesisSpace_linear_iff`.
  - Lemma 2 (`root.tex:365-444`): `singleLeakyRelu`,
    `vecLeakyRelu_approx_reluControlFamily`.
  - Eq. (17) & Lemma 3 (`root.tex:447-540`): `twoPiecewiseLinear`,
    `twoPiecewiseLinear_approx_reluControlFamily`,
    `not_twoPiecewiseLinear_approx_with_last_index`.

## Formalization Notes

* In `root.tex` (`arXiv:2312.12903v2`), Lemma 3
  (`\label{th:T_as_flowmap}`, line 461) writes $\max(1, \alpha)|a w_d| < 1$ for general $T^{(j)}$,
  whereas line 458 requires $1 + a w_j > 0$ and $1 + \alpha a w_j > 0$. When $j \neq d$, the bound
  must use $w_j$ ($\max(1, \alpha)|a w_j| < 1$); `not_twoPiecewiseLinear_approx_with_last_index`
  exhibits a counterexample for $d = 2$, $j = 0$, $w = e_0$, $a = -1$, $\beta = 0$, $\alpha = 1$.
  Line 538 also writes $\gamma_1 = (1 + \alpha a w_d a)/(1 + a w_d)$ with a duplicated factor $a$;
  the true slope ratio from line 508 is $(1 + \alpha a w_j)/(1 + a w_j)$ (for $w_j > 0$) and
  $(1 + a w_j)/(1 + \alpha a w_j)$ (for $w_j < 0$). See `README.md#formalization-notes`.
-/

public section

open Set Filter Topology Metric MeasureTheory TauCeti
open scoped NNReal

namespace Papers.arxiv_2312_12903

/-! ### Helper Plumbing for Lipschitz Maps and Affine Compositions -/

/-- Negation preserves global Lipschitz continuity. -/
theorem isGloballyLipschitz_neg {E : Type*} [NormedAddCommGroup E] {f : E → E}
    (hf : IsGloballyLipschitz f) : IsGloballyLipschitz (-f) := by
  rw [isGloballyLipschitz_iff] at hf ⊢
  obtain ⟨K, hK⟩ := hf
  exact ⟨K, hK.neg⟩

/-- `flowMap` is independent of the global-Lipschitz proof witness. -/
theorem flowMap_congr_proof {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : E → E} (hf₁ hf₂ : IsGloballyLipschitz f) (t : ℝ) (x : E) :
    flowMap f hf₁ t x = flowMap f hf₂ t x := by
  obtain ⟨K, hK⟩ := isGloballyLipschitz_iff.mp hf₁
  exact (flowMap_eq_flowOfLipschitz hf₁ hK t x).trans (flowMap_eq_flowOfLipschitz hf₂ hK t x).symm

/-- Every affine map belongs to $\mathcal{F}_0$. -/
theorem affineVecMap_mem_linearControlFamily {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Vec d) :
    affineVecMap A b ∈ linearControlFamily d :=
  mem_linearControlFamily_iff.mpr ⟨A, b, rfl⟩

/-- Every affine map belongs to $\mathcal{F}_1$. -/
theorem affineVecMap_mem_reluControlFamily {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (b : Vec d) :
    affineVecMap A b ∈ reluControlFamily d :=
  linearControlFamily_subset_reluControlFamily d (affineVecMap_mem_linearControlFamily A b)

/-- Coordinatewise ReLU belongs to $\mathcal{F}_1$. -/
theorem reluVec_mem_reluControlFamily (d : ℕ) :
    reluVec d ∈ reluControlFamily d :=
  mem_reluControlFamily_iff.mpr (Or.inr rfl)

private lemma affineVecMap_comp {d : ℕ} (A₁ : Matrix (Fin d) (Fin d) ℝ) (b₁ : Vec d)
    (A₂ : Matrix (Fin d) (Fin d) ℝ) (b₂ : Vec d) :
    affineVecMap A₁ b₁ ∘ affineVecMap A₂ b₂ =
      affineVecMap (A₁ * A₂) (affineVecMap A₁ b₁ b₂) := by
  ext x i
  simp only [Function.comp_apply, affineVecMap_apply, Matrix.mul_apply, Finset.sum_mul]
  calc ∑ j : Fin d, A₁ i j * ((∑ k : Fin d, A₂ j k * x k) + b₂ j) + b₁ i
      = (∑ j : Fin d, ∑ k : Fin d, A₁ i j * (A₂ j k * x k)) +
          ((∑ j : Fin d, A₁ i j * b₂ j) + b₁ i) := by
        simp [mul_add, Finset.mul_sum, Finset.sum_add_distrib, add_assoc]
    _ = (∑ k : Fin d, ∑ j : Fin d, A₁ i j * A₂ j k * x k) +
          ((∑ j : Fin d, A₁ i j * b₂ j) + b₁ i) := by
        rw [Finset.sum_comm]
        simp [mul_assoc]

private lemma affineVecMap_comp_linear {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    affineVecMap A 0 ∘ affineVecMap B 0 = affineVecMap (A * B) 0 := by
  rw [affineVecMap_comp]
  congr 1
  ext i
  simp [affineVecMap_apply]

private lemma affineVecMap_one_zero (d : ℕ) :
    affineVecMap (1 : Matrix (Fin d) (Fin d) ℝ) 0 = id := by
  ext x i
  simp [affineVecMap_apply, Matrix.one_apply]

private lemma hasDerivAt_vec_of_coord {d : ℕ} {γ : ℝ → Vec d} {v : Vec d} {s : ℝ}
    (h : ∀ i : Fin d, HasDerivAt (fun u ↦ γ u i) (v i) s) :
    HasDerivAt γ v s := by
  have hpi : HasDerivAt (fun u : ℝ ↦ WithLp.ofLp (γ u)) (WithLp.ofLp v) s :=
    hasDerivAt_pi.mpr h
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivAt s hpi

/-! ### Table 1 and Equations (13)–(14): Explicit Flow Maps -/

/-- Every autonomous flow map $\phi_f^t$ of a globally Lipschitz vector field is injective. -/
theorem flowMap_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : E → E) (hf : IsGloballyLipschitz f) (t : ℝ) :
    Function.Injective (flowMap f hf t) := by
  intro x y hxy
  have h1 := congr_arg (flowMap f hf (-t)) hxy
  simpa [flowMap_add] using h1

/-- Every element of $\mathcal{H}(\mathcal{F})$ is injective. -/
theorem injective_of_mem_flowHypothesisSpace {d : ℕ} {F : ControlFamily d} {h : Vec d → Vec d}
    (hh : h ∈ flowHypothesisSpace F) :
    Function.Injective h := by
  rw [mem_flowHypothesisSpace_iff] at hh
  induction hh with
  | id => exact Function.injective_id
  | step _ hfLip _ _ ih => exact (flowMap_injective _ hfLip _).comp ih

/-- Linear ODE flow map $\phi_{A\cdot}^t(x) = e^{tA} x$ (`root.tex`, Table 1). -/
theorem flowMap_linear {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (x : Vec d) :
    flowMap (affineVecMap A 0) (isGloballyLipschitz_affineVecMap A 0) t x =
      (EuclideanSpace.equiv (Fin d) ℝ).symm
        ((NormedSpace.exp (t • A)).mulVec (WithLp.ofLp x)) := by
  open scoped Matrix.Norms.Operator in
  let mapLin : Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun M ↦ M.mulVec (WithLp.ofLp x)
      map_add' := fun M N ↦ Matrix.add_mulVec M N (WithLp.ofLp x)
      map_smul' := fun c M ↦ by
        ext i
        simp [Matrix.mulVec, dotProduct, mul_assoc, Finset.mul_sum] }
  open scoped Matrix.Norms.Operator in
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Vec d :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearMap.comp mapLin.toContinuousLinearMap
  let γ : ℝ → Vec d := fun s ↦ L (NormedSpace.exp (s • A))
  have hγ0 : γ 0 = x := by
    ext i
    simp [γ, L, mapLin, NormedSpace.exp_zero]
  have hγ : ∀ s : ℝ, HasDerivAt γ (affineVecMap A 0 (γ s)) s := by
    intro s
    open scoped Matrix.Norms.Operator in
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A))
        (A * NormedSpace.exp (s • A)) s :=
      hasDerivAt_exp_smul_const' A s
    have hcomp : HasDerivAt γ (L (A * NormedSpace.exp (s • A))) s :=
      L.hasFDerivAt.comp_hasDerivAt s hexp
    have heq_deriv : L (A * NormedSpace.exp (s • A)) = affineVecMap A 0 (γ s) := by
      ext i
      have hlhs : (L (A * NormedSpace.exp (s • A))) i =
          ((A * NormedSpace.exp (s • A)).mulVec (WithLp.ofLp x)) i := rfl
      have hrhs : affineVecMap A 0 (γ s) i =
          ∑ k : Fin d, A i k * ((NormedSpace.exp (s • A)).mulVec (WithLp.ofLp x)) k := by
        simp [affineVecMap_apply, γ, L, mapLin]
      rw [hlhs, hrhs, ← Matrix.mulVec_mulVec]
      simp [Matrix.mulVec, dotProduct]
    rwa [heq_deriv] at hcomp
  have huniq := (eq_flowMap_of_hasDerivAt (isGloballyLipschitz_affineVecMap A 0) hγ t).symm
  rw [hγ0] at huniq
  exact huniq

/-- Affine ODE flow map $\phi_{A\cdot + b}^t(x) = e^{tA} x + \phi_{A\cdot + b}^t(0)$. -/
theorem flowMap_affine {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (b : Vec d) (t : ℝ) (x : Vec d) :
    flowMap (affineVecMap A b) (isGloballyLipschitz_affineVecMap A b) t x =
      affineVecMap (NormedSpace.exp (t • A))
        (flowMap (affineVecMap A b) (isGloballyLipschitz_affineVecMap A b) t 0) x := by
  let hf0 := isGloballyLipschitz_affineVecMap A 0
  let hfb := isGloballyLipschitz_affineVecMap A b
  let γ : ℝ → Vec d := fun s ↦
    flowMap (affineVecMap A 0) hf0 s x + flowMap (affineVecMap A b) hfb s 0
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ : ∀ s : ℝ, HasDerivAt γ (affineVecMap A b (γ s)) s := by
    intro s
    have h1 := hasDerivAt_flowMap (affineVecMap A 0) hf0 x s
    have h2 := hasDerivAt_flowMap (affineVecMap A b) hfb 0 s
    have hsum := h1.add h2
    have heq_val : affineVecMap A 0 (flowMap (affineVecMap A 0) hf0 s x) +
        affineVecMap A b (flowMap (affineVecMap A b) hfb s 0) =
        affineVecMap A b (γ s) := by
      ext i
      simp only [γ, PiLp.add_apply, affineVecMap_apply, PiLp.zero_apply, add_zero, mul_add,
        Finset.sum_add_distrib]
      ring
    rwa [heq_val] at hsum
  have huniq := (eq_flowMap_of_hasDerivAt hfb hγ t).symm
  rw [hγ0] at huniq
  rw [huniq]
  ext i
  simp [γ, flowMap_linear, affineVecMap_apply, Matrix.mulVec, dotProduct]

/-- Constant vector-field flow map $\phi_b^t(x) = x + t b$ (`root.tex`, Table 1). -/
theorem flowMap_const {d : ℕ} (b : Vec d) (t : ℝ) (x : Vec d) :
    flowMap (affineVecMap 0 b) (isGloballyLipschitz_affineVecMap 0 b) t x = x + t • b := by
  let γ : ℝ → Vec d := fun s ↦ x + s • b
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ : ∀ s : ℝ, HasDerivAt γ (affineVecMap 0 b (γ s)) s := by
    intro s
    have hd : HasDerivAt γ b s := by
      simpa [γ] using ((hasDerivAt_id s).smul_const b).const_add x
    have heq_b : b = affineVecMap 0 b (γ s) := by
      ext i
      simp [affineVecMap_apply]
    rwa [← heq_b]
  simpa [γ, hγ0] using (eq_flowMap_of_hasDerivAt
    (isGloballyLipschitz_affineVecMap 0 b) hγ t).symm

/-- ReLU flow map $\phi_{\sigma_0}^t(x) = e^t \sigma_{e^{-t}}(x)$ (`root.tex`, Table 1). -/
theorem flowMap_reluVec {d : ℕ} (t : ℝ) (x : Vec d) :
    flowMap (reluVec d) (isGloballyLipschitz_reluVec d) t x =
      Real.exp t • vecLeakyRelu (fun _ ↦ Real.exp (-t)) x := by
  let γ : ℝ → Vec d := fun s ↦ Real.exp s • vecLeakyRelu (fun _ ↦ Real.exp (-s)) x
  have hγ0 : γ 0 = x := by
    ext i
    simp [γ, leakyRelu_one]
  have hγ : ∀ s : ℝ, HasDerivAt γ (reluVec d (γ s)) s := by
    intro s
    refine hasDerivAt_vec_of_coord fun i ↦ ?_
    by_cases hxi : 0 ≤ x i
    · have heq : (fun u : ℝ ↦ γ u i) = fun u : ℝ ↦ Real.exp u * x i := by
        ext u
        simp [γ, leakyRelu_of_nonneg _ hxi]
      rw [heq]
      have hnonneg : 0 ≤ Real.exp s * x i := mul_nonneg (Real.exp_pos s).le hxi
      have hrel : reluVec d (γ s) i = Real.exp s * x i := by
        rw [reluVec_apply, Real.relu_def]
        have hgs : γ s i = Real.exp s * x i := by simp [γ, leakyRelu_of_nonneg _ hxi]
        rw [hgs, max_eq_right hnonneg]
      rw [hrel]
      simpa using (Real.hasDerivAt_exp s).mul_const (x i)
    · have hxneg : x i < 0 := lt_of_not_ge hxi
      have heq : (fun u : ℝ ↦ γ u i) = fun _ : ℝ ↦ x i := by
        ext u
        simp only [γ, PiLp.smul_apply, smul_eq_mul, vecLeakyRelu_apply,
          leakyRelu_of_neg _ hxneg]
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      rw [heq]
      have hrel : reluVec d (γ s) i = 0 := by
        rw [reluVec_apply, Real.relu_def]
        have hgs : γ s i = x i := congr_fun heq s
        rw [hgs, max_eq_left hxneg.le]
      rw [hrel]
      exact hasDerivAt_const s (x i)
  simpa [γ, hγ0] using (eq_flowMap_of_hasDerivAt (isGloballyLipschitz_reluVec d) hγ t).symm

/-- Negative-ReLU flow map $\phi_{-\sigma_0}^t(x) = e^{-t} \sigma_{e^t}(x)$
(`root.tex`, Table 1). -/
theorem flowMap_neg_reluVec {d : ℕ} (t : ℝ) (x : Vec d) :
    flowMap (-reluVec d) (isGloballyLipschitz_neg (isGloballyLipschitz_reluVec d)) t x =
      Real.exp (-t) • vecLeakyRelu (fun _ ↦ Real.exp t) x := by
  let hneg := isGloballyLipschitz_neg (isGloballyLipschitz_reluVec d)
  let γ : ℝ → Vec d := fun s ↦ Real.exp (-s) • vecLeakyRelu (fun _ ↦ Real.exp s) x
  have hγ0 : γ 0 = x := by
    ext i
    simp [γ, leakyRelu_one]
  have hγ : ∀ s : ℝ, HasDerivAt γ ((-reluVec d) (γ s)) s := by
    intro s
    refine hasDerivAt_vec_of_coord fun i ↦ ?_
    by_cases hxi : 0 ≤ x i
    · have heq : (fun u : ℝ ↦ γ u i) = fun u : ℝ ↦ Real.exp (-u) * x i := by
        ext u
        simp [γ, leakyRelu_of_nonneg _ hxi]
      rw [heq]
      have hnonneg : 0 ≤ Real.exp (-s) * x i := mul_nonneg (Real.exp_pos (-s)).le hxi
      have hrel : (-reluVec d) (γ s) i = -(Real.exp (-s) * x i) := by
        simp only [Pi.neg_apply, PiLp.neg_apply, reluVec_apply, Real.relu_def]
        have hgs : γ s i = Real.exp (-s) * x i := by
          simp [γ, leakyRelu_of_nonneg _ hxi]
        rw [hgs, max_eq_right hnonneg]
      rw [hrel]
      have hd1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (Real.exp (-s) * (-1)) s :=
        (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
      have hd2 := hd1.mul_const (x i)
      have hval : Real.exp (-s) * (-1) * x i = -(Real.exp (-s) * x i) := by ring
      rwa [hval] at hd2
    · have hxneg : x i < 0 := lt_of_not_ge hxi
      have heq : (fun u : ℝ ↦ γ u i) = fun _ : ℝ ↦ x i := by
        ext u
        simp only [γ, PiLp.smul_apply, smul_eq_mul, vecLeakyRelu_apply,
          leakyRelu_of_neg _ hxneg]
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
      rw [heq]
      have hrel : (-reluVec d) (γ s) i = 0 := by
        simp only [Pi.neg_apply, PiLp.neg_apply, reluVec_apply, Real.relu_def]
        have hgs : γ s i = x i := congr_fun heq s
        rw [hgs, max_eq_left hxneg.le, neg_zero]
      rw [hrel]
      exact hasDerivAt_const s (x i)
  simpa [γ, hγ0] using (eq_flowMap_of_hasDerivAt hneg hγ t).symm

/-- Linear conjugation law $\phi^t_{A^{-1} \circ v \circ A} = A^{-1} \circ \phi^t_v \circ A$
(`root.tex`, Eq. (13)). -/
theorem flowMap_conj {d : ℕ} (A : Vec d ≃L[ℝ] Vec d) {v : Vec d → Vec d}
    (hv : IsGloballyLipschitz v)
    (hconj : IsGloballyLipschitz (fun x ↦ A.symm (v (A x)))) (t : ℝ) (x : Vec d) :
    flowMap (fun y ↦ A.symm (v (A y))) hconj t x = A.symm (flowMap v hv t (A x)) := by
  let γ : ℝ → Vec d := fun s ↦ A.symm (flowMap v hv s (A x))
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ : ∀ s : ℝ, HasDerivAt γ (A.symm (v (A (γ s)))) s := by
    intro s
    have hd : HasDerivAt γ (A.symm (v (flowMap v hv s (A x)))) s :=
      A.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        (hasDerivAt_flowMap v hv (A x) s)
    have hval : A.symm (v (flowMap v hv s (A x))) = A.symm (v (A (γ s))) := by
      simp [γ]
    rwa [hval] at hd
  simpa [γ, hγ0] using (eq_flowMap_of_hasDerivAt hconj hγ t).symm

/-- Translation law $\phi^t_{v(\cdot + b)} = (\cdot - b) \circ \phi^t_{v(\cdot)} \circ (\cdot + b)$
(`root.tex`, Eq. (14)). -/
theorem flowMap_translate {d : ℕ} (b : Vec d) {v : Vec d → Vec d}
    (hv : IsGloballyLipschitz v)
    (htrans : IsGloballyLipschitz (fun x ↦ v (x + b))) (t : ℝ) (x : Vec d) :
    flowMap (fun y ↦ v (y + b)) htrans t x = flowMap v hv t (x + b) - b := by
  let γ : ℝ → Vec d := fun s ↦ flowMap v hv s (x + b) - b
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ : ∀ s : ℝ, HasDerivAt γ (v (γ s + b)) s := by
    intro s
    have hd := (hasDerivAt_flowMap v hv (x + b) s).sub_const b
    convert hd using 1
    simp [γ]
  simpa [γ, hγ0] using (eq_flowMap_of_hasDerivAt htrans hγ t).symm

/-! ### Remark 1 and Lemma 1: Characterization of $\mathcal{H}(\mathcal{F}_0)$ -/

/-- Any matrix with a real logarithm $W = e^A$ defines a linear map in
$\mathcal{H}(\mathcal{F}_0)$ (`root.tex:312`). -/
theorem linear_mem_flowHypothesisSpace_linear_of_exp {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    (A : Matrix (Fin d) (Fin d) ℝ) (hW : NormedSpace.exp A = W) :
    affineVecMap W 0 ∈ flowHypothesisSpace (linearControlFamily d) := by
  have heq : flowMap (affineVecMap A 0) (isGloballyLipschitz_affineVecMap A 0) 1 =
      affineVecMap W 0 := by
    ext x i
    simp [flowMap_linear, hW, affineVecMap_apply, Matrix.mulVec, dotProduct]
  rw [← heq]
  exact flowMap_mem_flowHypothesisSpace (affineVecMap_mem_linearControlFamily A 0)
    (isGloballyLipschitz_affineVecMap A 0) zero_le_one

/-- Remark 1(1) (`root.tex:317`): conjugation of a real-logarithm matrix preserves membership in
$\mathcal{H}(\mathcal{F}_0)$. -/
theorem linear_conj_of_exp {d : ℕ} {P W₀ A₀ : Matrix (Fin d) (Fin d) ℝ}
    (hP : IsUnit P) (hW₀ : NormedSpace.exp A₀ = W₀) :
    affineVecMap (P * W₀ * P⁻¹) 0 ∈ flowHypothesisSpace (linearControlFamily d) := by
  refine linear_mem_flowHypothesisSpace_linear_of_exp (P * A₀ * P⁻¹) ?_
  rw [Matrix.exp_conj P A₀ hP, hW₀]

/-- Remark 1(2) (`root.tex:318`): every positive diagonal matrix belongs to
$\mathcal{H}(\mathcal{F}_0)$. -/
theorem posDiagonal_mem_flowHypothesisSpace_linear {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    affineVecMap (Matrix.diagonal lam) 0 ∈ flowHypothesisSpace (linearControlFamily d) := by
  refine linear_mem_flowHypothesisSpace_linear_of_exp
    (Matrix.diagonal (fun i ↦ Real.log (lam i))) ?_
  rw [Matrix.exp_diagonal]
  congr 1
  ext i
  rw [Pi.exp_def, ← Real.exp_eq_exp_ℝ]
  exact Real.exp_log (hlam i)

section SkewPairExp
open scoped Matrix.Norms.Operator

/-- Matrix exponential of the $\pi$-rotation generator in the $(i, j)$ plane negates coordinates
$i$ and $j$ while fixing all other coordinates (`root.tex:324-343`). -/
private lemma exp_pi_smul_skewPair {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    NormedSpace.exp (Real.pi •
        (Matrix.single i j (1 : ℝ) - Matrix.single j i 1)) =
      Matrix.diagonal (fun k ↦ if k = i ∨ k = j then (-1 : ℝ) else 1) := by
  let J : Matrix (Fin d) (Fin d) ℝ := Matrix.single i j 1 - Matrix.single j i 1
  let P : Matrix (Fin d) (Fin d) ℝ := Matrix.single i i 1 + Matrix.single j j 1
  have hJ_mul_P : J * P = J := by
    ext r c
    simp only [J, P, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply]
    by_cases hri : r = i
    · subst hri
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm, hij.symm])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
      simp [hij, hij.symm]
    · by_cases hrj : r = j
      · subst hrj
        rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm, hij])
          (fun h ↦ (h (Finset.mem_univ i)).elim)]
        by_cases hci : i = c
        · subst hci; simp [hij, hij.symm]
        · simp [hci, hij, hri]
      · rw [Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hri, Ne.symm hrj]]
        simp [Ne.symm hri, Ne.symm hrj]
  have hJ_mul_J : J * J = -P := by
    ext r c
    simp only [J, P, Matrix.mul_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.add_apply,
      Matrix.single_apply]
    by_cases hri : r = i
    · subst hri
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm, hij.symm])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
      simp [hij, hij.symm]
    · by_cases hrj : r = j
      · subst hrj
        rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm, hij])
          (fun h ↦ (h (Finset.mem_univ i)).elim)]
        by_cases hcr : r = c
        · subst hcr; simp [hij, hij.symm]
        · simp [hcr, hij, hri]
      · rw [Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hri, Ne.symm hrj]]
        simp [Ne.symm hri, Ne.symm hrj]
  let γ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ (1 - P) + Real.cos t • P + Real.sin t • J
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (J * γ t) t := by
    intro t
    have hd1 : HasDerivAt γ ((-Real.sin t) • P + (Real.cos t) • J) t :=
      (((Real.hasDerivAt_cos t).smul_const P).const_add (1 - P)).add
        ((Real.hasDerivAt_sin t).smul_const J)
    have hmat : (-Real.sin t) • P + (Real.cos t) • J = J * γ t := by
      symm
      calc J * ((1 - P) + Real.cos t • P + Real.sin t • J)
          = J * 1 - J * P + Real.cos t • (J * P) + Real.sin t • (J * J) := by
            simp only [mul_add, mul_sub, Matrix.mul_smul]
        _ = (-Real.sin t) • P + Real.cos t • J := by
            rw [mul_one, hJ_mul_P, hJ_mul_J, sub_self, zero_add, smul_neg, neg_smul, add_comm]
    rwa [hmat] at hd1
  let δ : ℝ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ NormedSpace.exp (t • (-J)) * γ t
  have hδ_deriv : ∀ t : ℝ, HasDerivAt δ 0 t := by
    intro t
    have hprod : HasDerivAt δ (NormedSpace.exp (t • (-J)) * (-J) * γ t +
        NormedSpace.exp (t • (-J)) * (J * γ t)) t :=
      (hasDerivAt_exp_smul_const (-J) t).mul (hγ_deriv t)
    have hzero : NormedSpace.exp (t • (-J)) * (-J) * γ t +
        NormedSpace.exp (t • (-J)) * (J * γ t) = 0 := by simp [mul_assoc]
    rwa [hzero] at hprod
  have hδ_const : δ Real.pi = δ 0 :=
    is_const_of_deriv_eq_zero (fun t ↦ (hδ_deriv t).differentiableAt)
      (fun t ↦ (hδ_deriv t).deriv) Real.pi 0
  have hδ0 : δ 0 = 1 := by simp [δ, γ, NormedSpace.exp_zero]
  have hexp_inv : NormedSpace.exp (Real.pi • J) * NormedSpace.exp (Real.pi • (-J)) = 1 := by
    rw [← Matrix.exp_add_of_commute (Real.pi • J) (Real.pi • (-J))
      (((Commute.refl J).neg_right.smul_left Real.pi).smul_right Real.pi),
      ← smul_add, add_neg_cancel, smul_zero, NormedSpace.exp_zero]
  have hmain : NormedSpace.exp (Real.pi • J) = γ Real.pi := by
    calc NormedSpace.exp (Real.pi • J)
        = NormedSpace.exp (Real.pi • J) * δ Real.pi := by rw [hδ_const, hδ0, mul_one]
      _ = (NormedSpace.exp (Real.pi • J) * NormedSpace.exp (Real.pi • (-J))) * γ Real.pi := by
          dsimp only [δ]; rw [mul_assoc]
      _ = γ Real.pi := by rw [hexp_inv, one_mul]
  rw [hmain]
  ext r c
  have hγpi : γ Real.pi r c = (1 : Matrix (Fin d) (Fin d) ℝ) r c - 2 * P r c := by
    simp only [γ, Real.cos_pi, Real.sin_pi, Matrix.add_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]; ring
  rw [hγpi]
  simp only [P, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, Matrix.diagonal_apply]
  by_cases hrc : r = c
  · subst hrc
    by_cases hri : r = i
    · subst hri; simp [hij.symm]; ring
    · by_cases hrj : r = j
      · subst hrj; simp [hij]; ring
      · simp [hri, hrj, Ne.symm hri, Ne.symm hrj]
  · have hni : ¬(i = r ∧ i = c) := fun ⟨h1, h2⟩ ↦ hrc (h1.symm.trans h2)
    have hnj : ¬(j = r ∧ j = c) := fun ⟨h1, h2⟩ ↦ hrc (h1.symm.trans h2)
    simp [hrc, hni, hnj]

end SkewPairExp

private lemma det_diagonal_neg_pair {d : ℕ} {i j : Fin d} (hij : i ≠ j) :
    (Matrix.diagonal (fun k : Fin d ↦ if k = i ∨ k = j then (-1 : ℝ) else 1)).det = 1 := by
  have h1 := congr_arg Matrix.det (exp_pi_smul_skewPair hij)
  rw [Matrix.det_exp] at h1
  have htr : Matrix.trace (Real.pi •
      (Matrix.single i j (1 : ℝ) - Matrix.single j i 1)) = 0 := by
    rw [Matrix.trace, Finset.sum_eq_zero]
    intro k _
    simp only [Matrix.diag_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply,
      smul_eq_mul]
    by_cases hik : i = k
    · subst hik
      simp [hij.symm]
    · simp [hik]
  rw [htr, NormedSpace.exp_zero] at h1
  exact h1.symm

/-- Remark 1(3) (`root.tex:319`): every $\pm 1$ diagonal matrix with positive determinant
belongs to $\mathcal{H}(\mathcal{F}_0)$. -/
theorem signDiagonal_mem_flowHypothesisSpace_linear {d : ℕ} {lam : Fin d → ℝ}
    (hlam : ∀ i, lam i = 1 ∨ lam i = -1) (hdet : 0 < (Matrix.diagonal lam).det) :
    affineVecMap (Matrix.diagonal lam) 0 ∈ flowHypothesisSpace (linearControlFamily d) := by
  suffices h : ∀ (n : ℕ) (μ : Fin d → ℝ),
      (Finset.univ.filter fun k ↦ μ k = -1).card = n →
      (∀ i, μ i = 1 ∨ μ i = -1) →
      0 < (Matrix.diagonal μ).det →
      affineVecMap (Matrix.diagonal μ) 0 ∈ flowHypothesisSpace (linearControlFamily d) from
    h _ lam rfl hlam hdet
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro μ hcard hμ hμdet
    rcases n with _ | _ | m
    · have hμ1 : μ = fun _ ↦ 1 := by
        ext k
        rcases hμ k with hk | hk
        · exact hk
        · exfalso
          have hkmem : k ∈ Finset.univ.filter (fun k ↦ μ k = -1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
          have hpos := Finset.card_pos.mpr ⟨k, hkmem⟩
          omega
      rw [hμ1, Matrix.diagonal_one, affineVecMap_one_zero]
      exact id_mem_flowHypothesisSpace _
    · exfalso
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
      have himem : i ∈ Finset.univ.filter (fun k ↦ μ k = -1) := by
        rw [hi]
        exact Finset.mem_singleton_self i
      have hi_eq : μ i = -1 := (Finset.mem_filter.mp himem).2
      have hother : ∀ k : Fin d, k ≠ i → μ k = 1 := by
        intro k hk
        rcases hμ k with hk1 | hkm1
        · exact hk1
        · exfalso
          have hkmem : k ∈ Finset.univ.filter (fun k ↦ μ k = -1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkm1⟩
          rw [hi, Finset.mem_singleton] at hkmem
          exact hk hkmem
      rw [Matrix.det_diagonal, Finset.prod_eq_single i (fun k _ hk ↦ hother k hk)
        (fun hni ↦ (hni (Finset.mem_univ i)).elim), hi_eq] at hμdet
      linarith
    · have hgt : 1 < (Finset.univ.filter fun k ↦ μ k = -1).card := by omega
      obtain ⟨i, hi_mem, j, hj_mem, hij⟩ := Finset.one_lt_card.mp hgt
      have hi : μ i = -1 := (Finset.mem_filter.mp hi_mem).2
      have hj : μ j = -1 := (Finset.mem_filter.mp hj_mem).2
      let s : Fin d → ℝ := fun k ↦ if k = i ∨ k = j then -1 else 1
      let μ' : Fin d → ℝ := fun k ↦ if k = i ∨ k = j then 1 else μ k
      have hfac : Matrix.diagonal μ = Matrix.diagonal s * Matrix.diagonal μ' := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        ext k
        by_cases hki : k = i
        · subst hki
          simp [s, μ', hi]
        · by_cases hkj : k = j
          · subst hkj
            simp [s, μ', hj]
          · simp [s, μ', hki, hkj]
      have hs_mem : affineVecMap (Matrix.diagonal s) 0 ∈
          flowHypothesisSpace (linearControlFamily d) :=
        linear_mem_flowHypothesisSpace_linear_of_exp _ (exp_pi_smul_skewPair hij)
      have hμ'_sign : ∀ k, μ' k = 1 ∨ μ' k = -1 := by
        intro k
        by_cases hk : k = i ∨ k = j
        · left; simp [μ', hk]
        · simpa [μ', hk] using hμ k
      have hs_det : (Matrix.diagonal s).det = 1 := det_diagonal_neg_pair hij
      have hμ'_det : 0 < (Matrix.diagonal μ').det := by
        have hdet_eq := congr_arg Matrix.det hfac
        rw [Matrix.det_mul, hs_det, one_mul] at hdet_eq
        linarith
      have hsub : (Finset.univ.filter fun k ↦ μ' k = -1) ⊂
          (Finset.univ.filter fun k ↦ μ k = -1) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun k hk ↦ ?_, fun heq_set ↦ ?_⟩
        · obtain ⟨_, hk'⟩ := Finset.mem_filter.mp hk
          have hnij : ¬(k = i ∨ k = j) := by
            intro hor
            simp only [μ', hor, ↓reduceIte] at hk'
            norm_num at hk'
          simp only [μ', hnij, ↓reduceIte] at hk'
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk'⟩
        · have himem' : i ∈ Finset.univ.filter (fun k ↦ μ' k = -1) := by
            rwa [heq_set]
          have hi' := (Finset.mem_filter.mp himem').2
          simp only [μ', true_or, ↓reduceIte] at hi'
          norm_num at hi'
      have hcard_lt : (Finset.univ.filter fun k ↦ μ' k = -1).card < m + 2 := by
        rw [← hcard]
        exact Finset.card_lt_card hsub
      rw [hfac, ← affineVecMap_comp_linear]
      exact comp_mem_flowHypothesisSpace hs_mem
        (ih _ hcard_lt μ' rfl hμ'_sign hμ'_det)

/-- Remark 1(4) (`root.tex:320`): every elementary transvection $I + \lambda E_{ij}$ ($i \neq j$)
belongs to $\mathcal{H}(\mathcal{F}_0)$. -/
theorem transvection_mem_flowHypothesisSpace_linear {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (lam : ℝ) :
    affineVecMap (Matrix.transvection i j lam) 0 ∈
      flowHypothesisSpace (linearControlFamily d) := by
  refine linear_mem_flowHypothesisSpace_linear_of_exp (Matrix.single i j lam) ?_
  have hnilp : (Matrix.single i j lam : Matrix (Fin d) (Fin d) ℝ) ^ 2 = 0 := by
    rw [sq]
    ext r c
    simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hkj : j = k
    · subst hkj
      simp [hij]
    · simp [hkj]
  have hpow : ∀ k : ℕ, 2 ≤ k → (Matrix.single i j lam : Matrix (Fin d) (Fin d) ℝ) ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hnilp, zero_mul]
  rw [NormedSpace.exp_eq_tsum_rat]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2)]
  · simp [Finset.sum_range_succ, Matrix.transvection]
  · intro k hk
    rw [Finset.mem_range, not_lt] at hk
    rw [hpow k hk, smul_zero]

/-- Lemma 1 (`root.tex:344-347`): every affine map $x \mapsto Wx + b$
with $\det(W) > 0$ belongs to $\mathcal{H}(\mathcal{F}_0)$. -/
theorem affine_mem_flowHypothesisSpace_linear {d : ℕ} {W : Matrix (Fin d) (Fin d) ℝ}
    (hW : 0 < W.det) (b : Vec d) :
    affineVecMap W b ∈ flowHypothesisSpace (linearControlFamily d) := by
  have hlin : affineVecMap W 0 ∈ flowHypothesisSpace (linearControlFamily d) := by
    refine Matrix.diagonal_transvection_induction
      (fun M ↦ affineVecMap M 0 ∈ flowHypothesisSpace (linearControlFamily d)) W
      (fun D hD ↦ ?_) (fun t ↦ ?_) (fun A B hA hB ↦ ?_)
    · have hDpos : 0 < (Matrix.diagonal D).det := hD.symm ▸ hW
      have hDne : ∀ i : Fin d, D i ≠ 0 := by
        intro i hi
        rw [Matrix.det_diagonal, Finset.prod_eq_zero (Finset.mem_univ i) hi] at hDpos
        exact lt_irrefl 0 hDpos
      let absD : Fin d → ℝ := fun i ↦ |D i|
      let sgnD : Fin d → ℝ := fun i ↦ if 0 ≤ D i then 1 else -1
      have hfac : Matrix.diagonal D = Matrix.diagonal absD * Matrix.diagonal sgnD := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        ext i
        by_cases hi : 0 ≤ D i
        · simp [absD, sgnD, hi, abs_of_nonneg hi]
        · push Not at hi
          simp [absD, sgnD, not_le.mpr hi, abs_of_neg hi]
      have hsgn_det : 0 < (Matrix.diagonal sgnD).det := by
        have hpos_prod : 0 < (Matrix.diagonal absD).det := by
          rw [Matrix.det_diagonal]
          exact Finset.prod_pos fun i _ ↦ abs_pos.mpr (hDne i)
        have hdet_eq := congr_arg Matrix.det hfac
        rw [Matrix.det_mul] at hdet_eq
        nlinarith
      rw [hfac, ← affineVecMap_comp_linear]
      exact comp_mem_flowHypothesisSpace
        (posDiagonal_mem_flowHypothesisSpace_linear fun i ↦ abs_pos.mpr (hDne i))
        (signDiagonal_mem_flowHypothesisSpace_linear
          (fun i ↦ by by_cases hi : 0 ≤ D i <;> simp [sgnD, hi]) hsgn_det)
    · rw [Matrix.TransvectionStruct.toMatrix_mk]
      exact transvection_mem_flowHypothesisSpace_linear t.hij t.c
    · rw [← affineVecMap_comp_linear]
      exact comp_mem_flowHypothesisSpace hA hB
  have hshift : flowMap (affineVecMap 0 b) (isGloballyLipschitz_affineVecMap 0 b) 1 ∘
      affineVecMap W 0 = affineVecMap W b := by
    ext x i
    simp [flowMap_const, affineVecMap_apply]
  rw [← hshift]
  exact comp_mem_flowHypothesisSpace
    (flowMap_mem_flowHypothesisSpace (affineVecMap_mem_linearControlFamily 0 b)
      (isGloballyLipschitz_affineVecMap 0 b) zero_le_one) hlin

/-- Converse of Lemma 1 (`root.tex:352-355`): every map in $\mathcal{H}(\mathcal{F}_0)$ is an
affine map $x \mapsto Wx + b$ with $\det(W) > 0$. -/
theorem det_pos_of_mem_flowHypothesisSpace_linear {d : ℕ} {h : Vec d → Vec d}
    (hh : h ∈ flowHypothesisSpace (linearControlFamily d)) :
    ∃ (W : Matrix (Fin d) (Fin d) ℝ) (b : Vec d), 0 < W.det ∧ h = affineVecMap W b := by
  rw [mem_flowHypothesisSpace_iff] at hh
  induction hh with
  | id =>
    refine ⟨1, 0, ?_, (affineVecMap_one_zero d).symm⟩
    simp
  | @step f g hfF hfLip τ _ _ ih =>
    obtain ⟨A, c, rfl⟩ := mem_linearControlFamily_iff.mp hfF
    obtain ⟨W₂, b₂, hW₂, hg_eq⟩ := ih
    have hstep_eq : flowMap (affineVecMap A c) hfLip τ =
        affineVecMap (NormedSpace.exp (τ • A))
          (flowMap (affineVecMap A c) hfLip τ 0) := by
      ext x
      rw [flowMap_congr_proof hfLip (isGloballyLipschitz_affineVecMap A c),
        flowMap_congr_proof hfLip (isGloballyLipschitz_affineVecMap A c) τ 0,
        flowMap_affine]
    rw [hstep_eq, hg_eq, affineVecMap_comp]
    refine ⟨NormedSpace.exp (τ • A) * W₂, _, ?_, rfl⟩
    rw [Matrix.det_mul, Matrix.det_exp, ← Real.exp_eq_exp_ℝ]
    exact mul_pos (Real.exp_pos _) hW₂

/-- Exact characterization $\mathcal{H}(\mathcal{F}_0) = \{x \mapsto Wx + b \mid \det(W) > 0\}$
(`root.tex:352-355`). -/
theorem mem_flowHypothesisSpace_linear_iff {d : ℕ} {h : Vec d → Vec d} :
    h ∈ flowHypothesisSpace (linearControlFamily d) ↔
      ∃ (W : Matrix (Fin d) (Fin d) ℝ) (b : Vec d), 0 < W.det ∧ h = affineVecMap W b :=
  ⟨det_pos_of_mem_flowHypothesisSpace_linear, fun ⟨_, _, hW, h_eq⟩ ↦
    h_eq ▸ affine_mem_flowHypothesisSpace_linear hW _⟩

/-- Remark 1(1) (`root.tex:317`) for any matrix $W_0$ in $\mathcal{H}(\mathcal{F}_0)$. -/
theorem linear_conj_mem_flowHypothesisSpace_linear {d : ℕ} {P W₀ : Matrix (Fin d) (Fin d) ℝ}
    (hP : IsUnit P) (hW₀ : affineVecMap W₀ 0 ∈ flowHypothesisSpace (linearControlFamily d)) :
    affineVecMap (P * W₀ * P⁻¹) 0 ∈ flowHypothesisSpace (linearControlFamily d) := by
  obtain ⟨W₁, b₁, hW₁, heq⟩ := det_pos_of_mem_flowHypothesisSpace_linear hW₀
  have hW_eq : W₀ = W₁ := by
    ext i j
    have hcol := congr_fun (congr_arg WithLp.ofLp (congr_fun heq (EuclideanSpace.single j 1))) i
    have hb1 : b₁ i = 0 := by
      have h0 := congr_fun (congr_arg WithLp.ofLp (congr_fun heq 0)) i
      simpa [affineVecMap_apply] using h0.symm
    simpa [affineVecMap_apply, PiLp.single_apply, hb1] using hcol
  rw [hW_eq]
  refine affine_mem_flowHypothesisSpace_linear ?_ 0
  rwa [Matrix.det_conj hP W₁]

/-! ### Lemma 2: Coordinatewise Leaky-ReLU Flow Maps in $\mathcal{H}(\mathcal{F}_1)$ -/

/-- Uniform positive-slope leaky-ReLU $\sigma_\alpha$ with $0 < \alpha \le 1$ belongs to
$\mathcal{H}(\mathcal{F}_1)$ (`root.tex:364`). -/
theorem vecLeakyRelu_const_mem_reluControlFamily (d : ℕ) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) :
    vecLeakyRelu (fun _ : Fin d ↦ α) ∈ flowHypothesisSpace (reluControlFamily d) := by
  let t : ℝ := -Real.log α
  have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos hα.le hα1)
  have heq : flowMap (affineVecMap (-1) 0) (isGloballyLipschitz_affineVecMap (-1) 0) t ∘
      flowMap (reluVec d) (isGloballyLipschitz_reluVec d) t =
      vecLeakyRelu (fun _ : Fin d ↦ α) := by
    ext x i
    have hexp_diag : NormedSpace.exp (t • (-1 : Matrix (Fin d) (Fin d) ℝ)) =
        Matrix.diagonal (fun _ ↦ Real.exp (-t)) := by
      have hsmul : t • (-1 : Matrix (Fin d) (Fin d) ℝ) = Matrix.diagonal (fun _ ↦ -t) := by
        ext r c
        simp only [Matrix.smul_apply, Matrix.neg_apply, Matrix.one_apply, Matrix.diagonal_apply,
          smul_eq_mul]
        by_cases hrc : r = c <;> simp [hrc]
      rw [hsmul, Matrix.exp_diagonal]
      congr 1
      ext r
      rw [Pi.exp_def, ← Real.exp_eq_exp_ℝ]
    simp only [Function.comp_apply, flowMap_linear, flowMap_reluVec, hexp_diag]
    have hlhs : ((EuclideanSpace.equiv (Fin d) ℝ).symm
        ((Matrix.diagonal fun _ : Fin d ↦ Real.exp (-t)).mulVec
          (WithLp.ofLp (Real.exp t • vecLeakyRelu (fun _ ↦ Real.exp (-t)) x)))) i =
        Real.exp (-t) * (Real.exp t * leakyRelu (Real.exp (-t)) (x i)) := by
      change ((Matrix.diagonal fun _ : Fin d ↦ Real.exp (-t)).mulVec
        (WithLp.ofLp (Real.exp t • vecLeakyRelu (fun _ ↦ Real.exp (-t)) x))) i = _
      rw [Matrix.mulVec_diagonal]
      simp
    rw [hlhs, vecLeakyRelu_apply]
    have h1 : Real.exp (-t) * (Real.exp t * leakyRelu (Real.exp (-t)) (x i)) =
        leakyRelu (Real.exp (-t)) (x i) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    rw [h1]
    have h2 : Real.exp (-t) = α := by
      simp only [t, neg_neg]
      exact Real.exp_log hα
    rw [h2]
  rw [← heq]
  exact comp_mem_flowHypothesisSpace
    (flowMap_mem_flowHypothesisSpace (affineVecMap_mem_reluControlFamily (-1) 0)
      (isGloballyLipschitz_affineVecMap (-1) 0) ht)
    (flowMap_mem_flowHypothesisSpace (reluVec_mem_reluControlFamily d)
      (isGloballyLipschitz_reluVec d) ht)

/-- Single-coordinate leaky-ReLU $\sigma_{\boldsymbol{\alpha}_i}$ changing only coordinate $i$
with slope $a$ and keeping all other coordinates $j \neq i$ unchanged (`root.tex:370`). -/
noncomputable def singleLeakyRelu {d : ℕ} (i : Fin d) (a : ℝ) : Vec d → Vec d :=
  vecLeakyRelu (Function.update (fun _ ↦ 1) i a)

@[simp]
theorem singleLeakyRelu_apply_self {d : ℕ} (i : Fin d) (a : ℝ) (x : Vec d) :
    singleLeakyRelu i a x i = leakyRelu a (x i) := by
  simp [singleLeakyRelu]

@[simp]
theorem singleLeakyRelu_apply_of_ne {d : ℕ} (i : Fin d) (a : ℝ) (x : Vec d) {j : Fin d}
    (hj : j ≠ i) :
    singleLeakyRelu i a x j = x j := by
  simp [singleLeakyRelu, Function.update_of_ne hj, leakyRelu_one]

theorem isGloballyLipschitz_singleLeakyRelu {d : ℕ} (i : Fin d) {a : ℝ} (ha : 0 ≤ a) :
    IsGloballyLipschitz (singleLeakyRelu i a) := by
  refine isGloballyLipschitz_vecLeakyRelu fun j ↦ ?_
  by_cases hj : j = i
  · subst hj; simpa using ha
  · simp [Function.update_of_ne hj]

private lemma composeList_singleLeakyRelu_nodup {d : ℕ} (α : Fin d → ℝ) :
    ∀ (l : List (Fin d)), l.Nodup → ∀ (x : Vec d) (j : Fin d),
      composeList (l.map fun i ↦ singleLeakyRelu i (α i)) x j =
        if j ∈ l then leakyRelu (α j) (x j) else x j
  | [], _, x, j => by simp
  | i :: tl, hnodup, x, j => by
    rw [List.nodup_cons] at hnodup
    simp only [List.map_cons, composeList_cons, List.mem_cons]
    by_cases hji : j = i
    · subst hji
      simp [singleLeakyRelu_apply_self,
        composeList_singleLeakyRelu_nodup α tl hnodup.2 x j, hnodup.1]
    · simp [hji, composeList_singleLeakyRelu_nodup α tl hnodup.2 x j]

private lemma vecLeakyRelu_eq_composeList_singleLeakyRelu {d : ℕ} (α : Fin d → ℝ) :
    vecLeakyRelu α = composeList ((List.finRange d).map fun i ↦ singleLeakyRelu i (α i)) := by
  ext x j
  rw [composeList_singleLeakyRelu_nodup α (List.finRange d) (List.nodup_finRange d) x j]
  simp

private lemma singleLeakyRelu_approx_of_lt_one {d : ℕ} (i : Fin d) {a : ℝ}
    (ha : 0 < a) (ha1 : a < 1) {K : Set (Vec d)} (hK : IsCompact K) :
    ∃ Φ ∈ flowHypothesisSpace (reluControlFamily d), ∀ x ∈ K, Φ x = singleLeakyRelu i a x := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Vec d)
  let C : ℝ := max R 0
  have hC : ∀ x ∈ K, ∀ j : Fin d, |x j| ≤ C := by
    intro x hx j
    have hxR : ‖x‖ ≤ R := by
      simpa [dist_eq_norm] using hR hx
    exact (abs_apply_le_supVecNorm x j).trans
      ((supVecNorm_le_norm x).trans (hxR.trans (le_max_left R 0)))
  let b : Vec d := WithLp.toLp 2 (fun j : Fin d ↦ if j = i then 0 else C + 1)
  let Φ : Vec d → Vec d :=
    affineVecMap 1 (-b) ∘ vecLeakyRelu (fun _ ↦ a) ∘ affineVecMap 1 b
  have hdet1 : (0 : ℝ) < (1 : Matrix (Fin d) (Fin d) ℝ).det := by simp
  have hΦ_mem : Φ ∈ flowHypothesisSpace (reluControlFamily d) := by
    refine comp_mem_flowHypothesisSpace
      (flowHypothesisSpace_mono (linearControlFamily_subset_reluControlFamily d)
        (affine_mem_flowHypothesisSpace_linear hdet1 (-b))) ?_
    refine comp_mem_flowHypothesisSpace
      (vecLeakyRelu_const_mem_reluControlFamily d ha ha1.le) ?_
    exact flowHypothesisSpace_mono (linearControlFamily_subset_reluControlFamily d)
      (affine_mem_flowHypothesisSpace_linear hdet1 b)
  refine ⟨Φ, hΦ_mem, fun x hx ↦ ?_⟩
  ext j
  have hshift1 : affineVecMap 1 b x j = x j + b j := by
    simp [affineVecMap_apply, Matrix.one_apply]
  have hshift2 : ∀ y : Vec d, affineVecMap 1 (-b) y j = y j - b j := by
    intro y
    simp [affineVecMap_apply, Matrix.one_apply, sub_eq_add_neg]
  simp only [Φ, Function.comp_apply, hshift2, vecLeakyRelu_apply, hshift1]
  by_cases hji : j = i
  · subst hji
    simp [b, singleLeakyRelu_apply_self]
  · have hpos : 0 ≤ x j + b j := by
      have habs : -C ≤ x j := (abs_le.mp (hC x hx j)).1
      simp only [b, hji, ↓reduceIte]
      linarith
    rw [leakyRelu_of_nonneg a hpos, add_sub_cancel_right, singleLeakyRelu_apply_of_ne i a x hji]

/-- Compact-domain realization of single-coordinate leaky-ReLU in $\mathcal{H}(\mathcal{F}_1)$
for $d \ge 2$ and $a > 0$ (`root.tex:374-443`). -/
theorem singleLeakyRelu_approx_reluControlFamily {d : ℕ} (hd : 2 ≤ d) (i : Fin d) {a : ℝ}
    (ha : 0 < a) {K : Set (Vec d)} (hK : IsCompact K) :
    ∃ Φ ∈ flowHypothesisSpace (reluControlFamily d), ∀ x ∈ K, Φ x = singleLeakyRelu i a x := by
  rcases lt_trichotomy a 1 with ha1 | rfl | ha1
  · exact singleLeakyRelu_approx_of_lt_one i ha ha1 hK
  · refine ⟨id, id_mem_flowHypothesisSpace _, fun x _ ↦ ?_⟩
    ext j
    by_cases hji : j = i
    · subst hji; simp [leakyRelu_one]
    · simp [hji]
  · let k : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ (by omega)⟩
    have hki : k ≠ i := by
      intro h
      have hval : (i.val + 1) % d = i.val := congr_arg Fin.val h
      have hi_lt : i.val < d := i.isLt
      rcases lt_or_eq_of_le (Nat.lt_iff_add_one_le.mp hi_lt) with hlt | heq
      · rw [Nat.mod_eq_of_lt hlt] at hval
        omega
      · rw [heq, Nat.mod_self] at hval
        omega
    let S : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.diagonal (fun j ↦ if j = i ∨ j = k then (-1 : ℝ) else 1)
    let D : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.diagonal (fun j ↦ if j = i then a else 1)
    have hS_det : 0 < S.det := by
      have hdet1 : S.det = 1 := det_diagonal_neg_pair hki.symm
      linarith
    have hD_det : 0 < D.det := by
      rw [Matrix.det_diagonal,
        Finset.prod_eq_single i (fun j _ hj ↦ by simp [hj]) (fun h ↦ (h (Finset.mem_univ i)).elim)]
      simpa using ha
    have hβ : 0 < 1 / a := one_div_pos.mpr ha
    have hβ1 : 1 / a < 1 := (div_lt_one ha).mpr ha1
    let K' : Set (Vec d) := (affineVecMap S 0) '' K
    have hK' : IsCompact K' :=
      hK.image (isGloballyLipschitz_affineVecMap S 0).continuous
    obtain ⟨Ψ, hΨ_mem, hΨ⟩ := singleLeakyRelu_approx_of_lt_one i hβ hβ1 hK'
    let Φ : Vec d → Vec d :=
      affineVecMap D 0 ∘ affineVecMap S 0 ∘ Ψ ∘ affineVecMap S 0
    have hΦ_mem : Φ ∈ flowHypothesisSpace (reluControlFamily d) := by
      refine comp_mem_flowHypothesisSpace
        (flowHypothesisSpace_mono (linearControlFamily_subset_reluControlFamily d)
          (affine_mem_flowHypothesisSpace_linear hD_det 0)) ?_
      refine comp_mem_flowHypothesisSpace
        (flowHypothesisSpace_mono (linearControlFamily_subset_reluControlFamily d)
          (affine_mem_flowHypothesisSpace_linear hS_det 0)) ?_
      refine comp_mem_flowHypothesisSpace hΨ_mem ?_
      exact flowHypothesisSpace_mono (linearControlFamily_subset_reluControlFamily d)
        (affine_mem_flowHypothesisSpace_linear hS_det 0)
    refine ⟨Φ, hΦ_mem, fun x hx ↦ ?_⟩
    have hΨx : Ψ (affineVecMap S 0 x) = singleLeakyRelu i (1 / a) (affineVecMap S 0 x) :=
      hΨ _ (mem_image_of_mem _ hx)
    ext j
    simp only [Φ, Function.comp_apply, hΨx]
    have hS_app : ∀ y : Vec d, ∀ r : Fin d,
        affineVecMap S 0 y r = (if r = i ∨ r = k then (-1 : ℝ) else 1) * y r := by
      intro y r
      simp [S, affineVecMap_apply, Matrix.diagonal_apply]
    have hD_app : ∀ y : Vec d, ∀ r : Fin d,
        affineVecMap D 0 y r = (if r = i then a else 1) * y r := by
      intro y r
      simp [D, affineVecMap_apply, Matrix.diagonal_apply]
    rw [hD_app, hS_app]
    by_cases hji : j = i
    · subst hji
      rw [singleLeakyRelu_apply_self, singleLeakyRelu_apply_self, hS_app]
      simp only [true_or, ↓reduceIte]
      have hneg := leakyRelu_neg_identity ha.ne' (-x j)
      rw [neg_neg] at hneg
      have harg : (-1 : ℝ) * x j = -x j := by ring
      rw [harg, hneg]
      ring
    · rw [singleLeakyRelu_apply_of_ne i (1 / a) _ hji, singleLeakyRelu_apply_of_ne i a x hji,
        hS_app]
      by_cases hjk : j = k
      · subst hjk
        simp only [hji, ↓reduceIte, or_true]
        ring
      · simp [hji, hjk]

/-- Lemma 2 (`root.tex:365-368`): for $d \ge 2$ and any positive slope
vector $\boldsymbol{\alpha} \in (0, \infty)^d$, on any compact set
$\mathcal{K} \subset \mathbb{R}^d$ there exists $\Phi \in \mathcal{H}(\mathcal{F}_1)$ agreeing with
$\sigma_{\boldsymbol{\alpha}}$ on $\mathcal{K}$. -/
theorem vecLeakyRelu_approx_reluControlFamily {d : ℕ} (hd : 2 ≤ d) (α : Fin d → ℝ)
    (hα : ∀ i, 0 < α i) {K : Set (Vec d)} (hK : IsCompact K) :
    ∃ Φ ∈ flowHypothesisSpace (reluControlFamily d), ∀ x ∈ K, Φ x = vecLeakyRelu α x := by
  rw [vecLeakyRelu_eq_composeList_singleLeakyRelu]
  suffices h : ∀ (l : List (Fin d)) (M : Set (Vec d)), IsCompact M →
      ∃ Φ ∈ flowHypothesisSpace (reluControlFamily d),
        ∀ x ∈ M, Φ x = composeList (l.map fun i ↦ singleLeakyRelu i (α i)) x from
    h (List.finRange d) K hK
  intro l
  induction l with
  | nil =>
    intro M _
    exact ⟨id, id_mem_flowHypothesisSpace _, fun x _ ↦ by simp⟩
  | cons i tl ih =>
    intro M hM
    have hcont : Continuous (composeList (tl.map fun r ↦ singleLeakyRelu r (α r))) := by
      clear ih M hM
      induction tl with
      | nil =>
        have heq : composeList ([] : List (Vec d → Vec d)) = id := by ext y; simp
        simp only [List.map_nil, heq]
        exact continuous_id
      | cons r rs ihrs =>
        have heq : composeList (singleLeakyRelu r (α r) ::
            List.map (fun r ↦ singleLeakyRelu r (α r)) rs) =
            singleLeakyRelu r (α r) ∘
              composeList (rs.map fun r ↦ singleLeakyRelu r (α r)) := by
          ext y; simp
        simp only [List.map_cons, heq]
        exact (isGloballyLipschitz_singleLeakyRelu r (hα r).le).continuous.comp ihrs
    obtain ⟨Φ₂, hΦ₂_mem, hΦ₂⟩ := ih M hM
    obtain ⟨Φ₁, hΦ₁_mem, hΦ₁⟩ :=
      singleLeakyRelu_approx_reluControlFamily hd i (hα i) (hM.image hcont)
    refine ⟨Φ₁ ∘ Φ₂, comp_mem_flowHypothesisSpace hΦ₁_mem hΦ₂_mem, fun x hx ↦ ?_⟩
    simp only [List.map_cons, composeList_cons, Function.comp_apply, hΦ₂ x hx]
    exact hΦ₁ _ (mem_image_of_mem _ hx)

/-! ### Lemma 3: Invertible Two-Piecewise Linear Maps in $\mathcal{H}(\mathcal{F}_1)$ -/

/-- Two-piecewise linear map $T^{(j)}(x) = x + a \sigma_\alpha(\langle w, x \rangle + \beta) e_j$
(`root.tex`, Eq. (17)). -/
noncomputable def twoPiecewiseLinear {d : ℕ} (j : Fin d) (w : Vec d) (a β α : ℝ)
    (x : Vec d) : Vec d :=
  WithLp.toLp 2 (fun i : Fin d ↦
    if i = j then x j + a * leakyRelu α (inner ℝ w x + β) else x i)

@[simp]
theorem twoPiecewiseLinear_apply_self {d : ℕ} (j : Fin d) (w : Vec d) (a β α : ℝ) (x : Vec d) :
    twoPiecewiseLinear j w a β α x j = x j + a * leakyRelu α (inner ℝ w x + β) := by
  simp [twoPiecewiseLinear]

@[simp]
theorem twoPiecewiseLinear_apply_of_ne {d : ℕ} (j : Fin d) (w : Vec d) (a β α : ℝ) (x : Vec d)
    {i : Fin d} (hi : i ≠ j) :
    twoPiecewiseLinear j w a β α x i = x i := by
  simp [twoPiecewiseLinear, hi]

theorem continuous_twoPiecewiseLinear {d : ℕ} (j : Fin d) (w : Vec d) (a β α : ℝ)
    (hα : 0 ≤ α) :
    Continuous (twoPiecewiseLinear j w a β α) := by
  have hpi : Continuous (fun x : Vec d ↦ fun i : Fin d ↦
      if i = j then x j + a * leakyRelu α (inner ℝ w x + β) else x i) := by
    refine continuous_pi fun i ↦ ?_
    by_cases hi : i = j
    · subst hi
      simp only [↓reduceIte]
      have hcoord : Continuous fun x : Vec d ↦ x i :=
        PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
      have hlin : Continuous fun x : Vec d ↦ inner ℝ w x + β :=
        (continuous_const.inner continuous_id).add continuous_const
      exact hcoord.add (continuous_const.mul ((lipschitzWith_leakyRelu hα).continuous.comp hlin))
    · simp only [hi, ↓reduceIte]
      exact PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i
  exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp hpi

private lemma one_add_mul_pos_of_max_mul_abs_lt_one {α c : ℝ} (hα : 0 < α)
    (hc : max 1 α * |c| < 1) :
    0 < 1 + c ∧ 0 < 1 + α * c := by
  have h1 : |c| < 1 := by
    have hle : 1 * |c| ≤ max 1 α * |c| :=
      mul_le_mul_of_nonneg_right (le_max_left 1 α) (abs_nonneg c)
    linarith
  have h2 : α * |c| < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right 1 α) (abs_nonneg c)) hc
  have h2' : |α * c| < 1 := by
    rwa [abs_mul, abs_of_pos hα]
  exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h2').1]⟩

private lemma scalar_leakyRelu_combine {a α s : ℝ} (hα : 0 < α)
    (hc : max 1 α * |a * s| < 1) :
    ∃ lam gam : ℝ, 0 < lam ∧ 0 < gam ∧
      ∀ t : ℝ, t + a * leakyRelu α (s * t) = lam * leakyRelu gam t := by
  obtain ⟨hpos1, hpos2⟩ := one_add_mul_pos_of_max_mul_abs_lt_one hα hc
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine ⟨1 + α * (a * s), (1 + a * s) / (1 + α * (a * s)),
      by linarith, div_pos hpos1 (by linarith), fun t ↦ ?_⟩
    by_cases ht : 0 ≤ t
    · have hst : s * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hs.le ht
      rcases lt_or_eq_of_le hst with hlt | heq
      · rw [leakyRelu_of_neg α hlt, leakyRelu_of_nonneg _ ht]
        ring
      · have ht0 : t = 0 := (mul_eq_zero.mp heq).resolve_left hs.ne
        subst ht0
        simp
    · push Not at ht
      have hst : 0 < s * t := mul_pos_of_neg_of_neg hs ht
      rw [leakyRelu_of_nonneg α hst.le, leakyRelu_of_neg _ ht]
      have hne : 1 + α * (a * s) ≠ 0 := by linarith
      have hcancel : (1 + α * (a * s)) * ((1 + a * s) / (1 + α * (a * s)) * t) =
          (1 + a * s) * t := by
        rw [← mul_assoc, mul_div_cancel₀ _ hne]
      rw [hcancel]
      ring
  · refine ⟨1, 1, zero_lt_one, zero_lt_one, fun t ↦ ?_⟩
    simp [leakyRelu_one]
  · refine ⟨1 + a * s, (1 + α * (a * s)) / (1 + a * s),
      hpos1, div_pos (by linarith) hpos1, fun t ↦ ?_⟩
    by_cases ht : 0 ≤ t
    · rw [leakyRelu_of_nonneg α (mul_nonneg hs.le ht), leakyRelu_of_nonneg _ ht]
      ring
    · push Not at ht
      rw [leakyRelu_of_neg α (mul_neg_of_pos_of_neg hs ht), leakyRelu_of_neg _ ht]
      have hne : 1 + a * s ≠ 0 := hpos1.ne'
      have hcancel : (1 + a * s) * ((1 + α * (a * s)) / (1 + a * s) * t) =
          (1 + α * (a * s)) * t := by
        rw [← mul_assoc, mul_div_cancel₀ _ hne]
      rw [hcancel]
      ring

private lemma twoPiecewiseLinear_zero_bias_of_off_diag_zero {d : ℕ} (hd : 2 ≤ d)
    (j : Fin d) (w : Vec d) (a α : ℝ) (hα : 0 < α) (hc : max 1 α * |a * w j| < 1)
    (hoff : ∀ i : Fin d, i ≠ j → w i = 0) {K : Set (Vec d)} (hK : IsCompact K) :
    ∃ Φ ∈ flowHypothesisSpace (reluControlFamily d),
      ∀ x ∈ K, Φ x = twoPiecewiseLinear j w a 0 α x := by
  obtain ⟨lam, gam, hlam, hgam, hcomb⟩ := scalar_leakyRelu_combine hα hc
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Function.update (fun _ ↦ 1) j lam)
  have hD_det : 0 < D.det := by
    rw [Matrix.det_diagonal,
      Finset.prod_eq_single j (fun i _ hi ↦ by simp [Function.update_of_ne hi])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
    simpa using hlam
  obtain ⟨Ψ, hΨ_mem, hΨ⟩ := singleLeakyRelu_approx_reluControlFamily hd j hgam hK
  refine ⟨affineVecMap D 0 ∘ Ψ,
    comp_mem_flowHypothesisSpace
      (flowHypothesisSpace_mono (linearControlFamily_subset_reluControlFamily d)
        (affine_mem_flowHypothesisSpace_linear hD_det 0)) hΨ_mem,
    fun x hx ↦ ?_⟩
  rw [Function.comp_apply, hΨ x hx]
  have hinner : inner ℝ w x + 0 = w j * x j := by
    rw [add_zero, PiLp.inner_apply,
      Finset.sum_eq_single j (fun i _ hi ↦ by simp [hoff i hi])
        (fun h ↦ (h (Finset.mem_univ j)).elim)]
    simp [mul_comm]
  ext i
  by_cases hij : i = j
  · subst hij
    rw [twoPiecewiseLinear_apply_self, hinner, hcomb (x i)]
    simp [D, affineVecMap_apply, Matrix.diagonal_apply]
  · simp [D, affineVecMap_apply, Matrix.diagonal_apply, Function.update_of_ne hij,
      singleLeakyRelu_apply_of_ne j gam x hij, twoPiecewiseLinear_apply_of_ne j w a 0 α x hij]

private lemma det_updateRow_one {d : ℕ} (k : Fin d) (r : Fin d → ℝ) :
    ((1 : Matrix (Fin d) (Fin d) ℝ).updateRow k r).det = r k := by
  have hrow : r = ∑ i : Fin d, r i • (1 : Matrix (Fin d) (Fin d) ℝ) i := by
    ext c; simp [Matrix.one_apply, eq_comm]
  rw [congr_arg ((1 : Matrix (Fin d) (Fin d) ℝ).updateRow k) hrow, Matrix.det_updateRow_sum]
  simp

private lemma twoPiecewiseLinear_zero_bias_of_pos_off_diag {d : ℕ} (hd : 2 ≤ d)
    {j k : Fin d} (hkj : k ≠ j) (w : Vec d) (a α : ℝ) (hα : 0 < α)
    (hwk : 0 < w k) (hc : max 1 α * |a * w j| < 1)
    {K : Set (Vec d)} (hK : IsCompact K) :
    ∃ Φ ∈ flowHypothesisSpace (reluControlFamily d),
      ∀ x ∈ K, Φ x = twoPiecewiseLinear j w a 0 α x := by
  obtain ⟨hpos1, hpos2⟩ := one_add_mul_pos_of_max_mul_abs_lt_one hα hc
  let lam : ℝ := 1 + a * w j
  let gam : ℝ := (1 + α * (a * w j)) / lam
  have hlam : 0 < lam := hpos1
  have hgam : 0 < gam := div_pos hpos2 hpos1
  let M₀ : Matrix (Fin d) (Fin d) ℝ := (1 : Matrix (Fin d) (Fin d) ℝ).updateRow k (WithLp.ofLp w)
  have hM₀_det : 0 < M₀.det := by simpa [M₀, det_updateRow_one] using hwk
  let T₂ : Matrix (Fin d) (Fin d) ℝ := Matrix.transvection j k a
  have hT₂_det : 0 < T₂.det := by
    rw [show T₂ = (Matrix.TransvectionStruct.mk j k hkj.symm a).toMatrix from
      (Matrix.TransvectionStruct.toMatrix_mk j k hkj.symm a).symm, Matrix.TransvectionStruct.det]
    exact zero_lt_one
  let D₄ : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal (Function.update (fun _ ↦ 1) k lam)
  have hD₄_det : 0 < D₄.det := by
    rw [Matrix.det_diagonal, Finset.prod_eq_single k
      (fun i _ hi ↦ by simp [Function.update_of_ne hi]) (fun h ↦ (h (Finset.mem_univ k)).elim)]
    simpa using hlam
  let r₅ : Fin d → ℝ := fun i ↦ if i = k then (w k)⁻¹ else -(w i) / (w k)
  let M₅ : Matrix (Fin d) (Fin d) ℝ := (1 : Matrix (Fin d) (Fin d) ℝ).updateRow k r₅
  have hM₅_det : 0 < M₅.det := by simpa [M₅, det_updateRow_one, r₅] using inv_pos.mpr hwk
  let F₀ : Vec d → Vec d := affineVecMap M₀ 0
  let F₁ : Vec d → Vec d := singleLeakyRelu k α
  let F₂ : Vec d → Vec d := affineVecMap T₂ 0
  let F₃ : Vec d → Vec d := singleLeakyRelu k (1 / α)
  let F₄_act : Vec d → Vec d := singleLeakyRelu k gam
  let F₄_lin : Vec d → Vec d := affineVecMap D₄ 0
  let F₅ : Vec d → Vec d := affineVecMap M₅ 0
  have hF₀_cont : Continuous F₀ := (isGloballyLipschitz_affineVecMap M₀ 0).continuous
  have hF₁_cont : Continuous F₁ := (isGloballyLipschitz_singleLeakyRelu k hα.le).continuous
  have hF₂_cont : Continuous F₂ := (isGloballyLipschitz_affineVecMap T₂ 0).continuous
  have hF₃_cont : Continuous F₃ :=
    (isGloballyLipschitz_singleLeakyRelu k (one_div_pos.mpr hα).le).continuous
  obtain ⟨Φ₁, hΦ₁_mem, hΦ₁⟩ := singleLeakyRelu_approx_reluControlFamily hd k hα (hK.image hF₀_cont)
  obtain ⟨Φ₃, hΦ₃_mem, hΦ₃⟩ := singleLeakyRelu_approx_reluControlFamily hd k (one_div_pos.mpr hα)
    (hK.image (hF₂_cont.comp (hF₁_cont.comp hF₀_cont)))
  obtain ⟨Φ₄, hΦ₄_mem, hΦ₄⟩ := singleLeakyRelu_approx_reluControlFamily hd k hgam
    (hK.image (hF₃_cont.comp (hF₂_cont.comp (hF₁_cont.comp hF₀_cont))))
  let Φ : Vec d → Vec d := F₅ ∘ F₄_lin ∘ Φ₄ ∘ Φ₃ ∘ F₂ ∘ Φ₁ ∘ F₀
  have hlin_mem : ∀ {M : Matrix (Fin d) (Fin d) ℝ}, 0 < M.det →
      affineVecMap M 0 ∈ flowHypothesisSpace (reluControlFamily d) :=
    fun hM ↦ flowHypothesisSpace_mono (linearControlFamily_subset_reluControlFamily d)
      (affine_mem_flowHypothesisSpace_linear hM 0)
  have hΦ_mem : Φ ∈ flowHypothesisSpace (reluControlFamily d) :=
    comp_mem_flowHypothesisSpace (hlin_mem hM₅_det)
      (comp_mem_flowHypothesisSpace (hlin_mem hD₄_det)
        (comp_mem_flowHypothesisSpace hΦ₄_mem
          (comp_mem_flowHypothesisSpace hΦ₃_mem
            (comp_mem_flowHypothesisSpace (hlin_mem hT₂_det)
              (comp_mem_flowHypothesisSpace hΦ₁_mem (hlin_mem hM₀_det))))))
  refine ⟨Φ, hΦ_mem, fun x hx ↦ ?_⟩
  have hstep1 : Φ₁ (F₀ x) = F₁ (F₀ x) := hΦ₁ _ (mem_image_of_mem _ hx)
  have hstep3 : Φ₃ (F₂ (F₁ (F₀ x))) = F₃ (F₂ (F₁ (F₀ x))) :=
    hΦ₃ _ (mem_image_of_mem (F₂ ∘ F₁ ∘ F₀) hx)
  have hstep4 : Φ₄ (F₃ (F₂ (F₁ (F₀ x)))) = F₄_act (F₃ (F₂ (F₁ (F₀ x)))) :=
    hΦ₄ _ (mem_image_of_mem (F₃ ∘ F₂ ∘ F₁ ∘ F₀) hx)
  have hΦ_eq : Φ x = F₅ (F₄_lin (F₄_act (F₃ (F₂ (F₁ (F₀ x)))))) := by
    simp only [Φ, Function.comp_apply, hstep1, hstep3, hstep4]
  rw [hΦ_eq]
  set ν : ℝ := inner ℝ w x
  have hν_sum : ν = ∑ i : Fin d, w i * x i := by simp [ν, PiLp.inner_apply, mul_comm]
  have hy₀_k : F₀ x k = ν := by simp [F₀, M₀, affineVecMap_apply, Matrix.updateRow_self, hν_sum]
  have hy₀_ne : ∀ r : Fin d, r ≠ k → F₀ x r = x r := fun r hr ↦ by
    simp [F₀, M₀, affineVecMap_apply, Matrix.updateRow_ne hr, Matrix.one_apply]
  have hy₁_k : F₁ (F₀ x) k = leakyRelu α ν := by simp [F₁, hy₀_k]
  have hy₁_ne : ∀ r : Fin d, r ≠ k → F₁ (F₀ x) r = x r := fun r hr ↦ by simp [F₁, hy₀_ne r hr, hr]
  have hy₂_j : F₂ (F₁ (F₀ x)) j = x j + a * leakyRelu α ν := by
    simp only [F₂, T₂, Matrix.transvection, affineVecMap_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, PiLp.zero_apply, add_zero]
    rw [Finset.sum_eq_add j k hkj.symm (fun r _ ⟨hrj, hrk⟩ ↦ by simp [hrj.symm, hrk.symm])
      (fun h ↦ (h (Finset.mem_univ j)).elim) (fun h ↦ (h (Finset.mem_univ k)).elim)]
    simp [hkj, hkj.symm, hy₁_ne j hkj.symm, hy₁_k]
  have hy₂_ne_j : ∀ r : Fin d, r ≠ j → F₂ (F₁ (F₀ x)) r = F₁ (F₀ x) r := by
    intro r hr
    simp only [F₂, T₂, Matrix.transvection, affineVecMap_apply, Matrix.add_apply,
      Matrix.one_apply, Matrix.single_apply, PiLp.zero_apply, add_zero, hr.symm, false_and,
      ↓reduceIte]
    simp
  have hcancel_α : leakyRelu (1 / α) (leakyRelu α ν) = ν := by
    by_cases hν : 0 ≤ ν
    · rw [leakyRelu_of_nonneg α hν, leakyRelu_of_nonneg (1 / α) hν]
    · push Not at hν
      rw [leakyRelu_of_neg α hν, leakyRelu_of_neg (1 / α) (mul_neg_of_pos_of_neg hα hν)]
      field_simp [hα.ne']
  have hy₃_k : F₃ (F₂ (F₁ (F₀ x))) k = ν := by
    rw [show F₃ (F₂ (F₁ (F₀ x))) k = leakyRelu (1 / α) (F₂ (F₁ (F₀ x)) k) from
      singleLeakyRelu_apply_self k (1 / α) _, hy₂_ne_j k hkj, hy₁_k, hcancel_α]
  have hy₃_ne : ∀ r : Fin d, r ≠ k → F₃ (F₂ (F₁ (F₀ x))) r = F₂ (F₁ (F₀ x)) r := fun r hr ↦ by
    simp [F₃, hr]
  have hy₄_k : F₄_lin (F₄_act (F₃ (F₂ (F₁ (F₀ x))))) k = ν + w j * a * leakyRelu α ν := by
    have hlin_k : F₄_lin (F₄_act (F₃ (F₂ (F₁ (F₀ x))))) k =
        lam * F₄_act (F₃ (F₂ (F₁ (F₀ x)))) k := by
      simp [F₄_lin, D₄, affineVecMap_apply, Matrix.diagonal_apply]
    have hact_k : F₄_act (F₃ (F₂ (F₁ (F₀ x)))) k = leakyRelu gam ν := by
      rw [show F₄_act (F₃ (F₂ (F₁ (F₀ x)))) k = leakyRelu gam (F₃ (F₂ (F₁ (F₀ x))) k) from
        singleLeakyRelu_apply_self k gam _, hy₃_k]
    rw [hlin_k, hact_k]
    by_cases hν : 0 ≤ ν
    · rw [leakyRelu_of_nonneg gam hν, leakyRelu_of_nonneg α hν]; dsimp only [lam]; ring
    · push Not at hν
      rw [leakyRelu_of_neg gam hν, leakyRelu_of_neg α hν]; dsimp only [gam]
      rw [← mul_assoc, mul_div_cancel₀ _ hlam.ne']; ring
  have hy₄_ne : ∀ r : Fin d, r ≠ k →
      F₄_lin (F₄_act (F₃ (F₂ (F₁ (F₀ x))))) r = F₂ (F₁ (F₀ x)) r := fun r hr ↦ by
    simp [F₄_lin, D₄, affineVecMap_apply, Matrix.diagonal_apply, Function.update_of_ne hr,
      F₄_act, singleLeakyRelu_apply_of_ne k gam _ hr, hy₃_ne r hr]
  ext r
  by_cases hrk : r = k
  · subst hrk
    set y₄ := F₄_lin (F₄_act (F₃ (F₂ (F₁ (F₀ x)))))
    have hy₅_k : F₅ y₄ r = ∑ i : Fin d, r₅ i * y₄ i := by
      simp [F₅, M₅, affineVecMap_apply, Matrix.updateRow_self]
    rw [hy₅_k, twoPiecewiseLinear_apply_of_ne j w a 0 α x hkj, ← Finset.add_sum_erase _ _
      (Finset.mem_univ r)]
    have hterm_r : r₅ r * y₄ r = (w r)⁻¹ * (ν + w j * a * leakyRelu α ν) := by simp [r₅, y₄, hy₄_k]
    have hsum_erase : ∑ i ∈ Finset.univ.erase r, r₅ i * y₄ i =
        -(w r)⁻¹ * ∑ i ∈ Finset.univ.erase r, w i * y₄ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp only [r₅, (Finset.mem_erase.mp hi).1, ↓reduceIte]; ring
    have hj_mem_erase : j ∈ Finset.univ.erase r :=
      Finset.mem_erase.mpr ⟨hkj.symm, Finset.mem_univ j⟩
    have hwy₄ : ∑ i ∈ Finset.univ.erase r, w i * y₄ i =
        (ν - w r * x r) + w j * a * leakyRelu α ν := by
      rw [← Finset.add_sum_erase _ _ hj_mem_erase]
      have hterm_j : w j * y₄ j = w j * x j + w j * a * leakyRelu α ν := by
        rw [hy₄_ne j hkj.symm, hy₂_j]; ring
      have hrest : ∑ i ∈ (Finset.univ.erase r).erase j, w i * y₄ i =
          ∑ i ∈ (Finset.univ.erase r).erase j, w i * x i := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hij : i ≠ j := (Finset.mem_erase.mp hi).1
        have hir : i ≠ r := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [hy₄_ne i hir, hy₂_ne_j i hij, hy₁_ne i hir]
      rw [hterm_j, hrest]
      have hsplit : ν = w r * x r + (w j * x j +
          ∑ i ∈ (Finset.univ.erase r).erase j, w i * x i) := by
        rw [hν_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
          ← Finset.add_sum_erase _ _ hj_mem_erase]
      linarith
    rw [hterm_r, hsum_erase, hwy₄]
    have hwr_ne : w r ≠ 0 := hwk.ne'
    field_simp [hwr_ne]; ring
  · have hy₅_ne : F₅ (F₄_lin (F₄_act (F₃ (F₂ (F₁ (F₀ x)))))) r =
        F₄_lin (F₄_act (F₃ (F₂ (F₁ (F₀ x))))) r := by
      simp [F₅, M₅, affineVecMap_apply, Matrix.updateRow_ne hrk, Matrix.one_apply]
    rw [hy₅_ne, hy₄_ne r hrk]
    by_cases hrj : r = j
    · subst hrj; simp [hy₂_j, ν]
    · simp [hy₂_ne_j r hrj, hy₁_ne r hrk, twoPiecewiseLinear_apply_of_ne j w a 0 α x hrj]

/-- Repaired Lemma 3 (`root.tex:459-462`): for $d \ge 2$, $\alpha > 0$,
and $\max(1, \alpha)|a w_j| < 1$, on any compact domain $\mathcal{K} \subset \mathbb{R}^d$ there
exists $\Phi \in \mathcal{H}(\mathcal{F}_1)$ agreeing with $T^{(j)}$ on $\mathcal{K}$. -/
theorem twoPiecewiseLinear_approx_reluControlFamily {d : ℕ} (hd : 2 ≤ d) (j : Fin d)
    (w : Vec d) (a β α : ℝ) (hα : 0 < α) (hc : max 1 α * |a * w j| < 1)
    {K : Set (Vec d)} (hK : IsCompact K) :
    ∃ Φ ∈ flowHypothesisSpace (reluControlFamily d),
      ∀ x ∈ K, Φ x = twoPiecewiseLinear j w a β α x := by
  by_cases hw : w = 0
  · subst hw
    let b₀ : Vec d := EuclideanSpace.single j (a * leakyRelu α β)
    have hdet1 : (0 : ℝ) < (1 : Matrix (Fin d) (Fin d) ℝ).det := by simp
    refine ⟨affineVecMap 1 b₀,
      flowHypothesisSpace_mono (linearControlFamily_subset_reluControlFamily d)
        (affine_mem_flowHypothesisSpace_linear hdet1 b₀),
      fun x _ ↦ ?_⟩
    ext i
    by_cases hij : i = j
    · subst hij
      simp [b₀, affineVecMap_apply, Matrix.one_apply]
    · simp [b₀, affineVecMap_apply, Matrix.one_apply, hij]
  · have hwnorm : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    let b : Vec d := (β / ‖w‖ ^ 2) • w
    have hwb : inner ℝ w b = β := by
      simp only [b, inner_smul_right, real_inner_self_eq_norm_sq]
      exact div_mul_cancel₀ β hwnorm
    have hconj_eq : ∀ x : Vec d,
        twoPiecewiseLinear j w a β α x =
          (affineVecMap 1 (-b) ∘ twoPiecewiseLinear j w a 0 α ∘ affineVecMap 1 b) x := by
      intro x
      have hshift1 : affineVecMap 1 b x = x + b := by
        ext i; simp [affineVecMap_apply, Matrix.one_apply]
      have hshift2 : ∀ y : Vec d, affineVecMap 1 (-b) y = y - b := by
        intro y; ext i; simp [affineVecMap_apply, Matrix.one_apply, sub_eq_add_neg]
      simp only [Function.comp_apply, hshift2, hshift1]
      ext i
      by_cases hij : i = j
      · subst hij
        simp [inner_add_right, hwb]
        ring
      · simp [hij]
    let K₁ : Set (Vec d) := (affineVecMap 1 b) '' K
    have hK₁ : IsCompact K₁ := hK.image (isGloballyLipschitz_affineVecMap 1 b).continuous
    suffices h0 : ∃ Ψ ∈ flowHypothesisSpace (reluControlFamily d),
        ∀ y ∈ K₁, Ψ y = twoPiecewiseLinear j w a 0 α y by
      obtain ⟨Ψ, hΨ_mem, hΨ⟩ := h0
      have hdet1 : (0 : ℝ) < (1 : Matrix (Fin d) (Fin d) ℝ).det := by simp
      refine ⟨affineVecMap 1 (-b) ∘ Ψ ∘ affineVecMap 1 b,
        comp_mem_flowHypothesisSpace
          (flowHypothesisSpace_mono (linearControlFamily_subset_reluControlFamily d)
            (affine_mem_flowHypothesisSpace_linear hdet1 (-b)))
          (comp_mem_flowHypothesisSpace hΨ_mem
            (flowHypothesisSpace_mono (linearControlFamily_subset_reluControlFamily d)
              (affine_mem_flowHypothesisSpace_linear hdet1 b))),
        fun x hx ↦ ?_⟩
      have himg := hΨ _ (mem_image_of_mem _ hx)
      rw [hconj_eq x]
      simp only [Function.comp_apply, himg]
    by_cases hoff : ∀ i : Fin d, i ≠ j → w i = 0
    · exact twoPiecewiseLinear_zero_bias_of_off_diag_zero hd j w a α hα hc hoff hK₁
    · push Not at hoff
      obtain ⟨k, hkj, hwk⟩ := hoff
      rcases lt_or_gt_of_ne hwk with hwk_neg | hwk_pos
      · let w' : Vec d := -w
        let a' : ℝ := -a * α
        let α' : ℝ := 1 / α
        have hα' : 0 < α' := one_div_pos.mpr hα
        have hwk' : 0 < w' k := neg_pos.mpr hwk_neg
        have hc' : max 1 α' * |a' * w' j| < 1 := by
          have habs : |a' * w' j| = α * |a * w j| := by
            simp only [a', w', PiLp.neg_apply, neg_mul, mul_neg, neg_neg, abs_mul,
              abs_of_pos hα]
            ring
          have hmax : max 1 α' * α = max 1 α := by
            by_cases h1α : 1 ≤ α
            · have hle : 1 / α ≤ 1 := (div_le_one hα).mpr h1α
              rw [max_eq_left hle, max_eq_right h1α, one_mul]
            · push Not at h1α
              have hge : 1 ≤ 1 / α := (one_le_div hα).mpr h1α.le
              rw [max_eq_right hge, max_eq_left h1α.le, one_div_mul_cancel hα.ne']
          rw [habs, ← mul_assoc, hmax]
          exact hc
        have hflip : twoPiecewiseLinear j w a 0 α = twoPiecewiseLinear j w' a' 0 α' := by
          ext x i
          by_cases hij : i = j
          · subst hij
            simp only [twoPiecewiseLinear_apply_self, add_zero, w', inner_neg_left, a', α']
            have hneg := leakyRelu_neg_identity hα.ne' (-inner ℝ w x)
            rw [neg_neg] at hneg
            rw [hneg]
            ring
          · simp [hij]
        rw [hflip]
        exact twoPiecewiseLinear_zero_bias_of_pos_off_diag hd hkj w' a' α' hα' hwk' hc' hK₁
      · exact twoPiecewiseLinear_zero_bias_of_pos_off_diag hd hkj w a α hα hwk_pos hc hK₁

/-- Counterexample to the un-repaired bound $\max(1, \alpha)|a w_d| < 1$ when $j \neq d$
(`root.tex`, Lemma 3, line 461): for $d = 2$, $j = 0$, $w = e_0$, $a = -1$, $\beta = 0$,
$\alpha = 1$, we have $\max(1, \alpha)|a w_1| = 0 < 1$, yet $T^{(0)}(e_0) = 0 = T^{(0)}(0)$ with
$e_0 \neq 0$, so no map in $\mathcal{H}(\mathcal{F}_1)$ can agree with $T^{(0)}$ on the unit ball
(or on $\mathbb{R}^2$). -/
theorem not_twoPiecewiseLinear_approx_with_last_index :
    let d : ℕ := 2
    let j : Fin d := 0
    let w : Vec d := EuclideanSpace.single 0 1
    let a : ℝ := -1
    let β : ℝ := 0
    let α : ℝ := 1
    max 1 α * |a * w 1| < 1 ∧
      ¬ ∃ Φ ∈ flowHypothesisSpace (reluControlFamily d),
        ∀ x ∈ Metric.closedBall (0 : Vec d) 1, Φ x = twoPiecewiseLinear j w a β α x := by
  dsimp only
  refine ⟨by simp, ?_⟩
  rintro ⟨Φ, hΦ_mem, hΦ⟩
  have hinj : Function.Injective Φ := injective_of_mem_flowHypothesisSpace hΦ_mem
  have hx0_mem : (0 : Vec 2) ∈ Metric.closedBall (0 : Vec 2) 1 := by simp
  have hx1_mem : EuclideanSpace.single (0 : Fin 2) 1 ∈ Metric.closedBall (0 : Vec 2) 1 := by
    simp [Metric.mem_closedBall, dist_eq_norm]
  have hT0 : twoPiecewiseLinear (0 : Fin 2) (EuclideanSpace.single 0 1) (-1) 0 1 0 = 0 := by
    ext i
    fin_cases i <;> simp [leakyRelu_of_nonneg]
  have hT1 : twoPiecewiseLinear (0 : Fin 2) (EuclideanSpace.single 0 1) (-1) 0 1
      (EuclideanSpace.single 0 1) = 0 := by
    ext i
    fin_cases i
    · rw [Fin.zero_eta, twoPiecewiseLinear_apply_self, add_zero, PiLp.inner_apply,
        Fin.sum_univ_two]
      simp [leakyRelu_of_nonneg]
    · simp
  have hΦ_eq : Φ (EuclideanSpace.single (0 : Fin 2) 1) = Φ 0 := by
    rw [hΦ _ hx1_mem, hΦ _ hx0_mem, hT1, hT0]
  have hcontra : EuclideanSpace.single (0 : Fin 2) 1 = (0 : Vec 2) := hinj hΦ_eq
  have h0 := congr_fun (congr_arg WithLp.ofLp hcontra) 0
  simp at h0

end Papers.arxiv_2312_12903
