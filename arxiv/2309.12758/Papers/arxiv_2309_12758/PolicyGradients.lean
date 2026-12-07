module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert D. McAllister, Peyman Mohajerin
   Esfahani, "Distributionally Robust Model Predictive Control: Closed-loop Guarantees and
   Scalable Algorithms", arXiv:2309.12758v2, https://arxiv.org/abs/2309.12758v2. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_12758.LMIReformulation

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.FDeriv.Remainder

/-!
# Exact Derivatives and Danskin Differentiability for DRMPC

Formalization of Appendix E (exact partial derivatives of $L$), the vectorized policy inner
product and norm, exact second-order Taylor identity for $L_x(\cdot, \mathbf{\Sigma})$, and
Danskin differentiability of $\theta \mapsto V_d(x, \theta)$ when $\widehat{\Sigma} \succ 0$
(Section 5.2 and Appendix D) from Robert D. McAllister and Peyman Mohajerin Esfahani,
*Distributionally Robust Model Predictive Control: Closed-loop Guarantees and Scalable Algorithms*,
`arXiv:2309.12758v2`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2309.12758».policyInner`, `policyNormSq`, `policyDualCLM`,
  `expectedCostGradV`, `expectedCostGradM`, `expectedCostGrad`, `expectedCostDeriv`:
  vectorized policy inner product, squared norm, and exact gradients (Appendix E).
- `Papers.«arxiv-2309.12758».expectedCostL_taylor_eq`, `hasFDerivAt_expectedCostL`:
  exact second-order Taylor expansion and Fréchet differentiability of
  $L_x(\cdot, \mathbf{\Sigma})$.
- `Papers.«arxiv-2309.12758».worstCaseCost_eq_supEnvelope`,
  `expectedCostGradM_eq_of_mem_activeSupSet`, `hasFDerivAt_worstCaseCost_of_posDef`:
  active-maximizer gradient uniqueness and Danskin differentiability of $V_d(x, \cdot)$ for
  $\widehat{\Sigma} \succ 0$.

## Source correspondence

In `paper.tex` (`arXiv:2309.12758v2`):
- Section 5.2 (`983`) and Appendix D (`1322-1326`): Danskin differentiability of $V_d(x, \cdot)$.
- Appendix E (`1357-1366`): exact partial derivatives $\partial L/\partial \mathbf{v}, \mathbf{M}$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2309_12758

open Matrix
open scoped InnerProductSpace BigOperators MatrixOrder Matrix.Norms.Frobenius Topology

/-! ### 1. Exact Derivatives (Appendix E) and Danskin Differentiability -/

section PolicyNormAndInner

/-- Vectorized Euclidean inner product $\langle \theta_1, \theta_2 \rangle =
\mathrm{tr}(\mathbf{M}_1' \mathbf{M}_2) + \langle \mathbf{v}_1, \mathbf{v}_2 \rangle$
on policy parameters (`paper.tex:910`). -/
noncomputable def policyInner {N m q : ℕ} (θ₁ θ₂ : PolicyParam N m q) : ℝ :=
  (θ₁.1ᵀ * θ₂.1).trace + ⟪θ₁.2, θ₂.2⟫_ℝ

theorem policyInner_def {N m q : ℕ} (θ₁ θ₂ : PolicyParam N m q) :
    policyInner θ₁ θ₂ = (θ₁.1ᵀ * θ₂.1).trace + ⟪θ₁.2, θ₂.2⟫_ℝ := by rfl

/-- Squared vectorized Euclidean norm $|\theta|^2 := \langle \theta, \theta \rangle$ on policy
parameters (`paper.tex:910, 999`). -/
noncomputable def policyNormSq {N m q : ℕ} (θ : PolicyParam N m q) : ℝ := policyInner θ θ

theorem policyNormSq_def {N m q : ℕ} (θ : PolicyParam N m q) :
    policyNormSq θ = policyInner θ θ := by rfl

theorem policyNormSq_eq_norm_sq {N m q : ℕ} (θ : PolicyParam N m q) :
    policyNormSq θ = ‖θ.1‖ ^ 2 + ‖θ.2‖ ^ 2 := by
  rw [policyNormSq_def, policyInner_def, frobenius_norm_sq_eq_trace, real_inner_self_eq_norm_sq]

/-- Continuous linear functional $h \mapsto \langle g, h \rangle$ on policy parameters. -/
noncomputable def policyDualCLM {N m q : ℕ} (g : PolicyParam N m q) :
    PolicyParam N m q →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := policyInner g
      map_add' := fun h₁ h₂ ↦ by
        simp only [policyInner_def, Prod.fst_add, Prod.snd_add, Matrix.mul_add, Matrix.trace_add,
          inner_add_right]; ring
      map_smul' := fun c h ↦ by
        simp only [policyInner_def, Prod.smul_snd, Prod.smul_fst, Matrix.mul_smul,
          Matrix.trace_smul, inner_smul_right, smul_eq_mul, RingHom.id_apply]; ring }

theorem policyDualCLM_def {N m q : ℕ} (g h : PolicyParam N m q) :
    policyDualCLM g h = policyInner g h := by rfl

@[simp, grind =]
theorem policyDualCLM_apply {N m q : ℕ} (g h : PolicyParam N m q) :
    policyDualCLM g h = policyInner g h := by rfl

@[simp]
private lemma policyInner_zero_right {N m q : ℕ} (g : PolicyParam N m q) :
    policyInner g 0 = 0 := by rw [← policyDualCLM_apply, map_zero]

private lemma policyInner_symm {N m q : ℕ} (θ₁ θ₂ : PolicyParam N m q) :
    policyInner θ₁ θ₂ = policyInner θ₂ θ₁ := by
  simp only [policyInner_def, real_inner_comm θ₁.2 θ₂.2]
  rw [← Matrix.trace_transpose (θ₁.1ᵀ * θ₂.1), Matrix.transpose_mul, Matrix.transpose_transpose]

theorem policyInner_sub_left {N m q : ℕ} (a b c : PolicyParam N m q) :
    policyInner (a - b) c = policyInner a c - policyInner b c := by
  rw [policyInner_symm (a - b), ← policyDualCLM_apply, map_sub, policyDualCLM_apply,
    policyDualCLM_apply, policyInner_symm a, policyInner_symm b]

private lemma policyInner_smul_left {N m q : ℕ} (c : ℝ) (θ₁ θ₂ : PolicyParam N m q) :
    policyInner (c • θ₁) θ₂ = c * policyInner θ₁ θ₂ := by
  rw [policyInner_symm, ← policyDualCLM_apply, map_smul, smul_eq_mul, policyDualCLM_apply,
    policyInner_symm]

theorem policyNormSq_nonneg {N m q : ℕ} (θ : PolicyParam N m q) : 0 ≤ policyNormSq θ := by
  rw [policyNormSq_eq_norm_sq]; positivity

theorem policyNormSq_smul {N m q : ℕ} (c : ℝ) (θ : PolicyParam N m q) :
    policyNormSq (c • θ) = c ^ 2 * policyNormSq θ := by
  rw [policyNormSq_def, policyInner_smul_left, ← policyDualCLM_apply, map_smul, smul_eq_mul,
    policyDualCLM_apply, ← policyNormSq_def]; ring

theorem policyNormSq_eq_zero_iff {N m q : ℕ} (θ : PolicyParam N m q) :
    policyNormSq θ = 0 ↔ θ = 0 := by
  rw [policyNormSq_eq_norm_sq]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h1 : ‖θ.1‖ = 0 := by nlinarith [norm_nonneg θ.1, norm_nonneg θ.2]
  have h2 : ‖θ.2‖ = 0 := by nlinarith [norm_nonneg θ.1, norm_nonneg θ.2]
  ext1 <;> [exact norm_eq_zero.mp h1; exact norm_eq_zero.mp h2]

private lemma abs_trace_transpose_mul_le {α β : Type*} [Fintype α] [Fintype β]
    (A B : Matrix α β ℝ) : |(Aᵀ * B).trace| ≤ ‖A‖ * ‖B‖ := by
  have htr : (Aᵀ * B).trace = ∑ p : α × β, A p.1 p.2 * B p.1 p.2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Fintype.sum_prod_type]; exact Finset.sum_comm
  have hnorm (M : Matrix α β ℝ) : ∑ p : α × β, M p.1 p.2 ^ 2 = ‖M‖ ^ 2 := by
    rw [frobenius_norm_sq_eq_trace]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Fintype.sum_prod_type, sq]; exact Finset.sum_comm
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (α × β))
    (fun p ↦ A p.1 p.2) (fun p ↦ B p.1 p.2)
  rw [hnorm A, hnorm B] at hcs
  exact le_of_sq_le_sq (by rw [htr, sq_abs, mul_pow]; exact hcs)
    (mul_nonneg (norm_nonneg A) (norm_nonneg B))

private lemma norm_frobenius_mul_le {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  have hsq : ‖A * B‖ ^ 2 ≤ (‖A‖ * ‖B‖) ^ 2 := by
    rw [mul_pow, frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    calc ∑ i : α, ∑ j : γ, (∑ k : β, A i k * B k j) * (∑ k : β, A i k * B k j)
        ≤ ∑ i : α, ∑ j : γ, (∑ k : β, A i k ^ 2) * (∑ k : β, B k j ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
            simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun k ↦ B k j)
      _ = (∑ i : α, ∑ k : β, A i k ^ 2) * (∑ j : γ, ∑ k : β, B k j ^ 2) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Finset.mul_sum]
      _ = (∑ k : β, ∑ i : α, A i k * A i k) * (∑ j : γ, ∑ k : β, B k j * B k j) := by
          simp_rw [sq]; rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  rw [← abs_of_nonneg (norm_nonneg (A * B))]
  exact le_of_sq_le_sq (by simpa only [sq_abs] using hsq)
    (mul_nonneg (norm_nonneg A) (norm_nonneg B))

theorem abs_policyInner_le {N m q : ℕ} (θ₁ θ₂ : PolicyParam N m q) :
    |policyInner θ₁ θ₂| ≤ Real.sqrt (policyNormSq θ₁) * Real.sqrt (policyNormSq θ₂) := by
  have hsum : |policyInner θ₁ θ₂| ≤ ‖θ₁.1‖ * ‖θ₂.1‖ + ‖θ₁.2‖ * ‖θ₂.2‖ :=
    (abs_add_le _ _).trans
      (add_le_add (abs_trace_transpose_mul_le θ₁.1 θ₂.1) (abs_real_inner_le_norm θ₁.2 θ₂.2))
  have hsq : (‖θ₁.1‖ * ‖θ₂.1‖ + ‖θ₁.2‖ * ‖θ₂.2‖) ^ 2 ≤ policyNormSq θ₁ * policyNormSq θ₂ := by
    rw [policyNormSq_eq_norm_sq, policyNormSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖θ₁.1‖ * ‖θ₂.2‖ - ‖θ₁.2‖ * ‖θ₂.1‖)]
  exact hsum.trans <| (Real.sqrt_mul (policyNormSq_nonneg θ₁) (policyNormSq θ₂)) ▸
    Real.le_sqrt_of_sq_le hsq

theorem inner_toEuclideanLin_eq_transpose {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (M : Matrix α β ℝ) (a : EuclideanSpace ℝ α)
    (b : EuclideanSpace ℝ β) :
    ⟪a, M.toEuclideanLin b⟫_ℝ = ⟪Mᵀ.toEuclideanLin a, b⟫_ℝ := by
  have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint M
  simp only [conjTranspose_eq_transpose_of_trivial] at h1
  rw [← LinearMap.adjoint_inner_left M.toEuclideanLin, ← h1]

end PolicyNormAndInner

section ExplicitCostDeriv

variable {n m q N : ℕ}
  (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
  (G : Matrix (Fin n) (Fin q) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
  (R : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)

/-- Exact partial gradient $\frac{\partial L}{\partial \mathbf{v}} =
2 H_u' H_x x + 2 H_u' H_u \mathbf{v}$ (Appendix E, `paper.tex:1360`). -/
noncomputable def expectedCostGradV (x : StateSpace n) (θ : PolicyParam N m q) :
    StackedInput N m :=
  (2 : ℝ) • (costMatrixHu A B Q R P N)ᵀ.toEuclideanLin
    ((costMatrixHx (m := m) A Q P N).toEuclideanLin x +
      (costMatrixHu A B Q R P N).toEuclideanLin θ.2)

theorem expectedCostGradV_def (x : StateSpace n) (θ : PolicyParam N m q) :
    expectedCostGradV A B Q R P x θ =
      (2 : ℝ) • (costMatrixHu A B Q R P N)ᵀ.toEuclideanLin
        ((costMatrixHx (m := m) A Q P N).toEuclideanLin x +
          (costMatrixHu A B Q R P N).toEuclideanLin θ.2) := by rfl

/-- Exact partial gradient $\frac{\partial L}{\partial \mathbf{M}} =
2 H_u' H_u \mathbf{M} \mathbf{\Sigma} + 2 H_u' H_w \mathbf{\Sigma}$
(Appendix E, `paper.tex:1365`). -/
noncomputable def expectedCostGradM (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) :
    Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ :=
  (2 : ℝ) • ((costMatrixHu A B Q R P N)ᵀ *
    (costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N) * bfS)

theorem expectedCostGradM_def (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) :
    expectedCostGradM A B G Q R P θ bfS =
      (2 : ℝ) • ((costMatrixHu A B Q R P N)ᵀ *
        (costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N) * bfS) := by rfl

theorem expectedCostGradM_eq_add (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) :
    expectedCostGradM A B G Q R P θ bfS =
      (2 : ℝ) • ((costMatrixHu A B Q R P N)ᵀ * costMatrixHu A B Q R P N * θ.1 * bfS) +
        (2 : ℝ) • ((costMatrixHu A B Q R P N)ᵀ * costMatrixHw (m := m) A G Q P N * bfS) := by
  simp only [expectedCostGradM_def, Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_assoc]

/-- Full policy gradient $\nabla_\theta L_x(\theta, \mathbf{\Sigma}) =
(\partial L/\partial \mathbf{M}, \partial L/\partial \mathbf{v})$. -/
noncomputable def expectedCostGrad (x : StateSpace n) (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) : PolicyParam N m q :=
  (expectedCostGradM A B G Q R P θ bfS, expectedCostGradV A B Q R P x θ)

theorem expectedCostGrad_def (x : StateSpace n) (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) :
    expectedCostGrad A B G Q R P x θ bfS =
      (expectedCostGradM A B G Q R P θ bfS, expectedCostGradV A B Q R P x θ) := by rfl

/-- Fréchet derivative linear functional $h \mapsto \langle \nabla_\theta L_x(\theta,
\mathbf{\Sigma}), h \rangle$ of $L_x(\cdot, \mathbf{\Sigma})$ at $\theta$. -/
noncomputable def expectedCostDeriv (x : StateSpace n) (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) : PolicyParam N m q →L[ℝ] ℝ :=
  policyDualCLM (expectedCostGrad A B G Q R P x θ bfS)

theorem expectedCostDeriv_def (x : StateSpace n) (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) :
    expectedCostDeriv A B G Q R P x θ bfS =
      policyDualCLM (expectedCostGrad A B G Q R P x θ bfS) := by rfl

@[simp, grind =]
theorem expectedCostDeriv_apply (x : StateSpace n) (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (h : PolicyParam N m q) :
    expectedCostDeriv A B G Q R P x θ bfS h =
      policyInner (expectedCostGrad A B G Q R P x θ bfS) h := by rfl

/-- Exact second-order Taylor identity for $L_x(\cdot, \mathbf{\Sigma})$ when
$\mathbf{\Sigma}' = \mathbf{\Sigma}$ (`paper.tex:984-986, 1360-1366`). -/
theorem expectedCostL_taylor_eq (x : StateSpace n) (θ h : PolicyParam N m q)
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ} (hbfS : bfSᵀ = bfS) :
    expectedCostL A B G Q R P x (θ + h) bfS - expectedCostL A B G Q R P x θ bfS =
      expectedCostDeriv A B G Q R P x θ bfS h +
        (‖(costMatrixHu A B Q R P N).toEuclideanLin h.2‖ ^ 2 +
          (((costMatrixHu A B Q R P N * h.1)ᵀ *
            (costMatrixHu A B Q R P N * h.1)) * bfS).trace) := by
  let Hx := costMatrixHx (m := m) A Q P N; let Hu := costMatrixHu A B Q R P N
  let y := Hx.toEuclideanLin x + Hu.toEuclideanLin θ.2
  let M := Hu * θ.1 + costMatrixHw (m := m) A G Q P N; let dM := Hu * h.1; let GM := Huᵀ * M * bfS
  have hv_diff : ‖Hx.toEuclideanLin x + Hu.toEuclideanLin (θ.2 + h.2)‖ ^ 2 -
      ‖y‖ ^ 2 = ⟪expectedCostGradV A B Q R P x θ, h.2⟫_ℝ + ‖Hu.toEuclideanLin h.2‖ ^ 2 := by
    rw [map_add, ← add_assoc, norm_add_sq_real y (Hu.toEuclideanLin h.2),
      expectedCostGradV_def, real_inner_smul_left, ← inner_toEuclideanLin_eq_transpose]
    change _ = 2 * ⟪y, Hu.toEuclideanLin h.2⟫_ℝ + ‖Hu.toEuclideanLin h.2‖ ^ 2; ring
  have hGMt : GMᵀ = bfS * Mᵀ * Hu := by
    simp only [GM, Matrix.transpose_mul, Matrix.transpose_transpose, hbfS, Matrix.mul_assoc]
  have htr1 : (dMᵀ * M * bfS).trace = (GMᵀ * h.1).trace := by
    have heq : (dMᵀ * M * bfS)ᵀ = bfS * Mᵀ * dM := by
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hbfS, Matrix.mul_assoc]
    rw [← Matrix.trace_transpose, heq]; dsimp only [dM]
    rw [← Matrix.mul_assoc (bfS * Mᵀ) Hu h.1, Matrix.trace_mul_comm (bfS * Mᵀ * Hu) h.1,
      ← hGMt, Matrix.trace_mul_comm]
  have htr2 : (Mᵀ * dM * bfS).trace = (GMᵀ * h.1).trace := by
    dsimp only [dM]
    rw [Matrix.trace_mul_comm (Mᵀ * (Hu * h.1)) bfS, ← Matrix.mul_assoc bfS Mᵀ (Hu * h.1),
      ← Matrix.mul_assoc (bfS * Mᵀ) Hu h.1, ← hGMt]
  have htr_diff : (((Hu * (θ.1 + h.1) + costMatrixHw (m := m) A G Q P N)ᵀ *
        (Hu * (θ.1 + h.1) + costMatrixHw (m := m) A G Q P N)) * bfS).trace -
      ((Mᵀ * M) * bfS).trace =
      ((expectedCostGradM A B G Q R P θ bfS)ᵀ * h.1).trace + ((dMᵀ * dM) * bfS).trace := by
    rw [show Hu * (θ.1 + h.1) + costMatrixHw (m := m) A G Q P N = M + dM by
        simp only [M, dM, Matrix.mul_add]; abel,
      Matrix.transpose_add, Matrix.add_mul Mᵀ dMᵀ, Matrix.mul_add Mᵀ M dM,
      Matrix.mul_add dMᵀ M dM, Matrix.add_mul _ _ bfS, Matrix.add_mul _ _ bfS,
      Matrix.add_mul _ _ bfS, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      htr1, htr2, expectedCostGradM_def, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.trace_smul, smul_eq_mul]; change _ = 2 * (GMᵀ * h.1).trace + _; ring
  rw [expectedCostL_def, expectedCostL_def, Prod.fst_add, Prod.snd_add, expectedCostDeriv_apply,
    expectedCostGrad_def, policyInner_def]
  change (‖Hx.toEuclideanLin x + Hu.toEuclideanLin (θ.2 + h.2)‖ ^ 2 + _) - (‖y‖ ^ 2 + _) = _
  linarith [hv_diff, htr_diff]

private lemma expectedCostL_quad_bound
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) (h : PolicyParam N m q) :
    |‖(costMatrixHu A B Q R P N).toEuclideanLin h.2‖ ^ 2 +
      (((costMatrixHu A B Q R P N * h.1)ᵀ *
        (costMatrixHu A B Q R P N * h.1)) * bfS).trace| ≤
      (‖(costMatrixHu A B Q R P N).toEuclideanLin.toContinuousLinearMap‖ ^ 2 +
        ‖costMatrixHu A B Q R P N‖ ^ 2 * ‖bfS‖) * ‖h‖ ^ 2 := by
  let Hu := costMatrixHu A B Q R P N
  have hv : ‖Hu.toEuclideanLin h.2‖ ^ 2 ≤
      ‖Hu.toEuclideanLin.toContinuousLinearMap‖ ^ 2 * ‖h‖ ^ 2 := by
    have hle := (Hu.toEuclideanLin.toContinuousLinearMap.le_opNorm h.2).trans
      (mul_le_mul_of_nonneg_left (norm_snd_le h) (norm_nonneg _))
    change ‖Hu.toEuclideanLin.toContinuousLinearMap h.2‖ ^ 2 ≤ _
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hm : |((Hu * h.1)ᵀ * (Hu * h.1) * bfS).trace| ≤ ‖Hu‖ ^ 2 * ‖bfS‖ * ‖h‖ ^ 2 := by
    have h1 := abs_trace_transpose_mul_le ((Hu * h.1)ᵀ * (Hu * h.1)) bfS
    rw [show ((Hu * h.1)ᵀ * (Hu * h.1))ᵀ = (Hu * h.1)ᵀ * (Hu * h.1) by simp] at h1
    have htr : ‖(Hu * h.1)ᵀ‖ = ‖Hu * h.1‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (Hu * h.1)ᵀ), ← Real.sqrt_sq (norm_nonneg (Hu * h.1)),
        frobenius_norm_sq_eq_trace, frobenius_norm_sq_eq_trace, Matrix.transpose_transpose,
        Matrix.trace_mul_comm (Hu * h.1)]
    have h3 := (norm_frobenius_mul_le Hu h.1).trans
      (mul_le_mul_of_nonneg_left (norm_fst_le h) (norm_nonneg _))
    calc |((Hu * h.1)ᵀ * (Hu * h.1) * bfS).trace|
        ≤ ‖(Hu * h.1)ᵀ * (Hu * h.1)‖ * ‖bfS‖ := h1
      _ ≤ (‖(Hu * h.1)ᵀ‖ * ‖Hu * h.1‖) * ‖bfS‖ :=
            mul_le_mul_of_nonneg_right (norm_frobenius_mul_le (Hu * h.1)ᵀ (Hu * h.1))
              (norm_nonneg _)
      _ = ‖Hu * h.1‖ ^ 2 * ‖bfS‖ := by rw [htr, sq]
      _ ≤ (‖Hu‖ * ‖h‖) ^ 2 * ‖bfS‖ :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) h3 2) (norm_nonneg _)
      _ = ‖Hu‖ ^ 2 * ‖bfS‖ * ‖h‖ ^ 2 := by ring
  exact (abs_add_le _ _).trans <| by rw [abs_of_nonneg (sq_nonneg _)]; linarith

/-- Fréchet differentiability of $\theta \mapsto L_x(\theta, \mathbf{\Sigma})$ for symmetric
$\mathbf{\Sigma}$ (`paper.tex:1357-1366`). -/
theorem hasFDerivAt_expectedCostL (x : StateSpace n) (θ : PolicyParam N m q)
    {bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ} (hbfS : bfSᵀ = bfS) :
    HasFDerivAt (fun ϑ ↦ expectedCostL A B G Q R P x ϑ bfS)
      (expectedCostDeriv A B G Q R P x θ bfS) θ := by
  refine (TauCeti.hasFDerivAt_iff_tendsto_norm_div_nhdsNE).mpr ?_
  let C := ‖(costMatrixHu A B Q R P N).toEuclideanLin.toContinuousLinearMap‖ ^ 2 +
    ‖costMatrixHu A B Q R P N‖ ^ 2 * ‖bfS‖
  have ht0 : Filter.Tendsto (fun h : PolicyParam N m q ↦ C * ‖h‖) (nhdsWithin 0 {0}ᶜ) (𝓝 0) := by
    have ht : Filter.Tendsto (fun h : PolicyParam N m q ↦ C * ‖h‖) (𝓝 (0 : PolicyParam N m q))
        (𝓝 (C * ‖(0 : PolicyParam N m q)‖)) :=
      tendsto_const_nhds.mul
        (continuous_norm : Continuous fun h : PolicyParam N m q ↦ ‖h‖).continuousAt.tendsto
    rw [norm_zero, mul_zero] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht0
    (Filter.Eventually.of_forall fun _ ↦ by positivity) ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hrem : expectedCostL A B G Q R P x (θ + h) bfS - expectedCostL A B G Q R P x θ bfS -
      expectedCostDeriv A B G Q R P x θ bfS h =
      ‖(costMatrixHu A B Q R P N).toEuclideanLin h.2‖ ^ 2 +
        (((costMatrixHu A B Q R P N * h.1)ᵀ *
          (costMatrixHu A B Q R P N * h.1)) * bfS).trace := by
    erw [expectedCostL_taylor_eq A B G Q R P x θ h hbfS, add_sub_cancel_left]
  erw [hrem]; rw [Real.norm_eq_abs, div_le_iff₀ (norm_pos_iff.mpr hh)]
  exact (expectedCostL_quad_bound A B Q R P bfS h).trans_eq (by ring)

theorem worstCaseCost_eq_supEnvelope (d : AmbiguityParam q) (x : StateSpace n)
    (θ : PolicyParam N m q) :
    worstCaseCost A B G Q R P d x θ =
      Optimization.supEnvelope (horizonGelbrichSet N d)
        (fun bfS ϑ ↦ expectedCostL A B G Q R P x ϑ bfS) θ := by
  rw [worstCaseCost_def, Optimization.supEnvelope_def]

private lemma mem_activeSupSet_worstCaseCost_iff {d : AmbiguityParam q} (hd1 : 0 ≤ d.1)
    (hd2 : d.2.PosSemidef) (x : StateSpace n) (θ : PolicyParam N m q)
    (bfS : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ) :
    bfS ∈ Optimization.activeSupSet (horizonGelbrichSet N d)
        (fun bfS' ϑ ↦ expectedCostL A B G Q R P x ϑ bfS') θ ↔
      bfS ∈ horizonGelbrichSet N d ∧
        IsMaxOn (fun bfS' ↦ expectedCostL A B G Q R P x θ bfS') (horizonGelbrichSet N d) bfS :=
  Optimization.mem_activeSupSet_iff_isMaxOn (nonempty_horizonGelbrichSet N hd1 hd2)
    (isCompact_horizonGelbrichSet N hd2) ((continuous_expectedCostL_joint N A B G Q R P x).comp
      (continuous_const.prodMk continuous_id')).continuousOn

end ExplicitCostDeriv

section ImplicitDanskin

variable {n m q N : ℕ}
  {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin m) ℝ} {G : Matrix (Fin n) (Fin q) ℝ}
  {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin m) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ}

/-- Uniqueness of the matrix gradient $\partial L / \partial \mathbf{M}$ across all active
worst-case covariance matrices when $\widehat{\Sigma} \succ 0$ (`paper.tex:983, 1322-1326`). -/
theorem expectedCostGradM_eq_of_mem_activeSupSet {ε : ℝ} (hε : 0 ≤ ε)
    {S_hat : Matrix (Fin q) (Fin q) ℝ} (hS_hat : S_hat.PosDef) {x : StateSpace n}
    {θ : PolicyParam N m q} {bfS₁ bfS₂ : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ}
    (h1 : bfS₁ ∈ Optimization.activeSupSet (horizonGelbrichSet N (ε, S_hat))
      (fun bfS ϑ ↦ expectedCostL A B G Q R P x ϑ bfS) θ)
    (h2 : bfS₂ ∈ Optimization.activeSupSet (horizonGelbrichSet N (ε, S_hat))
      (fun bfS ϑ ↦ expectedCostL A B G Q R P x ϑ bfS) θ) :
    expectedCostGradM A B G Q R P θ bfS₁ = expectedCostGradM A B G Q R P θ bfS₂ := by
  let M := costMatrixHu A B Q R P N * θ.1 + costMatrixHw (m := m) A G Q P N
  let Ztilde := Mᵀ * M
  have hmax1 :=
    (mem_activeSupSet_worstCaseCost_iff A B G Q R P hε hS_hat.posSemidef x θ bfS₁).mp h1
  have hmax2 :=
    (mem_activeSupSet_worstCaseCost_iff A B G Q R P hε hS_hat.posSemidef x θ bfS₂).mp h2
  rcases (mem_horizonGelbrichSet_iff).mp hmax1.1 with ⟨S₁, hS₁_ball, rfl⟩
  rcases (mem_horizonGelbrichSet_iff).mp hmax2.1 with ⟨S₂, hS₂_ball, rfl⟩
  have hL_block (S : Fin N → Matrix (Fin q) (Fin q) ℝ) :
      expectedCostL A B G Q R P x θ (blockDiagCov S) =
        expectedCostL A B G Q R P x θ 0 + ∑ k : Fin N, (diagBlock Ztilde k * S k).trace := by
    rw [expectedCostL_def, expectedCostL_def]; simp only [Matrix.mul_zero, Matrix.trace_zero,
      add_zero]; congr 1; exact trace_mul_blockDiagCov Ztilde S
  have hblock_max (S : Fin N → Matrix (Fin q) (Fin q) ℝ)
      (hS_ball : ∀ k, S k ∈ MeasureTheory.gelbrichCovBall S_hat ε)
      (hS_max : IsMaxOn (fun bfS ↦ expectedCostL A B G Q R P x θ bfS)
        (horizonGelbrichSet N (ε, S_hat)) (blockDiagCov S)) (k : Fin N) :
      IsMaxOn (fun Sk ↦ (diagBlock Ztilde k * Sk).trace)
        (MeasureTheory.gelbrichCovBall S_hat ε) (S k) := by
    classical
    intro Sk' hSk'; let S' := Function.update S k Sk'
    have hS'_mem : blockDiagCov S' ∈ horizonGelbrichSet N (ε, S_hat) :=
      (mem_horizonGelbrichSet_iff).mpr ⟨S', fun j ↦ by
        by_cases hj : j = k
        · subst hj; simpa [S'] using hSk'
        · simpa [S', hj] using hS_ball j, rfl⟩
    have hsum : ∑ j : Fin N, (diagBlock Ztilde j * S' j).trace ≤
        ∑ j : Fin N, (diagBlock Ztilde j * S j).trace := by
      have hle : expectedCostL A B G Q R P x θ (blockDiagCov S') ≤
          expectedCostL A B G Q R P x θ (blockDiagCov S) := hS_max hS'_mem
      rw [hL_block S', hL_block S] at hle; linarith
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ k)] at hsum
    have hrest : ∑ j ∈ Finset.univ.erase k, (diagBlock Ztilde j * S' j).trace =
        ∑ j ∈ Finset.univ.erase k, (diagBlock Ztilde j * S j).trace :=
      Finset.sum_congr rfl fun j hj ↦ by simp [S', Function.update_of_ne (Finset.mem_erase.mp hj).1]
    simp only [S', Function.update_self] at hsum; rw [hrest] at hsum
    exact le_of_add_le_add_right hsum
  have hM_eq : M * blockDiagCov S₁ = M * blockDiagCov S₂ := by
    ext r ⟨k, c⟩
    have hcell (S : Fin N → Matrix (Fin q) (Fin q) ℝ) :
        (M * blockDiagCov S) r (k, c) = ∑ c' : Fin q, M r (k, c') * S k c' c := by
      simp only [Matrix.mul_apply, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single k (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [blockDiagCov_apply, hj]) (fun hk ↦ absurd (Finset.mem_univ k) hk)]
      exact Finset.sum_congr rfl fun c' _ ↦ by simp [blockDiagCov_apply]
    rw [hcell S₁, hcell S₂]
    by_cases hne : diagBlock Ztilde k = 0
    · have hM_zero (c' : Fin q) : M r (k, c') = 0 := by
        have hdiag : (diagBlock Ztilde k) c' c' = 0 := by rw [hne]; rfl
        rw [diagBlock_apply] at hdiag
        simp only [Ztilde, Matrix.mul_apply, Matrix.transpose_apply, ← sq] at hdiag
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          sq_nonneg (M i (k, c'))).mp hdiag r (Finset.mem_univ r))
      simp [hM_zero]
    · have : Nonempty (Fin q) := by
        by_contra hq; have : IsEmpty (Fin q) := not_nonempty_iff.mp hq
        exact hne (by ext i; exact isEmptyElim i)
      have hS12 : S₁ k = S₂ k := by
        rcases eq_or_lt_of_le hε with hε0 | hε_pos
        · subst hε0
          have hzero := Optimization.gelbrichCovBall_zero_eq_singleton hS_hat.posSemidef
          have h1s : S₁ k = S_hat := by simpa [hzero] using hS₁_ball k
          have h2s : S₂ k = S_hat := by simpa [hzero] using hS₂_ball k
          rw [h1s, h2s]
        · obtain ⟨hSstar_mem, hgreatest, huniq⟩ :=
            MeasureTheory.isGreatest_trace_mul_gelbrichCovBall_of_ne_zero hS_hat
              (diagBlock_posSemidef (posSemidef_transpose_mul_self_real M) k) hne hε_pos
          have h1eq := huniq (S₁ k) (hS₁_ball k) (le_antisymm
            (hgreatest.2 ⟨S₁ k, hS₁_ball k, rfl⟩) (hblock_max S₁ hS₁_ball hmax1.2 k hSstar_mem))
          have h2eq := huniq (S₂ k) (hS₂_ball k) (le_antisymm
            (hgreatest.2 ⟨S₂ k, hS₂_ball k, rfl⟩) (hblock_max S₂ hS₂_ball hmax2.2 k hSstar_mem))
          rw [h1eq, h2eq]
      rw [hS12]
  simp only [expectedCostGradM_def, Matrix.mul_assoc]; rw [hM_eq]

/-- **Danskin differentiability (`paper.tex:983, 1322-1326`)**: for $\varepsilon \ge 0$ and
$\widehat{\Sigma} \succ 0$, $\theta \mapsto V_d(x, \theta)$ is Fréchet differentiable at $\theta$
with derivative $\nabla_\theta L_x(\theta, \mathbf{\Sigma}^*)$ for any active maximizer
$\mathbf{\Sigma}^* \in \arg\max_{\mathbf{\Sigma} \in \mathbb{B}_d^N}
L_x(\theta, \mathbf{\Sigma})$. -/
theorem hasFDerivAt_worstCaseCost_of_posDef {ε : ℝ} (hε : 0 ≤ ε)
    {S_hat : Matrix (Fin q) (Fin q) ℝ} (hS_hat : S_hat.PosDef) {x : StateSpace n}
    {θ : PolicyParam N m q} {bfS_star : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ}
    (hbfS_star : bfS_star ∈ Optimization.activeSupSet (horizonGelbrichSet N (ε, S_hat))
      (fun bfS ϑ ↦ expectedCostL A B G Q R P x ϑ bfS) θ) :
    HasFDerivAt (fun ϑ ↦ worstCaseCost A B G Q R P (ε, S_hat) x ϑ)
      (expectedCostDeriv A B G Q R P x θ bfS_star) θ := by
  let Bd := horizonGelbrichSet N (ε, S_hat)
  let Φ : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ → PolicyParam N m q → ℝ :=
    fun bfS ϑ ↦ expectedCostL A B G Q R P x ϑ bfS
  let f : PolicyParam N m q → ℝ := fun ϑ ↦ worstCaseCost A B G Q R P (ε, S_hat) x ϑ
  let L' := expectedCostDeriv A B G Q R P x θ bfS_star; let Hu := costMatrixHu A B Q R P N
  have hB_ne := nonempty_horizonGelbrichSet N (d := (ε, S_hat)) hε hS_hat.posSemidef
  have hB_comp := isCompact_horizonGelbrichSet N (d := (ε, S_hat)) hS_hat.posSemidef
  obtain ⟨R_B, hR_B⟩ := hB_comp.isBounded.subset_closedBall
    (0 : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ)
  let C : ℝ := ‖Hu.toEuclideanLin.toContinuousLinearMap‖ ^ 2 + ‖Hu‖ ^ 2 * max R_B 0
  have hcont_bfS (ϑ : PolicyParam N m q) : ContinuousOn (fun bfS ↦ Φ bfS ϑ) Bd :=
    ((continuous_expectedCostL_joint N A B G Q R P x).comp
      (continuous_const.prodMk continuous_id')).continuousOn
  have hf_eq (ϑ : PolicyParam N m q) : f ϑ = Optimization.supEnvelope Bd Φ ϑ :=
    worstCaseCost_eq_supEnvelope A B G Q R P (ε, S_hat) x ϑ
  have hbfS_psd := posSemidef_of_mem_horizonGelbrichSet hbfS_star.1
  have hbfS_symm : bfS_starᵀ = bfS_star := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hbfS_psd.isHermitian.eq
  have hlow (h : PolicyParam N m q) : 0 ≤ f (θ + h) - f θ - L' h := by
    have hge := (hf_eq (θ + h)).symm ▸ Optimization.le_supEnvelope hB_comp (hcont_bfS (θ + h))
      hbfS_star.1
    have hθ_eq : f θ = Φ bfS_star θ := (hf_eq θ).trans hbfS_star.2.symm
    have htay := expectedCostL_taylor_eq A B G Q R P x θ h hbfS_symm
    have htr_nn := trace_mul_nonneg_of_posSemidef (posSemidef_transpose_mul_self_real (Hu * h.1))
      hbfS_psd
    linarith [sq_nonneg ‖Hu.toEuclideanLin h.2‖]
  refine (TauCeti.hasFDerivAt_iff_tendsto_norm_div_nhdsNE).mpr ?_
  rw [Metric.tendsto_nhdsWithin_nhds]
  by_contra hnot; push Not at hnot; obtain ⟨δ₀, hδ₀, hnot_ex⟩ := hnot
  have hseq : ∀ k : ℕ, ∃ hk : PolicyParam N m q,
      hk ≠ 0 ∧ ‖hk‖ < 1 / ((k : ℝ) + 1) ∧ δ₀ ≤ ‖f (θ + hk) - f θ - L' hk‖ / ‖hk‖ := by
    intro k; obtain ⟨hk, hne, hdist, hbound⟩ := hnot_ex (1 / ((k : ℝ) + 1)) (by positivity)
    refine ⟨hk, hne, by simpa only [dist_zero_right] using hdist, ?_⟩
    erw [dist_zero_right, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
      at hbound
    exact hbound
  choose h hh_ne hh_norm hh_lb using hseq
  choose bfS hbfS_act using fun k ↦
    Optimization.nonempty_activeSupSet hB_ne hB_comp (hcont_bfS (θ + h k))
  have hup (k : ℕ) : ‖f (θ + h k) - f θ - L' (h k)‖ / ‖h k‖ ≤
      ‖expectedCostGradM A B G Q R P θ (bfS k) -
        expectedCostGradM A B G Q R P θ bfS_star‖ + C * ‖h k‖ := by
    have hbfS_k_symm : (bfS k)ᵀ = bfS k := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        (posSemidef_of_mem_horizonGelbrichSet (hbfS_act k).1).isHermitian.eq
    have hθk_eq : f (θ + h k) = Φ (bfS k) (θ + h k) := (hf_eq (θ + h k)).trans (hbfS_act k).2.symm
    have hθ_le := (hf_eq θ).symm ▸ Optimization.le_supEnvelope hB_comp (hcont_bfS θ) (hbfS_act k).1
    have htay := expectedCostL_taylor_eq A B G Q R P x θ (h k) hbfS_k_symm
    have hderiv_diff : |expectedCostDeriv A B G Q R P x θ (bfS k) (h k) - L' (h k)| ≤
        ‖expectedCostGradM A B G Q R P θ (bfS k) -
          expectedCostGradM A B G Q R P θ bfS_star‖ * ‖h k‖ := by
      simp only [L', expectedCostDeriv_apply, expectedCostGrad_def, policyInner_def]
      rw [show ((expectedCostGradM A B G Q R P θ (bfS k))ᵀ * (h k).1).trace +
            ⟪expectedCostGradV A B Q R P x θ, (h k).2⟫_ℝ -
          (((expectedCostGradM A B G Q R P θ bfS_star)ᵀ * (h k).1).trace +
            ⟪expectedCostGradV A B Q R P x θ, (h k).2⟫_ℝ) =
          (((expectedCostGradM A B G Q R P θ (bfS k) -
            expectedCostGradM A B G Q R P θ bfS_star))ᵀ * (h k).1).trace by
        simp only [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]; ring]
      exact (abs_trace_transpose_mul_le _ _).trans
        (mul_le_mul_of_nonneg_left (norm_fst_le (h k)) (norm_nonneg _))
    have hnorm_bfS : ‖bfS k‖ ≤ max R_B 0 := by
      have hm := hR_B (hbfS_act k).1; rw [Metric.mem_closedBall, dist_zero_right] at hm
      exact hm.trans (le_max_left _ _)
    have hquad_le : |‖Hu.toEuclideanLin (h k).2‖ ^ 2 +
          (((Hu * (h k).1)ᵀ * (Hu * (h k).1)) * bfS k).trace| ≤ C * ‖h k‖ ^ 2 := by
      dsimp only [C]; exact (expectedCostL_quad_bound A B Q R P (bfS k) (h k)).trans (by gcongr)
    have hdiff_le : f (θ + h k) - f θ - L' (h k) ≤
        ‖expectedCostGradM A B G Q R P θ (bfS k) -
          expectedCostGradM A B G Q R P θ bfS_star‖ * ‖h k‖ + C * ‖h k‖ ^ 2 := by
      have h1 := (le_abs_self _).trans hderiv_diff; have h2 := (le_abs_self _).trans hquad_le
      linarith
    rw [Real.norm_of_nonneg (hlow (h k)), div_le_iff₀ (norm_pos_iff.mpr (hh_ne k))]
    nlinarith [norm_nonneg (expectedCostGradM A B G Q R P θ (bfS k) -
      expectedCostGradM A B G Q R P θ bfS_star)]
  obtain ⟨bfS_lim, hbfS_lim_mem, hcl⟩ := hB_comp (f := Filter.map bfS Filter.atTop)
    (Filter.tendsto_principal.mpr (Filter.Eventually.of_forall fun k ↦ (hbfS_act k).1))
  let 𝓖 : Filter ℕ := Filter.atTop ⊓ Filter.comap bfS (𝓝 bfS_lim)
  have hG_ne : 𝓖.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    obtain ⟨s, hs, t, ⟨U, hU, hUt⟩, hst⟩ := Filter.inf_eq_bot_iff.mp hbot
    obtain ⟨_, hyU, k, hk, rfl⟩ := hcl.nonempty_of_mem
      (Filter.inter_mem_inf hU (Filter.image_mem_map hs))
    exact Set.eq_empty_iff_forall_notMem.mp hst k ⟨hk, hUt hyU⟩
  have hh_tend : Filter.Tendsto h 𝓖 (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hh_norm k).le) tendsto_one_div_add_atTop_nhds_zero_nat).mono_left inf_le_left
  have hbfS_tend : Filter.Tendsto bfS 𝓖 (𝓝 bfS_lim) := Filter.tendsto_comap.mono_left inf_le_right
  have hθ_tend : Filter.Tendsto (fun k ↦ θ + h k) 𝓖 (𝓝 θ) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := θ)).add hh_tend
  have hL_tend : Filter.Tendsto (fun k ↦ Φ (bfS k) (θ + h k)) 𝓖 (𝓝 (Φ bfS_lim θ)) :=
    (continuous_expectedCostL_joint N A B G Q R P x).continuousAt.tendsto.comp
      (hθ_tend.prodMk_nhds hbfS_tend)
  have hf_tend : Filter.Tendsto (fun k ↦ f (θ + h k)) 𝓖 (𝓝 (f θ)) :=
    ((continuous_worstCaseCost A B G Q R P hε hS_hat.posSemidef).comp
      (continuous_const.prodMk continuous_id')).continuousAt.tendsto.comp hθ_tend
  have hlim_eq : Φ bfS_lim θ = f θ := tendsto_nhds_unique hL_tend <|
    hf_tend.congr fun k ↦ (hf_eq (θ + h k)).trans (hbfS_act k).2.symm
  have hgrad_eq := expectedCostGradM_eq_of_mem_activeSupSet hε hS_hat
    ⟨hbfS_lim_mem, (hf_eq θ).symm ▸ hlim_eq⟩ hbfS_star
  let gradMLin : Matrix (Fin N × Fin q) (Fin N × Fin q) ℝ →ₗ[ℝ]
      Matrix (Fin N × Fin m) (Fin N × Fin q) ℝ :=
    { toFun := fun S ↦ expectedCostGradM A B G Q R P θ S
      map_add' := fun _ _ ↦ by simp only [expectedCostGradM_def, Matrix.mul_add, smul_add]
      map_smul' := fun c _ ↦ by
        simp only [expectedCostGradM_def, Matrix.mul_smul, RingHom.id_apply, smul_comm c] }
  have hgrad_tend : Filter.Tendsto (fun k ↦ ‖expectedCostGradM A B G Q R P θ (bfS k) -
      expectedCostGradM A B G Q R P θ bfS_star‖ + C * ‖h k‖) 𝓖 (𝓝 0) := by
    have h1 : Filter.Tendsto (fun k ↦ ‖expectedCostGradM A B G Q R P θ (bfS k) -
        expectedCostGradM A B G Q R P θ bfS_star‖) 𝓖 (𝓝 0) := by
      rw [← hgrad_eq, ← tendsto_iff_norm_sub_tendsto_zero]
      exact gradMLin.continuous_of_finiteDimensional.continuousAt.tendsto.comp hbfS_tend
    have h2 : Filter.Tendsto (fun k ↦ C * ‖h k‖) 𝓖 (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_zero_iff_norm_tendsto_zero.mp hh_tend)
    simpa only [add_zero] using h1.add h2
  obtain ⟨k, _⟩ := (hgrad_tend.eventually (gt_mem_nhds hδ₀)).exists
  linarith [hh_lb k, hup k]

end ImplicitDanskin

end Papers.arxiv_2309_12758
