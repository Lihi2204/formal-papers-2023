module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev Naram, Tanmay Kumar Sinha, Pawan
   Kumar, "Structured Low-Rank Tensor Learning", arXiv:2305.07967 (v1),
   https://arxiv.org/abs/2305.07967v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07967.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Proposed Fixed-Rank Manifold Algorithm, Gradient/Hessian Formulas, and Duality Gap

This module formalizes Section 5 (*Proposed Algorithm*) and Appendix C (*Proof of Duality Gap*) of
Jayadev Naram, Tanmay Kumar Sinha, and Pawan Kumar, *Structured Low-Rank Tensor Learning*
(`arXiv:2305.07967v1`):

* Fixed-rank parameterization $\Theta_k = U_k U_k^T$ on the product of unit Frobenius-norm spheres
  $S_{r_1}^{n_1} \times \cdots \times S_{r_K}^{n_K}$ (equations (6)–(7),
  , ), spectrahedron
  membership $\Theta_k \in P^{n_k}$, rank bound $\mathrm{rank}(\Theta_k) \le r_k$, and strong
  concavity of the inner maximization objective in $\mathcal{Z}$.
* Lemma 3: exact formulas for the Euclidean gradient
  $\nabla g(U) = -(\lambda_1 P_1, \dots, \lambda_K P_K)$ and its directional derivative
  $D\nabla g(U)[V] = -(\lambda_1 Q_1, \dots, \lambda_K Q_K)$, proved via Danskin's envelope
  theorem on the outer objective $g(U)$ (`hasDerivAt_fixedRankOuterObjective`, valid for any
  multiplier domain $S_{\mathrm{dom}}$ including $s \ge 0$ and $\mathbb{R}^m$) and general
  differentiable-curve differentiation of $\nabla g(U)$
  (`hasDerivAt_euclideanGrad_eq_dirDerivEuclideanGrad`).
* Remark 4 and Algorithm 1: candidate primal
  reconstruction $\hat{\mathcal{W}} = \sum_{k=1}^K \lambda_k (\hat{\mathcal{Z}} + A^*(\hat{s}))
  \times_k (U_k U_k^T)$, first-order optimality conditions of the inner problem (7), general
  differentiable-curve differentiation of the optimality residuals
  (`hasDerivAt_firstOrderOptimality_residual`), and the resulting Remark 4 linear system
  (`dirDeriv_firstOrderOptimality_system`) determining $(\dot{\mathcal{Z}}, \dot{s})$.
* Theorem 5 and Appendix C: exact spectral evaluation
  $B_k(\mathcal{Z}, s) = \max_{\Theta_k \in P^{n_k}} \langle M_k, \Theta_k M_k \rangle_F =
  \sigma_1(M_k)^2$, weak min-max duality $G_2(\mathcal{Z}, s) \le G_1(\Theta)$, the exact
  duality gap identity $G_1(\hat{\Theta}) - G_2(\hat{\mathcal{Z}}, \hat{s}) = \Delta$,
  nonnegativity $\Delta \ge 0$, and the suboptimality certificate
  $G_1(\hat{\Theta}) - G_1(\Theta) \le \Delta$ (`theorem_duality_gap`).

## Source correspondence

* `main_arxiv.tex`, Section 5 (lines 244–305) and Appendix C
  (lines 654–686).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_07967

open Matrix
open scoped BigOperators InnerProductSpace MatrixOrder

private theorem hasDerivAt_quad_zero (c₀ c₁ c₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c₀ + t * c₁ - t ^ 2 * c₂) c₁ 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ c₀ + t * c₁) (0 + 1 * c₁) 0 :=
    (hasDerivAt_const (0 : ℝ) c₀).add ((hasDerivAt_id (0 : ℝ)).mul_const c₁)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * c₂) (((2 : ℕ) * (0 : ℝ) ^ (2 - 1)) * c₂) 0 :=
    (hasDerivAt_pow 2 (0 : ℝ)).mul_const c₂
  convert h1.sub h2 using 1
  ring

private theorem linearMap_apply_eq_sum {α β : Type*} [Fintype α] [DecidableEq α]
    (L : (α → ℝ) →ₗ[ℝ] (β → ℝ)) (x : α → ℝ) (b : β) :
    L x b = ∑ a : α, x a * L (Pi.single a 1) b := by
  have hx : x = ∑ a : α, x a • Pi.single a (1 : ℝ) := by
    ext a
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  simp [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem hasDerivAt_linearMap_apply {α β : Type*} [Finite α]
    (L : (α → ℝ) →ₗ[ℝ] (β → ℝ)) {f : ℝ → α → ℝ} {f' : α → ℝ}
    (hf : ∀ a : α, HasDerivAt (fun t : ℝ ↦ f t a) (f' a) 0) (b : β) :
    HasDerivAt (fun t : ℝ ↦ L (f t) b) (L f' b) 0 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hfun : (fun t : ℝ ↦ L (f t) b) =
      fun t : ℝ ↦ ∑ a : α, f t a * L (Pi.single a 1) b := by
    ext t; exact linearMap_apply_eq_sum L (f t) b
  rw [hfun, linearMap_apply_eq_sum L f' b]
  exact HasDerivAt.fun_sum fun a _ ↦ (hf a).mul_const (L (Pi.single a 1) b)

private theorem continuousAt_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) 0) : ContinuousAt (fun t ↦ ∑ i ∈ s, f i t) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem continuousAt_linearMap_apply {α β : Type*} [Finite α]
    (L : (α → ℝ) →ₗ[ℝ] (β → ℝ)) {f : ℝ → α → ℝ}
    (hf : ∀ a : α, ContinuousAt (fun t : ℝ ↦ f t a) 0) (b : β) :
    ContinuousAt (fun t : ℝ ↦ L (f t) b) 0 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have hfun : (fun t : ℝ ↦ L (f t) b) =
      fun t : ℝ ↦ ∑ a : α, f t a * L (Pi.single a 1) b := by
    ext t; exact linearMap_apply_eq_sum L (f t) b
  rw [hfun]
  exact continuousAt_finset_sum _ fun a _ ↦ (hf a).mul continuousAt_const

/-! ### 1. Fixed-rank factorization on the sphere product manifold and strong concavity -/

section FixedRankManifold

variable {K : ℕ} {n r : Fin K → ℕ}

/-- If $U \in S_r^d$ has unit Frobenius norm (`IsUnitFrobenius U`), then $\Theta = U U^T$ lies in
the unit-trace positive-semidefinite spectrahedron $P^d$ (`IsUnitTracePSD (U * Uᵀ)`). -/
theorem isUnitTracePSD_mul_transpose_of_isUnitFrobenius {d r₀ : Type*} [Fintype d] [Fintype r₀]
    {U : Matrix d r₀ ℝ} (hU : IsUnitFrobenius U) :
    IsUnitTracePSD (U * Uᵀ) := by
  rw [isUnitTracePSD_iff]
  refine ⟨?_, ?_⟩
  · have hconj : Uᵀ = Uᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [hconj]
    exact Matrix.posSemidef_self_mul_conjTranspose U
  · rw [← matNormSq_eq_trace_mul_transpose]
    exact isUnitFrobenius_iff.mp hU

/-- For any factor matrix $U \in \mathbb{R}^{d \times r}$, the rank of $U U^T$ is at most $r$. -/
theorem rank_mul_transpose_le {d : Type*} [Fintype d] {r₀ : ℕ} (U : Matrix d (Fin r₀) ℝ) :
    (U * Uᵀ).rank ≤ r₀ := by
  calc (U * Uᵀ).rank ≤ U.rank := Matrix.rank_mul_le_left U Uᵀ
    _ ≤ Fintype.card (Fin r₀) := Matrix.rank_le_card_width U
    _ = r₀ := Fintype.card_fin r₀

/-- If mode-$k$ factor $U_k \in S_{r_k}^{n_k}$ satisfies `IsUnitFrobenius (U k)`, then
$\Theta_k = U_k U_k^T$ (`factorizedTheta U k`) belongs to $P^{n_k}$. -/
theorem isUnitTracePSD_factorizedTheta
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ) {k : Fin K}
    (hUk : IsUnitFrobenius (U k)) :
    IsUnitTracePSD (factorizedTheta U k) := by
  rw [factorizedTheta_def]
  exact isUnitTracePSD_mul_transpose_of_isUnitFrobenius hUk

/-- If $U = (U_1, \dots, U_K)$ is feasible for the outer manifold problem (6)
(, `IsManifoldFeasible U`), then $\Theta_k = U_k U_k^T \in
P^{n_k}$ for every mode $k$ (Theorem 5, , line 297). -/
theorem isUnitTracePSD_factorizedTheta_of_isManifoldFeasible
    {U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ} (hU : IsManifoldFeasible U)
    (k : Fin K) :
    IsUnitTracePSD (factorizedTheta U k) :=
  isUnitTracePSD_factorizedTheta U ((isManifoldFeasible_def U).mp hU k)

/-- Every factorized matrix $\Theta_k = U_k U_k^T$ has rank at most $r_k$
(Section 5, line 246). -/
theorem rank_factorizedTheta_le
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ) (k : Fin K) :
    (factorizedTheta U k).rank ≤ r k := by
  rw [factorizedTheta_def]
  exact rank_mul_transpose_le (U k)

/-- Exact quadratic Taylor expansion of the inner objective `fixedRankInnerObjective` of problem (7)
(, line 252) in $\mathcal{Z}$ around $\hat{\mathcal{Z}}$,
exhibiting the negative-definite quadratic term
$-\frac{1}{4C} \|\mathcal{Z} - \hat{\mathcal{Z}}\|^2 -
\sum_{k=1}^K \frac{\lambda_k}{2} \|U_k^T (Z_k - \hat{Z}_k)\|_F^2$. -/
theorem fixedRankInnerObjective_quadratic_expansion_Z {m : Type*} (C : ℝ) (lam : Fin K → ℝ)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) :
    fixedRankInnerObjective C lam Y_Ω A_adj U Z s =
      fixedRankInnerObjective C lam Y_Ω A_adj U Z_hat s +
        (Matrix.frobeniusInner (Z - Z_hat) Y_Ω -
          (1 / (2 * C)) * Matrix.frobeniusInner Z_hat (Z - Z_hat) -
          ∑ k : Fin K, lam k *
            matInner ((U k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s)))
              ((U k)ᵀ * Matrix.modeUnfold k (Z - Z_hat))) -
        (1 / (4 * C)) * Matrix.frobeniusNorm (Z - Z_hat) ^ 2 -
        ∑ k : Fin K, (lam k / 2) * matNormSq ((U k)ᵀ * Matrix.modeUnfold k (Z - Z_hat)) := by
  have hZ : Matrix.frobeniusInner Z Y_Ω =
      Matrix.frobeniusInner Z_hat Y_Ω + Matrix.frobeniusInner (Z - Z_hat) Y_Ω := by
    rw [← Matrix.frobeniusInner_add_left, add_sub_cancel]
  have hnorm : Matrix.frobeniusNorm Z ^ 2 =
      Matrix.frobeniusNorm Z_hat ^ 2 + 2 * Matrix.frobeniusInner Z_hat (Z - Z_hat) +
        Matrix.frobeniusNorm (Z - Z_hat) ^ 2 := by
    rw [Matrix.sq_frobeniusNorm, Matrix.sq_frobeniusNorm, Matrix.sq_frobeniusNorm]
    conv_lhs => rw [show Z = Z_hat + (Z - Z_hat) by abel]
    rw [Matrix.frobeniusInner_add_left, Matrix.frobeniusInner_add_right,
      Matrix.frobeniusInner_add_right, Matrix.frobeniusInner_comm (Z - Z_hat) Z_hat]
    ring
  have hsum : (∑ k : Fin K, (lam k / 2) *
        matNormSq ((U k)ᵀ * (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s)))) =
      (∑ k : Fin K, (lam k / 2) *
        matNormSq ((U k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s)))) +
      (∑ k : Fin K, lam k *
        matInner ((U k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s)))
          ((U k)ᵀ * Matrix.modeUnfold k (Z - Z_hat))) +
      (∑ k : Fin K, (lam k / 2) * matNormSq ((U k)ᵀ * Matrix.modeUnfold k (Z - Z_hat))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hUk : (U k)ᵀ * (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s)) =
        (U k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s)) +
          (U k)ᵀ * Matrix.modeUnfold k (Z - Z_hat) := by
      rw [← Matrix.mul_add, modeUnfold_sub]
      congr 1; abel
    rw [hUk, matNormSq_add]
    ring
  rw [fixedRankInnerObjective_def, fixedRankInnerObjective_def, hZ, hnorm, hsum]
  ring

/-- Strong concavity upper bound on `fixedRankInnerObjective` in $\mathcal{Z}$ when
$\lambda_k \ge 0$ (Section 5, line 255): the second-order remainder is bounded above by
$-\frac{1}{4C} \|\mathcal{Z} - \hat{\mathcal{Z}}\|^2$. -/
theorem fixedRankInnerObjective_strong_concavity_bound {m : Type*} (C : ℝ)
    {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 ≤ lam k)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) :
    fixedRankInnerObjective C lam Y_Ω A_adj U Z s ≤
      fixedRankInnerObjective C lam Y_Ω A_adj U Z_hat s +
        (Matrix.frobeniusInner (Z - Z_hat) Y_Ω -
          (1 / (2 * C)) * Matrix.frobeniusInner Z_hat (Z - Z_hat) -
          ∑ k : Fin K, lam k *
            matInner ((U k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s)))
              ((U k)ᵀ * Matrix.modeUnfold k (Z - Z_hat))) -
        (1 / (4 * C)) * Matrix.frobeniusNorm (Z - Z_hat) ^ 2 := by
  rw [fixedRankInnerObjective_quadratic_expansion_Z C lam Y_Ω A_adj U Z_hat Z s]
  have hnonneg : 0 ≤ ∑ k : Fin K, (lam k / 2) *
      matNormSq ((U k)ᵀ * Matrix.modeUnfold k (Z - Z_hat)) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (div_nonneg (hlam k) zero_le_two) (matNormSq_nonneg _)
  linarith

end FixedRankManifold

/-! ### 2. Lemma 3: Euclidean gradient and directional derivative -/

section GradAndHessian

variable {K : ℕ} {n r : Fin K → ℕ}

/-- The symmetric part $\mathrm{sym}(X) = \frac{1}{2}(X + X^T)$ of a square matrix $X$
(Lemma 3, , line 270). -/
def symMatrix {d : Type*} (X : Matrix d d ℝ) : Matrix d d ℝ :=
  (1 / 2 : ℝ) • (X + Xᵀ)

/-- Definitional expansion of `symMatrix`. -/
theorem symMatrix_def {d : Type*} (X : Matrix d d ℝ) :
    symMatrix X = (1 / 2 : ℝ) • (X + Xᵀ) := by rfl

/-- Twice the symmetric part satisfies $2\,\mathrm{sym}(X) = X + X^T$. -/
theorem two_smul_symMatrix {d : Type*} (X : Matrix d d ℝ) :
    (2 : ℝ) • symMatrix X = X + Xᵀ := by
  rw [symMatrix_def, smul_smul]
  norm_num

/-- `symMatrix X` is always symmetric. -/
theorem isSymm_symMatrix {d : Type*} (X : Matrix d d ℝ) :
    (symMatrix X).IsSymm := by
  ext i j
  simp [symMatrix_def, mul_add, add_comm]

/-- Transposition leaves `symMatrix X` invariant. -/
@[simp] theorem symMatrix_transpose {d : Type*} (X : Matrix d d ℝ) :
    (symMatrix X)ᵀ = symMatrix X :=
  isSymm_symMatrix X

/-- The mode-$k$ gradient factor
$P_k = (\hat{Z}_k + (A^*(\hat{s}))_k)(\hat{Z}_k + (A^*(\hat{s}))_k)^T U_k$ from Lemma 3
(, line 266). -/
def gradTermP {m : Type*}
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ) (k : Fin K) :
    Matrix (Fin (n k)) (Fin (r k)) ℝ :=
  let M_k := Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)
  (M_k * M_kᵀ) * U k

/-- Definitional expansion of `gradTermP`. -/
theorem gradTermP_def {m : Type*}
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ) (k : Fin K) :
    gradTermP A_adj U Z_hat s_hat k =
      ((Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)) *
        (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat))ᵀ) * U k := by rfl

/-- The Euclidean gradient $\nabla g(U)_k = -\lambda_k P_k$ from Lemma 3
(, lines 263–266). -/
def euclideanGrad {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ) (k : Fin K) :
    Matrix (Fin (n k)) (Fin (r k)) ℝ :=
  (-lam k) • gradTermP A_adj U Z_hat s_hat k

/-- Definitional expansion of `euclideanGrad`. -/
theorem euclideanGrad_def {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ) (k : Fin K) :
    euclideanGrad lam A_adj U Z_hat s_hat k =
      (-lam k) • gradTermP A_adj U Z_hat s_hat k := by rfl

/-- The mode-$k$ directional-derivative factor
$Q_k = (\hat{Z}_k + (A^*(\hat{s}))_k)(\hat{Z}_k + (A^*(\hat{s}))_k)^T V_k +
2\,\mathrm{sym}((\dot{Z}_k + (A^*(\dot{s}))_k)(\hat{Z}_k + (A^*(\hat{s}))_k)^T) U_k$
from Lemma 3 (, line 270). -/
def hessianTermQ {m : Type*}
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ)
    (V : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_dot : ((k : Fin K) → Fin (n k)) → ℝ) (s_dot : m → ℝ) (k : Fin K) :
    Matrix (Fin (n k)) (Fin (r k)) ℝ :=
  let M_k := Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)
  let M_dot_k := Matrix.modeUnfold k Z_dot + Matrix.modeUnfold k (A_adj s_dot)
  (M_k * M_kᵀ) * V k + ((2 : ℝ) • symMatrix (M_dot_k * M_kᵀ)) * U k

/-- Definitional expansion of `hessianTermQ`. -/
theorem hessianTermQ_def {m : Type*}
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ)
    (V : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_dot : ((k : Fin K) → Fin (n k)) → ℝ) (s_dot : m → ℝ) (k : Fin K) :
    hessianTermQ A_adj U Z_hat s_hat V Z_dot s_dot k =
      ((Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)) *
        (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat))ᵀ) * V k +
      ((2 : ℝ) • symMatrix ((Matrix.modeUnfold k Z_dot + Matrix.modeUnfold k (A_adj s_dot)) *
        (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat))ᵀ)) * U k := by rfl

/-- The directional derivative $D\nabla g(U)[V]_k = -\lambda_k Q_k$ of the Euclidean gradient
from Lemma 3 (, lines 267–270). -/
def dirDerivEuclideanGrad {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ)
    (V : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_dot : ((k : Fin K) → Fin (n k)) → ℝ) (s_dot : m → ℝ) (k : Fin K) :
    Matrix (Fin (n k)) (Fin (r k)) ℝ :=
  (-lam k) • hessianTermQ A_adj U Z_hat s_hat V Z_dot s_dot k

/-- Definitional expansion of `dirDerivEuclideanGrad`. -/
theorem dirDerivEuclideanGrad_def {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ)
    (V : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_dot : ((k : Fin K) → Fin (n k)) → ℝ) (s_dot : m → ℝ) (k : Fin K) :
    dirDerivEuclideanGrad lam A_adj U Z_hat s_hat V Z_dot s_dot k =
      (-lam k) • hessianTermQ A_adj U Z_hat s_hat V Z_dot s_dot k := by rfl

private theorem matInner_transpose_mul_eq_gram_mul {d T r₀ : Type*} [Fintype d] [Fintype T]
    [Fintype r₀] (M : Matrix d T ℝ) (U V : Matrix d r₀ ℝ) :
    matInner (Uᵀ * M) (Vᵀ * M) = matInner ((M * Mᵀ) * U) V := by
  rw [← matInner_transpose (Uᵀ * M) (Vᵀ * M)]
  simp only [transpose_mul, transpose_transpose]
  rw [matInner_mul_left, matInner_mul_left]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- Exact second-order perturbation identity in $U$ along $V$ for `fixedRankInnerObjective`
(Lemma 3, , lines 261–266):
$$g(U + tV; \hat{\mathcal{Z}}, \hat{s}) = g(U; \hat{\mathcal{Z}}, \hat{s}) +
t \sum_{k=1}^K \langle \nabla g(U)_k, V_k \rangle_F -
t^2 \sum_{k=1}^K \frac{\lambda_k}{2} \|V_k^T (\hat{Z}_k + (A^*(\hat{s}))_k)\|_F^2.$$ -/
theorem fixedRankInnerObjective_add_smul_U {m : Type*} (C : ℝ) (lam : Fin K → ℝ)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U V : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ) (t : ℝ) :
    fixedRankInnerObjective C lam Y_Ω A_adj (fun k ↦ U k + t • V k) Z_hat s_hat =
      fixedRankInnerObjective C lam Y_Ω A_adj U Z_hat s_hat +
        t * (∑ k : Fin K, matInner (euclideanGrad lam A_adj U Z_hat s_hat k) (V k)) -
        t ^ 2 * ∑ k : Fin K, (lam k / 2) *
          matNormSq ((V k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat))) := by
  rw [fixedRankInnerObjective_def, fixedRankInnerObjective_def, Finset.mul_sum, Finset.mul_sum]
  have hsum : (∑ k : Fin K, (lam k / 2) *
        matNormSq ((U k + t • V k)ᵀ *
          (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)))) =
      (∑ k : Fin K, (lam k / 2) *
        matNormSq ((U k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)))) -
      (∑ k : Fin K, t * matInner (euclideanGrad lam A_adj U Z_hat s_hat k) (V k)) +
      (∑ k : Fin K, t ^ 2 * ((lam k / 2) *
        matNormSq ((V k)ᵀ *
          (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat))))) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    set M_k := Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)
    have hexp : (U k + t • V k)ᵀ * M_k = (U k)ᵀ * M_k + t • ((V k)ᵀ * M_k) := by
      rw [transpose_add, transpose_smul, Matrix.add_mul, Matrix.smul_mul]
    rw [hexp, matNormSq_add, matInner_smul_right, matNormSq_smul,
      matInner_transpose_mul_eq_gram_mul M_k (U k) (V k), euclideanGrad_def, gradTermP_def,
      matInner_smul_left]
    ring
  rw [hsum]
  ring

/-- **Lemma 3 (, part 1)**: the directional derivative of
$U \mapsto \mathrm{fixedRankInnerObjective}\; C\; \mathrm{lam}\; \mathcal{Y}_\Omega\; A^*\; U\;
\hat{\mathcal{Z}}\; \hat{s}$ at $U$ along $V$ equals
$\sum_{k=1}^K \langle \nabla g(U)_k, V_k \rangle_F$. -/
theorem hasDerivAt_fixedRankInnerObjective_along_U {m : Type*} (C : ℝ) (lam : Fin K → ℝ)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U V : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        fixedRankInnerObjective C lam Y_Ω A_adj (fun k ↦ U k + t • V k) Z_hat s_hat)
      (∑ k : Fin K, matInner (euclideanGrad lam A_adj U Z_hat s_hat k) (V k)) 0 := by
  have hfun : (fun t : ℝ ↦
        fixedRankInnerObjective C lam Y_Ω A_adj (fun k ↦ U k + t • V k) Z_hat s_hat) =
      fun t : ℝ ↦
        fixedRankInnerObjective C lam Y_Ω A_adj U Z_hat s_hat +
          t * (∑ k : Fin K, matInner (euclideanGrad lam A_adj U Z_hat s_hat k) (V k)) -
          t ^ 2 * ∑ k : Fin K, (lam k / 2) *
            matNormSq ((V k)ᵀ *
              (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat))) := by
    ext t
    exact fixedRankInnerObjective_add_smul_U C lam Y_Ω A_adj U V Z_hat s_hat t
  rw [hfun]
  exact hasDerivAt_quad_zero _ _ _

private theorem neg_smul_gram_add_smul {d T r₀ : Type*} [Fintype d] [Fintype T]
    (lam_k t : ℝ) (M M_dot : Matrix d T ℝ) (U_k V_k : Matrix d r₀ ℝ) :
    (-lam_k) • (((M + t • M_dot) * (M + t • M_dot)ᵀ) * (U_k + t • V_k)) =
      (-lam_k) • ((M * Mᵀ) * U_k) +
        t • ((-lam_k) • ((M * Mᵀ) * V_k + ((2 : ℝ) • symMatrix (M_dot * Mᵀ)) * U_k)) +
        t ^ 2 • ((-lam_k) •
          (((2 : ℝ) • symMatrix (M_dot * Mᵀ)) * V_k + (M_dot * M_dotᵀ) * U_k)) +
        t ^ 3 • ((-lam_k) • ((M_dot * M_dotᵀ) * V_k)) := by
  have hsym : (2 : ℝ) • symMatrix (M_dot * Mᵀ) = M_dot * Mᵀ + M * M_dotᵀ := by
    rw [two_smul_symMatrix, transpose_mul, transpose_transpose]
  rw [hsym, transpose_add, transpose_smul]
  ext i j
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact cubic expansion of `euclideanGrad` along a first-order perturbation
$(U + tV, \hat{\mathcal{Z}} + t\dot{\mathcal{Z}}, \hat{s} + t\dot{s})$, isolating the linear term
`dirDerivEuclideanGrad` from Lemma 3 (, lines 267–270). -/
theorem euclideanGrad_add_smul {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U V : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat Z_dot : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat s_dot : m → ℝ)
    (k : Fin K) (t : ℝ) :
    let M_k := Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)
    let M_dot_k := Matrix.modeUnfold k Z_dot + Matrix.modeUnfold k (A_adj s_dot)
    euclideanGrad lam A_adj (fun k' ↦ U k' + t • V k')
        (Z_hat + t • Z_dot) (s_hat + t • s_dot) k =
      euclideanGrad lam A_adj U Z_hat s_hat k +
        t • dirDerivEuclideanGrad lam A_adj U Z_hat s_hat V Z_dot s_dot k +
        t ^ 2 • ((-lam k) •
          (((2 : ℝ) • symMatrix (M_dot_k * M_kᵀ)) * V k + (M_dot_k * M_dot_kᵀ) * U k)) +
        t ^ 3 • ((-lam k) • ((M_dot_k * M_dot_kᵀ) * V k)) := by
  intro M_k M_dot_k
  have hM : Matrix.modeUnfold k (Z_hat + t • Z_dot) +
      Matrix.modeUnfold k (A_adj (s_hat + t • s_dot)) = M_k + t • M_dot_k := by
    rw [map_add, map_smul, modeUnfold_add, modeUnfold_smul, modeUnfold_add, modeUnfold_smul]
    dsimp [M_k, M_dot_k]
    ext i j
    simp [Matrix.add_apply, Matrix.smul_apply]
    ring
  rw [euclideanGrad_def, gradTermP_def, hM, euclideanGrad_def, gradTermP_def,
    dirDerivEuclideanGrad_def, hessianTermQ_def]
  exact neg_smul_gram_add_smul (lam k) t M_k M_dot_k (U k) (V k)

/-- **Lemma 3 (, part 2)**: along any differentiable curve
$t \mapsto (\mathcal{Z}(t), s(t))$ with $\mathcal{Z}(0) = \hat{\mathcal{Z}}$,
$s(0) = \hat{s}$, $\mathcal{Z}'(0) = \dot{\mathcal{Z}}$, and $s'(0) = \dot{s}$, the entrywise
directional derivative of the Euclidean gradient $\nabla g(U + tV)$ at $t = 0$ is given by
$D\nabla g(U)[V]_k = -\lambda_k Q_k$ (`dirDerivEuclideanGrad`). -/
theorem hasDerivAt_euclideanGrad_eq_dirDerivEuclideanGrad {m : Type*} [Finite m]
    (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U V : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    {Z : ℝ → ((k : Fin K) → Fin (n k)) → ℝ} {s : ℝ → m → ℝ}
    {Z_hat Z_dot : ((k : Fin K) → Fin (n k)) → ℝ} {s_hat s_dot : m → ℝ}
    (hZ0 : Z 0 = Z_hat) (hs0 : s 0 = s_hat)
    (hZ : ∀ idx, HasDerivAt (fun t : ℝ ↦ Z t idx) (Z_dot idx) 0)
    (hs : ∀ p, HasDerivAt (fun t : ℝ ↦ s t p) (s_dot p) 0)
    (k : Fin K) (i : Fin (n k)) (j : Fin (r k)) :
    HasDerivAt
      (fun t : ℝ ↦
        euclideanGrad lam A_adj (fun k' ↦ U k' + t • V k') (Z t) (s t) k i j)
      (dirDerivEuclideanGrad lam A_adj U Z_hat s_hat V Z_dot s_dot k i j) 0 := by
  let M : ℝ → Matrix (Fin (n k)) ((j' : {j' : Fin K // j' ≠ k}) → Fin (n j')) ℝ :=
    fun t ↦ Matrix.modeUnfold k (Z t) + Matrix.modeUnfold k (A_adj (s t))
  let M₀ := Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)
  let M' := Matrix.modeUnfold k Z_dot + Matrix.modeUnfold k (A_adj s_dot)
  have hM0 : M 0 = M₀ := by simp [M, M₀, hZ0, hs0]
  have hM_deriv : ∀ a b, HasDerivAt (fun t : ℝ ↦ M t a b) (M' a b) 0 := fun a b ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ Matrix.modeUnfold k (Z t) a b)
        (Matrix.modeUnfold k Z_dot a b) 0 := hZ _
    have h2 : HasDerivAt (fun t : ℝ ↦ Matrix.modeUnfold k (A_adj (s t)) a b)
        (Matrix.modeUnfold k (A_adj s_dot) a b) 0 :=
      hasDerivAt_linearMap_apply A_adj hs _
    exact h1.fun_add h2
  have hU_deriv : ∀ a b, HasDerivAt (fun t : ℝ ↦ (U k + t • V k) a b) (V k a b) 0 := fun a b ↦ by
    have h1 := (hasDerivAt_const (0 : ℝ) (U k a b)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (V k a b))
    simpa [Matrix.add_apply, Matrix.smul_apply] using h1
  have hMM : ∀ a c, HasDerivAt (fun t : ℝ ↦ (M t * (M t)ᵀ) a c)
      ((M' * M₀ᵀ + M₀ * M'ᵀ) a c) 0 := fun a c ↦ by
    have hfun : (fun t : ℝ ↦ (M t * (M t)ᵀ) a c) =
        fun t : ℝ ↦ ∑ b, M t a b * M t c b := by
      ext t; simp [Matrix.mul_apply]
    rw [hfun]
    refine (HasDerivAt.fun_sum fun b _ ↦ (hM_deriv a b).fun_mul (hM_deriv c b)).congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have ha : M 0 a b = M₀ a b := congrFun (congrFun hM0 a) b
    have hc : M 0 c b = M₀ c b := congrFun (congrFun hM0 c) b
    rw [ha, hc]
  have hP : HasDerivAt (fun t : ℝ ↦ ((M t * (M t)ᵀ) * (U k + t • V k)) i j)
      (((M₀ * M₀ᵀ) * V k + (M' * M₀ᵀ + M₀ * M'ᵀ) * U k) i j) 0 := by
    have hfun : (fun t : ℝ ↦ ((M t * (M t)ᵀ) * (U k + t • V k)) i j) =
        fun t : ℝ ↦ ∑ c, (M t * (M t)ᵀ) i c * (U k + t • V k) c j := by
      ext t; simp [Matrix.mul_apply]
    rw [hfun]
    refine (HasDerivAt.fun_sum fun c _ ↦ (hMM i c).fun_mul (hU_deriv c j)).congr_deriv ?_
    simp only [Matrix.add_apply, Matrix.mul_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp only [hM0, zero_smul, Matrix.zero_apply, add_zero]; ring
  have hfinal := hP.const_mul (-lam k)
  convert hfinal using 1
  · ext t
    simp [euclideanGrad_def, gradTermP_def, M]
  · rw [dirDerivEuclideanGrad_def, hessianTermQ_def, two_smul_symMatrix,
      transpose_mul, transpose_transpose]
    simp [M₀, M']

end GradAndHessian

/-! ### 3. Remark 4 and Algorithm 1 -/

section Remark4AndAlgorithm1

variable {K : ℕ} {n r : Fin K → ℕ}

/-- The candidate primal tensor output by Algorithm 1 (, line 281):
$$\hat{\mathcal{W}}(U, \hat{\mathcal{Z}}, \hat{s}) =
\sum_{k=1}^K \lambda_k (\hat{\mathcal{Z}} + A^*(\hat{s})) \times_k (U_k U_k^T).$$ -/
def algorithmCandidateTensor {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ) :
    ((k : Fin K) → Fin (n k)) → ℝ :=
  primalDualReconstruction lam A_adj (factorizedTheta U) Z_hat s_hat

/-- Definitional expansion of `algorithmCandidateTensor`. -/
theorem algorithmCandidateTensor_def {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ) :
    algorithmCandidateTensor lam A_adj U Z_hat s_hat =
      primalDualReconstruction lam A_adj (factorizedTheta U) Z_hat s_hat := by rfl

/-- Adjoint identity relating the mode-wise factorized inner products to the tensor Frobenius inner
product with `algorithmCandidateTensor`:
$$\sum_{k=1}^K \lambda_k \langle U_k^T (\hat{Z}_k + (A^*(\hat{s}))_k), U_k^T X_k \rangle_F =
\langle \hat{\mathcal{W}}(U, \hat{\mathcal{Z}}, \hat{s}), \mathcal{X} \rangle.$$ -/
theorem sum_lam_matInner_eq_frobeniusInner_algorithmCandidateTensor {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ)
    (X : ((k : Fin K) → Fin (n k)) → ℝ) :
    (∑ k : Fin K, lam k *
      matInner ((U k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)))
        ((U k)ᵀ * Matrix.modeUnfold k X)) =
      Matrix.frobeniusInner (algorithmCandidateTensor lam A_adj U Z_hat s_hat) X := by
  rw [algorithmCandidateTensor_def, primalDualReconstruction_def]
  have hsum : Matrix.frobeniusInner
      (∑ k : Fin K, primalDualComponent lam A_adj (factorizedTheta U) Z_hat s_hat k) X =
      ∑ k : Fin K,
        Matrix.frobeniusInner
          (primalDualComponent lam A_adj (factorizedTheta U) Z_hat s_hat k) X := by
    simp only [Matrix.frobeniusInner_def, Finset.sum_apply, Finset.sum_mul]
    exact Finset.sum_comm
  rw [hsum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [primalDualComponent_def, Matrix.frobeniusInner_smul_left, ← matInner_modeUnfold k,
    modeUnfold_modeEndo, modeUnfold_add, factorizedTheta_def,
    matInner_mul_left (U k)ᵀ, matInner_mul_left (U k * (U k)ᵀ)]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- First-order optimality conditions of the strongly concave inner maximization problem (7)
(, Remark 4 , lines 273–275) at
$(\hat{\mathcal{Z}}, \hat{s})$:
$$\hat{\mathcal{Z}} \in \mathcal{C}(\Omega), \quad
\left(\mathcal{Y}_\Omega - \frac{1}{2C}\hat{\mathcal{Z}} -
\hat{\mathcal{W}}(U, \hat{\mathcal{Z}}, \hat{s})\right)_\Omega = 0, \quad
A\left(\hat{\mathcal{W}}(U, \hat{\mathcal{Z}}, \hat{s})\right) = 0.$$ -/
def IsInnerStationary {m : Type*} (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ))
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ) : Prop :=
  Z_hat ∈ obsSubspace Ω ∧
    obsProj Ω (Y_Ω - (1 / (2 * C)) • Z_hat -
      algorithmCandidateTensor lam A_adj U Z_hat s_hat) = 0 ∧
    A (algorithmCandidateTensor lam A_adj U Z_hat s_hat) = 0

/-- Definitional expansion of `IsInnerStationary`. -/
theorem isInnerStationary_def {m : Type*} (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ))
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ) :
    IsInnerStationary C lam Ω Y_Ω A A_adj U Z_hat s_hat ↔
      Z_hat ∈ obsSubspace Ω ∧
        obsProj Ω (Y_Ω - (1 / (2 * C)) • Z_hat -
          algorithmCandidateTensor lam A_adj U Z_hat s_hat) = 0 ∧
        A (algorithmCandidateTensor lam A_adj U Z_hat s_hat) = 0 := Iff.rfl

/-- Directional derivative of $(\mathcal{Z}, s) \mapsto
\mathrm{fixedRankInnerObjective}\; C\; \mathrm{lam}\; \mathcal{Y}_\Omega\; A^*\; U\;
\mathcal{Z}\; s$ at $(\hat{\mathcal{Z}}, \hat{s})$ along $(\delta\mathcal{Z}, \delta s)$ with
$\delta\mathcal{Z} \in \mathcal{C}(\Omega)$:
$$\left\langle \delta\mathcal{Z}, \left(\mathcal{Y}_\Omega - \frac{1}{2C}\hat{\mathcal{Z}} -
\hat{\mathcal{W}}(U, \hat{\mathcal{Z}}, \hat{s})\right)_\Omega \right\rangle -
\delta s \cdot A\left(\hat{\mathcal{W}}(U, \hat{\mathcal{Z}}, \hat{s})\right).$$ -/
theorem hasDerivAt_fixedRankInnerObjective_along_Zs {m : Type*} [Fintype m]
    (C : ℝ) (lam : Fin K → ℝ) (Ω : Set ((k : Fin K) → Fin (n k)))
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ))
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (hA : IsStructuralAdjoint A A_adj)
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat δZ : ((k : Fin K) → Fin (n k)) → ℝ) (hδZ : δZ ∈ obsSubspace Ω)
    (s_hat δs : m → ℝ) :
    HasDerivAt
      (fun t : ℝ ↦
        fixedRankInnerObjective C lam Y_Ω A_adj U (Z_hat + t • δZ) (s_hat + t • δs))
      (Matrix.frobeniusInner δZ
        (obsProj Ω (Y_Ω - (1 / (2 * C)) • Z_hat -
          algorithmCandidateTensor lam A_adj U Z_hat s_hat)) -
        δs ⬝ᵥ A (algorithmCandidateTensor lam A_adj U Z_hat s_hat)) 0 := by
  have hA' := (isStructuralAdjoint_def A A_adj).mp hA
  set c₀ := fixedRankInnerObjective C lam Y_Ω A_adj U Z_hat s_hat
  set c₁ := Matrix.frobeniusInner δZ
    (obsProj Ω (Y_Ω - (1 / (2 * C)) • Z_hat -
      algorithmCandidateTensor lam A_adj U Z_hat s_hat)) -
    δs ⬝ᵥ A (algorithmCandidateTensor lam A_adj U Z_hat s_hat)
  set c₂ := (1 / (4 * C)) * Matrix.frobeniusNorm δZ ^ 2 +
    ∑ k : Fin K, (lam k / 2) *
      matNormSq ((U k)ᵀ * (Matrix.modeUnfold k δZ + Matrix.modeUnfold k (A_adj δs)))
  have hfun : (fun t : ℝ ↦
        fixedRankInnerObjective C lam Y_Ω A_adj U (Z_hat + t • δZ) (s_hat + t • δs)) =
      fun t : ℝ ↦ c₀ + t * c₁ - t ^ 2 * c₂ := by
    ext t
    have hZ : Matrix.frobeniusInner (Z_hat + t • δZ) Y_Ω =
        Matrix.frobeniusInner Z_hat Y_Ω + t * Matrix.frobeniusInner δZ Y_Ω := by
      rw [Matrix.frobeniusInner_add_left, Matrix.frobeniusInner_smul_left]
    have hnorm : Matrix.frobeniusNorm (Z_hat + t • δZ) ^ 2 =
        Matrix.frobeniusNorm Z_hat ^ 2 + 2 * t * Matrix.frobeniusInner δZ Z_hat +
          t ^ 2 * Matrix.frobeniusNorm δZ ^ 2 := by
      rw [Matrix.sq_frobeniusNorm, Matrix.sq_frobeniusNorm, Matrix.sq_frobeniusNorm,
        Matrix.frobeniusInner_add_left, Matrix.frobeniusInner_add_right,
        Matrix.frobeniusInner_add_right, Matrix.frobeniusInner_smul_left,
        Matrix.frobeniusInner_smul_right, Matrix.frobeniusInner_smul_left,
        Matrix.frobeniusInner_smul_right, Matrix.frobeniusInner_comm Z_hat δZ]
      ring
    have hsum : (∑ k : Fin K, (lam k / 2) *
          matNormSq ((U k)ᵀ *
            (Matrix.modeUnfold k (Z_hat + t • δZ) +
              Matrix.modeUnfold k (A_adj (s_hat + t • δs))))) =
        (∑ k : Fin K, (lam k / 2) *
          matNormSq ((U k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)))) +
        t * (∑ k : Fin K, lam k *
          matInner ((U k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)))
            ((U k)ᵀ * Matrix.modeUnfold k (δZ + A_adj δs))) +
        t ^ 2 * (∑ k : Fin K, (lam k / 2) *
          matNormSq ((U k)ᵀ * (Matrix.modeUnfold k δZ + Matrix.modeUnfold k (A_adj δs)))) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have h1 : Matrix.modeUnfold k (Z_hat + t • δZ) +
            Matrix.modeUnfold k (A_adj (s_hat + t • δs)) =
          (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)) +
            t • Matrix.modeUnfold k (δZ + A_adj δs) := by
        rw [map_add, map_smul, modeUnfold_add, modeUnfold_smul, modeUnfold_add, modeUnfold_smul,
          modeUnfold_add]
        ext i j
        simp [Matrix.add_apply, Matrix.smul_apply]
        ring
      have hUk : (U k)ᵀ * (Matrix.modeUnfold k (Z_hat + t • δZ) +
            Matrix.modeUnfold k (A_adj (s_hat + t • δs))) =
          (U k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)) +
            t • ((U k)ᵀ * Matrix.modeUnfold k (δZ + A_adj δs)) := by
        rw [h1, Matrix.mul_add, Matrix.mul_smul]
      rw [hUk, matNormSq_add, matInner_smul_right, matNormSq_smul, modeUnfold_add]
      ring
    have hlin : Matrix.frobeniusInner δZ Y_Ω -
        (1 / (2 * C)) * Matrix.frobeniusInner δZ Z_hat -
        (∑ k : Fin K, lam k *
          matInner ((U k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)))
            ((U k)ᵀ * Matrix.modeUnfold k (δZ + A_adj δs))) = c₁ := by
      rw [sum_lam_matInner_eq_frobeniusInner_algorithmCandidateTensor,
        Matrix.frobeniusInner_add_right,
        Matrix.frobeniusInner_comm (algorithmCandidateTensor lam A_adj U Z_hat s_hat) δZ,
        Matrix.frobeniusInner_comm (algorithmCandidateTensor lam A_adj U Z_hat s_hat) (A_adj δs),
        ← hA' δs (algorithmCandidateTensor lam A_adj U Z_hat s_hat)]
      have hproj : Matrix.frobeniusInner δZ
          (obsProj Ω (Y_Ω - (1 / (2 * C)) • Z_hat -
            algorithmCandidateTensor lam A_adj U Z_hat s_hat)) =
          Matrix.frobeniusInner δZ Y_Ω - (1 / (2 * C)) * Matrix.frobeniusInner δZ Z_hat -
            Matrix.frobeniusInner δZ (algorithmCandidateTensor lam A_adj U Z_hat s_hat) := by
        rw [← frobeniusInner_eq_obsProj_right_of_mem_obsSubspace hδZ,
          Matrix.frobeniusInner_sub_right, Matrix.frobeniusInner_sub_right,
          Matrix.frobeniusInner_smul_right]
      dsimp [c₁]
      linarith
    rw [fixedRankInnerObjective_def, hZ, hnorm, hsum]
    dsimp [c₀, c₂]
    rw [fixedRankInnerObjective_def, ← hlin]
    ring
  rw [hfun]
  exact hasDerivAt_quad_zero c₀ c₁ c₂

/-- If $(\hat{\mathcal{Z}}, \hat{s})$ satisfies the first-order optimality conditions
`IsInnerStationary` and $C > 0$, $\lambda_k \ge 0$, then $(\hat{\mathcal{Z}}, \hat{s})$ is a global
maximizer of `fixedRankInnerObjective` over $(\mathcal{Z}, s) \in \mathcal{C}(\Omega) \times
\mathbb{R}^m$. -/
theorem fixedRankInnerObjective_le_of_isInnerStationary {m : Type*} [Fintype m]
    {C : ℝ} (hC : 0 < C) {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 ≤ lam k)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ))
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (hA : IsStructuralAdjoint A A_adj)
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    {Z_hat : ((k : Fin K) → Fin (n k)) → ℝ} {s_hat : m → ℝ}
    (hstat : IsInnerStationary C lam Ω Y_Ω A A_adj U Z_hat s_hat)
    {Z : ((k : Fin K) → Fin (n k)) → ℝ} (hZ : Z ∈ obsSubspace Ω) (s : m → ℝ) :
    fixedRankInnerObjective C lam Y_Ω A_adj U Z s ≤
      fixedRankInnerObjective C lam Y_Ω A_adj U Z_hat s_hat := by
  have hA' := (isStructuralAdjoint_def A A_adj).mp hA
  have hstat' := (isInnerStationary_def C lam Ω Y_Ω A A_adj U Z_hat s_hat).mp hstat
  have hδZ : Z - Z_hat ∈ obsSubspace Ω := by
    rw [mem_obsSubspace_iff, obsProj_sub, ← mem_obsSubspace_iff.mp hZ,
      ← mem_obsSubspace_iff.mp hstat'.1]
  set c₀ := fixedRankInnerObjective C lam Y_Ω A_adj U Z_hat s_hat
  set c₁ := Matrix.frobeniusInner (Z - Z_hat)
    (obsProj Ω (Y_Ω - (1 / (2 * C)) • Z_hat -
      algorithmCandidateTensor lam A_adj U Z_hat s_hat)) -
    (s - s_hat) ⬝ᵥ A (algorithmCandidateTensor lam A_adj U Z_hat s_hat)
  have hc₁ : c₁ = 0 := by
    dsimp [c₁]
    rw [hstat'.2.1, hstat'.2.2, Matrix.frobeniusInner_zero_right, dotProduct_zero, sub_zero]
  have hquad : fixedRankInnerObjective C lam Y_Ω A_adj U Z s =
      c₀ + c₁ - ((1 / (4 * C)) * Matrix.frobeniusNorm (Z - Z_hat) ^ 2 +
        ∑ k : Fin K, (lam k / 2) *
          matNormSq ((U k)ᵀ *
            (Matrix.modeUnfold k (Z - Z_hat) + Matrix.modeUnfold k (A_adj (s - s_hat))))) := by
    have hZ_inner : Matrix.frobeniusInner Z Y_Ω =
        Matrix.frobeniusInner Z_hat Y_Ω + Matrix.frobeniusInner (Z - Z_hat) Y_Ω := by
      rw [← Matrix.frobeniusInner_add_left, add_sub_cancel]
    have hnorm : Matrix.frobeniusNorm Z ^ 2 =
        Matrix.frobeniusNorm Z_hat ^ 2 + 2 * Matrix.frobeniusInner (Z - Z_hat) Z_hat +
          Matrix.frobeniusNorm (Z - Z_hat) ^ 2 := by
      rw [Matrix.sq_frobeniusNorm, Matrix.sq_frobeniusNorm, Matrix.sq_frobeniusNorm]
      conv_lhs => rw [show Z = Z_hat + (Z - Z_hat) by abel]
      rw [Matrix.frobeniusInner_add_left, Matrix.frobeniusInner_add_right,
        Matrix.frobeniusInner_add_right, Matrix.frobeniusInner_comm Z_hat (Z - Z_hat)]
      ring
    have hsum : (∑ k : Fin K, (lam k / 2) *
          matNormSq ((U k)ᵀ * (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s)))) =
        (∑ k : Fin K, (lam k / 2) *
          matNormSq ((U k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)))) +
        (∑ k : Fin K, lam k *
          matInner ((U k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)))
            ((U k)ᵀ * Matrix.modeUnfold k ((Z - Z_hat) + A_adj (s - s_hat)))) +
        (∑ k : Fin K, (lam k / 2) *
          matNormSq ((U k)ᵀ *
            (Matrix.modeUnfold k (Z - Z_hat) + Matrix.modeUnfold k (A_adj (s - s_hat))))) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hUk : (U k)ᵀ * (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s)) =
          (U k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)) +
            (U k)ᵀ * Matrix.modeUnfold k ((Z - Z_hat) + A_adj (s - s_hat)) := by
        rw [← Matrix.mul_add, modeUnfold_add, modeUnfold_sub, map_sub, modeUnfold_sub]
        congr 1; abel
      rw [hUk, matNormSq_add, modeUnfold_add]
      ring
    have hlin : Matrix.frobeniusInner (Z - Z_hat) Y_Ω -
        (1 / (2 * C)) * Matrix.frobeniusInner (Z - Z_hat) Z_hat -
        (∑ k : Fin K, lam k *
          matInner ((U k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)))
            ((U k)ᵀ * Matrix.modeUnfold k ((Z - Z_hat) + A_adj (s - s_hat)))) = c₁ := by
      rw [sum_lam_matInner_eq_frobeniusInner_algorithmCandidateTensor,
        Matrix.frobeniusInner_add_right,
        Matrix.frobeniusInner_comm (algorithmCandidateTensor lam A_adj U Z_hat s_hat) (Z - Z_hat),
        Matrix.frobeniusInner_comm (algorithmCandidateTensor lam A_adj U Z_hat s_hat),
        ← hA' (s - s_hat) (algorithmCandidateTensor lam A_adj U Z_hat s_hat)]
      have hproj : Matrix.frobeniusInner (Z - Z_hat)
          (obsProj Ω (Y_Ω - (1 / (2 * C)) • Z_hat -
            algorithmCandidateTensor lam A_adj U Z_hat s_hat)) =
          Matrix.frobeniusInner (Z - Z_hat) Y_Ω -
            (1 / (2 * C)) * Matrix.frobeniusInner (Z - Z_hat) Z_hat -
            Matrix.frobeniusInner (Z - Z_hat)
              (algorithmCandidateTensor lam A_adj U Z_hat s_hat) := by
        rw [← frobeniusInner_eq_obsProj_right_of_mem_obsSubspace hδZ,
          Matrix.frobeniusInner_sub_right, Matrix.frobeniusInner_sub_right,
          Matrix.frobeniusInner_smul_right]
      dsimp [c₁]
      linarith
    rw [fixedRankInnerObjective_def, hZ_inner, hnorm, hsum]
    dsimp [c₀]
    rw [fixedRankInnerObjective_def, ← hlin]
    ring
  have hnonneg1 : 0 ≤ (1 / (4 * C)) * Matrix.frobeniusNorm (Z - Z_hat) ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hnonneg2 : 0 ≤ ∑ k : Fin K, (lam k / 2) *
      matNormSq ((U k)ᵀ *
        (Matrix.modeUnfold k (Z - Z_hat) + Matrix.modeUnfold k (A_adj (s - s_hat)))) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (div_nonneg (hlam k) zero_le_two) (matNormSq_nonneg _)
  rw [hquad, hc₁]
  linarith

/-- **Lemma 3 (, part 1 — Danskin Envelope Theorem for $g(U)$)**:
For any dual multiplier domain $S_{\mathrm{dom}} \subseteq \mathbb{R}^m$ (including both the
nonnegative cone $\{s : s \ge 0\}$ for $A(\mathcal{W}) \ge 0$ and $\mathbb{R}^m$ for
$A(\mathcal{W}) = 0$), if $t \mapsto (\mathcal{Z}(t), s(t)) \in \mathcal{C}(\Omega) \times
S_{\mathrm{dom}}$ is a maximizer curve for `fixedRankInnerObjective` along $U + tV$ that is
continuous at $t = 0$, then the outer objective $g(U) = \mathrm{fixedRankOuterObjective}$ has
directional derivative at $t = 0$ equal to
$$\sum_{k=1}^K \langle \nabla g(U)_k, V_k \rangle_F,$$
evaluated at $(\hat{\mathcal{Z}}, \hat{s}) = (\mathcal{Z}(0), s(0))$. -/
theorem hasDerivAt_fixedRankOuterObjective {m : Type*} [Finite m]
    (C : ℝ) (lam : Fin K → ℝ) (Ω : Set ((k : Fin K) → Fin (n k)))
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (S_dom : Set (m → ℝ))
    (U V : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    {Z : ℝ → ((k : Fin K) → Fin (n k)) → ℝ} {s : ℝ → m → ℝ}
    (hZ_mem : ∀ t : ℝ, Z t ∈ obsSubspace Ω)
    (hs_mem : ∀ t : ℝ, s t ∈ S_dom)
    (hmax : ∀ (t : ℝ) (Z' : ((k : Fin K) → Fin (n k)) → ℝ) (s' : m → ℝ),
      Z' ∈ obsSubspace Ω → s' ∈ S_dom →
      fixedRankInnerObjective C lam Y_Ω A_adj (fun k ↦ U k + t • V k) Z' s' ≤
        fixedRankInnerObjective C lam Y_Ω A_adj (fun k ↦ U k + t • V k) (Z t) (s t))
    (hZ_cont : ∀ idx, ContinuousAt (fun t : ℝ ↦ Z t idx) 0)
    (hs_cont : ∀ p, ContinuousAt (fun t : ℝ ↦ s t p) 0) :
    HasDerivAt
      (fun t : ℝ ↦ fixedRankOuterObjective C lam Ω Y_Ω A_adj S_dom (fun k ↦ U k + t • V k))
      (∑ k : Fin K, matInner (euclideanGrad lam A_adj U (Z 0) (s 0) k) (V k)) 0 := by
  have : Fintype m := Fintype.ofFinite m
  let g : ℝ → ℝ :=
    fun t ↦ fixedRankOuterObjective C lam Ω Y_Ω A_adj S_dom (fun k ↦ U k + t • V k)
  let c₁ : ℝ → ℝ :=
    fun t ↦ ∑ k : Fin K, matInner (euclideanGrad lam A_adj U (Z t) (s t) k) (V k)
  let q : ℝ → ℝ :=
    fun t ↦ ∑ k : Fin K, (lam k / 2) *
      matNormSq ((V k)ᵀ * (Matrix.modeUnfold k (Z t) + Matrix.modeUnfold k (A_adj (s t))))
  have hg_eq : ∀ t : ℝ, g t =
      fixedRankInnerObjective C lam Y_Ω A_adj (fun k ↦ U k + t • V k) (Z t) (s t) := fun t ↦
    fixedRankOuterObjective_eq_of_isMax C lam Ω Y_Ω A_adj S_dom (fun k ↦ U k + t • V k)
      (hZ_mem t) (hs_mem t) (hmax t)
  have hg0 : g 0 = fixedRankInnerObjective C lam Y_Ω A_adj U (Z 0) (s 0) := by
    simpa using hg_eq 0
  have hlower : ∀ t : ℝ, g 0 + t * c₁ 0 - t ^ 2 * q 0 ≤ g t := fun t ↦ by
    rw [hg_eq t]
    have h1 := hmax t (Z 0) (s 0) (hZ_mem 0) (hs_mem 0)
    have h2 := fixedRankInnerObjective_add_smul_U C lam Y_Ω A_adj U V (Z 0) (s 0) t
    linarith [hg0]
  have hupper : ∀ t : ℝ, g t ≤ g 0 + t * c₁ t - t ^ 2 * q t := fun t ↦ by
    rw [hg_eq t]
    have h1 : fixedRankInnerObjective C lam Y_Ω A_adj U (Z t) (s t) ≤ g 0 := by
      simpa [hg0] using hmax 0 (Z t) (s t) (hZ_mem t) (hs_mem t)
    have h2 := fixedRankInnerObjective_add_smul_U C lam Y_Ω A_adj U V (Z t) (s t) t
    linarith
  have hM_cont : ∀ (k : Fin K) a b,
      ContinuousAt (fun t : ℝ ↦
        (Matrix.modeUnfold k (Z t) + Matrix.modeUnfold k (A_adj (s t))) a b) 0 :=
    fun k a b ↦ (hZ_cont _).add (continuousAt_linearMap_apply A_adj hs_cont _)
  have hc₁_cont : ContinuousAt c₁ 0 := by
    refine continuousAt_finset_sum _ fun k _ ↦ ?_
    have hinner : (fun t : ℝ ↦ matInner (euclideanGrad lam A_adj U (Z t) (s t) k) (V k)) =
        fun t : ℝ ↦ ∑ a, ∑ b, ((-lam k) * ∑ c, (∑ d,
          (Matrix.modeUnfold k (Z t) + Matrix.modeUnfold k (A_adj (s t))) a d *
          (Matrix.modeUnfold k (Z t) + Matrix.modeUnfold k (A_adj (s t))) c d) * U k c b) *
          V k a b := by
      ext t; rw [matInner_eq_sum]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        simp [euclideanGrad_def, gradTermP_def, Matrix.mul_apply]
    rw [hinner]
    exact continuousAt_finset_sum _ fun a _ ↦ continuousAt_finset_sum _ fun b _ ↦
      (continuousAt_const.mul (continuousAt_finset_sum _ fun c _ ↦
        (continuousAt_finset_sum _ fun d _ ↦
          (hM_cont k a d).mul (hM_cont k c d)).mul continuousAt_const)).mul continuousAt_const
  have hq_cont : ContinuousAt q 0 := by
    refine continuousAt_finset_sum _ fun k _ ↦ continuousAt_const.mul ?_
    have hnorm : (fun t : ℝ ↦ matNormSq ((V k)ᵀ *
          (Matrix.modeUnfold k (Z t) + Matrix.modeUnfold k (A_adj (s t))))) =
        fun t : ℝ ↦ ∑ a, ∑ b, (∑ c, V k c a *
          (Matrix.modeUnfold k (Z t) + Matrix.modeUnfold k (A_adj (s t))) c b) ^ 2 := by
      ext t; rw [matNormSq_eq_sum_sq]
      exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
        simp [Matrix.mul_apply]
    rw [hnorm]
    exact continuousAt_finset_sum _ fun a _ ↦ continuousAt_finset_sum _ fun b _ ↦
      (continuousAt_finset_sum _ fun c _ ↦ continuousAt_const.mul (hM_cont k c b)).pow 2
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hbound : ∀ᶠ t : ℝ in nhdsWithin 0 {(0 : ℝ)}ᶜ,
      ‖t⁻¹ • (g (0 + t) - g 0) - c₁ 0‖ ≤ |c₁ t - c₁ 0| + |t| * (|q 0| + |q t|) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
    rw [zero_add, smul_eq_mul, Real.norm_eq_abs]
    have hlo := hlower t
    have hhi := hupper t
    have h1 : t * (t⁻¹ * (g t - g 0) - c₁ 0) = g t - g 0 - t * c₁ 0 := by field_simp [ht0]
    set y := t⁻¹ * (g t - g 0) - c₁ 0
    set a := -t * q 0
    set b := c₁ t - c₁ 0 - t * q t
    have hy : |y| ≤ |a| + |b| := by
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · have hA : y ≤ a := by nlinarith
        have hB : b ≤ y := by nlinarith
        rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self a, neg_abs_le b,
          le_abs_self b, abs_nonneg a, abs_nonneg b]
      · have hA : a ≤ y := by nlinarith
        have hB : y ≤ b := by nlinarith
        rw [abs_le]; constructor <;> linarith [neg_abs_le a, le_abs_self a, neg_abs_le b,
          le_abs_self b, abs_nonneg a, abs_nonneg b]
    have ha : |a| = |t| * |q 0| := by simp [a, abs_mul]
    have hb : |b| ≤ |c₁ t - c₁ 0| + |t| * |q t| := by
      calc |b| = |(c₁ t - c₁ 0) - t * q t| := rfl
        _ ≤ |c₁ t - c₁ 0| + |t * q t| := abs_sub _ _
        _ = |c₁ t - c₁ 0| + |t| * |q t| := by rw [abs_mul]
    linarith
  have htend : Filter.Tendsto (fun t : ℝ ↦ |c₁ t - c₁ 0| + |t| * (|q 0| + |q t|))
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    have h1 : Filter.Tendsto (fun t : ℝ ↦ |c₁ t - c₁ 0|) (nhds 0) (nhds |c₁ 0 - c₁ 0|) :=
      (hc₁_cont.sub continuousAt_const).abs
    have h2 : Filter.Tendsto (fun t : ℝ ↦ |t| * (|q 0| + |q t|)) (nhds 0)
        (nhds (|(0 : ℝ)| * (|q 0| + |q 0|))) :=
      continuousAt_id.abs.mul (continuousAt_const.add hq_cont.abs)
    simpa using (h1.add h2).mono_left nhdsWithin_le_nhds
  exact tendsto_sub_nhds_zero_iff.mp (squeeze_zero_norm' hbound htend)

/-- The directional derivative of the candidate primal tensor
$\hat{\mathcal{W}}(U, \hat{\mathcal{Z}}, \hat{s})$ along $(V, \dot{\mathcal{Z}}, \dot{s})$
(Remark 4, , lines 273–275):
$$\dot{\mathcal{W}} = \sum_{k=1}^K \lambda_k (\dot{\mathcal{Z}} + A^*(\dot{s})) \times_k
(U_k U_k^T) + \sum_{k=1}^K \lambda_k (\hat{\mathcal{Z}} + A^*(\hat{s})) \times_k
(2\,\mathrm{sym}(V_k U_k^T)).$$ -/
def dirDerivCandidateTensor {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ)
    (V : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_dot : ((k : Fin K) → Fin (n k)) → ℝ) (s_dot : m → ℝ) :
    ((k : Fin K) → Fin (n k)) → ℝ :=
  ∑ k : Fin K,
    (lam k • Matrix.modeEndo k (factorizedTheta U k) (Z_dot + A_adj s_dot) +
      lam k • Matrix.modeEndo k ((2 : ℝ) • symMatrix (V k * (U k)ᵀ)) (Z_hat + A_adj s_hat))

/-- Definitional expansion of `dirDerivCandidateTensor`. -/
theorem dirDerivCandidateTensor_def {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ)
    (V : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_dot : ((k : Fin K) → Fin (n k)) → ℝ) (s_dot : m → ℝ) :
    dirDerivCandidateTensor lam A_adj U Z_hat s_hat V Z_dot s_dot =
      ∑ k : Fin K,
        (lam k • Matrix.modeEndo k (factorizedTheta U k) (Z_dot + A_adj s_dot) +
          lam k • Matrix.modeEndo k ((2 : ℝ) • symMatrix (V k * (U k)ᵀ))
            (Z_hat + A_adj s_hat)) := by rfl

/-- Along any differentiable curve $t \mapsto (\mathcal{Z}(t), s(t))$ with
$(\mathcal{Z}(0), s(0)) = (\hat{\mathcal{Z}}, \hat{s})$ and
$(\mathcal{Z}'(0), s'(0)) = (\dot{\mathcal{Z}}, \dot{s})$, the candidate primal tensor
$\hat{\mathcal{W}}(U + tV, \mathcal{Z}(t), s(t))$ has entrywise derivative at $t = 0$ equal to
`dirDerivCandidateTensor`. -/
theorem hasDerivAt_algorithmCandidateTensor {m : Type*} [Finite m]
    (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U V : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    {Z : ℝ → ((k : Fin K) → Fin (n k)) → ℝ} {s : ℝ → m → ℝ}
    {Z_hat Z_dot : ((k : Fin K) → Fin (n k)) → ℝ} {s_hat s_dot : m → ℝ}
    (hZ0 : Z 0 = Z_hat) (hs0 : s 0 = s_hat)
    (hZ : ∀ idx, HasDerivAt (fun t : ℝ ↦ Z t idx) (Z_dot idx) 0)
    (hs : ∀ p, HasDerivAt (fun t : ℝ ↦ s t p) (s_dot p) 0)
    (idx : (k : Fin K) → Fin (n k)) :
    HasDerivAt
      (fun t : ℝ ↦ algorithmCandidateTensor lam A_adj (fun k ↦ U k + t • V k) (Z t) (s t) idx)
      (dirDerivCandidateTensor lam A_adj U Z_hat s_hat V Z_dot s_dot idx) 0 := by
  have : Fintype m := Fintype.ofFinite m
  have hW_deriv : ∀ j, HasDerivAt (fun t : ℝ ↦ (Z t + A_adj (s t)) j)
      ((Z_dot + A_adj s_dot) j) 0 := fun j ↦
    (hZ j).fun_add (hasDerivAt_linearMap_apply A_adj hs j)
  have hU_deriv : ∀ (k : Fin K) a b,
      HasDerivAt (fun t : ℝ ↦ (U k + t • V k) a b) (V k a b) 0 := fun k a b ↦ by
    have h := (hasDerivAt_const (0 : ℝ) (U k a b)).fun_add
      ((hasDerivAt_id (0 : ℝ)).mul_const (V k a b))
    simpa [Matrix.add_apply, Matrix.smul_apply] using h
  have hΘ_deriv : ∀ (k : Fin K) a b,
      HasDerivAt (fun t : ℝ ↦ factorizedTheta (fun k' ↦ U k' + t • V k') k a b)
        (((2 : ℝ) • symMatrix (V k * (U k)ᵀ)) a b) 0 := fun k a b ↦ by
    have hfun : (fun t : ℝ ↦ factorizedTheta (fun k' ↦ U k' + t • V k') k a b) =
        fun t : ℝ ↦ ∑ c : Fin (r k), (U k + t • V k) a c * (U k + t • V k) b c := by
      ext t; simp [factorizedTheta_def, Matrix.mul_apply]
    rw [hfun]
    refine (HasDerivAt.fun_sum fun c _ ↦ (hU_deriv k a c).fun_mul (hU_deriv k b c)).congr_deriv ?_
    rw [two_smul_symMatrix, transpose_mul, transpose_transpose]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp
  have hmode : ∀ k : Fin K,
      HasDerivAt
        (fun t : ℝ ↦
          primalDualComponent lam A_adj (factorizedTheta fun k' ↦ U k' + t • V k')
            (Z t) (s t) k idx)
        ((lam k • Matrix.modeEndo k (factorizedTheta U k) (Z_dot + A_adj s_dot) +
          lam k • Matrix.modeEndo k ((2 : ℝ) • symMatrix (V k * (U k)ᵀ))
            (Z_hat + A_adj s_hat)) idx) 0 := fun k ↦ by
    have hfun : (fun t : ℝ ↦
          primalDualComponent lam A_adj (factorizedTheta fun k' ↦ U k' + t • V k')
            (Z t) (s t) k idx) =
        fun t : ℝ ↦ lam k * ∑ j : Fin (n k),
          factorizedTheta (fun k' ↦ U k' + t • V k') k (idx k) j *
            (Z t + A_adj (s t)) (Function.update idx k j) := by
      ext t; simp [primalDualComponent_def, Matrix.modeEndo_apply]
    rw [hfun]
    refine ((HasDerivAt.fun_sum fun j _ ↦
      (hΘ_deriv k (idx k) j).fun_mul (hW_deriv (Function.update idx k j))).const_mul
        (lam k)).congr_deriv ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.modeEndo_apply,
      ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hΘ0 : factorizedTheta (fun k' ↦ U k' + (0 : ℝ) • V k') k (idx k) j =
        factorizedTheta U k (idx k) j := by simp [factorizedTheta_def]
    rw [hΘ0, hZ0, hs0]; ring
  have htot : (fun t : ℝ ↦
        algorithmCandidateTensor lam A_adj (fun k ↦ U k + t • V k) (Z t) (s t) idx) =
      fun t : ℝ ↦ ∑ k : Fin K,
        primalDualComponent lam A_adj (factorizedTheta fun k' ↦ U k' + t • V k')
          (Z t) (s t) k idx := by
    ext t; simp [algorithmCandidateTensor_def, primalDualReconstruction_def, Finset.sum_apply]
  rw [htot, dirDerivCandidateTensor_def, Finset.sum_apply]
  exact HasDerivAt.fun_sum fun k _ ↦ hmode k

/-- **Remark 4 (, lines 273–275 — residual derivative along any curve)**:
Along any differentiable curve $t \mapsto (\mathcal{Z}(t), s(t))$ with
$(\mathcal{Z}(0), s(0)) = (\hat{\mathcal{Z}}, \hat{s})$ and
$(\mathcal{Z}'(0), s'(0)) = (\dot{\mathcal{Z}}, \dot{s})$, the directional derivatives of the
first-order optimality residuals of problem (7) along $U + tV$ at $t = 0$ are
$\left(-\frac{1}{2C}\dot{\mathcal{Z}} - \dot{\mathcal{W}}\right)_\Omega$ and
$A(\dot{\mathcal{W}})$. -/
theorem hasDerivAt_firstOrderOptimality_residual {m : Type*} [Finite m]
    (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ))
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U V : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    {Z : ℝ → ((k : Fin K) → Fin (n k)) → ℝ} {s : ℝ → m → ℝ}
    {Z_hat Z_dot : ((k : Fin K) → Fin (n k)) → ℝ} {s_hat s_dot : m → ℝ}
    (hZ0 : Z 0 = Z_hat) (hs0 : s 0 = s_hat)
    (hZ : ∀ idx, HasDerivAt (fun t : ℝ ↦ Z t idx) (Z_dot idx) 0)
    (hs : ∀ p, HasDerivAt (fun t : ℝ ↦ s t p) (s_dot p) 0) :
    (∀ idx : (k : Fin K) → Fin (n k),
      HasDerivAt
        (fun t : ℝ ↦
          obsProj Ω (Y_Ω - (1 / (2 * C)) • Z t -
            algorithmCandidateTensor lam A_adj (fun k ↦ U k + t • V k) (Z t) (s t)) idx)
        (obsProj Ω (-(1 / (2 * C)) • Z_dot -
          dirDerivCandidateTensor lam A_adj U Z_hat s_hat V Z_dot s_dot) idx) 0) ∧
    (∀ i : m,
      HasDerivAt
        (fun t : ℝ ↦
          A (algorithmCandidateTensor lam A_adj (fun k ↦ U k + t • V k) (Z t) (s t)) i)
        (A (dirDerivCandidateTensor lam A_adj U Z_hat s_hat V Z_dot s_dot) i) 0) := by
  have hW := hasDerivAt_algorithmCandidateTensor lam A_adj U V hZ0 hs0 hZ hs
  constructor
  · intro idx
    by_cases hidx : idx ∈ Ω
    · have hfun : (fun t : ℝ ↦
            obsProj Ω (Y_Ω - (1 / (2 * C)) • Z t -
              algorithmCandidateTensor lam A_adj (fun k ↦ U k + t • V k) (Z t) (s t)) idx) =
          fun t : ℝ ↦ Y_Ω idx - (1 / (2 * C)) * Z t idx -
            algorithmCandidateTensor lam A_adj (fun k ↦ U k + t • V k) (Z t) (s t) idx := by
        ext t; simp [obsProj_apply_of_mem _ hidx]
      rw [hfun, obsProj_apply_of_mem _ hidx]
      have h1 := ((hasDerivAt_const (0 : ℝ) (Y_Ω idx)).fun_sub
        ((hZ idx).const_mul (1 / (2 * C)))).fun_sub (hW idx)
      convert h1 using 1
      simp
    · have hfun : (fun t : ℝ ↦
            obsProj Ω (Y_Ω - (1 / (2 * C)) • Z t -
              algorithmCandidateTensor lam A_adj (fun k ↦ U k + t • V k) (Z t) (s t)) idx) =
          fun _ ↦ 0 := by
        ext t; simp [obsProj_apply_of_notMem _ hidx]
      rw [hfun, obsProj_apply_of_notMem _ hidx]
      exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
  · intro i
    exact hasDerivAt_linearMap_apply A hW i

/-- **Remark 4 (, lines 273–275 — linear system for $(\dot{\mathcal{Z}},
\dot{s})$)**: along any differentiable stationary trajectory
$t \mapsto (\mathcal{Z}(t), s(t))$ satisfying `IsInnerStationary` in a neighborhood of $t = 0$,
differentiating the first-order optimality conditions at $t = 0$ yields the linear system
$$\left(-\frac{1}{2C}\dot{\mathcal{Z}} - \dot{\mathcal{W}}\right)_\Omega = 0 \quad\text{and}\quad
A(\dot{\mathcal{W}}) = 0.$$ -/
theorem dirDeriv_firstOrderOptimality_system {m : Type*} [Finite m]
    (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ))
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U V : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    {Z : ℝ → ((k : Fin K) → Fin (n k)) → ℝ} {s : ℝ → m → ℝ}
    {Z_hat Z_dot : ((k : Fin K) → Fin (n k)) → ℝ} {s_hat s_dot : m → ℝ}
    (hZ0 : Z 0 = Z_hat) (hs0 : s 0 = s_hat)
    (hZ : ∀ idx, HasDerivAt (fun t : ℝ ↦ Z t idx) (Z_dot idx) 0)
    (hs : ∀ p, HasDerivAt (fun t : ℝ ↦ s t p) (s_dot p) 0)
    (hstat : ∀ᶠ t : ℝ in nhds 0,
      IsInnerStationary C lam Ω Y_Ω A A_adj (fun k ↦ U k + t • V k) (Z t) (s t)) :
    obsProj Ω (-(1 / (2 * C)) • Z_dot -
      dirDerivCandidateTensor lam A_adj U Z_hat s_hat V Z_dot s_dot) = 0 ∧
    A (dirDerivCandidateTensor lam A_adj U Z_hat s_hat V Z_dot s_dot) = 0 := by
  have ⟨hresZ, hresA⟩ := hasDerivAt_firstOrderOptimality_residual C lam Ω Y_Ω A A_adj U V
    hZ0 hs0 hZ hs
  constructor
  · ext idx
    have hev : (fun t : ℝ ↦
          obsProj Ω (Y_Ω - (1 / (2 * C)) • Z t -
            algorithmCandidateTensor lam A_adj (fun k ↦ U k + t • V k) (Z t) (s t)) idx) =ᶠ[nhds 0]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hstat] with t ht
      exact congr_fun ((isInnerStationary_def C lam Ω Y_Ω A A_adj _ _ _).mp ht).2.1 idx
    exact (hresZ idx).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)
  · ext i
    have hev : (fun t : ℝ ↦
          A (algorithmCandidateTensor lam A_adj (fun k ↦ U k + t • V k) (Z t) (s t)) i) =ᶠ[nhds 0]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hstat] with t ht
      exact congr_fun ((isInnerStationary_def C lam Ω Y_Ω A A_adj _ _ _).mp ht).2.2 i
    exact (hresA i).unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hev)

end Remark4AndAlgorithm1

/-! ### 4. Theorem 5 and Appendix C -/

section DualityGap

variable {K : ℕ} {n r : Fin K → ℕ}

open scoped Matrix.Norms.Frobenius in
private theorem frobenius_norm_sq_eq_matNormSq {d T : Type*} [Fintype d] [Fintype T]
    (A : Matrix d T ℝ) : ‖A‖ ^ 2 = matNormSq A := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, matNormSq_eq_sum_sq]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

/-- **Spectral upper bound on $P^d$ (Appendix C, lines 678–681)**: for any real matrix
$M \in \mathbb{R}^{d \times T}$ and any $\Theta \in P^d$ (`IsUnitTracePSD Θ`),
$$\langle M, \Theta M \rangle_F \le \sigma_1(M)^2 = (M.\mathrm{singularValue}\; 0)^2.$$ -/
theorem matInner_mul_le_sq_singularValue_zero {d T : Type*} [Fintype d] [Fintype T]
    [DecidableEq T] (M : Matrix d T ℝ) {Θ : Matrix d d ℝ} (hΘ : IsUnitTracePSD Θ) :
    matInner M (Θ * M) ≤ (M.singularValue 0) ^ 2 := by
  classical
  open scoped Matrix.Norms.Frobenius in
  let R : Matrix d d ℝ := CFC.sqrt Θ
  have hRR : R * Rᵀ = Θ := hΘ.posSemidef.sqrt_mul_transpose_sqrt
  have hR_norm : ‖R‖ ^ 2 = 1 := by
    rw [frobenius_norm_sq_eq_matNormSq, matNormSq_eq_trace_mul_transpose, hRR, hΘ.trace_eq_one]
  have hinner : matInner M (Θ * M) = ‖Mᵀ * R‖ ^ 2 := by
    rw [← hRR, matInner_mul_transpose_mul_self, ← matNormSq_transpose, transpose_mul,
      transpose_transpose, frobenius_norm_sq_eq_matNormSq]
  have hbound : ‖Mᵀ * R‖ ≤ Mᵀ.spectralNorm * ‖R‖ :=
    Matrix.frobenius_norm_mul_le_spectralNorm_mul Mᵀ R
  have hsq : ‖Mᵀ * R‖ ^ 2 ≤ (Mᵀ.spectralNorm * ‖R‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hbound 2
  rw [hinner]
  calc ‖Mᵀ * R‖ ^ 2 ≤ (Mᵀ.spectralNorm * ‖R‖) ^ 2 := hsq
    _ = Mᵀ.spectralNorm ^ 2 * ‖R‖ ^ 2 := mul_pow _ _ 2
    _ = (M.singularValue 0) ^ 2 := by
      rw [hR_norm, mul_one, Matrix.spectralNorm_transpose,
        Matrix.singularValue_zero_eq_spectralNorm]

/-- **Spectral attainment on $P^d$ (Appendix C, lines 678–681)**: for any nonempty row index type
$d$ and any real matrix $M \in \mathbb{R}^{d \times T}$, there exists $\Theta \in P^d$
(`IsUnitTracePSD Θ`, of rank $1$) such that
$$\langle M, \Theta M \rangle_F = \sigma_1(M)^2 = (M.\mathrm{singularValue}\; 0)^2.$$ -/
theorem exists_isUnitTracePSD_matInner_mul_eq_sq_singularValue_zero {d T : Type*}
    [Fintype d] [Nonempty d] [Fintype T] [DecidableEq T] (M : Matrix d T ℝ) :
    ∃ Θ : Matrix d d ℝ, IsUnitTracePSD Θ ∧ matInner M (Θ * M) = (M.singularValue 0) ^ 2 := by
  classical
  have hpos : 0 < Module.finrank ℝ (EuclideanSpace ℝ d) := by
    rw [finrank_euclideanSpace]
    exact Fintype.card_pos
  let i₀ : Fin (Module.finrank ℝ (EuclideanSpace ℝ d)) := ⟨0, hpos⟩
  let v : EuclideanSpace ℝ d := Mᵀ.toEuclideanLin.rightSingularBasis i₀
  have hv_norm : ‖v‖ = 1 := Mᵀ.toEuclideanLin.rightSingularBasis.orthonormal.1 i₀
  have hMv_norm : ‖Mᵀ.toEuclideanLin v‖ = M.singularValue 0 := by
    have h1 := Mᵀ.toEuclideanLin.norm_apply_rightSingularBasis i₀
    change ‖Mᵀ.toEuclideanLin v‖ = Mᵀ.singularValue 0 at h1
    rw [h1, Matrix.singularValue_transpose]
  let U : Matrix d (Fin 1) ℝ := Matrix.of fun i _ ↦ v.ofLp i
  have hU : IsUnitFrobenius U := by
    rw [isUnitFrobenius_iff, matNormSq_eq_sum_sq]
    simp only [Fin.sum_univ_one]
    have hv_sq : ‖v‖ ^ 2 = ∑ i : d, U i 0 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [U, Real.norm_eq_abs]
    rw [← hv_sq, hv_norm, one_pow]
  refine ⟨U * Uᵀ, isUnitTracePSD_mul_transpose_of_isUnitFrobenius hU, ?_⟩
  rw [matInner_mul_transpose_mul_self, matNormSq_eq_sum_sq, Fin.sum_univ_one, ← hMv_norm,
    EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcoord : (Mᵀ.toEuclideanLin v).ofLp j = (Uᵀ * M) 0 j := by
    change (Mᵀ *ᵥ v.ofLp) j = (Uᵀ * M) 0 j
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply, U,
      Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [Real.norm_eq_abs, sq_abs, hcoord]

/-- **Variational characterization of $\sigma_1(M)^2$ over $P^d$ (Appendix C, lines 678–681)**:
$$\sup_{\Theta \in P^d} \langle M, \Theta M \rangle_F = (M.\mathrm{singularValue}\; 0)^2.$$ -/
theorem sSup_matInner_unitTraceSpectrahedron_eq_sq_singularValue_zero {d T : Type*}
    [Fintype d] [Nonempty d] [Fintype T] [DecidableEq T] (M : Matrix d T ℝ) :
    sSup ((fun Θ : Matrix d d ℝ ↦ matInner M (Θ * M)) '' unitTraceSpectrahedron) =
      (M.singularValue 0) ^ 2 := by
  obtain ⟨Θ₀, hΘ₀, hEq⟩ := exists_isUnitTracePSD_matInner_mul_eq_sq_singularValue_zero M
  refine IsGreatest.csSup_eq ⟨⟨Θ₀, mem_unitTraceSpectrahedron_iff.mpr hΘ₀, hEq⟩, ?_⟩
  rintro _ ⟨Θ, hΘ, rfl⟩
  exact matInner_mul_le_sq_singularValue_zero M (mem_unitTraceSpectrahedron_iff.mp hΘ)

/-- The mode-$k$ maximum Rayleigh term
$B_k(\mathcal{Z}, s) = \sigma_1(Z_k + (A^*(s))_k)^2$ from Appendix C
(, lines 678–681). -/
def maxRayleighTermB {m : Type*}
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) (k : Fin K) : ℝ :=
  ((Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s)).singularValue 0) ^ 2

/-- Definitional expansion of `maxRayleighTermB`. -/
theorem maxRayleighTermB_def {m : Type*}
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) (k : Fin K) :
    maxRayleighTermB A_adj Z s k =
      ((Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s)).singularValue 0) ^ 2 := by rfl

/-- When $n_k > 0$, `maxRayleighTermB A_adj Z s k` equals the supremum
$\max_{\Theta_k \in P^{n_k}} \langle Z_k + (A^*(s))_k, \Theta_k [Z_k + (A^*(s))_k] \rangle_F$
defining $B_k(\mathcal{Z}, s)$ in Appendix C (line 678). -/
theorem maxRayleighTermB_eq_sSup {m : Type*}
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) (k : Fin K) [NeZero (n k)] :
    maxRayleighTermB A_adj Z s k =
      sSup ((fun Θ_k : Matrix (Fin (n k)) (Fin (n k)) ℝ ↦
        matInner (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s))
          (Θ_k * (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s)))) ''
        unitTraceSpectrahedron) :=
  (sSup_matInner_unitTraceSpectrahedron_eq_sq_singularValue_zero
    (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s))).symm

/-- The max-min dual lower-bound objective $G_2(\mathcal{Z}, s)$ from Appendix C
(, lines 671–675):
$$G_2(\mathcal{Z}, s) = \langle \mathcal{Z}, \mathcal{Y}_\Omega \rangle -
\frac{1}{4C} \|\mathcal{Z}\|^2 - \sum_{k=1}^K \frac{\lambda_k}{2} B_k(\mathcal{Z}, s).$$ -/
def dualLowerObjectiveG2 {m : Type*} (C : ℝ) (lam : Fin K → ℝ)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) : ℝ :=
  Matrix.frobeniusInner Z Y_Ω - (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2 -
    ∑ k : Fin K, (lam k / 2) * maxRayleighTermB A_adj Z s k

/-- Definitional expansion of `dualLowerObjectiveG2`. -/
theorem dualLowerObjectiveG2_def {m : Type*} (C : ℝ) (lam : Fin K → ℝ)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) :
    dualLowerObjectiveG2 C lam Y_Ω A_adj Z s =
      Matrix.frobeniusInner Z Y_Ω - (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2 -
        ∑ k : Fin K, (lam k / 2) * maxRayleighTermB A_adj Z s k := by rfl

/-- The duality gap formula (8) from Theorem 5 (,
, line 299):
$$\Delta = \sum_{k=1}^K \frac{\lambda_k}{2}
\left( \sigma_k^2 - \|\hat{U}_k^T (\hat{Z}_k + \hat{A}_k)\|_F^2 \right).$$ -/
def dualityGap {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U_hat : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ) : ℝ :=
  ∑ k : Fin K, (lam k / 2) *
    (maxRayleighTermB A_adj Z_hat s_hat k -
      matNormSq ((U_hat k)ᵀ * (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat))))

/-- Definitional expansion of `dualityGap`. -/
theorem dualityGap_def {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U_hat : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ) :
    dualityGap lam A_adj U_hat Z_hat s_hat =
      ∑ k : Fin K, (lam k / 2) *
        (maxRayleighTermB A_adj Z_hat s_hat k -
          matNormSq ((U_hat k)ᵀ *
            (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)))) := by rfl

/-- For any $\Theta \in P^{n_1} \times \cdots \times P^{n_K}$ and $\lambda_k \ge 0$,
$G_2(\mathcal{Z}, s) \le \mathrm{partialDualObjective}\; C\; \mathrm{lam}\; \mathcal{Y}_\Omega\;
A^*\; \Theta\; \mathcal{Z}\; s$ (Appendix C, lines 671–675). -/
theorem dualLowerObjectiveG2_le_partialDualObjective {m : Type*} (C : ℝ)
    {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 ≤ lam k)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    {Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hΘ : ∀ k : Fin K, IsUnitTracePSD (Θ k))
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) :
    dualLowerObjectiveG2 C lam Y_Ω A_adj Z s ≤
      partialDualObjective C lam Y_Ω A_adj Θ Z s := by
  rw [dualLowerObjectiveG2_def, partialDualObjective_def]
  have hsum : (∑ k : Fin K, (lam k / 2) *
        matInner (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s))
          (Θ k * (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s)))) ≤
      ∑ k : Fin K, (lam k / 2) * maxRayleighTermB A_adj Z s k := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact mul_le_mul_of_nonneg_left
      (matInner_mul_le_sq_singularValue_zero _ (hΘ k))
      (div_nonneg (hlam k) zero_le_two)
  linarith

/-- When every mode dimension $n_k > 0$ and $\lambda_k \ge 0$, $G_2(\mathcal{Z}, s)$ is the exact
infimum of `partialDualObjective` over $\Theta \in P^{n_1} \times \cdots \times P^{n_K}$
(Appendix C, equation for $G_2(\mathcal{Z}, s)$, lines 671–675). -/
theorem dualLowerObjectiveG2_eq_sInf_partialDualObjective {m : Type*} (C : ℝ)
    {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 ≤ lam k)
    (hn : ∀ k : Fin K, 0 < n k)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) :
    sInf ((fun Θ ↦ partialDualObjective C lam Y_Ω A_adj Θ Z s) ''
        {Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ |
          ∀ k : Fin K, IsUnitTracePSD (Θ k)}) =
      dualLowerObjectiveG2 C lam Y_Ω A_adj Z s := by
  have hatt : ∀ k : Fin K, ∃ Θ_k : Matrix (Fin (n k)) (Fin (n k)) ℝ,
      IsUnitTracePSD Θ_k ∧
        matInner (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s))
          (Θ_k * (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s))) =
          maxRayleighTermB A_adj Z s k := fun k ↦ by
    have : Nonempty (Fin (n k)) := Fin.pos_iff_nonempty.mp (hn k)
    exact exists_isUnitTracePSD_matInner_mul_eq_sq_singularValue_zero
      (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s))
  choose Θ₀ hΘ₀ hEq using hatt
  refine IsLeast.csInf_eq ⟨⟨Θ₀, hΘ₀, ?_⟩, ?_⟩
  · dsimp only
    rw [partialDualObjective_def, dualLowerObjectiveG2_def]
    congr 1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hEq k]
  · rintro _ ⟨Θ, hΘ, rfl⟩
    exact dualLowerObjectiveG2_le_partialDualObjective C hlam Y_Ω A_adj hΘ Z s

/-- **Theorem 5 (, , Appendix C line 683)**:
the difference between the fixed-rank objective at $(\hat{U}, \hat{\mathcal{Z}}, \hat{s})$ and the
dual lower-bound objective $G_2(\hat{\mathcal{Z}}, \hat{s})$ equals the closed-form duality gap
$$\Delta = \sum_{k=1}^K \frac{\lambda_k}{2}
\left( \sigma_k^2 - \|\hat{U}_k^T (\hat{Z}_k + \hat{A}_k)\|_F^2 \right).$$ -/
theorem fixedRankInnerObjective_sub_dualLowerObjectiveG2_eq_dualityGap {m : Type*}
    (C : ℝ) (lam : Fin K → ℝ) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U_hat : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ) :
    fixedRankInnerObjective C lam Y_Ω A_adj U_hat Z_hat s_hat -
        dualLowerObjectiveG2 C lam Y_Ω A_adj Z_hat s_hat =
      dualityGap lam A_adj U_hat Z_hat s_hat := by
  rw [fixedRankInnerObjective_def, dualLowerObjectiveG2_def, dualityGap_def]
  have hsum : (∑ k : Fin K, (lam k / 2) * maxRayleighTermB A_adj Z_hat s_hat k) -
      (∑ k : Fin K, (lam k / 2) *
        matNormSq ((U_hat k)ᵀ *
          (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)))) =
      ∑ k : Fin K, (lam k / 2) *
        (maxRayleighTermB A_adj Z_hat s_hat k -
          matNormSq ((U_hat k)ᵀ *
            (Matrix.modeUnfold k Z_hat + Matrix.modeUnfold k (A_adj s_hat)))) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  linarith

/-- Equivalently, evaluated on the candidate spectrahedron tuple
$\hat{\Theta}_k = \hat{U}_k \hat{U}_k^T$, `partialDualObjective` minus `dualLowerObjectiveG2`
equals `dualityGap` (Appendix C, line 683). -/
theorem partialDualObjective_factorizedTheta_sub_dualLowerObjectiveG2_eq_dualityGap {m : Type*}
    (C : ℝ) (lam : Fin K → ℝ) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U_hat : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ) :
    partialDualObjective C lam Y_Ω A_adj (factorizedTheta U_hat) Z_hat s_hat -
        dualLowerObjectiveG2 C lam Y_Ω A_adj Z_hat s_hat =
      dualityGap lam A_adj U_hat Z_hat s_hat := by
  rw [partialDualObjective_factorizedTheta,
    fixedRankInnerObjective_sub_dualLowerObjectiveG2_eq_dualityGap]

/-- For any feasible manifold point $\hat{U} \in S_{r_1}^{n_1} \times \cdots \times S_{r_K}^{n_K}$
(`IsManifoldFeasible U_hat`) and $\lambda_k \ge 0$, the duality gap $\Delta$ is nonnegative. -/
theorem dualityGap_nonneg {m : Type*} {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 ≤ lam k)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    {U_hat : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ} (hU : IsManifoldFeasible U_hat)
    (Z_hat : ((k : Fin K) → Fin (n k)) → ℝ) (s_hat : m → ℝ) :
    0 ≤ dualityGap lam A_adj U_hat Z_hat s_hat := by
  rw [dualityGap_def]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (div_nonneg (hlam k) zero_le_two) ?_
  rw [sub_nonneg, maxRayleighTermB_def, ← matInner_mul_transpose_mul_self, ← factorizedTheta_def]
  exact matInner_mul_le_sq_singularValue_zero _
    (isUnitTracePSD_factorizedTheta_of_isManifoldFeasible hU k)

/-- **Weak min-max duality (Appendix C, lines 663–675)**: for $C > 0$, $\lambda_k \ge 0$, any
$\Theta \in P^{n_1} \times \cdots \times P^{n_K}$, and any feasible
$(\mathcal{Z}, s) \in \mathcal{C}(\Omega) \times S_{\mathrm{dom}}$,
$G_2(\mathcal{Z}, s) \le G_1(\Theta)$. -/
theorem dualLowerObjectiveG2_le_dualUpperObjectiveG1 {m : Type*} {C : ℝ} (hC : 0 < C)
    {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 ≤ lam k) (Ω : Set ((k : Fin K) → Fin (n k)))
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ)) (S_dom : Set (m → ℝ))
    {Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hΘ : ∀ k : Fin K, IsUnitTracePSD (Θ k)) {Z : ((k : Fin K) → Fin (n k)) → ℝ} {s : m → ℝ}
    (hZ : Z ∈ obsSubspace Ω) (hs : s ∈ S_dom) :
    dualLowerObjectiveG2 C lam Y_Ω A_adj Z s ≤
      dualUpperObjectiveG1 C lam Ω Y_Ω A_adj S_dom Θ := by
  refine (dualLowerObjectiveG2_le_partialDualObjective C hlam Y_Ω A_adj hΘ Z s).trans ?_
  rw [dualUpperObjectiveG1_def]
  exact le_csSup
    (bddAbove_partialDualObjective_image hC hlam Ω Y_Ω A_adj S_dom (fun k ↦ (hΘ k).posSemidef))
    ⟨(Z, s), ⟨hZ, hs⟩, rfl⟩

/-- **Theorem 5 (, , Appendix C)**: for any
feasible manifold point $\hat{U} \in S_{r_1}^{n_1} \times \cdots \times S_{r_K}^{n_K}$ and inner
maximizer $(\hat{\mathcal{Z}}, \hat{s}) \in \mathcal{C}(\Omega) \times S_{\mathrm{dom}}$ of (7),
$\hat{\Theta}_k = \hat{U}_k \hat{U}_k^T \in P^{n_k}$,
$G_1(\hat{\Theta}) - G_2(\hat{\mathcal{Z}}, \hat{s}) = \Delta \ge 0$, and
$G_1(\hat{\Theta}) - G_1(\Theta) \le \Delta$ for all
$\Theta \in P^{n_1} \times \cdots \times P^{n_K}$. -/
theorem theorem_duality_gap {m : Type*} {C : ℝ} (hC : 0 < C) {lam : Fin K → ℝ}
    (hlam : ∀ k : Fin K, 0 ≤ lam k) (Ω : Set ((k : Fin K) → Fin (n k)))
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ)) (S_dom : Set (m → ℝ))
    {U_hat : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ} (hU : IsManifoldFeasible U_hat)
    {Z_hat : ((k : Fin K) → Fin (n k)) → ℝ} {s_hat : m → ℝ}
    (hZ : Z_hat ∈ obsSubspace Ω) (hs : s_hat ∈ S_dom)
    (hmax : ∀ (Z' : ((k : Fin K) → Fin (n k)) → ℝ) (s' : m → ℝ),
      Z' ∈ obsSubspace Ω → s' ∈ S_dom →
      fixedRankInnerObjective C lam Y_Ω A_adj U_hat Z' s' ≤
        fixedRankInnerObjective C lam Y_Ω A_adj U_hat Z_hat s_hat) :
    (∀ k : Fin K, IsUnitTracePSD (factorizedTheta U_hat k)) ∧
      dualUpperObjectiveG1 C lam Ω Y_Ω A_adj S_dom (factorizedTheta U_hat) -
        dualLowerObjectiveG2 C lam Y_Ω A_adj Z_hat s_hat =
        dualityGap lam A_adj U_hat Z_hat s_hat ∧
      0 ≤ dualityGap lam A_adj U_hat Z_hat s_hat ∧
      ∀ (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ),
        (∀ k : Fin K, IsUnitTracePSD (Θ k)) →
        dualUpperObjectiveG1 C lam Ω Y_Ω A_adj S_dom (factorizedTheta U_hat) -
          dualUpperObjectiveG1 C lam Ω Y_Ω A_adj S_dom Θ ≤
          dualityGap lam A_adj U_hat Z_hat s_hat := by
  have hG1 : dualUpperObjectiveG1 C lam Ω Y_Ω A_adj S_dom (factorizedTheta U_hat) =
      fixedRankInnerObjective C lam Y_Ω A_adj U_hat Z_hat s_hat := by
    rw [dualUpperObjectiveG1_factorizedTheta,
      fixedRankOuterObjective_eq_of_isMax C lam Ω Y_Ω A_adj S_dom U_hat hZ hs hmax]
  have hgap : dualUpperObjectiveG1 C lam Ω Y_Ω A_adj S_dom (factorizedTheta U_hat) -
      dualLowerObjectiveG2 C lam Y_Ω A_adj Z_hat s_hat =
      dualityGap lam A_adj U_hat Z_hat s_hat := by
    rw [hG1, fixedRankInnerObjective_sub_dualLowerObjectiveG2_eq_dualityGap]
  refine ⟨isUnitTracePSD_factorizedTheta_of_isManifoldFeasible hU, hgap,
    dualityGap_nonneg hlam A_adj hU Z_hat s_hat, fun Θ hΘ ↦ ?_⟩
  have hle := dualLowerObjectiveG2_le_dualUpperObjectiveG1 hC hlam Ω Y_Ω A_adj S_dom hΘ hZ hs
  linarith

end DualityGap

end Papers.arxiv_2305_07967
