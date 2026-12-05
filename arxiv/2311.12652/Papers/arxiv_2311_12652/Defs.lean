module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prashant Khanduri, Chengyin Li, Rafi Ibn
   Sultan, Yao Qiang, Joerg Kliewer, Dongxiao Zhu, "FedDRO: Federated Compositional Optimization
   for Distributionally Robust Learning", arXiv:2311.12652 (v1),
   https://arxiv.org/abs/2311.12652. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Federated Compositional Optimization Objectives and Calculus

This module formalizes the client-averaging and empirical-variance vector lemmas (Appendix D),
Euclidean compositional gradient calculus via the Hilbert adjoint Jacobian, and the centralized,
federated, and non-distributed compositional optimization objectives from Sections 1 and 2 and
Appendices A.1, D, and G of arXiv:2311.12652v1 under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_12652.clientAverage`, `norm_sum_sq_le_card_mul_sum_norm_sq`,
  `norm_sub_sq_le_two_mul`, `sum_norm_sub_clientAverage_sq_le`,
  `sum_norm_clientAverage_sub_step_sq_eq`: client averaging and Appendix D vector and
  empirical-variance inequalities.
* `Papers.arxiv_2311_12652.adjointJacobian`, `gradient_comp_eq_adjointJacobian`: Hilbert adjoint
  Jacobian $(\mathrm{D}g(x))^\dagger$ and Euclidean compositional gradient chain rule.
* `Papers.arxiv_2311_12652.basicCompositeObj`, `globalNonCompObj`, `globalInnerObj`,
  `fedCompositeObj`, `nonDistCompositeObj`, `gradient_fedCompositeObj`: centralized, federated, and
  non-distributed compositional optimization objectives and gradient decomposition.

## Source correspondence

* Section 1, Eq. (1): `basicCompositeObj`
* Section 2, Eq. (2), Remark 1 &
  Appendix A.1, Eq. (9): `globalNonCompObj`, `globalInnerObj`,
  `fedCompositeObj`, `nonDistCompositeObj`, `exists_fedCompositeObj_ne_nonDistCompositeObj`
* Appendix D, Lemmas D.1–D.2 & Appendix G,
  Eq. (13): `norm_sum_sq_le_card_mul_sum_norm_sq`,
  `sum_norm_sub_clientAverage_sq_le`, `gradient_fedCompositeObj`

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped BigOperators Gradient InnerProductSpace

namespace Papers.arxiv_2311_12652

/-! ## Section 1: Appendix D Vector and Empirical Variance Lemmas -/

/-- The squared norm of a finite sum of vectors is at most the cardinality of the index set times
the sum of their squared norms. -/
theorem norm_sum_sq_le_card_mul_sum_norm_sq {ι E : Type*} [SeminormedAddCommGroup E]
    (s : Finset ι) (a : ι → E) : ‖∑ i ∈ s, a i‖ ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖a i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, a i‖ ^ 2 ≤ (∑ i ∈ s, ‖a i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le s a) 2
  have h2 : (∑ i ∈ s, ‖a i‖) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖a i‖ ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖a i‖)
  exact h1.trans h2

private lemma norm_sum_fin_sq_le {n : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (a : Fin n → E) : ‖∑ i : Fin n, a i‖ ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, ‖a i‖ ^ 2 := by
  simpa using norm_sum_sq_le_card_mul_sum_norm_sq Finset.univ a

/-- The squared norm of the sum of two vectors is at most twice the sum of their squared norms. -/
theorem norm_add_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2
  linarith [sq_nonneg (‖u‖ - ‖v‖)]

/-- The squared norm of the difference of two vectors is at most twice the sum of their squared
norms. -/
theorem norm_sub_sq_le_two_mul {E : Type*} [SeminormedAddCommGroup E] (u v : E) :
    ‖u - v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  simpa [sub_eq_add_neg, norm_neg] using norm_add_sq_le_two_mul u (-v)

/-- The squared norm of the sum of three vectors is at most three times the sum of their squared
norms. -/
theorem norm_add₃_sq_le_three_mul {E : Type*} [SeminormedAddCommGroup E] (u v w : E) :
    ‖u + v + w‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
  have h : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by linarith [norm_add_le (u + v) w, norm_add_le u v]
  have hsq : ‖u + v + w‖ ^ 2 ≤ (‖u‖ + ‖v‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  linarith [sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖u‖ - ‖w‖), sq_nonneg (‖v‖ - ‖w‖)]

/-- Empirical average $\bar{v} = \frac{1}{K} \sum_{k=1}^K v_k$ of a family of $K$ client vectors. -/
noncomputable def clientAverage {K : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (v : Fin K → E) : E := (K : ℝ)⁻¹ • ∑ k : Fin K, v k

/-- Unfolding lemma for `clientAverage`. -/
theorem clientAverage_def {K : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] (v : Fin K → E) :
    clientAverage v = (K : ℝ)⁻¹ • ∑ k : Fin K, v k := rfl

@[simp]
theorem clientAverage_zero (K : ℕ) {E : Type*} [AddCommMonoid E] [Module ℝ E] :
    clientAverage (fun _ : Fin K ↦ (0 : E)) = 0 := by
  simp [clientAverage]

/-- The client average of a constant family equals that constant when $K > 0$. -/
@[simp]
theorem clientAverage_const {K : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (hK : 0 < K) (c : E) : clientAverage (fun _ : Fin K ↦ c) = c := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [clientAverage, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ K c, smul_smul, inv_mul_cancel₀ hKne, one_smul]

/-- The client average distributes over vector addition. -/
theorem clientAverage_add {K : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E] (u v : Fin K → E) :
    clientAverage (fun k ↦ u k + v k) = clientAverage u + clientAverage v := by
  simp [clientAverage, Finset.sum_add_distrib, smul_add]

/-- The client average distributes over vector subtraction. -/
theorem clientAverage_sub {K : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E] (u v : Fin K → E) :
    clientAverage (fun k ↦ u k - v k) = clientAverage u - clientAverage v := by
  simp [clientAverage, Finset.sum_sub_distrib, smul_sub]

/-- The client average commutes with scalar multiplication. -/
theorem clientAverage_smul {K : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (c : ℝ) (v : Fin K → E) : clientAverage (fun k ↦ c • v k) = c • clientAverage v := by
  simp [clientAverage, Finset.smul_sum, smul_comm (K : ℝ)⁻¹ c]

/-- Coordinate evaluation of `clientAverage` on `EuclideanSpace ℝ (Fin d)`. -/
@[simp]
theorem clientAverage_euclidean_apply {K d : ℕ}
    (v : Fin K → EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    clientAverage v i = (K : ℝ)⁻¹ * ∑ k : Fin K, v k i := by
  simp [clientAverage]

/-- A continuous linear map commutes with `clientAverage`. -/
theorem ContinuousLinearMap.map_clientAverage {K : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) (v : Fin K → E) :
    L (clientAverage v) = clientAverage (fun k ↦ L (v k)) := by
  simp [clientAverage]

/-- Pointwise evaluation of `clientAverage` of continuous linear maps. -/
theorem clientAverage_clm_apply {K : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Fin K → (E →L[ℝ] F)) (v : E) :
    (clientAverage L) v = clientAverage (fun k ↦ L k v) := by
  simp [clientAverage]

/-- If every vector in a $K$-client family has norm at most $C$ and $K > 0$, their client average
has norm at most $C$. -/
theorem norm_clientAverage_le_of_forall_le {K : ℕ} {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] (hK : 0 < K)
    (v : Fin K → E) {C : ℝ} (hv : ∀ k : Fin K, ‖v k‖ ≤ C) : ‖clientAverage v‖ ≤ C := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [clientAverage, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hKpos)]
  calc
    (K : ℝ)⁻¹ * ‖∑ k : Fin K, v k‖
      ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖v k‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hKpos.le)
    _ ≤ (K : ℝ)⁻¹ * ∑ _k : Fin K, C :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hv k) (inv_nonneg.mpr hKpos.le)
    _ = C := by simp [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hKpos.ne']

/-- The squared norm of the client average is at most the average of the squared norms. -/
theorem norm_clientAverage_sq_le {K : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Fin K → E) : ‖clientAverage a‖ ^ 2 ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖a k‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp [clientAverage]
  · have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    rw [clientAverage, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hKpos), mul_pow]
    have hsum := norm_sum_fin_sq_le a
    calc
      ((K : ℝ)⁻¹) ^ 2 * ‖∑ k : Fin K, a k‖ ^ 2
        ≤ ((K : ℝ)⁻¹) ^ 2 * ((K : ℝ) * ∑ k : Fin K, ‖a k‖ ^ 2) := by gcongr
      _ = (K : ℝ)⁻¹ * ∑ k : Fin K, ‖a k‖ ^ 2 := by field_simp [hKpos.ne']

/-- Exact bias-variance decomposition of the sum of squared deviations from the client average in a
real inner product space. -/
theorem sum_norm_sub_clientAverage_sq_eq {K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hK : 0 < K) (a : Fin K → E) :
    (∑ k : Fin K, ‖a k - clientAverage a‖ ^ 2) + (K : ℝ) * ‖clientAverage a‖ ^ 2 =
      ∑ k : Fin K, ‖a k‖ ^ 2 := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsum : ∑ k : Fin K, a k = (K : ℝ) • clientAverage a := by
    rw [clientAverage, smul_smul, mul_inv_cancel₀ hKne, one_smul]
  have hexpand : ∀ k : Fin K, ‖a k - clientAverage a‖ ^ 2 =
      ‖a k‖ ^ 2 - 2 * inner ℝ (a k) (clientAverage a) + ‖clientAverage a‖ ^ 2 :=
    fun k ↦ @norm_sub_sq ℝ E _ _ _ (a k) (clientAverage a)
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← sum_inner, hsum, real_inner_smul_left, real_inner_self_eq_norm_sq, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The empirical variance across clients is bounded above by the sum of squared client norms. -/
theorem sum_norm_sub_clientAverage_sq_le {K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Fin K → E) :
    ∑ k : Fin K, ‖a k - clientAverage a‖ ^ 2 ≤ ∑ k : Fin K, ‖a k‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · linarith [sum_norm_sub_clientAverage_sq_eq hK a,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) K) (sq_nonneg ‖clientAverage a‖)]

/-- For any reference vector $c$,
$\sum_{k=1}^K \|a_k - \bar{a}\|^2 \le \sum_{k=1}^K \|a_k - c\|^2$. -/
theorem sum_norm_sub_clientAverage_sq_le_sub_const {K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a : Fin K → E) (c : E) :
    ∑ k : Fin K, ‖a k - clientAverage a‖ ^ 2 ≤ ∑ k : Fin K, ‖a k - c‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · simp
  · have hshift : ∀ k : Fin K, a k - clientAverage a =
        (a k - c) - clientAverage (fun m ↦ a m - c) := fun k ↦ by
      rw [clientAverage_sub, clientAverage_const hK]; abel
    simp_rw [hshift]
    exact sum_norm_sub_clientAverage_sq_le (fun m ↦ a m - c)

/-- Exact variance decomposition for a synchronized parameter jump:
$\sum_{k=1}^K \|(\bar{x} - d) - x_k\|^2 = K \|d\|^2 + \sum_{k=1}^K \|x_k - \bar{x}\|^2$. -/
theorem sum_norm_clientAverage_sub_step_sq_eq {K : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (hK : 0 < K)
    (x : Fin K → E) (d : E) :
    ∑ k : Fin K, ‖(clientAverage x - d) - x k‖ ^ 2 =
      (K : ℝ) * ‖d‖ ^ 2 + ∑ k : Fin K, ‖x k - clientAverage x‖ ^ 2 := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hsum_zero : ∑ k : Fin K, (x k - clientAverage x) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ K (clientAverage x), clientAverage, smul_smul,
      mul_inv_cancel₀ hKne, one_smul, sub_self]
  have hpt : ∀ k : Fin K, ‖(clientAverage x - d) - x k‖ ^ 2 =
      ‖d‖ ^ 2 + 2 * inner ℝ d (x k - clientAverage x) + ‖x k - clientAverage x‖ ^ 2 := fun k ↦ by
    have heq : (clientAverage x - d) - x k = -(d + (x k - clientAverage x)) := by abel
    rw [heq, norm_neg, norm_add_sq_real]
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← inner_sum, hsum_zero,
    inner_zero_right, mul_zero, add_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-! ## Section 2: Euclidean Gradient and Adjoint Jacobian Calculus -/

/-- The adjoint Jacobian $(\mathrm{D}g(x))^\dagger : \mathbb{R}^{d_g} \toL[\mathbb{R}] \mathbb{R}^d$
of a vector-valued mapping $g : \mathbb{R}^d \to \mathbb{R}^{d_g}$ at $x$, defined as the Hilbert
space adjoint of the Fréchet derivative `fderiv ℝ g x`. -/
noncomputable def adjointJacobian {d d_g : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d_g) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearMap.adjoint (fderiv ℝ g x)

/-- Unfolding lemma for `adjointJacobian`. -/
theorem adjointJacobian_def {d d_g : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)) (x : EuclideanSpace ℝ (Fin d)) :
    adjointJacobian g x = ContinuousLinearMap.adjoint (fderiv ℝ g x) := rfl

/-- Fundamental inner-product identity on the left for `adjointJacobian`. -/
@[simp]
theorem inner_adjointJacobian_left {d d_g : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x u : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d_g)) :
    inner ℝ (adjointJacobian g x v) u = inner ℝ v (fderiv ℝ g x u) :=
  ContinuousLinearMap.adjoint_inner_left (fderiv ℝ g x) u v

/-- Fundamental inner-product identity on the right for `adjointJacobian`. -/
@[simp]
theorem inner_adjointJacobian_right {d d_g : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x u : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d_g)) :
    inner ℝ u (adjointJacobian g x v) = inner ℝ (fderiv ℝ g x u) v :=
  ContinuousLinearMap.adjoint_inner_right (fderiv ℝ g x) u v

/-- The operator norm of `adjointJacobian g x` equals the operator norm of `fderiv ℝ g x`. -/
@[simp]
theorem norm_adjointJacobian_eq_norm_fderiv {d d_g : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)) (x : EuclideanSpace ℝ (Fin d)) :
    ‖adjointJacobian g x‖ = ‖fderiv ℝ g x‖ :=
  ContinuousLinearMap.adjoint.norm_map (fderiv ℝ g x)

/-- The norm of the Euclidean gradient equals the operator norm of the Fréchet derivative. -/
@[simp]
theorem norm_gradient_eq_norm_fderiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (f : E → ℝ) (x : E) :
    ‖gradient f x‖ = ‖fderiv ℝ f x‖ :=
  (InnerProductSpace.toDual ℝ E).symm.norm_map (fderiv ℝ f x)

/-- Chain rule for the gradient of a composition $f \circ g$:
$\nabla (f \circ g)(x) = (\mathrm{D}g(x))^\dagger \nabla f(g(x))$. -/
theorem gradient_comp_eq_adjointJacobian {d d_g : ℕ}
    (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)) (x : EuclideanSpace ℝ (Fin d))
    (hg : DifferentiableAt ℝ g x) (hf : DifferentiableAt ℝ f (g x)) :
    gradient (f ∘ g) x = adjointJacobian g x (gradient f (g x)) := by
  refine ext_inner_right ℝ fun u ↦ ?_
  rw [inner_gradient_left, fderiv_comp x hf hg, ContinuousLinearMap.comp_apply,
    ← inner_gradient_left, inner_adjointJacobian_left]

/-- If a scalar function $f$ is $B_f$-Lipschitz, its gradient norm is bounded by $B_f$. -/
theorem norm_gradient_le_of_lipschitz {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (B_f : ℝ) (hB : 0 ≤ B_f)
    (hlip : ∀ y₁ y₂ : E, ‖f y₁ - f y₂‖ ≤ B_f * ‖y₁ - y₂‖) (y : E) : ‖gradient f y‖ ≤ B_f := by
  rw [norm_gradient_eq_norm_fderiv]
  exact norm_fderiv_le_of_lip' ℝ hB (Filter.Eventually.of_forall fun z ↦ hlip z y)

/-- If a vector-valued function $g$ is $B_g$-Lipschitz, the operator norm of its adjoint Jacobian is
bounded by $B_g$ everywhere. -/
theorem norm_adjointJacobian_le_of_lipschitz {d d_g : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)) (B_g : ℝ) (hB : 0 ≤ B_g)
    (hlip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ B_g * ‖x₁ - x₂‖) (x : EuclideanSpace ℝ (Fin d)) :
    ‖adjointJacobian g x‖ ≤ B_g := by
  rw [norm_adjointJacobian_eq_norm_fderiv]
  exact norm_fderiv_le_of_lip' ℝ hB (Filter.Eventually.of_forall fun z ↦ hlip z x)

/-- If $g$ is $B_g$-Lipschitz, applying its adjoint Jacobian to any vector $v$ scales the norm by at
most $B_g$. -/
theorem norm_adjointJacobian_apply_le_of_lipschitz {d d_g : ℕ}
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g)) (B_g : ℝ) (hB : 0 ≤ B_g)
    (hlip : ∀ x₁ x₂, ‖g x₁ - g x₂‖ ≤ B_g * ‖x₁ - x₂‖)
    (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d_g)) :
    ‖adjointJacobian g x v‖ ≤ B_g * ‖v‖ :=
  (ContinuousLinearMap.le_opNorm (adjointJacobian g x) v).trans
    (mul_le_mul_of_nonneg_right (norm_adjointJacobian_le_of_lipschitz g B_g hB hlip x)
      (norm_nonneg v))

/-- The gradient of a finite sum of differentiable scalar functions is the sum of their
gradients. -/
theorem gradient_sum {ι E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (s : Finset ι) (f : ι → E → ℝ) (x : E) (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    gradient (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, gradient (f i) x := by
  have hfun : (fun y ↦ ∑ i ∈ s, f i y) = ∑ i ∈ s, f i := by ext y; simp
  rw [gradient, hfun, fderiv_sum hf, map_sum]; rfl

/-- The gradient of a scalar multiple of a function is the scalar multiple of its gradient. -/
theorem gradient_const_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (f : E → ℝ) (x : E) :
    gradient (fun y ↦ c * f y) x = c • gradient f x := by
  by_cases hf : DifferentiableAt ℝ f x
  · rw [gradient, fderiv_const_mul hf, map_smul]; rfl
  · by_cases hc : c = 0
    · subst hc; simp
    · have hcf : ¬DifferentiableAt ℝ (fun y ↦ c * f y) x := fun h ↦
        hf (by simpa [inv_mul_cancel_left₀ hc] using h.const_mul c⁻¹)
      rw [gradient_eq_zero_of_not_differentiableAt hcf,
        gradient_eq_zero_of_not_differentiableAt hf, smul_zero]

/-- The gradient of the sum of two differentiable functions is the sum of their gradients. -/
theorem gradient_add {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f₁ f₂ : E → ℝ} {x : E}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) :
    gradient (fun y ↦ f₁ y + f₂ y) x = gradient f₁ x + gradient f₂ x := by
  change gradient (f₁ + f₂) x = gradient f₁ x + gradient f₂ x
  rw [gradient, fderiv_add hf₁ hf₂, map_add]; rfl

/-- The adjoint Jacobian of a client average of differentiable vector-valued functions is the client
average of their adjoint Jacobians. -/
theorem adjointJacobian_clientAverage {K d d_g : ℕ}
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x : EuclideanSpace ℝ (Fin d)) (hg : ∀ k : Fin K, DifferentiableAt ℝ (g k) x) :
    adjointJacobian (fun y ↦ clientAverage (fun k ↦ g k y)) x =
      clientAverage (fun k ↦ adjointJacobian (g k) x) := by
  have hfun : (fun y ↦ clientAverage (fun k ↦ g k y)) = (K : ℝ)⁻¹ • ∑ k : Fin K, g k := by
    ext y i; simp [clientAverage]
  rw [adjointJacobian, hfun, fderiv_const_smul (DifferentiableAt.sum fun k _ ↦ hg k),
    fderiv_sum (fun k _ ↦ hg k), map_smul, map_sum]; rfl

/-! ## Section 3: Federated Compositional Optimization Problem Formulation -/

/-- Basic centralized compositional objective $f(g(x))$. -/
def basicCompositeObj {d d_g : ℕ} (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := f (g x)

/-- Unfolding lemma for `basicCompositeObj`. -/
@[simp]
theorem basicCompositeObj_apply {d d_g : ℕ} (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x : EuclideanSpace ℝ (Fin d)) : basicCompositeObj f g x = f (g x) := rfl

/-- Global non-compositional objective $h(x) = \frac{1}{K} \sum_{k=1}^K h_k(x)$. -/
noncomputable def globalNonCompObj {K d : ℕ}
    (h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (K : ℝ)⁻¹ * ∑ k : Fin K, h k x

/-- Unfolding lemma for `globalNonCompObj`. -/
theorem globalNonCompObj_def {K d : ℕ}
    (h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    globalNonCompObj h x = (K : ℝ)⁻¹ * ∑ k : Fin K, h k x := rfl

@[simp]
theorem globalNonCompObj_zero {K d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    globalNonCompObj (fun _ : Fin K ↦ fun _ ↦ (0 : ℝ)) x = 0 := by
  simp [globalNonCompObj]

/-- Global inner embedding $g(x) = \frac{1}{K} \sum_{k=1}^K g_k(x)$. -/
noncomputable def globalInnerObj {K d d_g : ℕ}
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d_g) := clientAverage (fun k ↦ g k x)

/-- Unfolding lemma for `globalInnerObj`. -/
theorem globalInnerObj_def {K d d_g : ℕ}
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x : EuclideanSpace ℝ (Fin d)) : globalInnerObj g x = clientAverage (fun k ↦ g k x) := rfl

/-- Federated compositional objective $\Phi(x) = h(x) + f(g(x))$ where
$h(x) = \frac{1}{K} \sum_{k=1}^K h_k(x)$ and $g(x) = \frac{1}{K} \sum_{k=1}^K g_k(x)$. -/
noncomputable def fedCompositeObj {K d d_g : ℕ}
    (h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := globalNonCompObj h x + f (globalInnerObj g x)

/-- Unfolding lemma for `fedCompositeObj`. -/
theorem fedCompositeObj_def {K d d_g : ℕ}
    (h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x : EuclideanSpace ℝ (Fin d)) :
    fedCompositeObj h f g x = globalNonCompObj h x + f (globalInnerObj g x) := rfl

/-- Non-distributed compositional objective $\frac{1}{K} \sum_{k=1}^K f_k(g_k(x))$ where each
client evaluates the outer composition locally on its own inner function $g_k(x)$. -/
noncomputable def nonDistCompositeObj {K d d_g : ℕ}
    (f : Fin K → EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (K : ℝ)⁻¹ * ∑ k : Fin K, f k (g k x)

/-- Unfolding lemma for `nonDistCompositeObj`. -/
theorem nonDistCompositeObj_def {K d d_g : ℕ}
    (f : Fin K → EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x : EuclideanSpace ℝ (Fin d)) :
    nonDistCompositeObj f g x = (K : ℝ)⁻¹ * ∑ k : Fin K, f k (g k x) := rfl

/-- Separation between the distributed compositional objective $f(\frac{1}{K}\sum_k g_k(x))$ and
the non-distributed objective $\frac{1}{K}\sum_k f(g_k(x))$ on $K = 2$ clients. -/
theorem exists_fedCompositeObj_ne_nonDistCompositeObj :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (x : EuclideanSpace ℝ (Fin 1)),
      fedCompositeObj (fun _ _ ↦ 0) f g x ≠ nonDistCompositeObj (fun _ ↦ f) g x := by
  refine ⟨fun y ↦ (y 0) ^ 2,
    fun k _ ↦ WithLp.toLp 2 (fun _ ↦ if k = 0 then (1 : ℝ) else -1), 0, ?_⟩
  simp [fedCompositeObj, globalNonCompObj, globalInnerObj, clientAverage, nonDistCompositeObj,
    Fin.sum_univ_two]

/-- The gradient of the global non-compositional objective is the client average of local
gradients. -/
theorem gradient_globalNonCompObj {K d : ℕ}
    (h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hh : ∀ k : Fin K, DifferentiableAt ℝ (h k) x) :
    gradient (globalNonCompObj h) x = clientAverage (fun k ↦ gradient (h k) x) := by
  unfold globalNonCompObj clientAverage
  rw [gradient_const_mul, gradient_sum Finset.univ h x (fun k _ ↦ hh k)]

/-- The adjoint Jacobian of the global inner objective is the client average of local adjoint
Jacobians. -/
theorem adjointJacobian_globalInnerObj {K d d_g : ℕ}
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x : EuclideanSpace ℝ (Fin d)) (hg : ∀ k : Fin K, DifferentiableAt ℝ (g k) x) :
    adjointJacobian (globalInnerObj g) x = clientAverage (fun k ↦ adjointJacobian (g k) x) :=
  adjointJacobian_clientAverage g x hg

/-- Differentiability of `globalNonCompObj` at $x$ from local differentiability. -/
theorem differentiableAt_globalNonCompObj {K d : ℕ}
    (h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (hh : ∀ k : Fin K, DifferentiableAt ℝ (h k) x) :
    DifferentiableAt ℝ (globalNonCompObj h) x :=
  (DifferentiableAt.fun_sum fun k _ ↦ hh k).const_mul (K : ℝ)⁻¹

/-- Differentiability of `globalInnerObj` at $x$ from local differentiability. -/
theorem differentiableAt_globalInnerObj {K d d_g : ℕ}
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x : EuclideanSpace ℝ (Fin d)) (hg : ∀ k : Fin K, DifferentiableAt ℝ (g k) x) :
    DifferentiableAt ℝ (globalInnerObj g) x :=
  (DifferentiableAt.fun_sum fun k _ ↦ hg k).const_smul (K : ℝ)⁻¹

/-- Gradient formula for the federated compositional objective:
$\nabla \Phi(x) =
\frac{1}{K} \sum_{k=1}^K [\nabla h_k(x) + (\mathrm{D}g_k(x))^\dagger \nabla f(g(x))]$. -/
theorem gradient_fedCompositeObj {K d d_g : ℕ}
    (h : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (f : EuclideanSpace ℝ (Fin d_g) → ℝ)
    (g : Fin K → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d_g))
    (x : EuclideanSpace ℝ (Fin d)) (hh : ∀ k : Fin K, DifferentiableAt ℝ (h k) x)
    (hg : ∀ k : Fin K, DifferentiableAt ℝ (g k) x)
    (hf : DifferentiableAt ℝ f (globalInnerObj g x)) :
    gradient (fedCompositeObj h f g) x =
      clientAverage (fun k ↦
        gradient (h k) x + adjointJacobian (g k) x (gradient f (globalInnerObj g x))) := by
  have hDiffH := differentiableAt_globalNonCompObj h x hh
  have hDiffG := differentiableAt_globalInnerObj g x hg
  have hComp : (fun y ↦ f (globalInnerObj g y)) = f ∘ globalInnerObj g := rfl
  unfold fedCompositeObj
  rw [gradient_add hDiffH (hComp ▸ hf.comp x hDiffG), gradient_globalNonCompObj h x hh, hComp,
    gradient_comp_eq_adjointJacobian f (globalInnerObj g) x hDiffG hf,
    adjointJacobian_globalInnerObj g x hg, clientAverage_add]
  simp [clientAverage]

end Papers.arxiv_2311_12652
