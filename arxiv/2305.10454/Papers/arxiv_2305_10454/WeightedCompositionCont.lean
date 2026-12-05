module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Representations of polynomial covariance type commutation relations
   by piecewise function multiplication and composition operators", arXiv:2305.10454,
   https://arxiv.org/abs/2305.10454v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Order.Compact

import Mathlib.Tactic

/-!
# Weighted Composition and Point-Evaluation Operators on $C[\alpha, \beta]$

This module formalizes under standard Lean axioms the theory of polynomial covariance commutation
relations $A B = B F(A)$ for bounded linear operators on the Banach algebra $C[\alpha, \beta]$
modeled as `C(Set.Icc α β, ℝ)`, involving general weighted composition operators
$(T_{w, \sigma} x)(t) = w(t) x(\sigma(t))$, continuous multiplication operators
$(M_w x)(t) = w(t) x(t)$, and rank-one point-evaluation multiplication operators
$(T_{w, \upsilon_\gamma} x)(t) = w(t) x(\gamma)$.

## Main declarations

* `Papers.arxiv_2305_10454.weightedCompContOp`: the bounded linear weighted composition operator
  $T_{w, \sigma} : C(X, \mathbb{R}) \to_L C(X, \mathbb{R})$ on a compact topological space $X$.
* `Papers.arxiv_2305_10454.mulContOp`: the bounded linear multiplication operator
  $M_w = T_{w, \mathrm{id}}$ on $C(X, \mathbb{R})$.
* `Papers.arxiv_2305_10454.evalMulContOp`: the bounded linear point-evaluation multiplication
  operator $T_{w, \upsilon_\gamma}$ sending $x \mapsto (t \mapsto w(t) x(\gamma))$.
* `Papers.arxiv_2305_10454.weightedCompContOp_comm_monomial_apply_iff` and
  `Papers.arxiv_2305_10454.weightedCompContOp_comm_monomial_eq_iff_of_orbit_eq`: pointwise and
  support characterizations of $A B x = B (\delta A^m) x$ for weighted composition operators.
* `Papers.arxiv_2305_10454.support_inter_eq_empty_of_volume_image_eq_zero`: on a non-degenerate
  compact interval $[\alpha, \beta]$ with $\alpha < \beta$, two continuous functions whose
  supports intersect in a set of Lebesgue measure zero have disjoint supports.
* `Papers.arxiv_2305_10454.evalMulContOp_mul_mulContOp_apply_iff`: pointwise characterization of
  $(A B x)(t) = (B F(A) x)(t)$ when $A = T_{a, \upsilon_\gamma}$ and $B = M_b$.
* `Papers.arxiv_2305_10454.evalMulContOp_mul_mulContOp_ne_of_not_const_on_Ioo`,
  `Papers.arxiv_2305_10454.evalMulContOp_mul_mulContOp_eq_iff_of_coeff_zero`, and
  `Papers.arxiv_2305_10454.evalMulContOp_mul_mulContOp_eq_iff_of_const_right`: non-existence and
  disjoint-support criteria when $a(\gamma) \neq 0$, $b(\gamma) \neq 0$, and $F(0) = 0$.
* `Papers.arxiv_2305_10454.evalMulContOp_mul_mulContOp_eq_iff_of_apply_eq_zero`,
  `Papers.arxiv_2305_10454.evalMulContOp_mul_mulContOp_eq_iff_of_right_apply_eq_zero`, and
  `Papers.arxiv_2305_10454.evalMulContOp_mul_mulContOp_eq_iff_of_both_apply_eq_zero`: complete
  classifications in the boundary-vanishing regimes $a(\gamma) = 0$ or $b(\gamma) = 0$.
* `Papers.arxiv_2305_10454.mulContOp_mul_evalMulContOp_eq_iff` and
  `Papers.arxiv_2305_10454.mulContOp_mul_evalMulContOp_eq_iff_of_apply_eq_zero`: disjoint-support
  characterization when $A = M_a$ is a multiplication operator and $B = T_{b, \upsilon_\gamma}$.
* Concrete continuous-function representations on $[0, 3]$, $[0, 2]$, and $[-1, 1]$, including the
  one-parameter deformed Weyl family $B A_\nu - A_\nu B = B$.

## Source correspondence

* Section 5 introductory identity $T_{w, \upsilon_\gamma} = T_{w, \sigma}$ for
  $\sigma = \upsilon_\gamma$: `evalMulContOp_eq_weightedCompContOp`.
* Section 5.1, Proposition 5.2:
  `weightedCompContOp_comm_monomial_apply_iff`, `weightedCompContOp_comm_monomial_iff_forall`,
  `weightedCompContOp_comm_monomial_eq_iff_of_orbit_eq`.
* Section 5.1.1, Lemma 5.3:
  `support_inter_eq_empty_of_volume_image_eq_zero`,
  `support_inter_eq_empty_iff_volume_image_eq_zero`.
* Section 5.1.1, Proposition 5.4:
  `evalMulContOp_mul_mulContOp_apply_iff`, `evalMulContOp_mul_mulContOp_sum_monomial_apply_iff`.
* Section 5.1.1, Corollary 5.5 and Remark 5.1:
  `evalMulContOp_mul_mulContOp_ne_of_not_const_on_Ioo`,
  `evalMulContOp_mul_mulContOp_eq_iff_of_coeff_zero`,
  `evalMulContOp_mul_mulContOp_eq_iff_of_const_right`,
  `sum_coeff_pow_eq_one_of_evalMulContOp_comm`.
* Section 5.1.1, Example 5.6: `quadCutoffWeight`, `constCubicWeight`,
  `quadCutoffWeight_evalMul_comm_iff`.
* Section 5.1.1, Corollary 5.7 and Remark 5.2:
  `evalMulContOp_mul_mulContOp_eq_iff_of_apply_eq_zero`,
  `evalMulContOp_mul_mulContOp_eq_smul_iff`,
  `evalMulContOp_comm_iff_quantum_plane_of_apply_eq_zero`.
* Section 5.1.1, Corollary 5.8:
  `evalMulContOp_mul_mulContOp_eq_iff_of_right_apply_eq_zero`.
* Section 5.1.1, Examples 5.9 and 5.10: `leftQuadBumpWeight`, `rightQuadBumpWeight`,
  `leftQuadBumpWeight_evalMul_comm_of_coeff_zero`, `oneAddSqWeight`, `coordWeightNegOneOne`,
  `oneAddSqWeight_evalMul_comm_iff`.
* Section 5.1.1, Corollary 5.11 and
  Example 5.12: `evalMulContOp_mul_mulContOp_eq_iff_of_both_apply_eq_zero`, `sinPiWeight`,
  `sqSubOneWeight`, `sinPiWeight_evalMul_comm_iff`.
* Section 5.1.2, Proposition 5.13 and Example 5.14:
  `mulContOp_mul_evalMulContOp_eq_iff`, `mulContOp_mul_evalMulContOp_eq_smul_pow_iff`.
* Section 5.1.2, Example 5.15: `shiftedLeftSinWeight`, `rightSinWeight`,
  `shiftedLeftSinWeight_comm_iff`, `shiftedLeftSinWeight_param_iff_fixedPoint`,
  `shiftedLeftSinWeight_param_iff_eval_sub_X_add_one`, `shiftedLeftSinWeight_weyl_comm`.
* Section 5.1.2, Corollary 5.16: `mulContOp_mul_evalMulContOp_eq_iff_of_apply_eq_zero`,
  `apply_eq_zero_of_mulContOp_comm_of_coeff_zero_ne_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_10454

/-! ### Bounded Weighted Composition, Multiplication, and Point-Evaluation Operators -/

section GeneralCompact

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- The bounded linear weighted composition operator $T_{w, \sigma}$ on $C(X, \mathbb{R})$ for a
compact space $X$, sending $x$ to $t \mapsto w(t) x(\sigma(t))$. -/
def weightedCompContOp (w : C(X, ℝ)) (σ : C(X, X)) : C(X, ℝ) →L[ℝ] C(X, ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ w * x.comp σ
      map_add' := fun x y ↦ by ext t; simp [mul_add]
      map_smul' := fun c x ↦ by ext t; simp }
    ‖w‖
    (fun x ↦ by
      rw [ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg w) (norm_nonneg x))]
      intro t
      calc
        ‖(w * x.comp σ) t‖ = ‖w t‖ * ‖x (σ t)‖ := by simp [norm_mul]
        _ ≤ ‖w‖ * ‖x‖ :=
          mul_le_mul (w.norm_coe_le_norm t) (x.norm_coe_le_norm (σ t))
            (norm_nonneg _) (norm_nonneg _))

/-- Applying $T_{w, \sigma}$ to $x \in C(X, \mathbb{R})$ equals $w \cdot (x \circ \sigma)$. -/
theorem weightedCompContOp_apply_eq (w : C(X, ℝ)) (σ : C(X, X)) (x : C(X, ℝ)) :
    weightedCompContOp w σ x = w * x.comp σ := by rfl

@[simp, grind =]
theorem weightedCompContOp_apply (w : C(X, ℝ)) (σ : C(X, X)) (x : C(X, ℝ)) (t : X) :
    weightedCompContOp w σ x t = w t * x (σ t) := by rfl

/-- The operator norm of $T_{w, \sigma}$ on $C(X, \mathbb{R})$ is at most $\|w\|_\infty$. -/
theorem norm_weightedCompContOp_le (w : C(X, ℝ)) (σ : C(X, X)) :
    ‖weightedCompContOp w σ‖ ≤ ‖w‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg w) _

@[simp]
theorem weightedCompContOp_zero_left (σ : C(X, X)) :
    weightedCompContOp (0 : C(X, ℝ)) σ = 0 := by ext x t; simp

@[simp]
theorem weightedCompContOp_one_id :
    weightedCompContOp (1 : C(X, ℝ)) (ContinuousMap.id X) = 1 := by ext x t; simp

/-- Composition of two weighted composition operators on $C(X, \mathbb{R})$ is a weighted
composition operator with weight $a \cdot (b \circ \upsilon)$ and symbol $\sigma \circ \upsilon$. -/
theorem weightedCompContOp_mul (a b : C(X, ℝ)) (υ σ : C(X, X)) :
    weightedCompContOp a υ * weightedCompContOp b σ =
      weightedCompContOp (a * b.comp υ) (σ.comp υ) := by ext x t; simp [mul_assoc]

/-- For every $m \in \mathbb{N}$, the $m$-th iterate of $T_{w, \sigma}$ acts pointwise as
$(T_{w, \sigma}^m x)(t) = \left(\prod_{k=0}^{m-1} w(\sigma^{\circ k}(t))\right)
x(\sigma^{\circ m}(t))$. -/
theorem weightedCompContOp_pow_apply (w : C(X, ℝ)) (σ : C(X, X)) (m : ℕ) (x : C(X, ℝ)) (t : X) :
    ((weightedCompContOp w σ ^ m) x) t =
      (∏ k ∈ Finset.range m, w ((σ^[k]) t)) * x ((σ^[m]) t) := by
  induction m generalizing t with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, weightedCompContOp_apply, ih (σ t), Finset.prod_range_succ']
    simp only [Function.iterate_zero_apply, Function.iterate_succ_apply]
    ring

/-- The bounded linear multiplication operator $M_w = T_{w, \mathrm{id}}$ on $C(X, \mathbb{R})$,
sending $x$ to $w \cdot x$. -/
def mulContOp (w : C(X, ℝ)) : C(X, ℝ) →L[ℝ] C(X, ℝ) :=
  weightedCompContOp w (ContinuousMap.id X)

/-- Multiplication operator $M_w$ equals the weighted composition operator $T_{w, \mathrm{id}}$. -/
theorem mulContOp_eq_weightedCompContOp (w : C(X, ℝ)) :
    mulContOp w = weightedCompContOp w (ContinuousMap.id X) := by rfl

@[simp, grind =]
theorem mulContOp_apply (w x : C(X, ℝ)) (t : X) :
    mulContOp w x t = w t * x t := by rfl

/-- The operator norm of $M_w$ on $C(X, \mathbb{R})$ is at most $\|w\|_\infty$. -/
theorem norm_mulContOp_le (w : C(X, ℝ)) : ‖mulContOp w‖ ≤ ‖w‖ :=
  norm_weightedCompContOp_le w (ContinuousMap.id X)

@[simp]
theorem mulContOp_zero : mulContOp (0 : C(X, ℝ)) = 0 := by ext x t; simp

@[simp]
theorem mulContOp_one : mulContOp (1 : C(X, ℝ)) = 1 := by ext x t; simp

/-- Multiplication operators on $C(X, \mathbb{R})$ preserve addition of weights. -/
@[simp]
theorem mulContOp_add (a b : C(X, ℝ)) :
    mulContOp (a + b) = mulContOp a + mulContOp b := by ext x t; simp [add_mul]

/-- Multiplication operators on $C(X, \mathbb{R})$ preserve subtraction of weights. -/
@[simp]
theorem mulContOp_sub (a b : C(X, ℝ)) :
    mulContOp (a - b) = mulContOp a - mulContOp b := by ext x t; simp [sub_mul]

/-- Multiplication operators on $C(X, \mathbb{R})$ preserve real scalar multiplication. -/
@[simp]
theorem mulContOp_smul (c : ℝ) (a : C(X, ℝ)) :
    mulContOp (c • a) = c • mulContOp a := by ext x t; simp [mul_assoc]

/-- Multiplication operators on $C(X, \mathbb{R})$ preserve multiplication of weights. -/
@[simp]
theorem mulContOp_mul (a b : C(X, ℝ)) :
    mulContOp (a * b) = mulContOp a * mulContOp b := by ext x t; simp [mul_assoc]

@[simp]
theorem mulContOp_pow_apply (w : C(X, ℝ)) (m : ℕ) (x : C(X, ℝ)) (t : X) :
    ((mulContOp w ^ m) x) t = (w t) ^ m * x t := by
  rw [mulContOp_eq_weightedCompContOp, weightedCompContOp_pow_apply]
  simp

/-- Polynomial functional calculus of a continuous multiplication operator acts pointwise by
evaluating the polynomial on the weight: $(F(M_w) x)(t) = F(w(t)) x(t)$. -/
@[simp]
theorem aeval_mulContOp_apply (w : C(X, ℝ)) (F : Polynomial ℝ) (x : C(X, ℝ)) (t : X) :
    (Polynomial.aeval (mulContOp w) F x) t = F.eval (w t) * x t := by
  induction F using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, hp, hq, Polynomial.eval_add, add_mul]
  | monomial n c => simp [Polynomial.aeval_monomial, Polynomial.eval_monomial, mul_assoc]

/-- The bounded linear point-evaluation multiplication ("boundary value" / rank-one) operator
$T_{w, \upsilon_\gamma}$ on $C(X, \mathbb{R})$, sending $x$ to $t \mapsto w(t) x(\gamma)$. -/
def evalMulContOp (w : C(X, ℝ)) (γ : X) : C(X, ℝ) →L[ℝ] C(X, ℝ) :=
  weightedCompContOp w (ContinuousMap.const X γ)

/-- The point-evaluation multiplication operator $T_{w, \upsilon_\gamma}$ coincides with the
weighted composition operator $T_{w, \sigma}$ for the constant map $\sigma = \upsilon_\gamma$. -/
theorem evalMulContOp_eq_weightedCompContOp (w : C(X, ℝ)) (γ : X) :
    evalMulContOp w γ = weightedCompContOp w (ContinuousMap.const X γ) := by rfl

@[simp, grind =]
theorem evalMulContOp_apply (w : C(X, ℝ)) (γ : X) (x : C(X, ℝ)) (t : X) :
    evalMulContOp w γ x t = w t * x γ := by rfl

/-- The operator norm of $T_{w, \upsilon_\gamma}$ is bounded by $\|w\|_\infty$. -/
theorem norm_evalMulContOp_le (w : C(X, ℝ)) (γ : X) : ‖evalMulContOp w γ‖ ≤ ‖w‖ :=
  norm_weightedCompContOp_le w (ContinuousMap.const X γ)

@[simp]
theorem evalMulContOp_zero_left (γ : X) : evalMulContOp (0 : C(X, ℝ)) γ = 0 := by ext x t; simp

/-- For every positive integer $m \ge 1$, the $m$-th power of $A = T_{a, \upsilon_\gamma}$ acts as
$(A^m x)(t) = a(t) a(\gamma)^{m - 1} x(\gamma)$. -/
theorem evalMulContOp_pow_apply {m : ℕ} (hm : 0 < m) (a : C(X, ℝ)) (γ : X) (x : C(X, ℝ)) (t : X) :
    ((evalMulContOp a γ ^ m) x) t = a t * (a γ) ^ (m - 1) * x γ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  clear hm
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, evalMulContOp_apply, ih γ]
    simp only [Nat.succ_sub_one]
    ring

/-- When $a(\gamma) = 0$, the point-evaluation multiplication operator $A = T_{a, \upsilon_\gamma}$
satisfies $A^2 = 0$. -/
theorem evalMulContOp_sq_eq_zero_of_apply_eq_zero {a : C(X, ℝ)} {γ : X} (haγ : a γ = 0) :
    evalMulContOp a γ ^ 2 = 0 := by
  ext x t
  rw [evalMulContOp_pow_apply (by decide) a γ x t, haγ]
  simp

private lemma range_succ_eq_insert_Icc (n : ℕ) :
    Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
  ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega

/-- Pointwise formula for the polynomial evaluation $F(A) x$ of $A = T_{a, \upsilon_\gamma}$:
$(F(A) x)(t) = F(0) x(t) + a(t) x(\gamma) \sum_{j = 1}^{\deg F} \delta_j a(\gamma)^{j - 1}$. -/
theorem aeval_evalMulContOp_apply (a : C(X, ℝ)) (γ : X) (F : Polynomial ℝ) (x : C(X, ℝ)) (t : X) :
    (Polynomial.aeval (evalMulContOp a γ) F x) t =
      F.coeff 0 * x t +
        a t * x γ * ∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j * (a γ) ^ (j - 1) := by
  rw [Polynomial.aeval_eq_sum_range, range_succ_eq_insert_Icc]
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 F.natDegree := by simp
  rw [Finset.sum_insert h0]
  simp only [pow_zero, add_apply, smul_apply, one_apply_eq_self, ContinuousMap.add_apply,
    ContinuousMap.smul_apply, smul_eq_mul, FunLike.coe_sum, Finset.sum_apply,
    ContinuousMap.coe_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [Finset.mem_Icc] at hj
  rw [evalMulContOp_pow_apply (by omega : 0 < j) a γ x t]
  ring

private lemma sum_coeff_pow_sub_one_at_zero (F : Polynomial ℝ) :
    ∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j * (0 : ℝ) ^ (j - 1) = F.coeff 1 := by
  rcases Nat.eq_zero_or_pos F.natDegree with hdeg | hdeg
  · have h1 : F.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    simp [hdeg, h1]
  · have hsplit : Finset.Icc 1 F.natDegree = insert 1 (Finset.Icc 2 F.natDegree) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1 : (1 : ℕ) ∉ Finset.Icc 2 F.natDegree := by simp
    rw [hsplit, Finset.sum_insert h1]
    simp only [Nat.sub_self, pow_zero, mul_one]
    suffices ∑ x ∈ Finset.Icc 2 F.natDegree, F.coeff x * (0 : ℝ) ^ (x - 1) = 0 by linarith
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    simp [zero_pow (by omega : j - 1 ≠ 0)]

/-- When $a(\gamma) = 0$, every polynomial in $A = T_{a, \upsilon_\gamma}$ collapses to its
constant and linear terms: $F(A) = F(0) I + F'(0) A$. -/
theorem aeval_evalMulContOp_of_apply_eq_zero {a : C(X, ℝ)} {γ : X} (haγ : a γ = 0)
    (F : Polynomial ℝ) :
    Polynomial.aeval (evalMulContOp a γ) F =
      F.coeff 0 • (1 : C(X, ℝ) →L[ℝ] C(X, ℝ)) + F.coeff 1 • evalMulContOp a γ := by
  ext x t
  rw [aeval_evalMulContOp_apply, haγ, sum_coeff_pow_sub_one_at_zero]
  simp
  ring

end GeneralCompact

private lemma support_inter_eq_empty_iff_mul_eq_zero {Y : Type*} (f g : Y → ℝ) :
    Function.support f ∩ Function.support g = ∅ ↔ ∀ t : Y, f t * g t = 0 := by
  constructor
  · intro h t
    by_cases hf : f t = 0
    · simp [hf]
    · have hg : g t = 0 := by
        by_contra hg
        exact Set.eq_empty_iff_forall_notMem.mp h t ⟨hf, hg⟩
      simp [hg]
  · intro h
    rw [Set.eq_empty_iff_forall_notMem]
    rintro t ⟨hf, hg⟩
    rcases mul_eq_zero.mp (h t) with h0 | h0
    · exact hf h0
    · exact hg h0

/-! ### General Weighted Composition Operators on $C[\alpha, \beta]$ -/

section WeightedCompositionInterval

variable {α β : ℝ}

/-- Pointwise characterization of the monomial covariance relation $(A B x)(t) = (B F(A) x)(t)$ on
$C[\alpha, \beta]$ for weighted composition operators $A = T_{a, \upsilon}$, $B = T_{b, \sigma}$,
and $F(z) = \delta z^m$. -/
theorem weightedCompContOp_comm_monomial_apply_iff (a b : C(Set.Icc α β, ℝ))
    (υ σ : C(Set.Icc α β, Set.Icc α β)) (δ : ℝ) (m : ℕ) (x : C(Set.Icc α β, ℝ))
    (t : Set.Icc α β) :
    ((weightedCompContOp a υ * weightedCompContOp b σ) x) t =
        ((weightedCompContOp b σ *
            Polynomial.aeval (weightedCompContOp a υ) (Polynomial.monomial m δ)) x) t ↔
      a t * b (υ t) * x (σ (υ t)) =
        δ * b t * (∏ k ∈ Finset.range m, a ((υ^[k]) (σ t))) * x ((υ^[m]) (σ t)) := by
  rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
  simp only [mul_apply_eq_comp, smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
    weightedCompContOp_apply, weightedCompContOp_pow_apply]
  have hlhs : a t * (b (υ t) * x (σ (υ t))) = a t * b (υ t) * x (σ (υ t)) := by ring
  have hrhs :
      b t * (δ * ((∏ k ∈ Finset.range m, a ((υ^[k]) (σ t))) * x ((υ^[m]) (σ t)))) =
        δ * b t * (∏ k ∈ Finset.range m, a ((υ^[k]) (σ t))) * x ((υ^[m]) (σ t)) := by
    ring
  rw [hlhs, hrhs]

/-- Operator-level characterization of $A B = B (\delta A^m)$ on $C[\alpha, \beta]$ for weighted
composition operators $A = T_{a, \upsilon}$ and $B = T_{b, \sigma}$. -/
theorem weightedCompContOp_comm_monomial_iff_forall (a b : C(Set.Icc α β, ℝ))
    (υ σ : C(Set.Icc α β, Set.Icc α β)) (δ : ℝ) (m : ℕ) :
    weightedCompContOp a υ * weightedCompContOp b σ =
        weightedCompContOp b σ *
          Polynomial.aeval (weightedCompContOp a υ) (Polynomial.monomial m δ) ↔
      ∀ (x : C(Set.Icc α β, ℝ)) (t : Set.Icc α β),
        a t * b (υ t) * x (σ (υ t)) =
          δ * b t * (∏ k ∈ Finset.range m, a ((υ^[k]) (σ t))) * x ((υ^[m]) (σ t)) := by
  constructor
  · intro h x t
    exact (weightedCompContOp_comm_monomial_apply_iff a b υ σ δ m x t).mp (by rw [h])
  · intro h
    ext x t
    exact (weightedCompContOp_comm_monomial_apply_iff a b υ σ δ m x t).mpr (h x t)

/-- If $x \in C[\alpha, \beta]$ is invariant along the orbits $\sigma(\upsilon(t))$ and
$\upsilon^{\circ m}(\sigma(t))$ in the sense that $x(\sigma(\upsilon(t))) =
x(\upsilon^{\circ m}(\sigma(t)))$ for all $t \in [\alpha, \beta]$, then $A B x = B (\delta A^m) x$
holds if and only if $a(t) b(\upsilon(t)) = \delta b(t) \prod_{k = 0}^{m - 1}
a(\upsilon^{\circ k}(\sigma(t)))$ on the support of $t \mapsto x(\sigma(\upsilon(t)))$. -/
theorem weightedCompContOp_comm_monomial_eq_iff_of_orbit_eq (a b : C(Set.Icc α β, ℝ))
    (υ σ : C(Set.Icc α β, Set.Icc α β)) (δ : ℝ) (m : ℕ) {x : C(Set.Icc α β, ℝ)}
    (hx : ∀ t : Set.Icc α β, x (σ (υ t)) = x ((υ^[m]) (σ t))) :
    (weightedCompContOp a υ * weightedCompContOp b σ) x =
        (weightedCompContOp b σ *
          Polynomial.aeval (weightedCompContOp a υ) (Polynomial.monomial m δ)) x ↔
      ∀ t ∈ Function.support (fun t : Set.Icc α β ↦ x (σ (υ t))),
        a t * b (υ t) = δ * b t * ∏ k ∈ Finset.range m, a ((υ^[k]) (σ t)) := by
  rw [DFunLike.ext_iff]
  simp_rw [weightedCompContOp_comm_monomial_apply_iff]
  constructor
  · intro h t ht
    rw [Function.mem_support] at ht
    have ht_eq := h t
    rw [← hx t] at ht_eq
    exact mul_right_cancel₀ ht ht_eq
  · intro h t
    rw [← hx t]
    by_cases ht : x (σ (υ t)) = 0
    · simp [ht]
    · rw [h t ht]

end WeightedCompositionInterval

/-! ### Measure-Zero Support Intersection Lemma on $C[\alpha, \beta]$ -/

section MeasureZeroSupport

private lemma exists_Ioo_subset_of_mem_isOpen {α β : ℝ} (hαβ : α < β) {U : Set (Set.Icc α β)}
    (hU : IsOpen U) {t₀ : Set.Icc α β} (ht₀ : t₀ ∈ U) :
    ∃ u v : ℝ, u < v ∧ Set.Ioo u v ⊆ Subtype.val '' U := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU t₀ ht₀
  refine ⟨max α (t₀.1 - ε / 2), min β (t₀.1 + ε / 2), ?_, ?_⟩
  · simp only [max_lt_iff, lt_min_iff]
    exact ⟨⟨hαβ, by linarith [t₀.2.1, t₀.2.2]⟩, ⟨by linarith [t₀.2.1, t₀.2.2], by linarith⟩⟩
  · intro s hs
    simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hs
    refine ⟨⟨s, ⟨hs.1.1.le, hs.2.1.le⟩⟩, hball ?_, rfl⟩
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1.2], by linarith [hs.2.2]⟩

/-- For continuous functions $a, b \in C[\alpha, \beta]$ on a non-degenerate interval
$\alpha < \beta$, if the intersection $\mathrm{supp}(a) \cap \mathrm{supp}(b)$ has Lebesgue measure
zero in $\mathbb{R}$, then it is empty. -/
theorem support_inter_eq_empty_of_volume_image_eq_zero {α β : ℝ} (hαβ : α < β)
    (a b : C(Set.Icc α β, ℝ))
    (hvol : MeasureTheory.volume (Subtype.val '' (Function.support a ∩ Function.support b)) = 0) :
    Function.support a ∩ Function.support b = ∅ := by
  by_contra hne
  obtain ⟨t₀, ht₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hopen : IsOpen (Function.support a ∩ Function.support b) :=
    (isOpen_compl_singleton.preimage a.continuous).inter
      (isOpen_compl_singleton.preimage b.continuous)
  obtain ⟨u, v, huv, hsub⟩ := exists_Ioo_subset_of_mem_isOpen hαβ hopen ht₀
  have hpos : 0 < MeasureTheory.volume (Set.Ioo u v) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  exact (not_lt_of_ge (hvol ▸ MeasureTheory.measure_mono hsub)) hpos

/-- On a non-degenerate compact interval $[\alpha, \beta]$ with $\alpha < \beta$, the support
intersection $\mathrm{supp}(a) \cap \mathrm{supp}(b)$ of two continuous functions has Lebesgue
measure zero if and only if it is empty. -/
theorem support_inter_eq_empty_iff_volume_image_eq_zero {α β : ℝ} (hαβ : α < β)
    (a b : C(Set.Icc α β, ℝ)) :
    MeasureTheory.volume (Subtype.val '' (Function.support a ∩ Function.support b)) = 0 ↔
      Function.support a ∩ Function.support b = ∅ :=
  ⟨support_inter_eq_empty_of_volume_image_eq_zero hαβ a b, fun hemp ↦ by simp [hemp]⟩

end MeasureZeroSupport

/-! ### Representations When $B$ Is the Multiplication Operator -/

section BIsMultiplication

variable {α β : ℝ}

/-- Pointwise characterization of $(A B x)(t) = (B F(A) x)(t)$ on $C[\alpha, \beta]$ when
$A = T_{a, \upsilon_\gamma}$ is a point-evaluation multiplication operator and $B = M_b$ is a
multiplication operator. -/
theorem evalMulContOp_mul_mulContOp_apply_iff (a b : C(Set.Icc α β, ℝ)) (γ : Set.Icc α β)
    (F : Polynomial ℝ) (x : C(Set.Icc α β, ℝ)) (t : Set.Icc α β) :
    ((evalMulContOp a γ * mulContOp b) x) t =
        ((mulContOp b * Polynomial.aeval (evalMulContOp a γ) F) x) t ↔
      a t * b γ * x γ =
        F.coeff 0 * b t * x t +
          b t * a t * x γ * ∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j * (a γ) ^ (j - 1) := by
  simp only [mul_apply_eq_comp, evalMulContOp_apply, mulContOp_apply, aeval_evalMulContOp_apply]
  have hlhs : a t * (b γ * x γ) = a t * b γ * x γ := by ring
  have hrhs :
      b t * (F.coeff 0 * x t +
          a t * x γ * ∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j * (a γ) ^ (j - 1)) =
        F.coeff 0 * b t * x t +
          b t * a t * x γ * ∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j * (a γ) ^ (j - 1) := by
    ring
  rw [hlhs, hrhs]

/-- Explicit indexed-sum form of the pointwise commutation relation for
$F(z) = \sum_{j = 0}^n \delta_j z^j$, $A = T_{a, \upsilon_\gamma}$, and $B = M_b$. -/
theorem evalMulContOp_mul_mulContOp_sum_monomial_apply_iff (a b : C(Set.Icc α β, ℝ))
    (γ : Set.Icc α β) (n : ℕ) (δ : ℕ → ℝ) (x : C(Set.Icc α β, ℝ)) (t : Set.Icc α β) :
    ((evalMulContOp a γ * mulContOp b) x) t =
        ((mulContOp b *
            Polynomial.aeval (evalMulContOp a γ)
              (∑ j ∈ Finset.range (n + 1), Polynomial.monomial j (δ j))) x) t ↔
      a t * b γ * x γ =
        δ 0 * b t * x t +
          b t * a t * x γ * ∑ j ∈ Finset.Icc 1 n, δ j * (a γ) ^ (j - 1) := by
  have hrng : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  have h0 : (0 : ℕ) ∉ Finset.Icc 1 n := by simp
  rw [map_sum, hrng, Finset.sum_insert h0]
  simp_rw [Polynomial.aeval_monomial, ← Algebra.smul_def]
  simp only [mul_apply_eq_comp, evalMulContOp_apply, mulContOp_apply, pow_zero, add_apply,
    smul_apply, one_apply_eq_self, ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul,
    FunLike.coe_sum, Finset.sum_apply, ContinuousMap.coe_sum]
  have hsum :
      (∑ j ∈ Finset.Icc 1 n, δ j * ((evalMulContOp a γ ^ j) x) t) =
        a t * x γ * ∑ j ∈ Finset.Icc 1 n, δ j * (a γ) ^ (j - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [evalMulContOp_pow_apply (by omega : 0 < j) a γ x t]
    ring
  rw [hsum]
  have hlhs : a t * (b γ * x γ) = a t * b γ * x γ := by ring
  have hrhs :
      b t * (δ 0 * x t + a t * x γ * ∑ j ∈ Finset.Icc 1 n, δ j * (a γ) ^ (j - 1)) =
        δ 0 * b t * x t + b t * a t * x γ * ∑ j ∈ Finset.Icc 1 n, δ j * (a γ) ^ (j - 1) := by
    ring
  rw [hlhs, hrhs]

/-- When $F(0) = 0$, the operators $A = T_{a, \upsilon_\gamma}$ and $B = M_b$ on $C[\alpha, \beta]$
satisfy $A B = B F(A)$ if and only if $\mathrm{supp}(a) \cap \mathrm{supp}(b(\gamma) - k_1 b) =
\emptyset$, where $k_1 = \sum_{j = 1}^{\deg F} \delta_j a(\gamma)^{j - 1}$. -/
theorem evalMulContOp_mul_mulContOp_eq_iff_of_coeff_zero (a b : C(Set.Icc α β, ℝ))
    (γ : Set.Icc α β) {F : Polynomial ℝ} (hF0 : F.coeff 0 = 0) :
    evalMulContOp a γ * mulContOp b = mulContOp b * Polynomial.aeval (evalMulContOp a γ) F ↔
      Function.support a ∩
          Function.support
            (fun t : Set.Icc α β ↦
              b γ - b t * ∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j * (a γ) ^ (j - 1)) =
        ∅ := by
  rw [support_inter_eq_empty_iff_mul_eq_zero]
  constructor
  · intro hcomm t
    have h1 :=
      (evalMulContOp_mul_mulContOp_apply_iff a b γ F 1 t).mp (by rw [hcomm])
    simp only [hF0, zero_mul, zero_add, ContinuousMap.one_apply, mul_one] at h1
    linarith
  · intro hdisj
    ext x t
    rw [evalMulContOp_mul_mulContOp_apply_iff, hF0]
    have ht := hdisj t
    calc
      a t * b γ * x γ =
          a t * (b γ - b t * ∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j * (a γ) ^ (j - 1)) * x γ +
            b t * a t * x γ * ∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j * (a γ) ^ (j - 1) := by
        ring
      _ = 0 * b t * x t +
            b t * a t * x γ * ∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j * (a γ) ^ (j - 1) := by
        rw [ht]
        ring

/-- If $a(\gamma) \neq 0$, $b(\gamma) \neq 0$, $F(0) = 0$, and $A B = B F(A)$ for
$A = T_{a, \upsilon_\gamma}$ and $B = M_b$, then necessarily
$\sum_{j = 1}^{\deg F} \delta_j a(\gamma)^{j - 1} = 1$. -/
theorem sum_coeff_pow_eq_one_of_evalMulContOp_comm {a b : C(Set.Icc α β, ℝ)} {γ : Set.Icc α β}
    (haγ : a γ ≠ 0) (hbγ : b γ ≠ 0) {F : Polynomial ℝ} (hF0 : F.coeff 0 = 0)
    (hcomm : evalMulContOp a γ * mulContOp b =
      mulContOp b * Polynomial.aeval (evalMulContOp a γ) F) :
    (∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j * (a γ) ^ (j - 1)) = 1 := by
  have hdisj := (evalMulContOp_mul_mulContOp_eq_iff_of_coeff_zero a b γ hF0).mp hcomm
  rw [support_inter_eq_empty_iff_mul_eq_zero] at hdisj
  have hγ := mul_eq_zero.mp (hdisj γ)
  rcases hγ with h_abs | hsub
  · exact absurd h_abs haγ
  · have hmul : b γ * (1 - ∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j * (a γ) ^ (j - 1)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hmul with h_abs | hone
    · exact absurd h_abs hbγ
    · linarith

/-- If $a(\gamma) \neq 0$, $b(\gamma) \neq 0$, $F(0) = 0$, and $b$ is not constant on any nonempty
open interval $(u, v) \subseteq [\alpha, \beta]$ with $\alpha < \beta$, then
$A B \neq B F(A)$ for $A = T_{a, \upsilon_\gamma}$ and $B = M_b$. -/
theorem evalMulContOp_mul_mulContOp_ne_of_not_const_on_Ioo (hαβ : α < β)
    {a b : C(Set.Icc α β, ℝ)} {γ : Set.Icc α β} (haγ : a γ ≠ 0) (hbγ : b γ ≠ 0)
    {F : Polynomial ℝ} (hF0 : F.coeff 0 = 0)
    (hb_not_const :
      ¬ ∃ u v : ℝ, u < v ∧ Set.Ioo u v ⊆ Set.Icc α β ∧
        ∀ x y : Set.Icc α β, x.1 ∈ Set.Ioo u v → y.1 ∈ Set.Ioo u v → b x = b y) :
    evalMulContOp a γ * mulContOp b ≠
      mulContOp b * Polynomial.aeval (evalMulContOp a γ) F := by
  intro hcomm
  have hk1 : (∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j * (a γ) ^ (j - 1)) = 1 :=
    sum_coeff_pow_eq_one_of_evalMulContOp_comm haγ hbγ hF0 hcomm
  have hdisj := (evalMulContOp_mul_mulContOp_eq_iff_of_coeff_zero a b γ hF0).mp hcomm
  rw [hk1, support_inter_eq_empty_iff_mul_eq_zero] at hdisj
  have hopen : IsOpen (Function.support a) := isOpen_compl_singleton.preimage a.continuous
  obtain ⟨u, v, huv, hsub⟩ := exists_Ioo_subset_of_mem_isOpen hαβ hopen haγ
  apply hb_not_const
  refine ⟨u, v, huv, ?_, ?_⟩
  · intro s hs
    obtain ⟨t, -, rfl⟩ := hsub hs
    exact t.2
  · intro x y hx hy
    obtain ⟨tx, htx_supp, htx_eq⟩ := hsub hx
    obtain ⟨ty, hty_supp, hty_eq⟩ := hsub hy
    have hx_eq : tx = x := Subtype.ext htx_eq
    have hy_eq : ty = y := Subtype.ext hty_eq
    rw [hx_eq] at htx_supp
    rw [hy_eq] at hty_supp
    have hbx : b γ - b x * 1 = 0 :=
      (mul_eq_zero.mp (hdisj x)).resolve_left htx_supp
    have hby : b γ - b y * 1 = 0 :=
      (mul_eq_zero.mp (hdisj y)).resolve_left hty_supp
    linarith

/-- When $b$ is identically equal to the non-zero constant $b(\gamma)$ on $[\alpha, \beta]$,
$a(\gamma) \neq 0$, and $F(0) = 0$, the operators $A = T_{a, \upsilon_\gamma}$ and $B = M_b$
satisfy $A B = B F(A)$ if and only if $\sum_{j = 1}^{\deg F} \delta_j a(\gamma)^{j - 1} = 1$. -/
theorem evalMulContOp_mul_mulContOp_eq_iff_of_const_right {a b : C(Set.Icc α β, ℝ)}
    {γ : Set.Icc α β} (haγ : a γ ≠ 0) (hbγ : b γ ≠ 0) (hb_const : ∀ t : Set.Icc α β, b t = b γ)
    {F : Polynomial ℝ} (hF0 : F.coeff 0 = 0) :
    evalMulContOp a γ * mulContOp b = mulContOp b * Polynomial.aeval (evalMulContOp a γ) F ↔
      (∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j * (a γ) ^ (j - 1)) = 1 := by
  constructor
  · exact sum_coeff_pow_eq_one_of_evalMulContOp_comm haγ hbγ hF0
  · intro hk1
    rw [evalMulContOp_mul_mulContOp_eq_iff_of_coeff_zero a b γ hF0, hk1,
      support_inter_eq_empty_iff_mul_eq_zero]
    intro t
    rw [hb_const t]
    ring

/-! #### Piecewise Quadratic and Cubic Representation on $[0, 3]$ -/

/-- The continuous weight $a \in C[0, 3]$ equal to $t(2 - t)$ on $[0, 2]$ and $0$ on $[2, 3]$. -/
def quadCutoffWeight : C(Set.Icc (0 : ℝ) 3, ℝ) where
  toFun t := if t.1 ≤ 2 then t.1 * (2 - t.1) else 0
  continuous_toFun :=
    Continuous.if_le (continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val))
      continuous_const continuous_subtype_val continuous_const (fun t ht ↦ by rw [ht]; ring)

/-- The continuous weight $b \in C[0, 3]$ equal to $1$ on $[0, 2]$ and $(t - 1)^3$ on $(2, 3]$. -/
def constCubicWeight : C(Set.Icc (0 : ℝ) 3, ℝ) where
  toFun t := if t.1 ≤ 2 then 1 else (t.1 - 1) ^ 3
  continuous_toFun :=
    Continuous.if_le continuous_const ((continuous_subtype_val.sub continuous_const).pow 3)
      continuous_subtype_val continuous_const (fun t ht ↦ by rw [ht]; norm_num)

/-- The interior evaluation point $\gamma = 1$ in $[0, 3]$. -/
def pointOneInZeroThree : Set.Icc (0 : ℝ) 3 :=
  ⟨1, by norm_num⟩

@[simp]
theorem quadCutoffWeight_pointOne : quadCutoffWeight pointOneInZeroThree = 1 := by
  change (if (1 : ℝ) ≤ 2 then 1 * (2 - 1) else 0) = 1
  norm_num

@[simp]
theorem constCubicWeight_pointOne : constCubicWeight pointOneInZeroThree = 1 := by
  change (if (1 : ℝ) ≤ 2 then (1 : ℝ) else (1 - 1) ^ 3) = 1
  norm_num

/-- On $C[0, 3]$ with $A = T_{a, \upsilon_1}$ for $a = \text{`quadCutoffWeight`}$ and $B = M_b$
for $b = \text{`constCubicWeight`}$, a polynomial $F$ with $F(0) = 0$ satisfies $A B = B F(A)$
if and only if $\sum_{j = 1}^{\deg F} \delta_j = 1$. -/
theorem quadCutoffWeight_evalMul_comm_iff {F : Polynomial ℝ} (hF0 : F.coeff 0 = 0) :
    evalMulContOp quadCutoffWeight pointOneInZeroThree * mulContOp constCubicWeight =
        mulContOp constCubicWeight *
          Polynomial.aeval (evalMulContOp quadCutoffWeight pointOneInZeroThree) F ↔
      (∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j) = 1 := by
  have ha1 : quadCutoffWeight pointOneInZeroThree ≠ 0 := by simp
  have hb1 : constCubicWeight pointOneInZeroThree ≠ 0 := by simp
  have hpow :
      (∑ j ∈ Finset.Icc 1 F.natDegree,
          F.coeff j * (quadCutoffWeight pointOneInZeroThree) ^ (j - 1)) =
        ∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j := by
    simp
  constructor
  · intro hcomm
    have hk := sum_coeff_pow_eq_one_of_evalMulContOp_comm ha1 hb1 hF0 hcomm
    rwa [hpow] at hk
  · intro hsum
    rw [evalMulContOp_mul_mulContOp_eq_iff_of_coeff_zero _ _ _ hF0, hpow, hsum,
      constCubicWeight_pointOne, support_inter_eq_empty_iff_mul_eq_zero]
    intro t
    change
      (if t.1 ≤ 2 then t.1 * (2 - t.1) else 0) *
        (1 - (if t.1 ≤ 2 then 1 else (t.1 - 1) ^ 3) * 1) = 0
    split_ifs <;> ring

/-! #### Boundary-Vanishing Regimes $a(\gamma) = 0$ and $b(\gamma) = 0$ -/

/-- When $b(\gamma) \neq 0$ and $a(\gamma) = 0$, the operators $A = T_{a, \upsilon_\gamma}$ and
$B = M_b$ on $C[\alpha, \beta]$ satisfy $A B = B F(A)$ if and only if $F(0) = 0$ and
$\mathrm{supp}(a) \cap \mathrm{supp}(b(\gamma) - \delta_1 b) = \emptyset$, where
$\delta_1 = F'(0)$. -/
theorem evalMulContOp_mul_mulContOp_eq_iff_of_apply_eq_zero {a b : C(Set.Icc α β, ℝ)}
    {γ : Set.Icc α β} (hbγ : b γ ≠ 0) (haγ : a γ = 0) (F : Polynomial ℝ) :
    evalMulContOp a γ * mulContOp b = mulContOp b * Polynomial.aeval (evalMulContOp a γ) F ↔
      F.coeff 0 = 0 ∧
        Function.support a ∩ Function.support (fun t : Set.Icc α β ↦ b γ - F.coeff 1 * b t) =
          ∅ := by
  constructor
  · intro hcomm
    have hγ := (evalMulContOp_mul_mulContOp_apply_iff a b γ F 1 γ).mp (by rw [hcomm])
    simp only [haγ, zero_mul, mul_zero, add_zero, ContinuousMap.one_apply, mul_one] at hγ
    have hF0 : F.coeff 0 = 0 := (mul_eq_zero.mp hγ.symm).resolve_right hbγ
    refine ⟨hF0, ?_⟩
    have hdisj := (evalMulContOp_mul_mulContOp_eq_iff_of_coeff_zero a b γ hF0).mp hcomm
    rw [haγ, sum_coeff_pow_sub_one_at_zero] at hdisj
    rw [support_inter_eq_empty_iff_mul_eq_zero] at hdisj ⊢
    intro t
    linarith [hdisj t]
  · rintro ⟨hF0, hdisj⟩
    rw [evalMulContOp_mul_mulContOp_eq_iff_of_coeff_zero a b γ hF0, haγ,
      sum_coeff_pow_sub_one_at_zero]
    rw [support_inter_eq_empty_iff_mul_eq_zero] at hdisj ⊢
    intro t
    linarith [hdisj t]

/-- Quantum-plane relation for $A = T_{a, \upsilon_\gamma}$ and $B = M_b$ on $C[\alpha, \beta]$:
$A B = \delta_1 B A$ holds if and only if
$\mathrm{supp}(a) \cap \mathrm{supp}(b(\gamma) - \delta_1 b) = \emptyset$. -/
theorem evalMulContOp_mul_mulContOp_eq_smul_iff (a b : C(Set.Icc α β, ℝ)) (γ : Set.Icc α β)
    (δ₁ : ℝ) :
    evalMulContOp a γ * mulContOp b = δ₁ • (mulContOp b * evalMulContOp a γ) ↔
      Function.support a ∩ Function.support (fun t : Set.Icc α β ↦ b γ - δ₁ * b t) = ∅ := by
  rw [support_inter_eq_empty_iff_mul_eq_zero]
  constructor
  · intro h t
    have ht := congr_arg (fun T : C(Set.Icc α β, ℝ) →L[ℝ] C(Set.Icc α β, ℝ) ↦ T 1 t) h
    simp only [mul_apply_eq_comp, smul_apply, evalMulContOp_apply, mulContOp_apply,
      ContinuousMap.one_apply, ContinuousMap.smul_apply, smul_eq_mul, mul_one] at ht
    linarith
  · intro h
    ext x t
    simp only [mul_apply_eq_comp, smul_apply, evalMulContOp_apply, mulContOp_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    have ht := h t
    calc
      a t * (b γ * x γ) = a t * (b γ - δ₁ * b t) * x γ + δ₁ * (b t * (a t * x γ)) := by ring
      _ = δ₁ * (b t * (a t * x γ)) := by rw [ht]; ring

/-- When $b(\gamma) \neq 0$ and $a(\gamma) = 0$, the polynomial commutation relation $A B = B F(A)$
for $A = T_{a, \upsilon_\gamma}$ and $B = M_b$ depends on $F$ solely through $F(0) = 0$ and the
quantum-plane relation $A B = F'(0) B A$. -/
theorem evalMulContOp_comm_iff_quantum_plane_of_apply_eq_zero {a b : C(Set.Icc α β, ℝ)}
    {γ : Set.Icc α β} (hbγ : b γ ≠ 0) (haγ : a γ = 0) (F : Polynomial ℝ) :
    evalMulContOp a γ * mulContOp b = mulContOp b * Polynomial.aeval (evalMulContOp a γ) F ↔
      F.coeff 0 = 0 ∧
        evalMulContOp a γ * mulContOp b = F.coeff 1 • (mulContOp b * evalMulContOp a γ) := by
  rw [evalMulContOp_mul_mulContOp_eq_iff_of_apply_eq_zero hbγ haγ F,
    evalMulContOp_mul_mulContOp_eq_smul_iff]

/-- When $b(\gamma) = 0$ and $F(0) = 0$, the operators $A = T_{a, \upsilon_\gamma}$ and $B = M_b$
on $C[\alpha, \beta]$ satisfy $A B = B F(A)$ if and only if either
$\sum_{j = 1}^{\deg F} \delta_j a(\gamma)^{j - 1} = 0$ or
$\mathrm{supp}(a) \cap \mathrm{supp}(b) = \emptyset$. -/
theorem evalMulContOp_mul_mulContOp_eq_iff_of_right_apply_eq_zero (a b : C(Set.Icc α β, ℝ))
    {γ : Set.Icc α β} (hbγ : b γ = 0) {F : Polynomial ℝ} (hF0 : F.coeff 0 = 0) :
    evalMulContOp a γ * mulContOp b = mulContOp b * Polynomial.aeval (evalMulContOp a γ) F ↔
      (∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j * (a γ) ^ (j - 1)) = 0 ∨
        Function.support a ∩ Function.support b = ∅ := by
  rw [evalMulContOp_mul_mulContOp_eq_iff_of_coeff_zero a b γ hF0,
    support_inter_eq_empty_iff_mul_eq_zero, support_inter_eq_empty_iff_mul_eq_zero]
  set k₁ := ∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j * (a γ) ^ (j - 1)
  constructor
  · intro h
    by_cases hk : k₁ = 0
    · exact Or.inl hk
    · refine Or.inr fun t ↦ ?_
      have ht := h t
      rw [hbγ, zero_sub, mul_neg, neg_eq_zero] at ht
      have hmul : k₁ * (a t * b t) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left hk
  · intro h t
    rw [hbγ, zero_sub]
    rcases h with hk | hab
    · rw [hk]
      ring
    · calc
        a t * -(b t * k₁) = -(a t * b t * k₁) := by ring
        _ = 0 := by rw [hab t]; ring

/-! #### Disjoint-Support and Polynomial-Constraint Examples with $b(\gamma) = 0$ -/

/-- The continuous weight $a \in C[0, 2]$ equal to $t(1 - t)$ on $[0, 1]$ and $0$ on $[1, 2]$. -/
def leftQuadBumpWeight : C(Set.Icc (0 : ℝ) 2, ℝ) where
  toFun t := if t.1 ≤ 1 then t.1 * (1 - t.1) else 0
  continuous_toFun :=
    Continuous.if_le (continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val))
      continuous_const continuous_subtype_val continuous_const (fun t ht ↦ by rw [ht]; ring)

/-- The continuous weight $b \in C[0, 2]$ equal to $0$ on $[0, 1]$ and $(1 - t)(t - 2)$ on
$[1, 2]$. -/
def rightQuadBumpWeight : C(Set.Icc (0 : ℝ) 2, ℝ) where
  toFun t := if t.1 ≤ 1 then 0 else (1 - t.1) * (t.1 - 2)
  continuous_toFun :=
    Continuous.if_le continuous_const
      ((continuous_const.sub continuous_subtype_val).mul
        (continuous_subtype_val.sub continuous_const))
      continuous_subtype_val continuous_const (fun t ht ↦ by rw [ht]; ring)

/-- The evaluation point $\gamma = 1 / 2$ in $[0, 2]$. -/
def pointHalfInZeroTwo : Set.Icc (0 : ℝ) 2 :=
  ⟨1 / 2, by norm_num⟩

@[simp]
theorem rightQuadBumpWeight_pointHalf : rightQuadBumpWeight pointHalfInZeroTwo = 0 := by
  change (if (1 / 2 : ℝ) ≤ 1 then (0 : ℝ) else (1 - 1 / 2) * (1 / 2 - 2)) = 0
  norm_num

/-- The continuous weights `leftQuadBumpWeight` and `rightQuadBumpWeight` on $[0, 2]$ have disjoint
supports. -/
theorem support_leftQuadBumpWeight_inter_rightQuadBumpWeight :
    Function.support leftQuadBumpWeight ∩ Function.support rightQuadBumpWeight = ∅ := by
  rw [support_inter_eq_empty_iff_mul_eq_zero]
  intro t
  change
    (if t.1 ≤ 1 then t.1 * (1 - t.1) else 0) *
      (if t.1 ≤ 1 then 0 else (1 - t.1) * (t.1 - 2)) = 0
  split_ifs <;> ring

/-- On $C[0, 2]$, the operators $A = T_{a, \upsilon_{1/2}}$ for $a = \text{`leftQuadBumpWeight`}$
and $B = M_b$ for $b = \text{`rightQuadBumpWeight`}$ satisfy $A B = B F(A)$ for every polynomial
$F \in \mathbb{R}[X]$ with $F(0) = 0$. -/
theorem leftQuadBumpWeight_evalMul_comm_of_coeff_zero {F : Polynomial ℝ} (hF0 : F.coeff 0 = 0) :
    evalMulContOp leftQuadBumpWeight pointHalfInZeroTwo * mulContOp rightQuadBumpWeight =
      mulContOp rightQuadBumpWeight *
        Polynomial.aeval (evalMulContOp leftQuadBumpWeight pointHalfInZeroTwo) F := by
  rw [evalMulContOp_mul_mulContOp_eq_iff_of_right_apply_eq_zero _ _
    rightQuadBumpWeight_pointHalf hF0]
  exact Or.inr support_leftQuadBumpWeight_inter_rightQuadBumpWeight

/-- The strictly positive quadratic weight $a(t) = 1 + t^2$ in $C[-1, 1]$. -/
def oneAddSqWeight : C(Set.Icc (-1 : ℝ) 1, ℝ) where
  toFun t := 1 + t.1 ^ 2
  continuous_toFun := continuous_const.add (continuous_subtype_val.pow 2)

/-- The coordinate weight $b(t) = t$ in $C[-1, 1]$. -/
def coordWeightNegOneOne : C(Set.Icc (-1 : ℝ) 1, ℝ) where
  toFun t := t.1
  continuous_toFun := continuous_subtype_val

/-- The origin $\gamma = 0$ in $[-1, 1]$. -/
def pointZeroInNegOneOne : Set.Icc (-1 : ℝ) 1 :=
  ⟨0, by norm_num⟩

@[simp]
theorem oneAddSqWeight_pointZero : oneAddSqWeight pointZeroInNegOneOne = 1 := by
  change (1 : ℝ) + 0 ^ 2 = 1
  norm_num

@[simp]
theorem coordWeightNegOneOne_pointZero : coordWeightNegOneOne pointZeroInNegOneOne = 0 := by
  rfl

/-- On $C[-1, 1]$ with $a(t) = 1 + t^2$, $b(t) = t$, and $\gamma = 0$, a polynomial $F$ with
$F(0) = 0$ satisfies $A B = B F(A)$ for $A = T_{a, \upsilon_0}$ and $B = M_b$ if and only if
$\sum_{j = 1}^{\deg F} \delta_j = 0$. -/
theorem oneAddSqWeight_evalMul_comm_iff {F : Polynomial ℝ} (hF0 : F.coeff 0 = 0) :
    evalMulContOp oneAddSqWeight pointZeroInNegOneOne * mulContOp coordWeightNegOneOne =
        mulContOp coordWeightNegOneOne *
          Polynomial.aeval (evalMulContOp oneAddSqWeight pointZeroInNegOneOne) F ↔
      (∑ j ∈ Finset.Icc 1 F.natDegree, F.coeff j) = 0 := by
  rw [evalMulContOp_mul_mulContOp_eq_iff_of_right_apply_eq_zero _ _
    coordWeightNegOneOne_pointZero hF0]
  simp only [oneAddSqWeight_pointZero, one_pow, mul_one]
  constructor
  · rintro (hsum | hdisj)
    · exact hsum
    · exfalso
      rw [support_inter_eq_empty_iff_mul_eq_zero] at hdisj
      have h1 := hdisj ⟨1, by norm_num⟩
      change ((1 : ℝ) + 1 ^ 2) * 1 = 0 at h1
      norm_num at h1
  · exact Or.inl

/-! #### Simultaneous Vanishing $a(\gamma) = b(\gamma) = 0$ -/

/-- When $b \neq 0$ and $a(\gamma) = b(\gamma) = 0$ on $C[\alpha, \beta]$, the operators
$A = T_{a, \upsilon_\gamma}$ and $B = M_b$ satisfy $A B = B F(A)$ if and only if $F(0) = 0$ and
either $F'(0) = 0$ or $\mathrm{supp}(a) \cap \mathrm{supp}(b) = \emptyset$. -/
theorem evalMulContOp_mul_mulContOp_eq_iff_of_both_apply_eq_zero {a b : C(Set.Icc α β, ℝ)}
    (hb : b ≠ 0) {γ : Set.Icc α β} (haγ : a γ = 0) (hbγ : b γ = 0) (F : Polynomial ℝ) :
    evalMulContOp a γ * mulContOp b = mulContOp b * Polynomial.aeval (evalMulContOp a γ) F ↔
      F.coeff 0 = 0 ∧ (F.coeff 1 = 0 ∨ Function.support a ∩ Function.support b = ∅) := by
  constructor
  · intro hcomm
    obtain ⟨t₀, ht₀⟩ := DFunLike.ne_iff.mp hb
    have ht₀_ne : t₀ ≠ γ := fun h ↦ ht₀ (h ▸ hbγ)
    have hsub_ne : t₀.1 - γ.1 ≠ 0 := sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr ht₀_ne)
    let x : C(Set.Icc α β, ℝ) := ⟨fun t ↦ t.1 - γ.1, continuous_subtype_val.sub continuous_const⟩
    have hxγ : x γ = 0 := sub_self γ.1
    have hxt₀ : x t₀ = t₀.1 - γ.1 := rfl
    have heq := (evalMulContOp_mul_mulContOp_apply_iff a b γ F x t₀).mp (by rw [hcomm])
    rw [hxγ, hxt₀] at heq
    simp only [mul_zero, zero_mul, add_zero] at heq
    have hF0 : F.coeff 0 = 0 := by
      have hmul : F.coeff 0 * (b t₀ * (t₀.1 - γ.1)) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_right (mul_ne_zero ht₀ hsub_ne)
    refine ⟨hF0, ?_⟩
    have hr :=
      (evalMulContOp_mul_mulContOp_eq_iff_of_right_apply_eq_zero a b hbγ hF0).mp hcomm
    rwa [haγ, sum_coeff_pow_sub_one_at_zero] at hr
  · rintro ⟨hF0, h1⟩
    rw [evalMulContOp_mul_mulContOp_eq_iff_of_right_apply_eq_zero a b hbγ hF0, haγ,
      sum_coeff_pow_sub_one_at_zero]
    exact h1

/-- The trigonometric weight $a(t) = \sin(\pi t)$ in $C[0, 2]$. -/
def sinPiWeight : C(Set.Icc (0 : ℝ) 2, ℝ) where
  toFun t := Real.sin (Real.pi * t.1)
  continuous_toFun := Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)

/-- The quadratic weight $b(t) = t^2 - 1$ in $C[0, 2]$. -/
def sqSubOneWeight : C(Set.Icc (0 : ℝ) 2, ℝ) where
  toFun t := t.1 ^ 2 - 1
  continuous_toFun := (continuous_subtype_val.pow 2).sub continuous_const

/-- The midpoint $\gamma = 1$ in $[0, 2]$. -/
def pointOneInZeroTwo : Set.Icc (0 : ℝ) 2 :=
  ⟨1, by norm_num⟩

@[simp]
theorem sinPiWeight_pointOne : sinPiWeight pointOneInZeroTwo = 0 := by
  change Real.sin (Real.pi * 1) = 0
  simp [Real.sin_pi]

@[simp]
theorem sqSubOneWeight_pointOne : sqSubOneWeight pointOneInZeroTwo = 0 := by
  change (1 : ℝ) ^ 2 - 1 = 0
  norm_num

/-- The continuous weight $b(t) = t^2 - 1$ on $[0, 2]$ is non-zero. -/
theorem sqSubOneWeight_ne_zero : sqSubOneWeight ≠ 0 := by
  intro h
  have h0 : sqSubOneWeight ⟨0, by norm_num⟩ = 0 := by simp [h]
  change (0 : ℝ) ^ 2 - 1 = 0 at h0
  norm_num at h0

/-- On $C[0, 2]$ with $a(t) = \sin(\pi t)$, $b(t) = t^2 - 1$, and $\gamma = 1$, a polynomial
$F \in \mathbb{R}[X]$ satisfies $A B = B F(A)$ for $A = T_{a, \upsilon_1}$ and $B = M_b$ if and
only if $F(0) = 0$ and $F'(0) = 0$ (that is, $F(z) = \sum_{j = 2}^n \delta_j z^j$). -/
theorem sinPiWeight_evalMul_comm_iff (F : Polynomial ℝ) :
    evalMulContOp sinPiWeight pointOneInZeroTwo * mulContOp sqSubOneWeight =
        mulContOp sqSubOneWeight *
          Polynomial.aeval (evalMulContOp sinPiWeight pointOneInZeroTwo) F ↔
      F.coeff 0 = 0 ∧ F.coeff 1 = 0 := by
  rw [evalMulContOp_mul_mulContOp_eq_iff_of_both_apply_eq_zero sqSubOneWeight_ne_zero
    sinPiWeight_pointOne sqSubOneWeight_pointOne F]
  constructor
  · rintro ⟨h0, h1 | hdisj⟩
    · exact ⟨h0, h1⟩
    · exfalso
      rw [support_inter_eq_empty_iff_mul_eq_zero] at hdisj
      have hhalf := hdisj pointHalfInZeroTwo
      change Real.sin (Real.pi * (1 / 2)) * ((1 / 2 : ℝ) ^ 2 - 1) = 0 at hhalf
      have hsin : Real.sin (Real.pi * (1 / 2)) = 1 := by
        rw [mul_one_div, Real.sin_pi_div_two]
      rw [hsin] at hhalf
      norm_num at hhalf
  · rintro ⟨h0, h1⟩
    exact ⟨h0, Or.inl h1⟩

end BIsMultiplication

/-! ### Representations When $A$ Is the Multiplication Operator -/

section AIsMultiplication

variable {α β : ℝ}

/-- For $A = M_a$ a continuous multiplication operator and $B = T_{b, \upsilon_\gamma}$ a
point-evaluation multiplication operator on $C[\alpha, \beta]$, a polynomial $F \in \mathbb{R}[X]$
satisfies $A B = B F(A)$ if and only if
$\mathrm{supp}(a - F(a(\gamma))) \cap \mathrm{supp}(b) = \emptyset$. -/
theorem mulContOp_mul_evalMulContOp_eq_iff (a b : C(Set.Icc α β, ℝ)) (γ : Set.Icc α β)
    (F : Polynomial ℝ) :
    mulContOp a * evalMulContOp b γ = evalMulContOp b γ * Polynomial.aeval (mulContOp a) F ↔
      Function.support (fun t : Set.Icc α β ↦ a t - F.eval (a γ)) ∩ Function.support b = ∅ := by
  rw [support_inter_eq_empty_iff_mul_eq_zero]
  constructor
  · intro hcomm t
    have ht :=
      congr_arg (fun T : C(Set.Icc α β, ℝ) →L[ℝ] C(Set.Icc α β, ℝ) ↦ T 1 t) hcomm
    simp only [mul_apply_eq_comp, mulContOp_apply, evalMulContOp_apply, aeval_mulContOp_apply,
      ContinuousMap.one_apply, mul_one] at ht
    linarith
  · intro hdisj
    ext x t
    simp only [mul_apply_eq_comp, mulContOp_apply, evalMulContOp_apply, aeval_mulContOp_apply]
    have ht := hdisj t
    calc
      a t * (b t * x γ) = (a t - F.eval (a γ)) * b t * x γ + b t * (F.eval (a γ) * x γ) := by ring
      _ = b t * (F.eval (a γ) * x γ) := by rw [ht]; ring

/-- Monomial specialization for $A = M_a$ and $B = T_{b, \upsilon_\gamma}$ on $C[\alpha, \beta]$:
for any $\zeta \in \mathbb{R}$ and $d \in \mathbb{N}$, $A B = \zeta B A^d$ holds if and only if
$\mathrm{supp}(a - \zeta a(\gamma)^d) \cap \mathrm{supp}(b) = \emptyset$. -/
theorem mulContOp_mul_evalMulContOp_eq_smul_pow_iff (a b : C(Set.Icc α β, ℝ)) (γ : Set.Icc α β)
    (ζ : ℝ) (d : ℕ) :
    mulContOp a * evalMulContOp b γ = ζ • (evalMulContOp b γ * (mulContOp a ^ d)) ↔
      Function.support (fun t : Set.Icc α β ↦ a t - ζ * (a γ) ^ d) ∩ Function.support b = ∅ := by
  have h := mulContOp_mul_evalMulContOp_eq_iff a b γ (Polynomial.monomial d ζ)
  simpa [Polynomial.aeval_monomial, ← Algebra.smul_def, Polynomial.eval_monomial,
    mul_smul_comm] using h

/-! #### One-Parameter Deformed Weyl Family on $C[0, 2]$ -/

/-- The one-parameter continuous weight $a_\nu(t) = \mathbf{1}_{[0, 1]}(t) \sin(\pi t) + \nu$ on
$[0, 2]$. -/
def shiftedLeftSinWeight (ν : ℝ) : C(Set.Icc (0 : ℝ) 2, ℝ) where
  toFun t := (if t.1 ≤ 1 then Real.sin (Real.pi * t.1) else 0) + ν
  continuous_toFun :=
    (Continuous.if_le (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
      continuous_const continuous_subtype_val continuous_const
      (fun t ht ↦ by
        change Real.sin (Real.pi * t.1) = 0
        rw [ht, mul_one, Real.sin_pi])).add continuous_const

/-- The continuous weight $b(t) = \mathbf{1}_{[1, 2]}(t) \sin(\pi t)$ on $[0, 2]$. -/
def rightSinWeight : C(Set.Icc (0 : ℝ) 2, ℝ) where
  toFun t := if t.1 ≤ 1 then 0 else Real.sin (Real.pi * t.1)
  continuous_toFun :=
    Continuous.if_le continuous_const
      (Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val))
      continuous_subtype_val continuous_const
      (fun t ht ↦ by rw [ht, mul_one, Real.sin_pi])

/-- Pointwise agreement of `shiftedLeftSinWeight ν` with the interval-indicator formula
$\mathbf{1}_{[0, 1]}(t) \sin(\pi t) + \nu$ on $[0, 2]$. -/
theorem shiftedLeftSinWeight_eq_indicator_add (ν : ℝ) (t : Set.Icc (0 : ℝ) 2) :
    shiftedLeftSinWeight ν t =
      (Set.Icc (0 : ℝ) 1).indicator (fun s ↦ Real.sin (Real.pi * s)) t.1 + ν := by
  change
    (if t.1 ≤ 1 then Real.sin (Real.pi * t.1) else 0) + ν =
      (Set.Icc (0 : ℝ) 1).indicator (fun s ↦ Real.sin (Real.pi * s)) t.1 + ν
  congr 1
  by_cases ht1 : t.1 ≤ 1
  · have hmem : t.1 ∈ Set.Icc (0 : ℝ) 1 := ⟨t.2.1, ht1⟩
    simp [ht1, Set.indicator_of_mem hmem]
  · simp [ht1]

/-- Pointwise agreement of `rightSinWeight` with the interval-indicator formula
$\mathbf{1}_{[1, 2]}(t) \sin(\pi t)$ on $[0, 2]$. -/
theorem rightSinWeight_eq_indicator (t : Set.Icc (0 : ℝ) 2) :
    rightSinWeight t = (Set.Icc (1 : ℝ) 2).indicator (fun s ↦ Real.sin (Real.pi * s)) t.1 := by
  change
    (if t.1 ≤ 1 then 0 else Real.sin (Real.pi * t.1)) =
      (Set.Icc (1 : ℝ) 2).indicator (fun s ↦ Real.sin (Real.pi * s)) t.1
  rcases lt_trichotomy t.1 1 with hlt | heq | hgt
  · have hle : t.1 ≤ 1 := hlt.le
    have hnmem : t.1 ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ not_le_of_gt hlt h.1
    simp [hle, Set.indicator_of_notMem hnmem]
  · simp [heq, Real.sin_pi]
  · have hnle : ¬t.1 ≤ 1 := not_le_of_gt hgt
    have hmem : t.1 ∈ Set.Icc (1 : ℝ) 2 := ⟨hgt.le, t.2.2⟩
    simp [hnle, Set.indicator_of_mem hmem]

@[simp]
theorem shiftedLeftSinWeight_pointHalf (ν : ℝ) :
    shiftedLeftSinWeight ν pointHalfInZeroTwo = 1 + ν := by
  change (if (1 / 2 : ℝ) ≤ 1 then Real.sin (Real.pi * (1 / 2)) else 0) + ν = 1 + ν
  split_ifs with hle
  · rw [mul_one_div, Real.sin_pi_div_two]
  · norm_num at hle

/-- On $C[0, 2]$, the multiplication operator $A_\nu = M_{a_\nu}$ for
$a_\nu = \text{`shiftedLeftSinWeight`}~\nu$ and the point-evaluation operator
$B = T_{b, \upsilon_{1/2}}$ for $b = \text{`rightSinWeight`}$ satisfy $A_\nu B = B F(A_\nu)$ if
and only if $\nu = F(1 + \nu)$. -/
theorem shiftedLeftSinWeight_comm_iff (ν : ℝ) (F : Polynomial ℝ) :
    mulContOp (shiftedLeftSinWeight ν) *
          evalMulContOp rightSinWeight pointHalfInZeroTwo =
        evalMulContOp rightSinWeight pointHalfInZeroTwo *
          Polynomial.aeval (mulContOp (shiftedLeftSinWeight ν)) F ↔
      ν = F.eval (1 + ν) := by
  rw [mulContOp_mul_evalMulContOp_eq_iff, shiftedLeftSinWeight_pointHalf,
    support_inter_eq_empty_iff_mul_eq_zero]
  constructor
  · intro h
    let t₃ : Set.Icc (0 : ℝ) 2 := ⟨3 / 2, by norm_num⟩
    have ht₃ := h t₃
    have ha₃ : shiftedLeftSinWeight ν t₃ = ν := by
      change (if (3 / 2 : ℝ) ≤ 1 then Real.sin (Real.pi * (3 / 2)) else 0) + ν = ν
      norm_num
    have hb₃ : rightSinWeight t₃ = -1 := by
      change (if (3 / 2 : ℝ) ≤ 1 then 0 else Real.sin (Real.pi * (3 / 2))) = -1
      split_ifs with hnle
      · norm_num at hnle
      · have harg : Real.pi * (3 / 2) = Real.pi / 2 + Real.pi := by ring
        rw [harg, Real.sin_add_pi, Real.sin_pi_div_two]
    rw [ha₃, hb₃] at ht₃
    linarith
  · intro hν t
    change
      (((if t.1 ≤ 1 then Real.sin (Real.pi * t.1) else 0) + ν) - F.eval (1 + ν)) *
        (if t.1 ≤ 1 then 0 else Real.sin (Real.pi * t.1)) = 0
    rw [← hν]
    split_ifs <;> ring

/-- Equivalence of the parameter condition $\nu = F(1 + \nu)$ with $1 + \nu$ being a fixed point
of $\tilde{F}(z) = F(z) + 1$. -/
theorem shiftedLeftSinWeight_param_iff_fixedPoint (ν : ℝ) (F : Polynomial ℝ) :
    ν = F.eval (1 + ν) ↔ (F + 1).eval (1 + ν) = 1 + ν := by
  simp only [Polynomial.eval_add, Polynomial.eval_one]
  constructor <;> intro h <;> linarith

/-- Equivalence of the parameter condition $\nu = F(1 + \nu)$ with $1 + \nu$ being a real root of
$F(z) - z + 1 = 0$. -/
theorem shiftedLeftSinWeight_param_iff_eval_sub_X_add_one (ν : ℝ) (F : Polynomial ℝ) :
    ν = F.eval (1 + ν) ↔ (F - Polynomial.X + 1).eval (1 + ν) = 0 := by
  simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one]
  constructor <;> intro h <;> linarith

/-- Affine decomposition $A_\nu = A_0 + \nu I$ of the multiplication family
$A_\nu = M_{\text{`shiftedLeftSinWeight`}~\nu}$ on $C[0, 2]$. -/
theorem mulContOp_shiftedLeftSinWeight_eq_add_smul (ν : ℝ) :
    mulContOp (shiftedLeftSinWeight ν) =
      mulContOp (shiftedLeftSinWeight 0) +
        ν • (1 : C(Set.Icc (0 : ℝ) 2, ℝ) →L[ℝ] C(Set.Icc (0 : ℝ) 2, ℝ)) := by
  ext x t
  change
    ((if t.1 ≤ 1 then Real.sin (Real.pi * t.1) else 0) + ν) * x t =
      ((if t.1 ≤ 1 then Real.sin (Real.pi * t.1) else 0) + 0) * x t + ν * x t
  ring

/-- Because $a_0$ and $b$ have disjoint supports on $[0, 2]$, $A_0 B = 0$. -/
theorem mulContOp_shiftedLeftSinWeight_zero_mul :
    mulContOp (shiftedLeftSinWeight 0) * evalMulContOp rightSinWeight pointHalfInZeroTwo = 0 := by
  ext x t
  change
    ((if t.1 ≤ 1 then Real.sin (Real.pi * t.1) else 0) + 0) *
      ((if t.1 ≤ 1 then 0 else Real.sin (Real.pi * t.1)) * x pointHalfInZeroTwo) = 0
  split_ifs <;> ring

/-- Because $a_0(1 / 2) = 1$, right-multiplying $B$ by $A_0$ reproduces $B$: $B A_0 = B$. -/
theorem evalMulContOp_rightSinWeight_mul_zero :
    evalMulContOp rightSinWeight pointHalfInZeroTwo * mulContOp (shiftedLeftSinWeight 0) =
      evalMulContOp rightSinWeight pointHalfInZeroTwo := by
  ext x t
  simp [mulContOp_apply, evalMulContOp_apply]

/-- Non-degeneracy of the rank-one operator $B = T_{\text{`rightSinWeight`}, \upsilon_{1/2}}$ on
$C[0, 2]$. -/
theorem evalMulContOp_rightSinWeight_ne_zero :
    evalMulContOp rightSinWeight pointHalfInZeroTwo ≠ 0 := by
  intro h
  let t₃ : Set.Icc (0 : ℝ) 2 := ⟨3 / 2, by norm_num⟩
  have ht₃ : evalMulContOp rightSinWeight pointHalfInZeroTwo 1 t₃ = 0 := by simp [h]
  change (if (3 / 2 : ℝ) ≤ 1 then 0 else Real.sin (Real.pi * (3 / 2))) * 1 = 0 at ht₃
  have hval : (if (3 / 2 : ℝ) ≤ 1 then 0 else Real.sin (Real.pi * (3 / 2))) = -1 := by
    split_ifs with hnle
    · norm_num at hnle
    · have harg : Real.pi * (3 / 2) = Real.pi / 2 + Real.pi := by ring
      rw [harg, Real.sin_add_pi, Real.sin_pi_div_two]
  rw [hval] at ht₃
  norm_num at ht₃

/-- For every real parameter $\nu \in \mathbb{R}$, the operators
$A_\nu = M_{\text{`shiftedLeftSinWeight`}~\nu}$ and
$B = T_{\text{`rightSinWeight`}, \upsilon_{1/2}}$ on $C[0, 2]$ satisfy the deformed Weyl
commutation relations $A_\nu B = B (A_\nu - I)$ and $B A_\nu - A_\nu B = B$. -/
theorem shiftedLeftSinWeight_weyl_comm (ν : ℝ) :
    let A := mulContOp (shiftedLeftSinWeight ν)
    let B := evalMulContOp rightSinWeight pointHalfInZeroTwo
    A * B = B * (A - 1) ∧ B * A - A * B = B := by
  intro A B
  let P : Polynomial ℝ := Polynomial.X - 1
  have hpoly : A * B = B * Polynomial.aeval A P := by
    refine (shiftedLeftSinWeight_comm_iff ν P).mpr ?_
    simp [P]
  have haeval : Polynomial.aeval A P = A - 1 := by
    simp [P]
  rw [haeval] at hpoly
  refine ⟨hpoly, ?_⟩
  rw [hpoly, mul_sub, mul_one, sub_sub_cancel]

/-! #### Vanishing Multiplier Weight $a(\gamma) = 0$ -/

/-- When $A = M_a$ and $B = T_{b, \upsilon_\gamma}$ on $C[\alpha, \beta]$ satisfy $a(\gamma) = 0$,
the polynomial relation $A B = B F(A)$ holds if and only if
$\mathrm{supp}(a - F(0)) \cap \mathrm{supp}(b) = \emptyset$. -/
theorem mulContOp_mul_evalMulContOp_eq_iff_of_apply_eq_zero {a b : C(Set.Icc α β, ℝ)}
    {γ : Set.Icc α β} (haγ : a γ = 0) (F : Polynomial ℝ) :
    mulContOp a * evalMulContOp b γ = evalMulContOp b γ * Polynomial.aeval (mulContOp a) F ↔
      Function.support (fun t : Set.Icc α β ↦ a t - F.coeff 0) ∩ Function.support b = ∅ := by
  rw [mulContOp_mul_evalMulContOp_eq_iff, haγ, ← Polynomial.coeff_zero_eq_eval_zero]

/-- If $A = M_a$ and $B = T_{b, \upsilon_\gamma}$ on $C[\alpha, \beta]$ satisfy $a(\gamma) = 0$,
$F(0) \neq 0$, and $A B = B F(A)$, then necessarily $b(\gamma) = 0$. -/
theorem apply_eq_zero_of_mulContOp_comm_of_coeff_zero_ne_zero {a b : C(Set.Icc α β, ℝ)}
    {γ : Set.Icc α β} (haγ : a γ = 0) {F : Polynomial ℝ} (hF0 : F.coeff 0 ≠ 0)
    (hcomm : mulContOp a * evalMulContOp b γ =
      evalMulContOp b γ * Polynomial.aeval (mulContOp a) F) :
    b γ = 0 := by
  have hdisj :=
    (mulContOp_mul_evalMulContOp_eq_iff_of_apply_eq_zero haγ F).mp hcomm
  rw [support_inter_eq_empty_iff_mul_eq_zero] at hdisj
  have hγ := hdisj γ
  rw [haγ, zero_sub, neg_mul, neg_eq_zero] at hγ
  exact (mul_eq_zero.mp hγ).resolve_left hF0

end AIsMultiplication

end Papers.arxiv_2305_10454
