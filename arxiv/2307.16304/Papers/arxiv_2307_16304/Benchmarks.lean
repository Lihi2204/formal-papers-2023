module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigorii Veviurko, Wendelin Böhmer, Mathijs
   de Weerdt, "You Shall Pass: Dealing with the Zero-Gradient Problem in Predict and Optimize
   for Convex Optimization", arXiv:2307.16304 (v1), https://arxiv.org/abs/2307.16304. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2307_16304.Defs

/-!
# Benchmark Optimization Problems, Regret Metric, and Non-Vacuity Witnesses

This module formalizes the experimental benchmark optimization problems, the Predict-and-Optimize
regret performance metric, and concrete intended-domain non-vacuity and zero-gradient escape
witnesses from Section 4 and Appendix C of Grigorii Veviurko, Wendelin Böhmer, and Mathijs de
Weerdt, *You Shall Pass: Dealing with the Zero-Gradient Problem in Predict and Optimize for Convex
Optimization* (`arXiv:2307.16304v1`).

All definitions and theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16304.portfolioObjective`,
  `Papers.arxiv_2307_16304.portfolioSimplex`: the Markowitz mean-variance portfolio objective
  $f(x, p, Q) = p^\top x - \lambda x^\top Q x$ and probability simplex feasible set
  $\Delta^{n-1} = \{x \in \mathbb{R}^n \mid \sum_i x_i = 1,\; x \ge 0\}$, together with concavity,
  strict concavity, $C^2$ smoothness, explicit gradient formula, compactness, and verification of
  standing assumptions.
* `Papers.arxiv_2307_16304.poRegret`: the Predict-and-Optimize regret metric
  $\mathrm{regret}(\hat{x}, w) = f(\hat{x}, w) - \sup_{x \in \mathcal{C}} f(x, w)$, with
  non-positivity and zero-regret optimality characterizations.
* `Papers.arxiv_2307_16304.logSumExpObjective`,
  `Papers.arxiv_2307_16304.sum_exp_neg_mul_pos`: the non-quadratic LogSumExp portfolio objective
  $f_{\mathrm{lse}}(x, p) = -\log \sum_{i=1}^n e^{-p_i x_i}$, together with proofs of strict
  positivity of the exponential sum, $C^2$ smoothness, concavity via Hölder's inequality, and
  standing assumptions.
* `Papers.arxiv_2307_16304.dcOpfObjective`,
  `Papers.arxiv_2307_16304.dcOpfFeasibleSet`: the linearized DC optimal power flow objective
  $f(v, w) = -v_0 w^\top (Y v)$ and voltage/power/current polyhedral feasible set.
* `Papers.arxiv_2307_16304.knapsackObjective`,
  `Papers.arxiv_2307_16304.knapsackFeasibleSet`: the continuous knapsack objective
  $f(x, w) = w^\top x$ and resource-constrained unit hypercube feasible set.
* `Papers.arxiv_2307_16304.benchmarkObjective`,
  `Papers.arxiv_2307_16304.nonposConstraint`,
  `Papers.arxiv_2307_16304.exists_intended_domain_zero_gradient_and_smoothing_escape_fin2`:
  concrete intended-domain witnesses demonstrating joint satisfaction of all standing assumptions,
  strict complementary slackness, strict suboptimality (negative regret), trapping of the true
  gradient in the zero-gradient cone span, and escape via the local smoothed QP update.

## Source correspondence

* Section 4.1 (Eq. (7), lines 398–409): `portfolioObjective`, `portfolioSimplex`,
  `concaveOn_portfolioObjective`, `strictConcaveOn_portfolioObjective`,
  `gradient_portfolioObjective`, `satisfiesAssumption1_portfolioObjective`,
  `satisfiesAssumption3_portfolioObjective`, `satisfiesAssumption3_portfolioObjective_joint`.
* Section 4.1 (Eq. (8), lines 437–441): `poRegret`,
  `poRegret_eq_sub_of_isInternalSolution`, `poRegret_nonpos_of_isInternalSolution`,
  `poRegret_eq_zero_iff_isInternalSolution`.
* Section 4.1 (Eq. (9), lines 445–452): `logSumExpObjective`,
  `sum_exp_neg_mul_pos`, `concaveOn_logSumExpObjective`, `contDiff_logSumExpObjective_fst`,
  `contDiff_logSumExpObjective_snd`, `satisfiesAssumption1_logSumExpObjective`,
  `satisfiesAssumption3_logSumExpObjective`.
* Appendix C.2 (lines 698–706): `dcOpfObjective`, `dcOpfFeasibleSet`,
  `satisfiesAssumption1_dcOpfObjective`, `satisfiesAssumption3_dcOpfObjective`,
  `convex_dcOpfFeasibleSet`, `isClosed_dcOpfFeasibleSet`.
* Appendix C.3 (lines 729–737): `knapsackObjective`, `knapsackFeasibleSet`,
  `satisfiesAssumption1_knapsackObjective`, `satisfiesAssumption3_knapsackObjective`,
  `convex_knapsackFeasibleSet`, `isClosed_knapsackFeasibleSet`, `isCompact_knapsackFeasibleSet`.
-/

@[expose] public section

namespace Papers.arxiv_2307_16304

open Set Finset Matrix InnerProductSpace
open scoped Gradient RealInnerProductSpace

/-! ### Section 4.1: Markowitz Mean-Variance Portfolio Optimization -/

/-- The Markowitz mean-variance portfolio optimization objective
$f(x, p, Q) = \langle p, x \rangle - \lambda \langle x, Q x \rangle$ with decision vector
$x \in \mathbb{R}^n$, expected return vector $p \in \mathbb{R}^n$, covariance matrix
$Q \in \mathbb{R}^{n \times n}$, and risk-aversion parameter $\lambda \in \mathbb{R}$. -/
noncomputable def portfolioObjective {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ⟪p, x⟫_ℝ - lam * ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ

theorem portfolioObjective_def {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    portfolioObjective lam x p Q = ⟪p, x⟫_ℝ - lam * ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ :=
  rfl

@[simp, grind =]
theorem portfolioObjective_apply {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin n)) (Q : Matrix (Fin n) (Fin n) ℝ) :
    portfolioObjective lam x p Q = ⟪p, x⟫_ℝ - lam * ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ :=
  rfl

/-- The portfolio optimization feasible set (the standard probability simplex)
$\Delta^{n-1} = \{x \in \mathbb{R}^n \mid \sum_{i=1}^n x_i = 1,\; \forall i,\, x_i \ge 0\}$. -/
def portfolioSimplex {n : ℕ} : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∑ i : Fin n, x i = 1) ∧ ∀ i : Fin n, 0 ≤ x i}

theorem portfolioSimplex_def {n : ℕ} :
    (@portfolioSimplex n) = {x | (∑ i : Fin n, x i = 1) ∧ ∀ i : Fin n, 0 ≤ x i} :=
  rfl

@[simp, grind =]
theorem mem_portfolioSimplex_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ (@portfolioSimplex n) ↔ (∑ i : Fin n, x i = 1) ∧ ∀ i : Fin n, 0 ≤ x i :=
  Iff.rfl

/-- The portfolio simplex $\Delta^{n-1}$ is a convex subset of $\mathbb{R}^n$. -/
theorem convex_portfolioSimplex {n : ℕ} : Convex ℝ (@portfolioSimplex n) := by
  rintro x ⟨hxsum, hxnonneg⟩ y ⟨hysum, hynonneg⟩ a b ha hb hab
  refine ⟨?_, fun i ↦ add_nonneg (mul_nonneg ha (hxnonneg i)) (mul_nonneg hb (hynonneg i))⟩
  calc
    ∑ i : Fin n, (a • x + b • y) i = a * (∑ i : Fin n, x i) + b * (∑ i : Fin n, y i) := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = a * 1 + b * 1 := by rw [hxsum, hysum]
    _ = 1 := by linarith

/-- The portfolio simplex $\Delta^{n-1}$ is a closed subset of $\mathbb{R}^n$. -/
theorem isClosed_portfolioSimplex {n : ℕ} : IsClosed (@portfolioSimplex n) := by
  have h_eq : (@portfolioSimplex n) =
      {x : EuclideanSpace ℝ (Fin n) | ∑ i : Fin n, x i = 1} ∩
        ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | 0 ≤ x i} := by
    ext x
    simp [portfolioSimplex]
  rw [h_eq]
  refine IsClosed.inter ?_ (isClosed_iInter fun i ↦ ?_)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_le continuous_const (PiLp.continuous_apply 2 _ i)

/-- Every coordinate of a vector in the portfolio simplex lies in $[0, 1]$. -/
theorem coord_le_one_of_mem_portfolioSimplex {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ (@portfolioSimplex n)) (i : Fin n) :
    x i ≤ 1 := by
  rw [← hx.1]
  exact Finset.single_le_sum (fun j _ ↦ hx.2 j) (Finset.mem_univ i)

/-- The portfolio simplex $\Delta^{n-1}$ is a compact subset of $\mathbb{R}^n$. -/
theorem isCompact_portfolioSimplex {n : ℕ} : IsCompact (@portfolioSimplex n) := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_portfolioSimplex ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt n, fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_of_nonneg (hx.2 i)]
      nlinarith [hx.2 i, coord_le_one_of_mem_portfolioSimplex hx i]
    _ = n := by simp

/-- For $n > 0$, the portfolio simplex $\Delta^{n-1}$ is nonempty. -/
theorem portfolioSimplex_nonempty {n : ℕ} (hn : 0 < n) : (@portfolioSimplex n).Nonempty := by
  let i₀ : Fin n := ⟨0, hn⟩
  refine ⟨EuclideanSpace.single i₀ 1, ?_, fun i ↦ ?_⟩
  · simp [PiLp.single_apply]
  · simp only [PiLp.single_apply]
    split_ifs <;> norm_num

/-- Connection between the Euclidean inner product $\langle x, Q y \rangle_{\mathbb{R}}$ and the
matrix-vector dot product $x \cdot (Q y)$. -/
theorem inner_toEuclideanLin_eq_dotProduct {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪x, Matrix.toEuclideanLin Q y⟫_ℝ = x.ofLp ⬝ᵥ (Q *ᵥ y.ofLp) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct, mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm]
  rfl

/-- For a symmetric matrix $Q$, the linear operator `Matrix.toEuclideanLin Q` is self-adjoint with
respect to the Euclidean inner product. -/
theorem inner_toEuclideanLin_left_of_isSymm {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪Matrix.toEuclideanLin Q x, y⟫_ℝ = ⟪x, Matrix.toEuclideanLin Q y⟫_ℝ := by
  rw [real_inner_comm, inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
    dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hQ.eq]

/-- For a positive semidefinite matrix $Q$, the quadratic form
$\langle x, Q x \rangle_{\mathbb{R}}$ is nonnegative for all $x \in \mathbb{R}^n$. -/
theorem inner_toEuclideanLin_self_nonneg {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  simpa using hQ.dotProduct_mulVec_nonneg x.ofLp

/-- For a positive definite matrix $Q$, the quadratic form $\langle x, Q x \rangle_{\mathbb{R}}$
is strictly positive for every nonzero $x \in \mathbb{R}^n$. -/
theorem inner_toEuclideanLin_self_pos {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosDef) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    0 < ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  have hx' : x.ofLp ≠ 0 := fun h ↦ hx (WithLp.ofLp_injective 2 h)
  simpa using hQ.dotProduct_mulVec_pos hx'

private theorem inner_toEuclideanLin_combo_identity {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) {a b : ℝ} (hab : a + b = 1) :
    a * ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ + b * ⟪y, Matrix.toEuclideanLin Q y⟫_ℝ -
        ⟪a • x + b • y, Matrix.toEuclideanLin Q (a • x + b • y)⟫_ℝ =
      a * b * ⟪x - y, Matrix.toEuclideanLin Q (x - y)⟫_ℝ := by
  have h1 : a * ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ + b * ⟪y, Matrix.toEuclideanLin Q y⟫_ℝ =
      (a + b) * (a * ⟪x, Matrix.toEuclideanLin Q x⟫_ℝ + b * ⟪y, Matrix.toEuclideanLin Q y⟫_ℝ) := by
    rw [hab, one_mul]
  rw [h1]
  simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right, inner_smul_left,
    inner_smul_right, inner_sub_left, inner_sub_right, conj_trivial]
  ring

/-- When $\lambda \ge 0$ and $Q$ is positive semidefinite, the Markowitz portfolio objective
$x \mapsto f(x, p, Q)$ is concave on $\mathbb{R}^n$. -/
theorem concaveOn_portfolioObjective {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (p : EuclideanSpace ℝ (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) :
    ConcaveOn ℝ Set.univ (fun x ↦ portfolioObjective lam x p Q) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [portfolioObjective, smul_eq_mul, inner_add_right, inner_smul_right]
  have hdiff := inner_toEuclideanLin_combo_identity Q x y hab
  have hnonneg : 0 ≤ a * b * ⟪x - y, Matrix.toEuclideanLin Q (x - y)⟫_ℝ :=
    mul_nonneg (mul_nonneg ha hb) (inner_toEuclideanLin_self_nonneg hQ (x - y))
  have hlam_nonneg : 0 ≤ lam * (a * b * ⟪x - y, Matrix.toEuclideanLin Q (x - y)⟫_ℝ) :=
    mul_nonneg hlam hnonneg
  nlinarith

/-- When $\lambda > 0$ and $Q$ is positive definite, the Markowitz portfolio objective
$x \mapsto f(x, p, Q)$ is strictly concave on $\mathbb{R}^n$. -/
theorem strictConcaveOn_portfolioObjective {n : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (p : EuclideanSpace ℝ (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) :
    StrictConcaveOn ℝ Set.univ (fun x ↦ portfolioObjective lam x p Q) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [portfolioObjective, smul_eq_mul, inner_add_right, inner_smul_right]
  have hdiff := inner_toEuclideanLin_combo_identity Q x y hab
  have hpos : 0 < a * b * ⟪x - y, Matrix.toEuclideanLin Q (x - y)⟫_ℝ :=
    mul_pos (mul_pos ha hb) (inner_toEuclideanLin_self_pos hQ (sub_ne_zero.mpr hxy))
  have hlam_pos : 0 < lam * (a * b * ⟪x - y, Matrix.toEuclideanLin Q (x - y)⟫_ℝ) :=
    mul_pos hlam hpos
  nlinarith

/-- The Markowitz portfolio objective $x \mapsto f(x, p, Q)$ is smooth of class $C^2$ in the
decision variable $x$. -/
theorem contDiff_portfolioObjective_fst {n : ℕ} (lam : ℝ) (p : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ 2 (fun x ↦ portfolioObjective lam x p Q) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin Q).toContinuousLinearMap
  change ContDiff ℝ 2 (fun x ↦ ⟪p, x⟫_ℝ - lam * ⟪x, L x⟫_ℝ)
  exact (contDiff_const.inner ℝ contDiff_id).sub
    (contDiff_const.mul (contDiff_id.inner ℝ L.contDiff))

/-- The Markowitz portfolio objective $p \mapsto f(x, p, Q)$ is smooth of class $C^2$ in the
return parameter $p$. -/
theorem contDiff_portfolioObjective_snd {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    ContDiff ℝ 2 (fun p ↦ portfolioObjective lam x p Q) := by
  unfold portfolioObjective
  exact (contDiff_id.inner ℝ contDiff_const).sub contDiff_const

/-- For $\lambda \ge 0$ and $Q$ positive semidefinite, the Markowitz portfolio objective satisfies
`SatisfiesAssumption1` with respect to the return parameter $p$. -/
theorem satisfiesAssumption1_portfolioObjective {n : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosSemidef) :
    SatisfiesAssumption1 (fun x p ↦ portfolioObjective lam x p Q) :=
  fun p ↦ ⟨concaveOn_portfolioObjective hlam p hQ, contDiff_portfolioObjective_fst lam p Q⟩

/-- The Markowitz portfolio objective satisfies `SatisfiesAssumption3` with respect to the return
parameter $p$. -/
theorem satisfiesAssumption3_portfolioObjective {n : ℕ} (lam : ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesAssumption3 (fun x p ↦ portfolioObjective lam x p Q) :=
  fun x ↦ contDiff_portfolioObjective_snd lam x Q

/-- The Markowitz portfolio objective $(p, Q) \mapsto f(x, p, Q)$ is smooth of class $C^2$ jointly
in the full parameter pair $w = (p, Q) \in \mathbb{R}^n \times \mathbb{R}^{n \times n}$. -/
theorem contDiff_portfolioObjective_joint {n : ℕ} (lam : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin n) × (Fin n → Fin n → ℝ) ↦
      portfolioObjective lam x w.1 (Matrix.of w.2)) := by
  let L : (EuclideanSpace ℝ (Fin n) × (Fin n → Fin n → ℝ)) →ₗ[ℝ] ℝ :=
    { toFun := fun w ↦ portfolioObjective lam x w.1 (Matrix.of w.2)
      map_add' := fun w₁ w₂ ↦ by
        simp only [portfolioObjective_apply, Prod.fst_add, Prod.snd_add, inner_add_left,
          inner_toEuclideanLin_eq_dotProduct, dotProduct, mulVec, Pi.add_apply, Matrix.of_apply,
          add_mul, Finset.sum_add_distrib, mul_add]
        ring
      map_smul' := fun r w ↦ by
        simp only [portfolioObjective_apply, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left,
          inner_toEuclideanLin_eq_dotProduct, dotProduct, mulVec, Pi.smul_apply, Matrix.of_apply,
          smul_eq_mul, RingHom.id_apply, mul_assoc, ← Finset.mul_sum]
        have h : ∀ i : Fin n, x.ofLp i * (r * ∑ j : Fin n, w.2 i j * x.ofLp j) =
            r * (x.ofLp i * ∑ j : Fin n, w.2 i j * x.ofLp j) := fun i ↦ by ring
        simp_rw [h, ← Finset.mul_sum]
        ring }
  exact L.toContinuousLinearMap.contDiff

/-- The Markowitz portfolio objective satisfies `SatisfiesAssumption3` jointly with respect to the
full unknown parameter vector $w = (p, Q) \in \mathbb{R}^n \times \mathbb{R}^{n \times n}$. -/
theorem satisfiesAssumption3_portfolioObjective_joint {n : ℕ} (lam : ℝ) :
    SatisfiesAssumption3 (fun (x : EuclideanSpace ℝ (Fin n))
      (w : EuclideanSpace ℝ (Fin n) × (Fin n → Fin n → ℝ)) ↦
        portfolioObjective lam x w.1 (Matrix.of w.2)) :=
  fun x ↦ contDiff_portfolioObjective_joint lam x

/-- When $Q$ is symmetric, the Markowitz portfolio objective $x \mapsto f(x, p, Q)$ has gradient
$p - 2 \lambda Q x$ at every $x \in \mathbb{R}^n$. -/
theorem hasGradientAt_portfolioObjective {n : ℕ} (lam : ℝ) (x p : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    HasGradientAt (fun y ↦ portfolioObjective lam y p Q)
      (p - (2 * lam) • Matrix.toEuclideanLin Q x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin Q).toContinuousLinearMap
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪p, y⟫_ℝ) (innerSL ℝ p) x :=
    (innerSL ℝ p).hasFDerivAt
  have h2 := (hasFDerivAt_id x).inner ℝ (L.hasFDerivAt (x := x))
  have h3 := h1.sub (h2.const_mul lam)
  refine h3.congr_fderiv ?_
  ext v
  have hsymm : ⟪x, Matrix.toEuclideanLin Q v⟫_ℝ = ⟪Matrix.toEuclideanLin Q x, v⟫_ℝ :=
    (inner_toEuclideanLin_left_of_isSymm hQ x v).symm
  simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, LinearMap.coe_toContinuousLinearMap',
    innerSL_apply_apply, toDual_apply_apply, inner_sub_left, inner_smul_left, conj_trivial,
    smul_eq_mul, sub_apply, smul_apply, id_eq]
  rw [hsymm, real_inner_comm v (Matrix.toEuclideanLin Q x)]
  ring

/-- Explicit gradient formula for the Markowitz portfolio objective when $Q$ is symmetric:
$\nabla_x f(x, p, Q) = p - 2 \lambda Q x$. -/
theorem gradient_portfolioObjective {n : ℕ} (lam : ℝ) (x p : EuclideanSpace ℝ (Fin n))
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm) :
    ∇ (fun y ↦ portfolioObjective lam y p Q) x = p - (2 * lam) • Matrix.toEuclideanLin Q x :=
  (hasGradientAt_portfolioObjective lam x p hQ).gradient

/-! ### Section 4.1: Regret Performance Metric -/

/-- The Predict-and-Optimize regret metric
$\mathrm{regret}(\hat{x}, w) = f(\hat{x}, w) - \sup_{x \in \mathcal{C}} f(x, w)$ measuring the
suboptimality of a predicted decision $\hat{x}$ under the true parameter $w$ relative to the best
feasible decision in $\mathcal{C}$. (Following the maximization sign convention,
$\mathrm{regret}(\hat{x}, w) \le 0$ for feasible $\hat{x}$.) -/
noncomputable def poRegret {n l : ℕ} {W : Type*} (f : EuclideanSpace ℝ (Fin n) → W → ℝ)
    (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) (xhat : EuclideanSpace ℝ (Fin n)) (w : W) : ℝ :=
  f xhat w - sSup ((fun x ↦ f x w) '' feasibleSet g)

theorem poRegret_def {n l : ℕ} {W : Type*} (f : EuclideanSpace ℝ (Fin n) → W → ℝ)
    (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) (xhat : EuclideanSpace ℝ (Fin n)) (w : W) :
    poRegret f g xhat w = f xhat w - sSup ((fun x ↦ f x w) '' feasibleSet g) :=
  rfl

@[simp, grind =]
theorem poRegret_apply {n l : ℕ} {W : Type*} (f : EuclideanSpace ℝ (Fin n) → W → ℝ)
    (g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ) (xhat : EuclideanSpace ℝ (Fin n)) (w : W) :
    poRegret f g xhat w = f xhat w - sSup ((fun x ↦ f x w) '' feasibleSet g) :=
  rfl

/-- If $x^\ast(w)$ is an optimal internal solution for parameter $w$, then the supremum of
$f(\cdot, w)$ over $\mathcal{C}$ is attained at $f(x^\ast(w), w)$. -/
theorem sSup_image_feasibleSet_eq_of_isInternalSolution {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : W} {xOpt : EuclideanSpace ℝ (Fin n)} (hOpt : IsInternalSolution f g w xOpt) :
    sSup ((fun x ↦ f x w) '' feasibleSet g) = f xOpt w := by
  refine IsGreatest.csSup_eq ⟨⟨xOpt, hOpt.1, rfl⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact hOpt.2 y hy

/-- When an optimal internal solution $x^\ast(w)$ exists for the true parameter $w$, the regret of
$\hat{x}$ equals $f(\hat{x}, w) - f(x^\ast(w), w)$. -/
theorem poRegret_eq_sub_of_isInternalSolution {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : W} {xOpt : EuclideanSpace ℝ (Fin n)} (hOpt : IsInternalSolution f g w xOpt)
    (xhat : EuclideanSpace ℝ (Fin n)) :
    poRegret f g xhat w = f xhat w - f xOpt w := by
  rw [poRegret_def, sSup_image_feasibleSet_eq_of_isInternalSolution hOpt]

/-- For any feasible decision $\hat{x} \in \mathcal{C}$ and true optimal solution $x^\ast(w)$, the
regret $\mathrm{regret}(\hat{x}, w)$ is non-positive. -/
theorem poRegret_nonpos_of_isInternalSolution {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : W} {xOpt xhat : EuclideanSpace ℝ (Fin n)} (hOpt : IsInternalSolution f g w xOpt)
    (hxhat : xhat ∈ feasibleSet g) :
    poRegret f g xhat w ≤ 0 := by
  rw [poRegret_eq_sub_of_isInternalSolution hOpt, sub_nonpos]
  exact hOpt.2 xhat hxhat

/-- A feasible decision $\hat{x} \in \mathcal{C}$ has zero regret if and only if $\hat{x}$ is
itself an optimal solution for the true parameter $w$. -/
theorem poRegret_eq_zero_iff_isInternalSolution {n l : ℕ} {W : Type*}
    {f : EuclideanSpace ℝ (Fin n) → W → ℝ} {g : Fin l → EuclideanSpace ℝ (Fin n) → ℝ}
    {w : W} {xOpt xhat : EuclideanSpace ℝ (Fin n)} (hOpt : IsInternalSolution f g w xOpt)
    (hxhat : xhat ∈ feasibleSet g) :
    poRegret f g xhat w = 0 ↔ IsInternalSolution f g w xhat := by
  rw [poRegret_eq_sub_of_isInternalSolution hOpt, sub_eq_zero]
  refine ⟨fun h ↦ ⟨hxhat, fun y hy ↦ (hOpt.2 y hy).trans_eq h.symm⟩, fun h ↦ ?_⟩
  exact le_antisymm (hOpt.2 xhat hxhat) (h.2 xOpt hOpt.1)

/-! ### Section 4.1: LogSumExp Portfolio Objective -/

/-- The non-quadratic LogSumExp portfolio objective
$f_{\mathrm{lse}}(x, p) = -\log \sum_{i=1}^n e^{-p_i x_i}$. -/
noncomputable def logSumExpObjective {n : ℕ} (x p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -Real.log (∑ i : Fin n, Real.exp (-(p i * x i)))

theorem logSumExpObjective_def {n : ℕ} (x p : EuclideanSpace ℝ (Fin n)) :
    logSumExpObjective x p = -Real.log (∑ i : Fin n, Real.exp (-(p i * x i))) :=
  rfl

@[simp, grind =]
theorem logSumExpObjective_apply {n : ℕ} (x p : EuclideanSpace ℝ (Fin n)) :
    logSumExpObjective x p = -Real.log (∑ i : Fin n, Real.exp (-(p i * x i))) :=
  rfl

/-- For $n > 0$, the exponential sum $\sum_{i=1}^n e^{-p_i x_i}$ is strictly positive for all
$x, p \in \mathbb{R}^n$. -/
theorem sum_exp_neg_mul_pos {n : ℕ} [NeZero n] (x p : EuclideanSpace ℝ (Fin n)) :
    0 < ∑ i : Fin n, Real.exp (-(p i * x i)) :=
  Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- For $n > 0$, the LogSumExp portfolio objective $x \mapsto f_{\mathrm{lse}}(x, p)$ is smooth of
class $C^2$ in the decision variable $x$. -/
theorem contDiff_logSumExpObjective_fst {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (fun x ↦ logSumExpObjective x p) := by
  unfold logSumExpObjective
  refine ContDiff.neg (ContDiff.log ?_ fun x ↦ (sum_exp_neg_mul_pos x p).ne')
  refine ContDiff.sum fun i _ ↦ ContDiff.exp ?_
  exact ContDiff.neg (contDiff_const.mul ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).contDiff))

/-- For $n > 0$, the LogSumExp portfolio objective $p \mapsto f_{\mathrm{lse}}(x, p)$ is smooth of
class $C^2$ in the parameter variable $p$. -/
theorem contDiff_logSumExpObjective_snd {n : ℕ} [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 2 (fun p ↦ logSumExpObjective x p) := by
  unfold logSumExpObjective
  refine ContDiff.neg (ContDiff.log ?_ fun p ↦ (sum_exp_neg_mul_pos x p).ne')
  refine ContDiff.sum fun i _ ↦ ContDiff.exp ?_
  exact ContDiff.neg (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).contDiff).mul contDiff_const)

/-- For $n > 0$, the LogSumExp portfolio objective $x \mapsto f_{\mathrm{lse}}(x, p)$ is concave on
$\mathbb{R}^n$ (proved via Hölder's inequality with conjugate exponents $1/a$ and $1/b$). -/
theorem concaveOn_logSumExpObjective {n : ℕ} [NeZero n] (p : EuclideanSpace ℝ (Fin n)) :
    ConcaveOn ℝ Set.univ (fun x ↦ logSumExpObjective x p) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp only [zero_add] at hab
    subst hab
    simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp only [add_zero] at hab
    subst hab
    simp
  have ha_lt_one : a < 1 := by linarith
  have hpq : Real.HolderConjugate (1 / a) (1 / b) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div ha_pos).mpr ha_lt_one, ?_⟩
    simp [hab]
  let u : Fin n → ℝ := fun i ↦ Real.exp (-a * (p i * x i))
  let v : Fin n → ℝ := fun i ↦ Real.exp (-b * (p i * y i))
  have h_holder := Real.inner_le_Lp_mul_Lq_of_nonneg (Finset.univ : Finset (Fin n)) hpq
    (f := u) (g := v) (fun i _ ↦ Real.exp_nonneg _) (fun i _ ↦ Real.exp_nonneg _)
  have h_lhs : (∑ i : Fin n, u i * v i) =
      ∑ i : Fin n, Real.exp (-(p i * (a • x + b • y) i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [u, v]
    rw [← Real.exp_add]
    congr 1
    change -a * (p.ofLp i * x.ofLp i) + -b * (p.ofLp i * y.ofLp i) =
      -(p.ofLp i * (a * x.ofLp i + b * y.ofLp i))
    ring
  have h_u_pow : (∑ i : Fin n, u i ^ (1 / a)) = ∑ i : Fin n, Real.exp (-(p i * x i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [u]
    rw [← Real.exp_mul]
    congr 1
    field_simp [ha_pos.ne']
  have h_v_pow : (∑ i : Fin n, v i ^ (1 / b)) = ∑ i : Fin n, Real.exp (-(p i * y i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [v]
    rw [← Real.exp_mul]
    congr 1
    field_simp [hb_pos.ne']
  rw [h_lhs, h_u_pow, h_v_pow, one_div_one_div, one_div_one_div] at h_holder
  have h_pos_xy := sum_exp_neg_mul_pos (a • x + b • y) p
  have h_pos_x := sum_exp_neg_mul_pos x p
  have h_pos_y := sum_exp_neg_mul_pos y p
  have h_log := Real.log_le_log h_pos_xy h_holder
  rw [Real.log_mul (Real.rpow_pos_of_pos h_pos_x a).ne' (Real.rpow_pos_of_pos h_pos_y b).ne',
    Real.log_rpow h_pos_x, Real.log_rpow h_pos_y] at h_log
  simp only [logSumExpObjective, smul_eq_mul]
  linarith

/-- For $n > 0$, the LogSumExp portfolio objective satisfies `SatisfiesAssumption1`. -/
theorem satisfiesAssumption1_logSumExpObjective {n : ℕ} [NeZero n] :
    SatisfiesAssumption1 (@logSumExpObjective n) :=
  fun p ↦ ⟨concaveOn_logSumExpObjective p, contDiff_logSumExpObjective_fst p⟩

/-- For $n > 0$, the LogSumExp portfolio objective satisfies `SatisfiesAssumption3`. -/
theorem satisfiesAssumption3_logSumExpObjective {n : ℕ} [NeZero n] :
    SatisfiesAssumption3 (@logSumExpObjective n) :=
  fun x ↦ contDiff_logSumExpObjective_snd x

/-! ### Appendix C.2 & C.3: Linearized DC Optimal Power Flow & Continuous Knapsack -/

/-- The linearized DC optimal power flow (DC-OPF) objective
$f(v, w) = -v_0 \langle w, Y v \rangle$ with reference voltage $v_0 \in \mathbb{R}$, nodal
admittance matrix $Y \in \mathbb{R}^{n \times n}$, nodal voltage vector $v \in \mathbb{R}^n$, and
nodal price/value parameter $w \in \mathbb{R}^n$. -/
noncomputable def dcOpfObjective {n : ℕ} (v0 : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  -v0 * ⟪w, Matrix.toEuclideanLin Y v⟫_ℝ

theorem dcOpfObjective_def {n : ℕ} (v0 : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    dcOpfObjective v0 Y v w = -v0 * ⟪w, Matrix.toEuclideanLin Y v⟫_ℝ :=
  rfl

@[simp, grind =]
theorem dcOpfObjective_apply {n : ℕ} (v0 : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (v w : EuclideanSpace ℝ (Fin n)) :
    dcOpfObjective v0 Y v w = -v0 * ⟪w, Matrix.toEuclideanLin Y v⟫_ℝ :=
  rfl

/-- The DC-OPF objective is concave (in fact linear) in the voltage vector $v$. -/
theorem concaveOn_dcOpfObjective {n : ℕ} (v0 : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    ConcaveOn ℝ Set.univ (fun v ↦ dcOpfObjective v0 Y v w) := by
  refine ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩
  simp only [dcOpfObjective, map_add, map_smul, inner_add_right, inner_smul_right, smul_eq_mul]
  linarith

/-- The DC-OPF objective satisfies `SatisfiesAssumption1`. -/
theorem satisfiesAssumption1_dcOpfObjective {n : ℕ} (v0 : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesAssumption1 (dcOpfObjective v0 Y) := by
  intro w
  refine ⟨concaveOn_dcOpfObjective v0 Y w, ?_⟩
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin Y).toContinuousLinearMap
  change ContDiff ℝ 2 (fun v ↦ -v0 * ⟪w, L v⟫_ℝ)
  exact contDiff_const.mul (contDiff_const.inner ℝ L.contDiff)

/-- The DC-OPF objective satisfies `SatisfiesAssumption3`. -/
theorem satisfiesAssumption3_dcOpfObjective {n : ℕ} (v0 : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ) :
    SatisfiesAssumption3 (dcOpfObjective v0 Y) := by
  intro v
  unfold dcOpfObjective
  exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)

/-- The linearized DC-OPF polyhedral feasible set defined by nodal voltage bounds
$\underline{V}_i \le v_i \le \overline{V}_i$, nodal power injection bounds
$\underline{P}_i \le -v_0 (Y v)_i \le \overline{P}_i$, and line current bounds
$\underline{I}_{ij} \le Y_{ij} (v_i - v_j) \le \overline{I}_{ij}$. -/
def dcOpfFeasibleSet {n : ℕ} (v0 : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (vMin vMax pMin pMax : Fin n → ℝ) (iMin iMax : Fin n → Fin n → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {v | (∀ i : Fin n, vMin i ≤ v i ∧ v i ≤ vMax i) ∧
    (∀ i : Fin n, pMin i ≤ -v0 * (Matrix.toEuclideanLin Y v) i ∧
      -v0 * (Matrix.toEuclideanLin Y v) i ≤ pMax i) ∧
    ∀ i j : Fin n, iMin i j ≤ Y i j * (v i - v j) ∧ Y i j * (v i - v j) ≤ iMax i j}

theorem dcOpfFeasibleSet_def {n : ℕ} (v0 : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (vMin vMax pMin pMax : Fin n → ℝ) (iMin iMax : Fin n → Fin n → ℝ) :
    dcOpfFeasibleSet v0 Y vMin vMax pMin pMax iMin iMax =
      {v | (∀ i : Fin n, vMin i ≤ v i ∧ v i ≤ vMax i) ∧
        (∀ i : Fin n, pMin i ≤ -v0 * (Matrix.toEuclideanLin Y v) i ∧
          -v0 * (Matrix.toEuclideanLin Y v) i ≤ pMax i) ∧
        ∀ i j : Fin n, iMin i j ≤ Y i j * (v i - v j) ∧ Y i j * (v i - v j) ≤ iMax i j} :=
  rfl

/-- The DC-OPF feasible set is convex. -/
theorem convex_dcOpfFeasibleSet {n : ℕ} (v0 : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (vMin vMax pMin pMax : Fin n → ℝ) (iMin iMax : Fin n → Fin n → ℝ) :
    Convex ℝ (dcOpfFeasibleSet v0 Y vMin vMax pMin pMax iMin iMax) := by
  rintro x ⟨hxv, hxp, hxi⟩ y ⟨hyv, hyp, hyi⟩ a b ha hb hab
  refine ⟨fun i ↦ ⟨?_, ?_⟩, fun i ↦ ⟨?_, ?_⟩, fun i j ↦ ⟨?_, ?_⟩⟩
  · calc
      vMin i = a * vMin i + b * vMin i := by linear_combination -(vMin i) * hab
      _ ≤ a * x i + b * y i :=
        add_le_add (mul_le_mul_of_nonneg_left (hxv i).1 ha) (mul_le_mul_of_nonneg_left (hyv i).1 hb)
  · calc
      a * x i + b * y i ≤ a * vMax i + b * vMax i :=
        add_le_add (mul_le_mul_of_nonneg_left (hxv i).2 ha) (mul_le_mul_of_nonneg_left (hyv i).2 hb)
      _ = vMax i := by linear_combination (vMax i) * hab
  · simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      pMin i = a * pMin i + b * pMin i := by linear_combination -(pMin i) * hab
      _ ≤ a * (-v0 * (Matrix.toEuclideanLin Y x) i) +
            b * (-v0 * (Matrix.toEuclideanLin Y y) i) :=
        add_le_add (mul_le_mul_of_nonneg_left (hxp i).1 ha) (mul_le_mul_of_nonneg_left (hyp i).1 hb)
      _ = -v0 * (a * (Matrix.toEuclideanLin Y x) i + b * (Matrix.toEuclideanLin Y y) i) := by ring
  · simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      -v0 * (a * (Matrix.toEuclideanLin Y x) i + b * (Matrix.toEuclideanLin Y y) i) =
          a * (-v0 * (Matrix.toEuclideanLin Y x) i) +
            b * (-v0 * (Matrix.toEuclideanLin Y y) i) := by ring
      _ ≤ a * pMax i + b * pMax i :=
        add_le_add (mul_le_mul_of_nonneg_left (hxp i).2 ha) (mul_le_mul_of_nonneg_left (hyp i).2 hb)
      _ = pMax i := by linear_combination (pMax i) * hab
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      iMin i j = a * iMin i j + b * iMin i j := by linear_combination -(iMin i j) * hab
      _ ≤ a * (Y i j * (x i - x j)) + b * (Y i j * (y i - y j)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hxi i j).1 ha)
          (mul_le_mul_of_nonneg_left (hyi i j).1 hb)
      _ = Y i j * (a * x i + b * y i - (a * x j + b * y j)) := by ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      Y i j * (a * x i + b * y i - (a * x j + b * y j)) =
          a * (Y i j * (x i - x j)) + b * (Y i j * (y i - y j)) := by ring
      _ ≤ a * iMax i j + b * iMax i j :=
        add_le_add (mul_le_mul_of_nonneg_left (hxi i j).2 ha)
          (mul_le_mul_of_nonneg_left (hyi i j).2 hb)
      _ = iMax i j := by linear_combination (iMax i j) * hab

/-- The DC-OPF feasible set is closed. -/
theorem isClosed_dcOpfFeasibleSet {n : ℕ} (v0 : ℝ) (Y : Matrix (Fin n) (Fin n) ℝ)
    (vMin vMax pMin pMax : Fin n → ℝ) (iMin iMax : Fin n → Fin n → ℝ) :
    IsClosed (dcOpfFeasibleSet v0 Y vMin vMax pMin pMax iMin iMax) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (Matrix.toEuclideanLin Y).toContinuousLinearMap
  have h_eq : dcOpfFeasibleSet v0 Y vMin vMax pMin pMax iMin iMax =
      (⋂ i : Fin n, {v | vMin i ≤ v i} ∩ {v | v i ≤ vMax i}) ∩
      ((⋂ i : Fin n, {v | pMin i ≤ -v0 * (L v) i} ∩ {v | -v0 * (L v) i ≤ pMax i}) ∩
      (⋂ i : Fin n, ⋂ j : Fin n,
        {v | iMin i j ≤ Y i j * (v i - v j)} ∩ {v | Y i j * (v i - v j) ≤ iMax i j})) := by
    ext v
    simp [dcOpfFeasibleSet, L]
  rw [h_eq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ IsClosed.inter
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i))
    (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const))
    (IsClosed.inter (isClosed_iInter fun i ↦ IsClosed.inter
      (isClosed_le continuous_const
        (continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp L.continuous)))
      (isClosed_le (continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp L.continuous))
        continuous_const))
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ IsClosed.inter
        (isClosed_le continuous_const (continuous_const.mul
          ((PiLp.continuous_apply 2 _ i).sub (PiLp.continuous_apply 2 _ j))))
        (isClosed_le (continuous_const.mul
          ((PiLp.continuous_apply 2 _ i).sub (PiLp.continuous_apply 2 _ j))) continuous_const)))

/-- The continuous knapsack problem objective $f(x, w) = \langle w, x \rangle$. -/
noncomputable def knapsackObjective {n : ℕ} (x w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪w, x⟫_ℝ

theorem knapsackObjective_def {n : ℕ} (x w : EuclideanSpace ℝ (Fin n)) :
    knapsackObjective x w = ⟪w, x⟫_ℝ :=
  rfl

@[simp, grind =]
theorem knapsackObjective_apply {n : ℕ} (x w : EuclideanSpace ℝ (Fin n)) :
    knapsackObjective x w = ⟪w, x⟫_ℝ :=
  rfl

/-- The continuous knapsack objective satisfies `SatisfiesAssumption1`. -/
theorem satisfiesAssumption1_knapsackObjective {n : ℕ} :
    SatisfiesAssumption1 (@knapsackObjective n) := by
  intro w
  refine ⟨⟨convex_univ, fun x _ y _ a b _ _ _ ↦ ?_⟩, contDiff_const.inner ℝ contDiff_id⟩
  simp only [knapsackObjective, inner_add_right, inner_smul_right, smul_eq_mul, le_refl]

/-- The continuous knapsack objective satisfies `SatisfiesAssumption3`. -/
theorem satisfiesAssumption3_knapsackObjective {n : ℕ} :
    SatisfiesAssumption3 (@knapsackObjective n) :=
  fun _ ↦ contDiff_id.inner ℝ contDiff_const

/-- The continuous knapsack feasible set
$\mathcal{C}_{\mathrm{knap}} = \{x \in \mathbb{R}^n \mid 0 \le x \le 1 \text{ and } W x \le b\}$
for weight matrix $W \in \mathbb{R}^{m \times n}$ and capacity vector $b \in \mathbb{R}^m$. -/
def knapsackFeasibleSet {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ j : Fin m, (Matrix.toEuclideanLin W x) j ≤ b j}

theorem knapsackFeasibleSet_def {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    knapsackFeasibleSet W b =
      {x | (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧
        ∀ j : Fin m, (Matrix.toEuclideanLin W x) j ≤ b j} :=
  rfl

@[simp, grind =]
theorem mem_knapsackFeasibleSet_iff {n m : ℕ} {W : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ knapsackFeasibleSet W b ↔
      (∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ j : Fin m, (Matrix.toEuclideanLin W x) j ≤ b j :=
  Iff.rfl

/-- The continuous knapsack feasible set is convex. -/
theorem convex_knapsackFeasibleSet {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (knapsackFeasibleSet W b) := by
  rintro x ⟨hxbox, hxw⟩ y ⟨hybox, hyw⟩ a c ha hc hac
  refine ⟨fun i ↦ ⟨add_nonneg (mul_nonneg ha (hxbox i).1) (mul_nonneg hc (hybox i).1), ?_⟩,
    fun j ↦ ?_⟩
  · calc
      a * x i + c * y i ≤ a * 1 + c * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hxbox i).2 ha)
          (mul_le_mul_of_nonneg_left (hybox i).2 hc)
      _ = 1 := by linarith
  · simp only [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc
      a * (Matrix.toEuclideanLin W x) j + c * (Matrix.toEuclideanLin W y) j ≤
          a * b j + c * b j :=
        add_le_add (mul_le_mul_of_nonneg_left (hxw j) ha) (mul_le_mul_of_nonneg_left (hyw j) hc)
      _ = b j := by linear_combination (b j) * hac

/-- The continuous knapsack feasible set is closed. -/
theorem isClosed_knapsackFeasibleSet {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed (knapsackFeasibleSet W b) := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    (Matrix.toEuclideanLin W).toContinuousLinearMap
  have h_eq : knapsackFeasibleSet W b =
      (⋂ i : Fin n, {x | 0 ≤ x i} ∩ {x | x i ≤ 1}) ∩
        ⋂ j : Fin m, {x | (L x) j ≤ b j} := by
    ext x
    simp [knapsackFeasibleSet, L]
  rw [h_eq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ IsClosed.inter
    (isClosed_le continuous_const (PiLp.continuous_apply 2 _ i))
    (isClosed_le (PiLp.continuous_apply 2 _ i) continuous_const))
    (isClosed_iInter fun j ↦
      isClosed_le ((PiLp.continuous_apply 2 _ j).comp L.continuous) continuous_const)

/-- The continuous knapsack feasible set is compact. -/
theorem isCompact_knapsackFeasibleSet {n m : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsCompact (knapsackFeasibleSet W b) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_knapsackFeasibleSet W b) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt n, fun x hx ↦ ?_⟩
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ i : Fin n, ‖x i‖ ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Real.norm_of_nonneg (hx.1 i).1]
      nlinarith [(hx.1 i).1, (hx.1 i).2]
    _ = n := by simp

/-! ### Joint Intended-Domain Non-Vacuity & Zero-Gradient Escape Benchmark -/

/-- Canonical strictly concave quadratic benchmark objective
$f(x, w) = \langle w, x \rangle - \frac{1}{2} \|x\|_2^2$ on $\mathbb{R}^n$. -/
noncomputable def benchmarkObjective {n : ℕ} (x w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪w, x⟫_ℝ - (1 / 2 : ℝ) * ‖x‖ ^ 2

theorem benchmarkObjective_def {n : ℕ} (x w : EuclideanSpace ℝ (Fin n)) :
    benchmarkObjective x w = ⟪w, x⟫_ℝ - (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem benchmarkObjective_apply {n : ℕ} (x w : EuclideanSpace ℝ (Fin n)) :
    benchmarkObjective x w = ⟪w, x⟫_ℝ - (1 / 2 : ℝ) * ‖x‖ ^ 2 :=
  rfl

/-- The benchmark objective $x \mapsto \langle w, x \rangle - \frac{1}{2} \|x\|_2^2$ has gradient
$w - x$ at every $x \in \mathbb{R}^n$. -/
theorem hasGradientAt_benchmarkObjective {n : ℕ} (x w : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y ↦ benchmarkObjective y w) (w - x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪w, y⟫_ℝ) (innerSL ℝ w) x :=
    (innerSL ℝ w).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2)
      (2 • (innerSL ℝ x).comp (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)))) x :=
    (hasFDerivAt_id x).norm_sq
  have h3 := h1.sub (h2.const_mul (1 / 2 : ℝ))
  refine h3.congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, innerSL_apply_apply, toDual_apply_apply,
    inner_sub_left, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
  ring

/-- Explicit gradient formula $\nabla_x f(x, w) = w - x$ for `benchmarkObjective`. -/
theorem gradient_benchmarkObjective {n : ℕ} (x w : EuclideanSpace ℝ (Fin n)) :
    ∇ (fun y ↦ benchmarkObjective y w) x = w - x :=
  (hasGradientAt_benchmarkObjective x w).gradient

/-- The benchmark objective $f(x, w) = \langle w, x \rangle - \frac{1}{2} \|x\|_2^2$ satisfies
`SatisfiesAssumption1` on $\mathbb{R}^n$. -/
theorem satisfiesAssumption1_benchmarkObjective {n : ℕ} :
    SatisfiesAssumption1 (@benchmarkObjective n) := by
  intro w
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    (contDiff_const.inner ℝ contDiff_id).sub (contDiff_const.mul (contDiff_norm_sq ℝ))⟩
  simp only [benchmarkObjective, smul_eq_mul, inner_add_right, inner_smul_right]
  have h1 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) := by
    rw [hab, one_mul]
  have h_id : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖a • x + b • y‖ ^ 2 = a * b * ‖x - y‖ ^ 2 := by
    rw [h1, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have h_nonneg : 0 ≤ a * b * ‖x - y‖ ^ 2 :=
    mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

/-- The benchmark objective $f(x, w) = \langle w, x \rangle - \frac{1}{2} \|x\|_2^2$ satisfies
`SatisfiesAssumption3` on $\mathbb{R}^n$. -/
theorem satisfiesAssumption3_benchmarkObjective {n : ℕ} :
    SatisfiesAssumption3 (@benchmarkObjective n) :=
  fun _ ↦ (contDiff_id.inner ℝ contDiff_const).sub contDiff_const

/-- The coordinate non-positivity constraint family $g_i(x) = x_i \le 0$ ($i \in \{1, \dots, n\}$)
defining the non-positive orthant $\mathcal{C} = (-\infty, 0]^n \subseteq \mathbb{R}^n$. -/
def nonposConstraint {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x i

theorem nonposConstraint_def {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    nonposConstraint i x = x i :=
  rfl

@[simp, grind =]
theorem nonposConstraint_apply {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    nonposConstraint i x = x i :=
  rfl

/-- The $i$-th coordinate constraint $g_i(x) = x_i$ has gradient equal to the $i$-th standard basis
vector $e_i$ at every $x \in \mathbb{R}^n$. -/
theorem hasGradientAt_nonposConstraint {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (nonposConstraint i) (EuclideanSpace.single i 1) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hproj : HasFDerivAt (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i)
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i) x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).hasFDerivAt
  refine hproj.congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, PiLp.single_apply]

/-- The constraint normal $n_i(x) = \nabla_x g_i(x)$ of `nonposConstraint i` is the standard basis
vector `EuclideanSpace.single i 1`. -/
theorem constraintNormal_nonposConstraint {n : ℕ} (i : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    constraintNormal (@nonposConstraint n) i x = EuclideanSpace.single i 1 :=
  (hasGradientAt_nonposConstraint i x).gradient

/-- The coordinate non-positivity constraint family $g_i(x) = x_i \le 0$ satisfies
`SatisfiesAssumption2` (convexity, differentiability, and linear independence constraint
qualification at every feasible point) in every dimension $n$. -/
theorem satisfiesAssumption2_nonposConstraint {n : ℕ} :
    SatisfiesAssumption2 (@nonposConstraint n) := by
  refine ⟨fun i ↦ ⟨⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by simp [nonposConstraint]⟩,
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n ↦ ℝ) i).differentiable⟩, fun x _ ↦ ?_⟩
  have h_eq : (fun i : activeIndices (@nonposConstraint n) x ↦
      constraintNormal (@nonposConstraint n) i.1 x) =
      (EuclideanSpace.basisFun (Fin n) ℝ) ∘
        (Subtype.val : activeIndices (@nonposConstraint n) x → Fin n) := by
    ext i : 1
    rw [Function.comp_apply, constraintNormal_nonposConstraint, EuclideanSpace.basisFun_apply]
  rw [h_eq]
  exact (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.linearIndependent.comp _
    Subtype.val_injective

/-- Any non-negative prediction vector $\hat{w} \in [0, \infty)^n$ projects onto the origin
$\hat{x} = 0$ under the QP internal problem on the non-positive orthant
$\mathcal{C} = (-\infty, 0]^n$. -/
theorem isQPSolution_nonposConstraint_zero_of_nonneg {n : ℕ} {what : EuclideanSpace ℝ (Fin n)}
    (hwhat : ∀ i : Fin n, 0 ≤ what i) :
    IsQPSolution (@nonposConstraint n) what 0 := by
  refine ⟨fun _ ↦ le_refl 0, fun y hy ↦ ?_⟩
  simp only [qpObjective_apply, zero_sub, norm_neg, neg_le_neg_iff, EuclideanSpace.norm_sq_eq,
    PiLp.sub_apply]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hyi : y i ≤ 0 := hy i
  have hwi : 0 ≤ what i := hwhat i
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  nlinarith

/-- For any prediction vector $\hat{w} \in [0, \infty)^n$, the multiplier vector
$\alpha_i = 2 \hat{w}_i$ satisfies the KKT conditions for `qpObjective` at $\hat{x} = 0$. -/
theorem isKKTMultiplier_qpObjective_nonposConstraint_zero {n : ℕ}
    {what : EuclideanSpace ℝ (Fin n)} (hwhat : ∀ i : Fin n, 0 ≤ what i) :
    IsKKTMultiplier qpObjective (@nonposConstraint n) 0 what (fun i ↦ 2 * what i) := by
  refine ⟨fun _ ↦ le_refl 0, fun i ↦ mul_nonneg zero_le_two (hwhat i),
    fun _ ↦ by simp [nonposConstraint], ?_⟩
  rw [gradient_qpObjective, sub_zero]
  simp_rw [constraintNormal_nonposConstraint]
  ext j
  simp [Pi.single_apply]

/-- For any strictly positive prediction vector $\hat{w} \in (0, \infty)^n$, all $n$ constraints of
`nonposConstraint` are active at $\hat{x} = 0$, strict complementary slackness holds with
$\alpha_i = 2 \hat{w}_i > 0$, and the active normal span is the entire space
$\mathcal{N}(0) = \top$. -/
theorem hasStrictComplementarySlackness_and_span_eq_top_nonposConstraint_zero {n : ℕ}
    {what : EuclideanSpace ℝ (Fin n)} (hwhat : ∀ i : Fin n, 0 < what i) :
    activeIndices (@nonposConstraint n) 0 = Set.univ ∧
      HasStrictComplementarySlackness qpObjective (@nonposConstraint n) 0 what
        (fun i ↦ 2 * what i) ∧
      gradientConeSpan (@nonposConstraint n) 0 = ⊤ := by
  have h_act : activeIndices (@nonposConstraint n) 0 = Set.univ := by
    ext i
    simp [mem_activeIndices_iff, nonposConstraint]
  refine ⟨h_act, ⟨isKKTMultiplier_qpObjective_nonposConstraint_zero fun i ↦ (hwhat i).le,
    fun i _ ↦ mul_pos zero_lt_two (hwhat i)⟩, ?_⟩
  rw [gradientConeSpan_def, h_act, Set.image_univ, eq_top_iff]
  intro v _
  have hv : v = ∑ i : Fin n, v i • constraintNormal (@nonposConstraint n) i 0 := by
    simp_rw [constraintNormal_nonposConstraint]
    ext j
    simp [Pi.single_apply]
  rw [hv]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (v i) (Submodule.subset_span ⟨i, rfl⟩)

/-- **Joint Intended-Domain Non-Vacuity and Zero-Gradient Escape Benchmark on $\mathbb{R}^2$**:
On `EuclideanSpace ℝ (Fin 2)` with the quadratic true objective
$f(x, w) = \langle w, x \rangle - \frac{1}{2} \|x\|_2^2$ and non-positivity constraints
$g_0(x) = x_0 \le 0,\; g_1(x) = x_1 \le 0$, for true parameter $w = (-1, 1)$ and current QP
prediction $\hat{w} = (1, 1)$ with decision $\hat{x} = (0, 0)$:
1. All three standing regularity assumptions (`SatisfiesAssumption1`, `SatisfiesAssumption2`, and
   `SatisfiesAssumption3`) hold jointly;
2. $\hat{x} = (0, 0)$ is the QP optimal solution at $\hat{w} = (1, 1)$ and satisfies strict
   complementary slackness with multiplier vector $\alpha = (2, 2)$;
3. The true optimal decision for $w = (-1, 1)$ is $x^\ast(w) = (-1, 0)$ with objective value $1/2$,
   so $\hat{x} = (0, 0)$ is strictly suboptimal with negative regret
   $\mathrm{regret}(\hat{x}, w) = -1/2 < 0$;
4. Both constraints are active at $\hat{x} = (0, 0)$ and $\mathcal{N}(\hat{x}) = \top$, trapping
   the nonzero true gradient $f_x = \nabla_x f(\hat{x}, w) = (-1, 1)$ inside the zero-gradient
   subspace $\mathcal{N}(\hat{x})$;
5. Under local smoothing, the internal QP gradient $e_1 = \nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w})
   = (2, 2)$ is orthogonal to $f_x = (-1, 1)$, so the smoothed update direction
   $\Delta \hat{w} = f_x - \frac{\langle f_x, e_1 \rangle}{\|e_1\|_2^2} e_1 = (-1, 1)$ is nonzero,
   and stepping to $\hat{w}' = \hat{w} + 2 \Delta \hat{w} = (-1, 3)$ moves the QP solution directly
   to the true optimum $x^\ast(w) = (-1, 0)$ with zero regret. -/
theorem exists_intended_domain_zero_gradient_and_smoothing_escape_fin2 :
    let f := @benchmarkObjective 2
    let g := @nonposConstraint 2
    let w : EuclideanSpace ℝ (Fin 2) := !₂[-1, 1]
    let what : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
    let xhat : EuclideanSpace ℝ (Fin 2) := 0
    let xOpt : EuclideanSpace ℝ (Fin 2) := !₂[-1, 0]
    let fx : EuclideanSpace ℝ (Fin 2) := ∇ (fun x ↦ f x w) xhat
    let e1 : EuclideanSpace ℝ (Fin 2) := ∇ (fun x ↦ qpObjective x what) xhat
    let Δwhat : EuclideanSpace ℝ (Fin 2) := fx - (⟪fx, e1⟫_ℝ / ‖e1‖ ^ 2) • e1
    SatisfiesAssumption1 f ∧
      SatisfiesAssumption2 g ∧
      SatisfiesAssumption3 f ∧
      IsQPSolution g what xhat ∧
      HasStrictComplementarySlackness qpObjective g xhat what (fun _ ↦ 2) ∧
      IsInternalSolution f g w xOpt ∧
      poRegret f g xhat w = -(1 / 2 : ℝ) ∧
      fx ∈ gradientConeSpan g xhat ∧
      Δwhat = !₂[-1, 1] ∧
      Δwhat ≠ 0 ∧
      IsQPSolution g (what + (2 : ℝ) • Δwhat) xOpt ∧
      poRegret f g xOpt w = 0 := by
  dsimp only
  have hwhat_pos : ∀ i : Fin 2, 0 < (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) i := by
    intro i
    fin_cases i <;> simp
  have h_kkt := hasStrictComplementarySlackness_and_span_eq_top_nonposConstraint_zero hwhat_pos
  have h_alpha : (fun i : Fin 2 ↦ 2 * (!₂[(1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) i) =
      fun _ ↦ (2 : ℝ) := by
    ext i
    fin_cases i <;> norm_num
  rw [h_alpha] at h_kkt
  have hOpt : IsInternalSolution (@benchmarkObjective 2) (@nonposConstraint 2)
      !₂[-1, 1] !₂[-1, 0] := by
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [nonposConstraint], fun y hy ↦ ?_⟩
    have hy0 : y 0 ≤ 0 := hy 0
    have hy1 : y 1 ≤ 0 := hy 1
    simp only [benchmarkObjective, PiLp.inner_apply, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y 0 + 1), sq_nonneg (y 1)]
  have hfx : ∇ (fun x ↦ benchmarkObjective x (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2))) 0 =
      !₂[-1, 1] := by
    rw [gradient_benchmarkObjective, sub_zero]
  have he1 : ∇ (fun x ↦ qpObjective x (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))) 0 =
      (2 : ℝ) • !₂[1, 1] := by
    rw [gradient_qpObjective, sub_zero]
  have h_orth : ⟪(!₂[-1, 1] : EuclideanSpace ℝ (Fin 2)),
      (2 : ℝ) • (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))⟫_ℝ = 0 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two]
  have hΔ : ∇ (fun x ↦ benchmarkObjective x (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2))) 0 -
      (⟪∇ (fun x ↦ benchmarkObjective x (!₂[-1, 1] : EuclideanSpace ℝ (Fin 2))) 0,
        ∇ (fun x ↦ qpObjective x (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))) 0⟫_ℝ /
        ‖∇ (fun x ↦ qpObjective x (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))) 0‖ ^ 2) •
        ∇ (fun x ↦ qpObjective x (!₂[1, 1] : EuclideanSpace ℝ (Fin 2))) 0 =
      !₂[-1, 1] := by
    rw [hfx, he1, h_orth, zero_div, zero_smul, sub_zero]
  refine ⟨satisfiesAssumption1_benchmarkObjective, satisfiesAssumption2_nonposConstraint,
    satisfiesAssumption3_benchmarkObjective,
    isQPSolution_nonposConstraint_zero_of_nonneg fun i ↦ (hwhat_pos i).le,
    h_kkt.2.1, hOpt, ?_, ?_, hΔ, ?_, ?_, ?_⟩
  · rw [poRegret_eq_sub_of_isInternalSolution hOpt]
    simp [benchmarkObjective, PiLp.inner_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    norm_num
  · rw [h_kkt.2.2]
    exact Submodule.mem_top
  · rw [hΔ]
    intro h
    have h0 : (!₂[(-1 : ℝ), 1] : EuclideanSpace ℝ (Fin 2)) 0 = 0 := by
      rw [h]
      rfl
    norm_num at h0
  · rw [hΔ]
    refine ⟨fun i ↦ by fin_cases i <;> norm_num [nonposConstraint], fun y hy ↦ ?_⟩
    have hy0 : y 0 ≤ 0 := hy 0
    have hy1 : y 1 ≤ 0 := hy 1
    simp only [qpObjective_apply, neg_le_neg_iff, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
      PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (y 0 + 1), sq_nonneg (y 1)]
  · exact (poRegret_eq_zero_iff_isInternalSolution hOpt hOpt.1).mpr hOpt

end Papers.arxiv_2307_16304
