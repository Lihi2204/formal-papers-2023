module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Matthew Ellison, "Realizing abstract simplicial complexes with specified edge lengths",
arXiv:2312.05376 (v1), https://arxiv.org/abs/2312.05376v1. Original paper copyright (c) 2023
Matthew Ellison, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2312_05376.NonSelfIntersection

import Mathlib.Analysis.Convex.Combination

/-!
# Interval Certificates, Singular-Value Bounds, and Convex Polytope Distance QP

This module formalizes Section 4.3 and Appendices A, B, and C of Matthew Ellison's paper on
realizing abstract simplicial complexes with prescribed edge lengths:

1. **Interval-arithmetic certification of the four main inequalities (Section 4.3)**: verified
   rational or real interval enclosures for $\sigma_{\min}$, $\rho$, $\sqrt{|E|}$, $\sqrt{|V|}$,
   and $\mathrm{CD}_\alpha(K)$ imply the four hypotheses of the main existence theorem.
2. **Singular-value bounds via Gram matrices (Appendix A)**: for an $m \times n$ matrix $A$,
   positive definiteness of $A^T A - \sigma_{lb}^2 I$ (with nonempty column index type $n$)
   certifies $\sigma_{lb} < \sigma_{\min}(A)$, while failure of positive definiteness of
   $A^T A - \sigma_{ub}^2 I$ when $|n| \le |m|$ certifies $\sigma_{\min}(A) \le \sigma_{ub}$
   (with dual statements for $A A^T$ when $|m| \le |n|$).
3. **Rational/real square-root interval bounds (Appendix B)**: $l^2 \le x \le u^2$ with
   $0 \le l, u$ implies $\sqrt{x} \in [l, u]$, extending monotonically to interval enclosures.
4. **Convex polytope squared distance as a convex QP (Appendix C)**: the squared Euclidean
   distance $\|\sum_i \alpha_i x_i - \sum_j \beta_j y_j\|^2$ between two polytopes is a
   positive-semidefinite quadratic form with block Gram matrix
   $\begin{pmatrix} X^T X & -X^T Y \\ -Y^T X & Y^T Y \end{pmatrix}$, and non-disjointness of the
   two convex hulls reduces to linear feasibility over the product of simplices.

## Main declarations

* `Papers.arxiv_2312_05376.exists_nonSelfIntersecting_realization_of_interval_bounds`: interval
  certificate for the four inequalities of Section 4.3.
* `Papers.arxiv_2312_05376.minSingularValue_gt_of_posDef_transpose_mul_self_sub` and
  `Papers.arxiv_2312_05376.minSingularValue_le_of_not_posDef_transpose_mul_self_sub`:
  Appendix A lower and upper singular-value bounds via $A^T A - \sigma^2 I$.
* `Papers.arxiv_2312_05376.minSingularValue_gt_of_posDef_self_mul_transpose_sub` and
  `Papers.arxiv_2312_05376.minSingularValue_le_of_not_posDef_self_mul_transpose_sub`:
  Appendix A lower and upper singular-value bounds via $A A^T - \sigma^2 I$.
* `Papers.arxiv_2312_05376.sqrt_mem_Icc_of_sq_bounds` and
  `Papers.arxiv_2312_05376.sqrt_mem_Icc_of_interval_sq_bounds`: Appendix B square-root interval
  enclosures.
* `Papers.arxiv_2312_05376.simplexPairGramMatrix`,
  `Papers.arxiv_2312_05376.simplexPairGramMatrix_posSemidef`,
  `Papers.arxiv_2312_05376.norm_sub_convexCombination_sq_eq_quadForm`, and
  `Papers.arxiv_2312_05376.not_disjoint_convexHull_range_iff`: Appendix C positive-semidefinite
  quadratic program formulation and linear-feasibility intersection test.

## Source correspondence

Formalizes Section 4.3 (`\label{checking inequalities}`, lines 222–236) and Appendices A–C
(lines 581–693) of Matthew Ellison, *Realizing abstract simplicial complexes with specified edge
lengths*, `arXiv:2312.05376v1`:

* Section 4.3 (`\label{checking inequalities}`, lines 222–236) $\leftrightarrow$
  `exists_nonSelfIntersecting_realization_of_interval_bounds`.
* Appendix A (`\label{bound sigma}`, lines 582–596) $\leftrightarrow$
  `minSingularValue_gt_of_posDef_transpose_mul_self_sub`,
  `minSingularValue_le_of_not_posDef_transpose_mul_self_sub`,
  `minSingularValue_gt_of_posDef_self_mul_transpose_sub`, and
  `minSingularValue_le_of_not_posDef_self_mul_transpose_sub`.
* Appendix B (`\label{bound sqrt}`, lines 597–608) $\leftrightarrow$
  `sqrt_mem_Icc_of_sq_bounds` and `sqrt_mem_Icc_of_interval_sq_bounds`.
* Appendix C (`\label{convex distance}`, lines 609–693) $\leftrightarrow$
  `simplexPairGramMatrix`, `simplexPairGramMatrix_posSemidef`,
  `norm_sub_convexCombination_sq_eq_quadForm`, and `not_disjoint_convexHull_range_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_05376

open scoped Papers.arxiv_2312_05376 RealInnerProductSpace Matrix

/-! ### Section 4.3: Interval-arithmetic certification of the main existence theorem -/

section IntervalCertification

variable {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V) (d : ℕ)

/-- Section 4.3: verified lower and upper bounds on
$\sigma_{\min}(Dl^2(\alpha))$, $\rho = \|l^2_* - l^2(\alpha)\|$, $\sqrt{|E(K)|}$,
$\sqrt{|V|}$, and $\mathrm{CD}_\alpha(K)$ certify all four conditions of
`exists_nonSelfIntersecting_realization`. -/
theorem exists_nonSelfIntersecting_realization_of_interval_bounds
    (α : VertexConfig V d) (lSqStar : EdgeSpace K) (hnsi : NonSelfIntersecting K α)
    {σ_lb ρ_ub e_lb e_ub v_ub cd_lb : ℝ}
    (hdim : Fintype.card (K.RealizationCell 1) ≤ d * Fintype.card V)
    (hσ_lb_pos : 0 < σ_lb)
    (hσ_lb : σ_lb ≤ minSingularValue (edgeSqLengthDeriv K d α).toLinearMap)
    (hρ_ub : ‖lSqStar - edgeSqLengthMap K d α‖ ≤ ρ_ub)
    (he_lb_pos : 0 < e_lb)
    (he_lb : e_lb ≤ Real.sqrt (Fintype.card (K.RealizationCell 1)))
    (he_ub : Real.sqrt (Fintype.card (K.RealizationCell 1)) ≤ e_ub)
    (hv_ub_pos : 0 < v_ub)
    (hv_ub : Real.sqrt (Fintype.card V) ≤ v_ub)
    (hcd_lb : cd_lb ≤ collisionDistance K α)
    (hcert3 : ρ_ub < σ_lb ^ 2 / (16 * e_ub))
    (hcert4 : (σ_lb - Real.sqrt (σ_lb ^ 2 - 16 * ρ_ub * e_ub)) / (8 * e_lb) < cd_lb / v_ub) :
    ∃ αStar : VertexConfig V d,
      edgeSqLengthMap K d αStar = lSqStar ∧ NonSelfIntersecting K αStar := by
  set σ := minSingularValue (edgeSqLengthDeriv K d α).toLinearMap
  set ρ := ‖lSqStar - edgeSqLengthMap K d α‖
  set sqE := Real.sqrt (Fintype.card (K.RealizationCell 1))
  set sqV := Real.sqrt (Fintype.card V)
  have hσ_pos : 0 < σ := lt_of_lt_of_le hσ_lb_pos hσ_lb
  have hsqE_pos : 0 < sqE := lt_of_lt_of_le he_lb_pos he_lb
  have he_ub_pos : 0 < e_ub := lt_of_lt_of_le hsqE_pos he_ub
  have hρ_nonneg : 0 ≤ ρ := norm_nonneg _
  have hρ_ub_nonneg : 0 ≤ ρ_ub := hρ_nonneg.trans hρ_ub
  have hρ_lt : ρ < σ ^ 2 / (16 * sqE) := by
    have h1 : ρ_ub * (16 * e_ub) < σ_lb ^ 2 := (lt_div_iff₀ (by positivity)).mp hcert3
    have h2 : σ_lb ^ 2 ≤ σ ^ 2 := by nlinarith
    have h3 : ρ * (16 * sqE) ≤ ρ_ub * (16 * e_ub) := by nlinarith
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hdisc_cert : 0 ≤ σ_lb ^ 2 - 16 * ρ_ub * e_ub := by
    have h1 : ρ_ub * (16 * e_ub) < σ_lb ^ 2 := (lt_div_iff₀ (by positivity)).mp hcert3
    linarith
  have hdisc_actual : 0 ≤ σ ^ 2 - 16 * ρ * sqE := by
    have h1 : ρ * (16 * sqE) < σ ^ 2 := (lt_div_iff₀ (by positivity)).mp hρ_lt
    linarith
  set s_cert := Real.sqrt (σ_lb ^ 2 - 16 * ρ_ub * e_ub)
  set s_act := Real.sqrt (σ ^ 2 - 16 * ρ * sqE)
  have hs_cert_sq : s_cert ^ 2 = σ_lb ^ 2 - 16 * ρ_ub * e_ub := Real.sq_sqrt hdisc_cert
  have hs_act_sq : s_act ^ 2 = σ ^ 2 - 16 * ρ * sqE := Real.sq_sqrt hdisc_actual
  have hs_cert_le_σ_lb : s_cert ≤ σ_lb :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hσ_lb_pos.le)
  have hs_act_le_σ : s_act ≤ σ :=
    (Real.sqrt_le_sqrt (by nlinarith)).trans_eq (Real.sqrt_sq hσ_pos.le)
  have hnum_le : σ - s_act ≤ σ_lb - s_cert := by
    have hprod_act : (σ - s_act) * (σ + s_act) = 16 * ρ * sqE := by linarith
    have hprod_cert : (σ_lb - s_cert) * (σ_lb + s_cert) = 16 * ρ_ub * e_ub := by linarith
    have hrhs_le : 16 * ρ * sqE ≤ 16 * ρ_ub * e_ub := by nlinarith
    have hsum_le : σ_lb + s_cert ≤ σ + s_act := by
      have hs_le : s_cert ≤ s_act := Real.sqrt_le_sqrt (by nlinarith)
      linarith
    have hsum_pos : 0 < σ_lb + s_cert := by
      linarith [Real.sqrt_nonneg (σ_lb ^ 2 - 16 * ρ_ub * e_ub)]
    nlinarith [sub_nonneg.mpr hs_act_le_σ, sub_nonneg.mpr hs_cert_le_σ_lb]
  have hlhs_le : (σ - s_act) / (8 * sqE) ≤ (σ_lb - s_cert) / (8 * e_lb) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum_nonneg : 0 ≤ σ - s_act := sub_nonneg.mpr hs_act_le_σ
    nlinarith
  have hsqV_pos : 0 < sqV := by
    by_contra hle
    have h0 : sqV = 0 := le_antisymm (not_lt.mp hle) (Real.sqrt_nonneg _)
    have hcard0 : Fintype.card V = 0 := by
      by_contra hne0
      have hpos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne0)
      have := Real.sqrt_pos.mpr hpos
      linarith
    have hE0 : Fintype.card (K.RealizationCell 1) = 0 := by
      rw [hcard0, mul_zero, nonpos_iff_eq_zero] at hdim
      exact hdim
    have hsqE0 : sqE = 0 := by simp [sqE, hE0]
    linarith
  have hrhs_ge : cd_lb / v_ub ≤ (1 / sqV) * collisionDistance K α := by
    rw [one_div, inv_mul_eq_div, div_le_div_iff₀ hv_ub_pos hsqV_pos]
    have hcd_nonneg : 0 ≤ collisionDistance K α := collisionDistance_nonneg K α
    nlinarith
  exact exists_nonSelfIntersecting_realization K d α lSqStar hnsi hdim hσ_pos hρ_lt
    (lt_of_le_of_lt hlhs_le (lt_of_lt_of_le hcert4 hrhs_ge))

end IntervalCertification

/-! ### Appendix B: Rational/real bounds on square roots -/

section SqrtBounds

/-- If $0 \le u$ and $l^2 \le x \le u^2$, then $\sqrt{x} \in [l, u]$. -/
theorem sqrt_mem_Icc_of_sq_bounds {l u x : ℝ} (hu0 : 0 ≤ u)
    (hl : l ^ 2 ≤ x) (hu : x ≤ u ^ 2) :
    Real.sqrt x ∈ Set.Icc l u :=
  ⟨Real.le_sqrt_of_sq_le hl, Real.sqrt_le_iff.mpr ⟨hu0, hu⟩⟩

/-- Rational-endpoint specialization of `sqrt_mem_Icc_of_sq_bounds`. -/
theorem sqrt_mem_Icc_of_rat_sq_bounds {l u : ℚ} {x : ℝ} (hu0 : 0 ≤ u)
    (hl : ((l : ℝ)) ^ 2 ≤ x) (hu : x ≤ ((u : ℝ)) ^ 2) :
    Real.sqrt x ∈ Set.Icc (l : ℝ) (u : ℝ) :=
  sqrt_mem_Icc_of_sq_bounds (Rat.cast_nonneg.mpr hu0) hl hu

/-- Interval extension of square-root bounds: if $0 \le u$, $l^2 \le x_l$, and $x_u \le u^2$, then
$\sqrt{x} \in [l, u]$ for every $x \in [x_l, x_u]$. -/
theorem sqrt_mem_Icc_of_interval_sq_bounds {xₗ xᵤ l u x : ℝ}
    (hu0 : 0 ≤ u) (hl : l ^ 2 ≤ xₗ) (hu : xᵤ ≤ u ^ 2)
    (hx : x ∈ Set.Icc xₗ xᵤ) :
    Real.sqrt x ∈ Set.Icc l u :=
  sqrt_mem_Icc_of_sq_bounds hu0 (hl.trans hx.1) (hx.2.trans hu)

end SqrtBounds

/-! ### Appendix A: Singular-value bounds via Gram matrix positive definiteness -/

section SingularValueGramBounds

variable {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private lemma norm_toEuclideanLin_sq_eq_dotProduct (A : Matrix m n ℝ)
    (x : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin A x‖ ^ 2 = x.ofLp ⬝ᵥ ((Aᵀ * A) *ᵥ x.ofLp) := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Matrix.transpose_apply,
    Matrix.mul_apply, dotProduct, sq]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma dotProduct_transpose_mul_self_sub_smul (A : Matrix m n ℝ) (c : ℝ)
    (x : EuclideanSpace ℝ n) :
    x.ofLp ⬝ᵥ ((Aᵀ * A - c • (1 : Matrix n n ℝ)) *ᵥ x.ofLp) =
      ‖Matrix.toEuclideanLin A x‖ ^ 2 - c * ‖x‖ ^ 2 := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, norm_toEuclideanLin_sq_eq_dotProduct]
  congr 1
  rw [EuclideanSpace.real_norm_sq_eq, dotProduct]
  simp [sq]

private lemma card_le_of_posDef_transpose_mul_self_sub (A : Matrix m n ℝ) {c : ℝ} (hc0 : 0 ≤ c)
    (hpd : (Aᵀ * A - c • (1 : Matrix n n ℝ)).PosDef) :
    Fintype.card n ≤ Fintype.card m := by
  by_contra hlt
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ m) < Module.finrank ℝ (EuclideanSpace ℝ n) := by
    simpa only [finrank_euclideanSpace] using Nat.lt_of_not_le hlt
  have hker_ne : LinearMap.ker (Matrix.toEuclideanLin A) ≠ ⊥ := by
    intro hbot
    have hinj := LinearMap.ker_eq_bot.mp hbot
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    omega
  obtain ⟨x, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
  rw [LinearMap.mem_ker] at hxker
  have hx0' : x.ofLp ≠ 0 := fun h ↦ hx0 (WithLp.ofLp_injective 2 h)
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hx0'
  rw [star_trivial, dotProduct_transpose_mul_self_sub_smul, hxker, norm_zero] at hpos
  have hnonneg : 0 ≤ c * ‖x‖ ^ 2 := by positivity
  linarith

/-- Lower bound on the smallest singular value (Appendix A): when $n$ is
nonempty, $\sigma_{lb} \ge 0$, and $A^T A - \sigma_{lb}^2 I$ is positive definite, we have
$\sigma_{lb} < \sigma_{\min}(A)$. -/
theorem minSingularValue_gt_of_posDef_transpose_mul_self_sub [Nonempty n]
    (A : Matrix m n ℝ) {σ_lb : ℝ} (hσ0 : 0 ≤ σ_lb)
    (hpd : (Aᵀ * A - σ_lb ^ 2 • (1 : Matrix n n ℝ)).PosDef) :
    σ_lb < minSingularValue (Matrix.toEuclideanLin A) := by
  have hcard : Fintype.card n ≤ Fintype.card m :=
    card_le_of_posDef_transpose_mul_self_sub A (sq_nonneg σ_lb) hpd
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ n) ≤ Module.finrank ℝ (EuclideanSpace ℝ m) := by
    simpa only [finrank_euclideanSpace] using hcard
  have hnpos : 0 < Fintype.card n := Fintype.card_pos
  set T := Matrix.toEuclideanLin A
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ n)) :=
    ⟨Fintype.card n - 1, by simp [finrank_euclideanSpace]; omega⟩
  let v : EuclideanSpace ℝ n := T.rightSingularBasis idx
  have hv_norm : ‖v‖ = 1 := T.rightSingularBasis.orthonormal.1 idx
  have hv_ne : v.ofLp ≠ 0 := by
    intro h
    have hv0 : v = 0 := WithLp.ofLp_injective 2 h
    rw [hv0, norm_zero] at hv_norm
    exact zero_ne_one hv_norm
  have hnorm_v : ‖T v‖ = minSingularValue T := by
    dsimp only [v]
    rw [LinearMap.norm_apply_rightSingularBasis, minSingularValue_eq_of_le_finrank T hdim]
    congr 1
    dsimp only [idx]
    simp [finrank_euclideanSpace]
  have hpos := (Matrix.posDef_iff_dotProduct_mulVec.mp hpd).2 hv_ne
  rw [star_trivial, dotProduct_transpose_mul_self_sub_smul, hv_norm, one_pow, mul_one,
    hnorm_v] at hpos
  have hnonneg : 0 ≤ minSingularValue T := minSingularValue_nonneg T
  nlinarith

/-- Upper bound on the smallest singular value (Appendix A): when
$|n| \le |m|$, $\sigma_{ub} \ge 0$, and $A^T A - \sigma_{ub}^2 I$ is not positive definite, we
have $\sigma_{\min}(A) \le \sigma_{ub}$. -/
theorem minSingularValue_le_of_not_posDef_transpose_mul_self_sub
    (A : Matrix m n ℝ) (hcard : Fintype.card n ≤ Fintype.card m)
    {σ_ub : ℝ} (hσ0 : 0 ≤ σ_ub)
    (hnpd : ¬ (Aᵀ * A - σ_ub ^ 2 • (1 : Matrix n n ℝ)).PosDef) :
    minSingularValue (Matrix.toEuclideanLin A) ≤ σ_ub := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ n) ≤ Module.finrank ℝ (EuclideanSpace ℝ m) := by
    simpa only [finrank_euclideanSpace] using hcard
  have hherm : (Aᵀ * A - σ_ub ^ 2 • (1 : Matrix n n ℝ)).IsHermitian := by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [Matrix.posDef_iff_dotProduct_mulVec] at hnpd
  push Not at hnpd
  obtain ⟨x₀, hx₀, hle0⟩ := hnpd hherm
  rw [star_trivial] at hle0
  let x : EuclideanSpace ℝ n := WithLp.toLp 2 x₀
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr (fun h ↦ hx₀ (congrArg WithLp.ofLp h))
  rw [dotProduct_transpose_mul_self_sub_smul] at hle0
  set T := Matrix.toEuclideanLin A
  change ‖T x‖ ^ 2 - σ_ub ^ 2 * ‖x‖ ^ 2 ≤ 0 at hle0
  have hsing_le : minSingularValue T * ‖x‖ ≤ ‖T x‖ := by
    rw [minSingularValue_eq_of_le_finrank T hdim, finrank_euclideanSpace]
    refine T.singularValues_mul_norm_le_norm_apply ?_
    rw [OrthonormalBasis.mem_spanIndices_iff]
    intro i hi
    exfalso
    have hi_lt := i.2
    have hfin_n : Module.finrank ℝ (EuclideanSpace ℝ n) = Fintype.card n := finrank_euclideanSpace
    simp only [Set.mem_ofPred_eq, not_le] at hi
    omega
  have hnonneg : 0 ≤ minSingularValue T := minSingularValue_nonneg T
  by_contra hgt
  push Not at hgt
  have hsq1 : (minSingularValue T * ‖x‖) ^ 2 ≤ ‖T x‖ ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (mul_nonneg hnonneg hx_pos.le), abs_of_nonneg (norm_nonneg _)]
      exact hsing_le)
  have hsq2 : σ_ub ^ 2 * ‖x‖ ^ 2 < (minSingularValue T * ‖x‖) ^ 2 := by
    have hmul : σ_ub * ‖x‖ < minSingularValue T * ‖x‖ := mul_lt_mul_of_pos_right hgt hx_pos
    nlinarith [mul_nonneg hσ0 hx_pos.le]
  linarith

/-- Dual lower bound via $B = A A^T$ (Appendix A): when $m$ is nonempty,
$\sigma_{lb} \ge 0$, and $A A^T - \sigma_{lb}^2 I$ is positive definite, we have
$\sigma_{lb} < \sigma_{\min}(A)$. -/
theorem minSingularValue_gt_of_posDef_self_mul_transpose_sub [DecidableEq m] [Nonempty m]
    (A : Matrix m n ℝ) {σ_lb : ℝ} (hσ0 : 0 ≤ σ_lb)
    (hpd : (A * Aᵀ - σ_lb ^ 2 • (1 : Matrix m m ℝ)).PosDef) :
    σ_lb < minSingularValue (Matrix.toEuclideanLin A) := by
  have hpd' : ((Aᵀ)ᵀ * Aᵀ - σ_lb ^ 2 • (1 : Matrix m m ℝ)).PosDef := by
    simpa [Matrix.transpose_transpose] using hpd
  have hgt := minSingularValue_gt_of_posDef_transpose_mul_self_sub Aᵀ hσ0 hpd'
  have hadj : minSingularValue (Matrix.toEuclideanLin Aᵀ) =
      minSingularValue (Matrix.toEuclideanLin A) := by
    have hlin : Matrix.toEuclideanLin Aᵀ = (Matrix.toEuclideanLin A).adjoint := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
    rw [minSingularValue_def, minSingularValue_def, hlin, LinearMap.singularValues_adjoint,
      Nat.min_comm]
  rwa [hadj] at hgt

/-- Dual upper bound via $B = A A^T$ (Appendix A): when $|m| \le |n|$,
$\sigma_{ub} \ge 0$, and $A A^T - \sigma_{ub}^2 I$ is not positive definite, we have
$\sigma_{\min}(A) \le \sigma_{ub}$. -/
theorem minSingularValue_le_of_not_posDef_self_mul_transpose_sub [DecidableEq m]
    (A : Matrix m n ℝ) (hcard : Fintype.card m ≤ Fintype.card n)
    {σ_ub : ℝ} (hσ0 : 0 ≤ σ_ub)
    (hnpd : ¬ (A * Aᵀ - σ_ub ^ 2 • (1 : Matrix m m ℝ)).PosDef) :
    minSingularValue (Matrix.toEuclideanLin A) ≤ σ_ub := by
  have hnpd' : ¬ ((Aᵀ)ᵀ * Aᵀ - σ_ub ^ 2 • (1 : Matrix m m ℝ)).PosDef := by
    simpa [Matrix.transpose_transpose] using hnpd
  have hle := minSingularValue_le_of_not_posDef_transpose_mul_self_sub Aᵀ hcard hσ0 hnpd'
  have hadj : minSingularValue (Matrix.toEuclideanLin Aᵀ) =
      minSingularValue (Matrix.toEuclideanLin A) := by
    have hlin : Matrix.toEuclideanLin Aᵀ = (Matrix.toEuclideanLin A).adjoint := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
    rw [minSingularValue_def, minSingularValue_def, hlin, LinearMap.singularValues_adjoint,
      Nat.min_comm]
  rwa [hadj] at hle

end SingularValueGramBounds

/-! ### Appendix C: Squared distance between convex polytopes as a convex QP -/

section ConvexPolytopeQP

variable {m n : Type*} {d : ℕ}

/-- The signed vertex family $(x_1, \dots, x_m, -y_1, \dots, -y_n)$ in $\mathbb{R}^d$. -/
def signedPolytopeVertices (x : m → EuclideanSpace ℝ (Fin d))
    (y : n → EuclideanSpace ℝ (Fin d)) : m ⊕ n → EuclideanSpace ℝ (Fin d) :=
  Sum.elim x (fun j ↦ -y j)

/-- The block Gram matrix
$\begin{pmatrix} X^T X & -X^T Y \\ -Y^T X & Y^T Y \end{pmatrix}$
of two vertex families $x_1, \dots, x_m$ and $y_1, \dots, y_n$ in $\mathbb{R}^d$. -/
noncomputable def simplexPairGramMatrix (x : m → EuclideanSpace ℝ (Fin d))
    (y : n → EuclideanSpace ℝ (Fin d)) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  Matrix.gram ℝ (signedPolytopeVertices x y)

@[simp]
theorem simplexPairGramMatrix_inl_inl (x : m → EuclideanSpace ℝ (Fin d))
    (y : n → EuclideanSpace ℝ (Fin d)) (i₁ i₂ : m) :
    simplexPairGramMatrix x y (Sum.inl i₁) (Sum.inl i₂) = ⟪x i₁, x i₂⟫ := by
  simp [simplexPairGramMatrix, signedPolytopeVertices, Matrix.gram_apply]

@[simp]
theorem simplexPairGramMatrix_inl_inr (x : m → EuclideanSpace ℝ (Fin d))
    (y : n → EuclideanSpace ℝ (Fin d)) (i : m) (j : n) :
    simplexPairGramMatrix x y (Sum.inl i) (Sum.inr j) = -⟪x i, y j⟫ := by
  simp [simplexPairGramMatrix, signedPolytopeVertices, Matrix.gram_apply, inner_neg_right]

@[simp]
theorem simplexPairGramMatrix_inr_inl (x : m → EuclideanSpace ℝ (Fin d))
    (y : n → EuclideanSpace ℝ (Fin d)) (j : n) (i : m) :
    simplexPairGramMatrix x y (Sum.inr j) (Sum.inl i) = -⟪y j, x i⟫ := by
  simp [simplexPairGramMatrix, signedPolytopeVertices, Matrix.gram_apply, inner_neg_left]

@[simp]
theorem simplexPairGramMatrix_inr_inr (x : m → EuclideanSpace ℝ (Fin d))
    (y : n → EuclideanSpace ℝ (Fin d)) (j₁ j₂ : n) :
    simplexPairGramMatrix x y (Sum.inr j₁) (Sum.inr j₂) = ⟪y j₁, y j₂⟫ := by
  simp [simplexPairGramMatrix, signedPolytopeVertices, Matrix.gram_apply,
    inner_neg_left, inner_neg_right]

/-- The block Gram matrix of Appendix C is positive semidefinite. -/
theorem simplexPairGramMatrix_posSemidef [Finite m] [Finite n]
    (x : m → EuclideanSpace ℝ (Fin d))
    (y : n → EuclideanSpace ℝ (Fin d)) :
    (simplexPairGramMatrix x y).PosSemidef :=
  Matrix.posSemidef_gram ℝ (signedPolytopeVertices x y)

/-- Quadratic form identity (Appendix C, lines 614–633): for any weight vectors
$\alpha : m \to \mathbb{R}$ and $\beta : n \to \mathbb{R}$,
$\|\sum_i \alpha_i x_i - \sum_j \beta_j y_j\|^2 =
(\alpha^T, \beta^T) \begin{pmatrix} X^T X & -X^T Y \\ -Y^T X & Y^T Y \end{pmatrix}
\begin{pmatrix} \alpha \\ \beta \end{pmatrix}$. -/
theorem norm_sub_convexCombination_sq_eq_quadForm [Fintype m] [Fintype n]
    (x : m → EuclideanSpace ℝ (Fin d)) (y : n → EuclideanSpace ℝ (Fin d))
    (α : m → ℝ) (β : n → ℝ) :
    ‖(∑ i : m, α i • x i) - (∑ j : n, β j • y j)‖ ^ 2 =
      (Sum.elim α β) ⬝ᵥ ((simplexPairGramMatrix x y) *ᵥ (Sum.elim α β)) := by
  have hvec : (∑ i : m, α i • x i) - (∑ j : n, β j • y j) =
      ∑ k : m ⊕ n, Sum.elim α β k • signedPolytopeVertices x y k := by
    rw [Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    simp [signedPolytopeVertices, smul_neg]
  rw [hvec, ← real_inner_self_eq_norm_sq, sum_inner]
  simp_rw [inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [dotProduct]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
  simp only [simplexPairGramMatrix, Matrix.gram_apply]
  ring

/-- Linear-feasibility characterization of polytope intersection (Appendix C, lines 666–671):
$\mathrm{conv}\{x_i\} \cap \mathrm{conv}\{y_j\} \ne \emptyset$ if and only if there exist
$\alpha_i, \beta_j \ge 0$ with $\sum_i \alpha_i = \sum_j \beta_j = 1$ and
$\sum_i \alpha_i x_i = \sum_j \beta_j y_j$. -/
theorem not_disjoint_convexHull_range_iff [Fintype m] [Fintype n]
    (x : m → EuclideanSpace ℝ (Fin d)) (y : n → EuclideanSpace ℝ (Fin d)) :
    ¬ Disjoint (convexHull ℝ (Set.range x)) (convexHull ℝ (Set.range y)) ↔
      ∃ (α : m → ℝ) (β : n → ℝ),
        (∀ i, 0 ≤ α i) ∧ (∀ j, 0 ≤ β j) ∧
        ∑ i, α i = 1 ∧ ∑ j, β j = 1 ∧
        ∑ i, α i • x i = ∑ j, β j • y j := by
  classical
  rw [Set.not_disjoint_iff]
  constructor
  · rintro ⟨z, hzx, hzy⟩
    have hzx' : z ∈ convexHull ℝ ((Finset.univ.image x : Finset _) : Set _) := by
      simpa [Finset.coe_image] using hzx
    have hzy' : z ∈ convexHull ℝ ((Finset.univ.image y : Finset _) : Set _) := by
      simpa [Finset.coe_image] using hzy
    obtain ⟨wx, hwx0, hwx1, hwxx⟩ := Finset.mem_convexHull'.mp hzx'
    obtain ⟨wy, hwy0, hwy1, hwyy⟩ := Finset.mem_convexHull'.mp hzy'
    let fibX (i : m) : Finset m := Finset.univ.filter fun i' ↦ x i' = x i
    let fibY (j : n) : Finset n := Finset.univ.filter fun j' ↦ y j' = y j
    let α : m → ℝ := fun i ↦ wx (x i) / (fibX i).card
    let β : n → ℝ := fun j ↦ wy (y j) / (fibY j).card
    have hcardX {i : m} : (0 : ℝ) < (fibX i).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩)
    have hcardY {j : n} : (0 : ℝ) < (fibY j).card :=
      Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩)
    have hfibX (p : EuclideanSpace ℝ (Fin d)) (hp : p ∈ Finset.univ.image x) :
        ∑ i : m with x i = p, α i = wx p := by
      obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp hp
      have hconst : ∀ i ∈ fibX i₀, α i = wx (x i₀) / (fibX i₀).card := by
        intro i hi
        have heq : x i = x i₀ := (Finset.mem_filter.mp hi).2
        simp [α, fibX, heq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ hcardX.ne']
    have hfibY (p : EuclideanSpace ℝ (Fin d)) (hp : p ∈ Finset.univ.image y) :
        ∑ j : n with y j = p, β j = wy p := by
      obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hp
      have hconst : ∀ j ∈ fibY j₀, β j = wy (y j₀) / (fibY j₀).card := by
        intro j hj
        have heq : y j = y j₀ := (Finset.mem_filter.mp hj).2
        simp [β, fibY, heq]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
        mul_div_cancel₀ _ hcardY.ne']
    refine ⟨α, β,
      fun i ↦ div_nonneg (hwx0 (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))) hcardX.le,
      fun j ↦ div_nonneg (hwy0 (y j) (Finset.mem_image_of_mem y (Finset.mem_univ j))) hcardY.le,
      ?_, ?_, ?_⟩
    · rw [← Finset.sum_fiberwise_of_maps_to (g := x) (t := Finset.univ.image x)
        (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))]
      rw [Finset.sum_congr rfl hfibX, hwx1]
    · rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := Finset.univ.image y)
        (fun j _ ↦ Finset.mem_image_of_mem y (Finset.mem_univ j))]
      rw [Finset.sum_congr rfl hfibY, hwy1]
    · have hsumX : ∑ i : m, α i • x i = z := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := x) (t := Finset.univ.image x)
          (fun i _ ↦ Finset.mem_image_of_mem x (Finset.mem_univ i))]
        have hfibX_vec (p : EuclideanSpace ℝ (Fin d)) (hp : p ∈ Finset.univ.image x) :
            ∑ i : m with x i = p, α i • x i = wx p • p := by
          have h1 : ∑ i : m with x i = p, α i • x i = ∑ i : m with x i = p, α i • p :=
            Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]
          rw [h1, ← Finset.sum_smul, hfibX p hp]
        rw [Finset.sum_congr rfl hfibX_vec, hwxx]
      have hsumY : ∑ j : n, β j • y j = z := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := y) (t := Finset.univ.image y)
          (fun j _ ↦ Finset.mem_image_of_mem y (Finset.mem_univ j))]
        have hfibY_vec (p : EuclideanSpace ℝ (Fin d)) (hp : p ∈ Finset.univ.image y) :
            ∑ j : n with y j = p, β j • y j = wy p • p := by
          have h1 : ∑ j : n with y j = p, β j • y j = ∑ j : n with y j = p, β j • p :=
            Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
          rw [h1, ← Finset.sum_smul, hfibY p hp]
        rw [Finset.sum_congr rfl hfibY_vec, hwyy]
      rw [hsumX, hsumY]
  · rintro ⟨α, β, hα0, hβ0, hα1, hβ1, heq⟩
    refine ⟨∑ i, α i • x i,
      mem_convexHull_of_exists_fintype α x hα0 hα1 (fun i ↦ Set.mem_range_self i) rfl, ?_⟩
    rw [heq]
    exact mem_convexHull_of_exists_fintype β y hβ0 hβ1 (fun j ↦ Set.mem_range_self j) rfl

end ConvexPolytopeQP

end Papers.arxiv_2312_05376
