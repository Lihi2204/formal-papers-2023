module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sorin G. Gal, Constantin P. Niculescu,
   "Quantitative estimates of convergence in nonlinear operator extensions of Korovkin's
   theorems", arXiv:2302.04779 (v1), https://arxiv.org/abs/2302.04779, DOI:
   https://doi.org/10.1007/s40574-023-00397-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04779.MainResults
public import Papers.arxiv_2302_04779.NonConvexCounterexample

/-!
# Non-Convexity Counterexample for the Quantitative Nonlinear Korovkin Estimate

This module constructs an explicit sequence of unital positive linear (hence weakly nonlinear and
monotone) operators $T_n : C(K, \mathbb{R}) \to C([0, 1], \mathbb{R})$ and a unital positive linear
limit operator $A : C(K, \mathbb{R}) \to C([0, 1], \mathbb{R})$ on the U-shaped domain
$K = \mathrm{uShapeSet} \subset \mathbb{R}_+^2$ demonstrating that the quantitative
Shisha–Mond–Korovkin inequality requires convexity of $K \subseteq \mathbb{R}_+^N$, even when $K$ is
nonempty, compact, path-connected, and contained in the nonnegative Euclidean orthant, $X = [0, 1]$
is nonempty, compact, Hausdorff, and connected, and $\|T_n(g) - A(g)\| \to 0$ uniformly for every
$g \in C(K, \mathbb{R})$.

Specifically, for $g \in C(\mathrm{uShapeSet}, \mathbb{R})$, define the constant-valued operators
\[
  A(g)(x) = g(0, 0), \qquad
  T_n(g)(x) = \Bigl(1 - \frac{1}{n + 2}\Bigr) g(0, 0) + \frac{1}{n + 2} g(0, 2).
\]
Both $A$ and every $T_n$ are unital, monotone, and weakly nonlinear, $A$ satisfies the algebraic
Korovkin condition $A(1) A(\mathrm{pr}_1^2 + \mathrm{pr}_2^2) = A(-\mathrm{pr}_1)^2 +
A(-\mathrm{pr}_2)^2$, and $\|T_n(g) - A(g)\| = \frac{|g(0, 2) - g(0, 0)|}{n + 2} \to 0$ as
$n \to \infty$ (illustrating that qualitative convergence holds without convexity). However, at
$n = 2$ and $f(y_0, y_1) = (10 - y_0) y_1$ (`Papers.arxiv_2302_04779.uShapePoly`), one has
$M = 1$, $\mu_2 = 1$, $\omega(f, \mu_2) = \omega(f, 1) = 2$, and $\|T_2(f) - A(f)\| = 5$, whereas
the quantitative right-hand side equals $4$.

## Main declarations

- **Counterexample operator family on `Papers.arxiv_2302_04779.uShapeSet` into `C(I, ℝ)`**:
  - `Papers.arxiv_2302_04779.uShapeLimitOp`, `Papers.arxiv_2302_04779.uShapeSeqOp`: the
    point-evaluation and convex-combination constant operators
    $A, T_n : C(\mathrm{uShapeSet}, \mathbb{R}) \to C(I, \mathbb{R})$.
- **Verification of standing and local operator hypotheses**:
  - `Papers.arxiv_2302_04779.isWeaklyNonlinear_uShapeLimitOp`,
    `Papers.arxiv_2302_04779.monotone_uShapeLimitOp`,
    `Papers.arxiv_2302_04779.uShapeLimitOp_one`,
    `Papers.arxiv_2302_04779.uShapeLimitOp_one_pos`,
    `Papers.arxiv_2302_04779.uShapeLimitOp_korovkin_sq`.
  - `Papers.arxiv_2302_04779.isWeaklyNonlinear_uShapeSeqOp`,
    `Papers.arxiv_2302_04779.monotone_uShapeSeqOp`,
    `Papers.arxiv_2302_04779.uShapeSeqOp_one`,
    `Papers.arxiv_2302_04779.tendsto_uShapeSeqOp`.
- **Exact evaluations at $n = 2$ and refutation of the quantitative bound without convexity**:
  - `Papers.arxiv_2302_04779.korovkinConst_uShapeLimitOp`,
    `Papers.arxiv_2302_04779.korovkinQuadExpr_uShapeSeqOp_two`,
    `Papers.arxiv_2302_04779.korovkinModulusScale_uShapeSeqOp_two`,
    `Papers.arxiv_2302_04779.norm_uShapeSeqOp_two_sub_uShapePoly`.
  - `Papers.arxiv_2302_04779.uShapePoly_counterexample_theorem2`,
    `Papers.arxiv_2302_04779.uShapePoly_counterexample_theorem2_unital`,
    `Papers.arxiv_2302_04779.not_forall_compact_theorem2`.

## Source correspondence

Sorin G. Gal and Constantin P. Niculescu, *Quantitative estimates of convergence in nonlinear
operator extensions of Korovkin's theorems* (`arXiv:2302.04779v1`):
- Section 1, Theorem 1 (qualitative uniform convergence on non-convex
  `Papers.arxiv_2302_04779.uShapeSet`): `Papers.arxiv_2302_04779.uShapeLimitOp_korovkin_sq`,
  `Papers.arxiv_2302_04779.tendsto_uShapeSeqOp`.
- Section 3, Theorem 2 and Eq. (3.1) (convexity requirement for the quantitative
  estimate): `Papers.arxiv_2302_04779.uShapePoly_counterexample_theorem2`,
  `Papers.arxiv_2302_04779.uShapePoly_counterexample_theorem2_unital`,
  `Papers.arxiv_2302_04779.not_forall_compact_theorem2`.

## Formalization Notes

In `arXiv:2302.04779v1`, Section 3, Theorem 2 (Eq. (3.1) and its unital specialization on
lines 354–357) states the quantitative estimate for an arbitrary compact subset $K$ of the
Euclidean orthant $\mathbb{R}_+^N$ via Lemma 2. There is a statement discrepancy when $K$ is
not convex: on the nonempty, compact, path-connected orthant subset
`Papers.arxiv_2302_04779.uShapeSet` $\subset \mathbb{R}_+^2$ and $X = [0, 1]$, the unital weakly
nonlinear monotone operators `Papers.arxiv_2302_04779.uShapeSeqOp` and
`Papers.arxiv_2302_04779.uShapeLimitOp` satisfy every hypothesis of both Theorem 1 and
Theorem 2 (including uniform convergence $T_n(g) \to A(g)$ for all $g$), yet at $n = 2$ and
`Papers.arxiv_2302_04779.uShapePoly` the left-hand side of Eq. (3.1) is $5$ while the
right-hand side is $4$ (`Papers.arxiv_2302_04779.uShapePoly_counterexample_theorem2`,
`Papers.arxiv_2302_04779.not_forall_compact_theorem2`). With `Convex ℝ K` added, the repaired
quantitative bound holds (`Papers.arxiv_2302_04779.norm_sub_le_korovkin_quantitative`,
`Papers.arxiv_2302_04779.norm_sub_le_two_mul_modulusOfContinuity`).
-/

public section

namespace Papers.arxiv_2302_04779

open Filter
open scoped Topology unitInterval Papers.arxiv_2302_04779

/-! ### 1. Point-evaluation and convex-combination operators on `uShapeSet` -/

/-- The constant-valued limit operator
$A : C(\mathrm{uShapeSet}, \mathbb{R}) \to C(I, \mathbb{R})$ evaluating each continuous function at
`Papers.arxiv_2302_04779.uShapeOrigin` $(0, 0)$. -/
noncomputable def uShapeLimitOp (g : C(uShapeSet, ℝ)) : C(I, ℝ) :=
  ContinuousMap.const I (g uShapeOrigin)

/-- Explicit definition of `Papers.arxiv_2302_04779.uShapeLimitOp` via `ContinuousMap.const`. -/
theorem uShapeLimitOp_def (g : C(uShapeSet, ℝ)) :
    uShapeLimitOp g = ContinuousMap.const I (g uShapeOrigin) := by
  unfold uShapeLimitOp
  rfl

@[simp, grind =]
theorem uShapeLimitOp_apply (g : C(uShapeSet, ℝ)) (x : I) :
    uShapeLimitOp g x = g uShapeOrigin := by
  unfold uShapeLimitOp
  rfl

/-- The sequence of constant-valued operators
$T_n : C(\mathrm{uShapeSet}, \mathbb{R}) \to C(I, \mathbb{R})$ given by the convex combination
$(1 - (n + 2)^{-1}) g(0, 0) + (n + 2)^{-1} g(0, 2)$. -/
noncomputable def uShapeSeqOp (n : ℕ) (g : C(uShapeSet, ℝ)) : C(I, ℝ) :=
  ContinuousMap.const I
    ((1 - ((n : ℝ) + 2)⁻¹) * g uShapeOrigin + ((n : ℝ) + 2)⁻¹ * g uShapeTopLeft)

/-- Explicit definition of `Papers.arxiv_2302_04779.uShapeSeqOp` via `ContinuousMap.const`. -/
theorem uShapeSeqOp_def (n : ℕ) (g : C(uShapeSet, ℝ)) :
    uShapeSeqOp n g =
      ContinuousMap.const I
        ((1 - ((n : ℝ) + 2)⁻¹) * g uShapeOrigin + ((n : ℝ) + 2)⁻¹ * g uShapeTopLeft) := by
  unfold uShapeSeqOp
  rfl

@[simp, grind =]
theorem uShapeSeqOp_apply (n : ℕ) (g : C(uShapeSet, ℝ)) (x : I) :
    uShapeSeqOp n g x =
      (1 - ((n : ℝ) + 2)⁻¹) * g uShapeOrigin + ((n : ℝ) + 2)⁻¹ * g uShapeTopLeft := by
  unfold uShapeSeqOp
  rfl

/-! ### 2. Verification of operator hypotheses and uniform convergence -/

private noncomputable def uShapeLimitLM : C(uShapeSet, ℝ) →ₗ[ℝ] C(I, ℝ) where
  toFun := uShapeLimitOp
  map_add' f g := by ext x; simp
  map_smul' α f := by ext x; simp

/-- `Papers.arxiv_2302_04779.uShapeLimitOp` is weakly nonlinear. -/
theorem isWeaklyNonlinear_uShapeLimitOp : IsWeaklyNonlinear uShapeLimitOp :=
  IsWeaklyNonlinear.of_linearMap uShapeLimitLM

/-- `Papers.arxiv_2302_04779.uShapeLimitOp` is monotone. -/
theorem monotone_uShapeLimitOp : Monotone uShapeLimitOp :=
  fun _ _ hfg ↦ ContinuousMap.le_def.mpr fun _ ↦ hfg uShapeOrigin

/-- `Papers.arxiv_2302_04779.uShapeLimitOp` preserves the constant function `1`. -/
@[simp, grind =]
theorem uShapeLimitOp_one : uShapeLimitOp 1 = 1 := by
  ext x
  simp

/-- Pointwise strict positivity of `Papers.arxiv_2302_04779.uShapeLimitOp 1` on $I$. -/
theorem uShapeLimitOp_one_pos (x : I) : 0 < uShapeLimitOp 1 x := by
  simp

/-- `Papers.arxiv_2302_04779.uShapeLimitOp` satisfies the algebraic Korovkin test identity
$A(1) A(\mathrm{pr}_1^2 + \mathrm{pr}_2^2) = \sum_{k=1}^2 A(-\mathrm{pr}_k)^2$. -/
theorem uShapeLimitOp_korovkin_sq :
    uShapeLimitOp 1 * uShapeLimitOp (sumCoordProjSq uShapeSet) =
      ∑ k : Fin 2, uShapeLimitOp (-coordProj uShapeSet k) ^ 2 := by
  ext x
  simp [Fin.sum_univ_two]

private noncomputable def uShapeSeqLM (n : ℕ) : C(uShapeSet, ℝ) →ₗ[ℝ] C(I, ℝ) where
  toFun := uShapeSeqOp n
  map_add' f g := by
    ext x
    simp only [uShapeSeqOp_apply, ContinuousMap.add_apply]
    ring
  map_smul' α f := by
    ext x
    simp only [uShapeSeqOp_apply, ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- For every $n \in \mathbb{N}$, `Papers.arxiv_2302_04779.uShapeSeqOp n` is weakly nonlinear. -/
theorem isWeaklyNonlinear_uShapeSeqOp (n : ℕ) : IsWeaklyNonlinear (uShapeSeqOp n) :=
  IsWeaklyNonlinear.of_linearMap (uShapeSeqLM n)

/-- For every $n \in \mathbb{N}$, `Papers.arxiv_2302_04779.uShapeSeqOp n` is monotone. -/
theorem monotone_uShapeSeqOp (n : ℕ) : Monotone (uShapeSeqOp n) := by
  intro f g hfg
  refine ContinuousMap.le_def.mpr fun x ↦ ?_
  simp only [uShapeSeqOp_apply]
  have hw_nonneg : (0 : ℝ) ≤ ((n : ℝ) + 2)⁻¹ := by positivity
  have hw_le_one : ((n : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h1w_nonneg : (0 : ℝ) ≤ 1 - ((n : ℝ) + 2)⁻¹ := sub_nonneg.mpr hw_le_one
  exact add_le_add (mul_le_mul_of_nonneg_left (hfg uShapeOrigin) h1w_nonneg)
    (mul_le_mul_of_nonneg_left (hfg uShapeTopLeft) hw_nonneg)

/-- For every $n \in \mathbb{N}$, `Papers.arxiv_2302_04779.uShapeSeqOp n` preserves the constant
function `1`. -/
@[simp, grind =]
theorem uShapeSeqOp_one (n : ℕ) : uShapeSeqOp n 1 = 1 := by
  ext x
  simp

private lemma norm_const_unitInterval (c : ℝ) : ‖ContinuousMap.const I c‖ = |c| := by
  refine le_antisymm ((ContinuousMap.norm_le _ (abs_nonneg c)).mpr fun _ ↦ ?_) ?_
  · simp
  · simpa using (ContinuousMap.const I c).norm_coe_le_norm (0 : I)

private lemma uShapeSeqOp_sub_uShapeLimitOp (n : ℕ) (g : C(uShapeSet, ℝ)) :
    uShapeSeqOp n g - uShapeLimitOp g =
      ContinuousMap.const I (((n : ℝ) + 2)⁻¹ * (g uShapeTopLeft - g uShapeOrigin)) := by
  ext x
  simp only [ContinuousMap.sub_apply, uShapeSeqOp_apply, uShapeLimitOp_apply,
    ContinuousMap.const_apply]
  ring

/-- For every $g \in C(\mathrm{uShapeSet}, \mathbb{R})$,
`Papers.arxiv_2302_04779.uShapeSeqOp n g` converges uniformly in supremum norm to
`Papers.arxiv_2302_04779.uShapeLimitOp g` as $n \to \infty$. -/
theorem tendsto_uShapeSeqOp (g : C(uShapeSet, ℝ)) :
    Filter.Tendsto (fun n ↦ ‖uShapeSeqOp n g - uShapeLimitOp g‖) Filter.atTop (𝓝 0) := by
  have hnorm : ∀ n : ℕ,
      ‖uShapeSeqOp n g - uShapeLimitOp g‖ =
        ((n : ℝ) + 2)⁻¹ * |g uShapeTopLeft - g uShapeOrigin| := fun n ↦ by
    have hw_nonneg : (0 : ℝ) ≤ ((n : ℝ) + 2)⁻¹ := by positivity
    rw [uShapeSeqOp_sub_uShapeLimitOp, norm_const_unitInterval, abs_mul, abs_of_nonneg hw_nonneg]
  simp_rw [hnorm]
  have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (2 : ℝ)
      tendsto_natCast_atTop_atTop)
  simpa only [zero_mul] using hinv.mul_const |g uShapeTopLeft - g uShapeOrigin|

/-! ### 3. Exact evaluations at $n = 2$ and refutation of the quantitative bound -/

/-- Positivity constant evaluation
`Papers.arxiv_2302_04779.korovkinConst Papers.arxiv_2302_04779.uShapeLimitOp = 1`. -/
theorem korovkinConst_uShapeLimitOp : korovkinConst uShapeLimitOp = 1 :=
  korovkinConst_of_map_one_eq_one uShapeLimitOp_one

/-- Quadratic test combination evaluation
`Papers.arxiv_2302_04779.korovkinQuadExpr (Papers.arxiv_2302_04779.uShapeSeqOp 2)
Papers.arxiv_2302_04779.uShapeLimitOp = 1`. -/
theorem korovkinQuadExpr_uShapeSeqOp_two :
    korovkinQuadExpr (uShapeSeqOp 2) uShapeLimitOp = 1 := by
  ext x
  rw [korovkinQuadExpr_apply, ContinuousMap.one_apply]
  have hsq_orig : sumCoordProjSq uShapeSet uShapeOrigin = 0 := by
    simp [Fin.sum_univ_two]
  have hsq_top : sumCoordProjSq uShapeSet uShapeTopLeft = 4 := by
    norm_num [sumCoordProjSq_apply, Fin.sum_univ_two]
  simp only [uShapeSeqOp_apply, uShapeLimitOp_apply, ContinuousMap.one_apply,
    ContinuousMap.neg_apply, coordProj_apply, hsq_orig, hsq_top, Fin.sum_univ_two,
    coe_uShapeOrigin]
  norm_num

/-- Quantitative modulus scale evaluation
`Papers.arxiv_2302_04779.korovkinModulusScale (Papers.arxiv_2302_04779.uShapeSeqOp 2)
Papers.arxiv_2302_04779.uShapeLimitOp = 1`. -/
theorem korovkinModulusScale_uShapeSeqOp_two :
    korovkinModulusScale (uShapeSeqOp 2) uShapeLimitOp = 1 := by
  rw [korovkinModulusScale_def, korovkinQuadExpr_uShapeSeqOp_two, norm_one, Real.one_rpow]

/-- Exact uniform approximation error
`‖Papers.arxiv_2302_04779.uShapeSeqOp 2 Papers.arxiv_2302_04779.uShapePoly -
Papers.arxiv_2302_04779.uShapeLimitOp Papers.arxiv_2302_04779.uShapePoly‖ = 5`. -/
theorem norm_uShapeSeqOp_two_sub_uShapePoly :
    ‖uShapeSeqOp 2 uShapePoly - uShapeLimitOp uShapePoly‖ = 5 := by
  rw [uShapeSeqOp_sub_uShapeLimitOp, norm_const_unitInterval, uShapePoly_topLeft,
    uShapePoly_origin]
  norm_num

/-- Concrete refutation of the unguarded quantitative Shisha–Mond–Korovkin inequality at $n = 2$
for `Papers.arxiv_2302_04779.uShapeSeqOp`, `Papers.arxiv_2302_04779.uShapeLimitOp`, and
`Papers.arxiv_2302_04779.uShapePoly` on the non-convex path-connected orthant domain
`Papers.arxiv_2302_04779.uShapeSet`: the left-hand side equals $5$ whereas the right-hand side
equals $4$. -/
theorem uShapePoly_counterexample_theorem2 :
    ¬ (‖uShapeSeqOp 2 uShapePoly - uShapeLimitOp uShapePoly‖ ≤
      korovkinConst uShapeLimitOp *
        (‖uShapeSeqOp 2 1 - uShapeLimitOp 1‖ * ‖uShapeLimitOp uShapePoly‖ +
          (‖uShapeSeqOp 2 1 * uShapeLimitOp 1‖ + 1) *
            Metric.modulusOfContinuity uShapePoly
              (korovkinModulusScale (uShapeSeqOp 2) uShapeLimitOp))) := by
  rw [norm_uShapeSeqOp_two_sub_uShapePoly, korovkinConst_uShapeLimitOp, uShapeSeqOp_one,
    uShapeLimitOp_one, sub_self, norm_zero, zero_mul, zero_add, mul_one, norm_one,
    korovkinModulusScale_uShapeSeqOp_two, modulusOfContinuity_uShapePoly_one]
  norm_num

/-- Concrete refutation of the unguarded unital specialization
$\|T_n(f) - A(f)\| \le 2 \omega(f, \mu_n)$ at $n = 2$ on `Papers.arxiv_2302_04779.uShapeSet`:
the left-hand side equals $5$ whereas $2 \omega(f, \mu_2) = 4$. -/
theorem uShapePoly_counterexample_theorem2_unital :
    ¬ (‖uShapeSeqOp 2 uShapePoly - uShapeLimitOp uShapePoly‖ ≤
      2 * Metric.modulusOfContinuity uShapePoly
        (korovkinModulusScale (uShapeSeqOp 2) uShapeLimitOp)) := by
  rw [norm_uShapeSeqOp_two_sub_uShapePoly, korovkinModulusScale_uShapeSeqOp_two,
    modulusOfContinuity_uShapePoly_one]
  norm_num

/-- Universal refutation showing that the quantitative Shisha–Mond–Korovkin inequality cannot hold
for all nonempty, compact, path-connected subsets $K \subseteq \mathbb{R}_+^N$ without assuming
convexity of $K$, even when the operators are unital, satisfy the algebraic Korovkin test
identity $A(1) A(\sum_{k=1}^N \mathrm{pr}_k^2) = \sum_{k=1}^N A(-\mathrm{pr}_k)^2$, and satisfy
uniform convergence $\|T_n(g) - A(g)\| \to 0$ for every $g \in C(K, \mathbb{R})$. -/
theorem not_forall_compact_theorem2 :
    ¬ (∀ (N : ℕ) (K : Set (EuclideanSpace ℝ (Fin N))),
      IsCompact K → K.Nonempty → IsPathConnected K →
        (∀ y ∈ K, ∀ k : Fin N, 0 ≤ y k) →
        ∀ (T : ℕ → C(K, ℝ) → C(I, ℝ)) (A : C(K, ℝ) → C(I, ℝ)),
          (∀ n, IsWeaklyNonlinear (T n)) → (∀ n, Monotone (T n)) →
          IsWeaklyNonlinear A → Monotone A →
          (∀ x : I, 0 < A 1 x) →
          (A 1 * A (sumCoordProjSq K) = ∑ k : Fin N, A (-coordProj K k) ^ 2) →
          (∀ n, T n 1 = 1) → A 1 = 1 →
          (∀ g : C(K, ℝ), Filter.Tendsto (fun n ↦ ‖T n g - A g‖) Filter.atTop (𝓝 0)) →
          ∀ (f : C(K, ℝ)) (n : ℕ),
            ‖T n f - A f‖ ≤
              korovkinConst A *
                (‖T n 1 - A 1‖ * ‖A f‖ +
                  (‖T n 1 * A 1‖ + 1) *
                    Metric.modulusOfContinuity f (korovkinModulusScale (T n) A))) := by
  intro h
  exact uShapePoly_counterexample_theorem2
    (h 2 uShapeSet isCompact_uShapeSet uShapeSet_nonempty isPathConnected_uShapeSet
      uShapeSet_coord_nonneg uShapeSeqOp uShapeLimitOp isWeaklyNonlinear_uShapeSeqOp
      monotone_uShapeSeqOp isWeaklyNonlinear_uShapeLimitOp monotone_uShapeLimitOp
      uShapeLimitOp_one_pos uShapeLimitOp_korovkin_sq uShapeSeqOp_one uShapeLimitOp_one
      tendsto_uShapeSeqOp uShapePoly 2)

attribute [nolint defsWithUnderscore] uShapeLimitOp uShapeSeqOp

end Papers.arxiv_2302_04779
