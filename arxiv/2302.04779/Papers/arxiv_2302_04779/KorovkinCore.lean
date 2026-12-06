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

public import PaperLib.Analysis.Approximation.Korovkin
public import Papers.arxiv_2302_04779.WeaklyNonlinear

/-!
# Core Quantitative Nonlinear Shisha–Mond–Korovkin Estimates

This module formalizes the Korovkin test functions, modulus-of-continuity quadratic oscillation
bound (Lemma 2), quantitative positivity constant and quadratic test combination, and the
quantitative nonlinear Shisha–Mond–Korovkin inequality (Theorem 2) from Sections 1 and 3 of Sorin G.
Gal and Constantin P. Niculescu, *Quantitative estimates of convergence in nonlinear operator
extensions of Korovkin's theorems* (`arXiv:2302.04779v1`):

1. **Coordinate projections and Korovkin test functions**:
   `Papers.arxiv_2302_04779.coordProj`, `Papers.arxiv_2302_04779.sumCoordProjSq`, and the
   Euclidean squared distance decomposition `Papers.arxiv_2302_04779.norm_sub_sq_eq_coordProj`.
2. **Modulus-of-continuity scale dilation and quadratic oscillation**:
   `Papers.arxiv_2302_04779.modulusOfContinuity_mul_le_one_add` and Lemma 2
   (`Papers.arxiv_2302_04779.abs_sub_le_one_add_norm_sq_mul_modulusOfContinuity`) on compact
   convex subsets $K \subseteq \mathbb{R}^N$.
3. **Quantitative nonlinear Shisha–Mond–Korovkin theorem**:
   the positivity constant $M = (\inf_{x \in X} A(1)(x))^{-1}$
   (`Papers.arxiv_2302_04779.korovkinConst`), the quadratic test combination
   `Papers.arxiv_2302_04779.korovkinQuadExpr`, the modulus scale $\mu_n$
   (`Papers.arxiv_2302_04779.korovkinModulusScale`), the intermediate estimates
   Eq. (3.2), Eq. (3.4), and Eq. (3.3), Theorem 2
   (`Papers.arxiv_2302_04779.norm_sub_le_korovkin_quantitative`), and its unital specialization
   `Papers.arxiv_2302_04779.norm_sub_le_two_mul_modulusOfContinuity`.

## Main declarations

- `Papers.arxiv_2302_04779.coordProj`, `Papers.arxiv_2302_04779.sumCoordProjSq`,
  `Papers.arxiv_2302_04779.norm_sub_sq_eq_coordProj`
- `Papers.arxiv_2302_04779.modulusOfContinuity_mul_le_one_add`,
  `Papers.arxiv_2302_04779.abs_sub_le_one_add_norm_sq_mul_modulusOfContinuity`
- `Papers.arxiv_2302_04779.korovkinConst`, `Papers.arxiv_2302_04779.korovkinQuadExpr`,
  `Papers.arxiv_2302_04779.korovkinModulusScale`
- `Papers.arxiv_2302_04779.norm_apply_mul_one_sub_le_of_quad_bound`,
  `Papers.arxiv_2302_04779.inv_korovkinConst_mul_norm_sub_le`,
  `Papers.arxiv_2302_04779.norm_apply_mul_one_sub_le`,
  `Papers.arxiv_2302_04779.norm_sub_mul_one_le`,
  `Papers.arxiv_2302_04779.norm_sub_le_korovkin_quantitative`,
  `Papers.arxiv_2302_04779.norm_sub_le_two_mul_modulusOfContinuity`

## Source correspondence

Sorin G. Gal and Constantin P. Niculescu, *Quantitative estimates of convergence in nonlinear
operator extensions of Korovkin's theorems* (`arXiv:2302.04779v1`):
- Section 1: `Papers.arxiv_2302_04779.coordProj` (`_def`, `_apply`),
  `Papers.arxiv_2302_04779.sumCoordProjSq` (`_def`, `_apply`, `_apply_eq_norm_sq`), and
  `Papers.arxiv_2302_04779.norm_sub_sq_eq_coordProj`.
- Section 3, Lemma 2:
  `Papers.arxiv_2302_04779.modulusOfContinuity_mul_le_one_add` and
  `Papers.arxiv_2302_04779.abs_sub_le_one_add_norm_sq_mul_modulusOfContinuity`.
- Section 3, Theorem 2: `Papers.arxiv_2302_04779.korovkinConst` (`_def`, `_pos`,
  `_of_map_one_eq_one`, `_of_isUnital`), `Papers.arxiv_2302_04779.sInf_range_pos_of_forall_pos`,
  `Papers.arxiv_2302_04779.korovkinQuadExpr` (`_def`, `_apply`),
  `Papers.arxiv_2302_04779.korovkinModulusScale` (`_def`, `_eq_sqrt`, `_nonneg`, `_sq`),
  `Papers.arxiv_2302_04779.norm_apply_mul_one_sub_le_of_quad_bound`,
  `Papers.arxiv_2302_04779.inv_korovkinConst_mul_norm_sub_le`,
  `Papers.arxiv_2302_04779.norm_apply_mul_one_sub_le`,
  `Papers.arxiv_2302_04779.norm_sub_mul_one_le`,
  `Papers.arxiv_2302_04779.norm_sub_le_korovkin_quantitative`, and
  `Papers.arxiv_2302_04779.norm_sub_le_two_mul_modulusOfContinuity`.

## Formalization Notes

In Section 3, Lemma 2 and Theorem 2 rely on the modulus
dilation inequality $\omega(f, \lambda \delta) \le (1 + \lambda) \omega(f, \delta)$, which
requires `Convex ℝ K` (and `[Nonempty X]` whenever `korovkinConst A` divides by
$\inf_{x \in X} A(1)(x)$); see `Papers/arxiv_2302_04779/NonConvexCounterexample.lean` for a
compact path-connected orthant counterexample when `K` is non-convex.
-/

public section

namespace Papers.arxiv_2302_04779

open Filter Set
open scoped Topology

/-! ### 1. Canonical coordinate projections and Korovkin test functions -/

section TestSet

/-- The $k$-th canonical coordinate projection $\mathrm{pr}_k : K \to \mathbb{R}$ as an element of
$C(K, \mathbb{R})$ for $K \subseteq \mathbb{R}^N$. -/
def coordProj {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N))) (k : Fin N) : C(K, ℝ) :=
  ⟨fun y : K ↦ (y : EuclideanSpace ℝ (Fin N)) k,
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k).comp continuous_subtype_val⟩

/-- Explicit constructor formula for `Papers.arxiv_2302_04779.coordProj`. -/
theorem coordProj_def {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N))) (k : Fin N) :
    coordProj K k =
      ⟨fun y : K ↦ (y : EuclideanSpace ℝ (Fin N)) k,
        (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) k).comp continuous_subtype_val⟩ := by
  unfold coordProj
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_04779.coordProj`. -/
@[simp, grind =]
theorem coordProj_apply {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N))) (k : Fin N) (y : K) :
    coordProj K k y = (y : EuclideanSpace ℝ (Fin N)) k := by
  unfold coordProj
  rfl

/-- The sum of squared coordinate projections $\sum_{k=1}^N \mathrm{pr}_k^2 \in C(K, \mathbb{R})$.
-/
def sumCoordProjSq {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N))) : C(K, ℝ) :=
  ∑ k : Fin N, coordProj K k ^ 2

/-- Definitional unfolding of `Papers.arxiv_2302_04779.sumCoordProjSq`. -/
theorem sumCoordProjSq_def {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N))) :
    sumCoordProjSq K = ∑ k : Fin N, coordProj K k ^ 2 := by
  unfold sumCoordProjSq
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_04779.sumCoordProjSq`. -/
@[simp, grind =]
theorem sumCoordProjSq_apply {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N))) (y : K) :
    sumCoordProjSq K y = ∑ k : Fin N, (y : EuclideanSpace ℝ (Fin N)) k ^ 2 := by
  simp [sumCoordProjSq_def]

/-- Pointwise identity $\bigl(\sum_{k=1}^N \mathrm{pr}_k^2\bigr)(y) = \|y\|_2^2$ on
`EuclideanSpace ℝ (Fin N)`. -/
theorem sumCoordProjSq_apply_eq_norm_sq {N : ℕ} (K : Set (EuclideanSpace ℝ (Fin N))) (y : K) :
    sumCoordProjSq K y = ‖(y : EuclideanSpace ℝ (Fin N))‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, sumCoordProjSq_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- Expansion of the squared Euclidean distance $\|x - y\|_2^2$ on $K$ in terms of the Korovkin
test functions $1$, $-\mathrm{pr}_k$, and $\sum_{k=1}^N \mathrm{pr}_k^2$. -/
theorem norm_sub_sq_eq_coordProj {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} (x y : K) :
    ‖(x : EuclideanSpace ℝ (Fin N)) - y‖ ^ 2 =
      sumCoordProjSq K x + 2 * ∑ k : Fin N, coordProj K k y * (-coordProj K k x) +
        sumCoordProjSq K y := by
  rw [PiLp.norm_sq_eq_of_L2, sumCoordProjSq_apply, sumCoordProjSq_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, coordProj_apply]
  ring

end TestSet

/-! ### 2. Lemma 2: modulus-of-continuity dilation and quadratic oscillation on convex domains -/

section Lemma2

private lemma exists_zeroExtend_modulusOfContinuityOn {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (f : C(K, ℝ)) :
    ∃ g : EuclideanSpace ℝ (Fin N) → ℝ,
      Bornology.IsBounded (g '' K) ∧ (∀ x : K, g x = f x) ∧
        ∀ δ : ℝ, Metric.modulusOfContinuity f δ = Metric.modulusOfContinuityOn g K δ := by
  classical
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let g : EuclideanSpace ℝ (Fin N) → ℝ := fun u ↦ if hu : u ∈ K then f ⟨u, hu⟩ else 0
  have hgx : ∀ x : K, g x = f x := fun x ↦ by simp [g, x.2]
  have himg : g '' K = Set.range f := by
    ext r; simp only [mem_image, mem_range, Subtype.exists, g]
    exact ⟨fun ⟨u, hu, hr⟩ ↦ ⟨u, hu, by simpa [hu] using hr⟩,
      fun ⟨u, hu, hr⟩ ↦ ⟨u, hu, by simp [hu, hr]⟩⟩
  refine ⟨g, himg ▸ (isCompact_range f.continuous).isBounded, hgx, fun δ ↦ ?_⟩
  rw [← Metric.modulusOfContinuity_comp_subtype K δ]
  exact congrArg (fun h : K → ℝ ↦ Metric.modulusOfContinuity h δ) (funext fun x ↦ (hgx x).symm)

/-- Scale dilation bound $\omega(f, \lambda \delta) \le (1 + \lambda) \omega(f, \delta)$ for
$f \in C(K, \mathbb{R})$ on a compact convex subset $K \subseteq \mathbb{R}^N$ ($\lambda \ge 0$,
$\delta > 0$). -/
theorem modulusOfContinuity_mul_le_one_add {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hK_conv : Convex ℝ K) (f : C(K, ℝ)) {lam δ : ℝ} (hlam : 0 ≤ lam)
    (hδ : 0 < δ) :
    Metric.modulusOfContinuity f (lam * δ) ≤ (1 + lam) * Metric.modulusOfContinuity f δ := by
  obtain ⟨g, hbdd, -, hmod⟩ := exists_zeroExtend_modulusOfContinuityOn hK f
  rw [hmod (lam * δ), hmod δ]
  exact Metric.modulusOfContinuityOn_mul_le_one_add hK_conv hbdd hlam hδ

/-- Quadratic modulus-of-continuity oscillation bound: on any compact convex subset
$K \subseteq \mathbb{R}^N$, every $f \in C(K, \mathbb{R})$, $x, y \in K$, and $\delta > 0$ satisfy
$|f(x) - f(y)| \le (1 + \|x - y\|_2^2 \delta^{-2}) \omega(f, \delta)$. -/
theorem abs_sub_le_one_add_norm_sq_mul_modulusOfContinuity {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hK_conv : Convex ℝ K)
    (f : C(K, ℝ)) (x y : K) {δ : ℝ} (hδ : 0 < δ) :
    |f x - f y| ≤
      (1 + ‖(x : EuclideanSpace ℝ (Fin N)) - y‖ ^ 2 * δ⁻¹ ^ 2) *
        Metric.modulusOfContinuity f δ := by
  obtain ⟨g, hbdd, hgx, hmod⟩ := exists_zeroExtend_modulusOfContinuityOn hK f
  have hbound := Metric.norm_sub_le_one_add_sq_div_sq_mul_modulusOfContinuityOn
    hK_conv hbdd x.2 y.2 hδ
  rwa [hgx x, hgx y, Real.norm_eq_abs, ← hmod δ, div_eq_mul_inv, ← inv_pow] at hbound

end Lemma2

/-! ### 3. Constants $M$, quadratic test combination, and modulus scale $\mu_n$ -/

section KorovkinDefs

/-- Positivity constant $M = (\inf_{x \in X} A(1)(x))^{-1}$ attached to a target operator
$A : C(K, \mathbb{R}) \to C(X, \mathbb{R})$. -/
noncomputable def korovkinConst {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    (A : C(K, ℝ) → C(X, ℝ)) : ℝ :=
  (sInf (Set.range (A 1)))⁻¹

/-- Definitional unfolding of `Papers.arxiv_2302_04779.korovkinConst`. -/
theorem korovkinConst_def {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    (A : C(K, ℝ) → C(X, ℝ)) : korovkinConst A = (sInf (Set.range (A 1)))⁻¹ := by
  unfold korovkinConst
  rfl

/-- On a nonempty compact space $X$, pointwise strict positivity $A(1)(x) > 0$ implies
$\inf_{x \in X} A(1)(x) > 0$. -/
theorem sInf_range_pos_of_forall_pos {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {A : C(K, ℝ) → C(X, ℝ)} (hA_pos : ∀ x : X, 0 < A 1 x) :
    0 < sInf (Set.range (A 1)) := by
  obtain ⟨_, ⟨x₀, rfl⟩, hx₀⟩ :=
    (isCompact_range (A 1).continuous).exists_isLeast (Set.range_nonempty (A 1))
  exact (hA_pos x₀).trans_le (le_csInf (Set.range_nonempty (A 1)) hx₀)

/-- On a nonempty compact space $X$, pointwise strict positivity $A(1)(x) > 0$ implies
`0 < korovkinConst A`. -/
theorem korovkinConst_pos {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] {A : C(K, ℝ) → C(X, ℝ)} (hA_pos : ∀ x : X, 0 < A 1 x) :
    0 < korovkinConst A :=
  inv_pos.mpr (sInf_range_pos_of_forall_pos hA_pos)

/-- When $A(1) = 1$ on a nonempty space $X$, `korovkinConst A = 1`. -/
@[simp, grind =]
theorem korovkinConst_of_map_one_eq_one {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    [Nonempty X] {A : C(K, ℝ) → C(X, ℝ)} (hA1 : A 1 = 1) :
    korovkinConst A = 1 := by
  have hrng : Set.range (A 1) = {(1 : ℝ)} := by
    rw [hA1]
    exact Set.range_const
  rw [korovkinConst_def, hrng, csInf_singleton, inv_one]

/-- For a unital operator $A$ ($A(1) = 1$) into $C(X, \mathbb{R})$ on a nonempty space $X$,
`korovkinConst A = 1`. -/
theorem korovkinConst_of_isUnital {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    [Nonempty X] {A : C(K, ℝ) → C(X, ℝ)} (hu : IsUnital A) :
    korovkinConst A = 1 :=
  korovkinConst_of_map_one_eq_one hu.map_one

/-- Quadratic test combination
$T\bigl(\sum_{k=1}^N \mathrm{pr}_k^2\bigr) A(1) - 2 \sum_{k=1}^N A(-\mathrm{pr}_k) T(-\mathrm{pr}_k)
+ A\bigl(\sum_{k=1}^N \mathrm{pr}_k^2\bigr) T(1) \in C(X, \mathbb{R})$. -/
noncomputable def korovkinQuadExpr {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} {X : Type*}
    [TopologicalSpace X] (T A : C(K, ℝ) → C(X, ℝ)) : C(X, ℝ) :=
  T (sumCoordProjSq K) * A 1 -
    (2 : ℝ) • ∑ k : Fin N, A (-coordProj K k) * T (-coordProj K k) +
    A (sumCoordProjSq K) * T 1

/-- Definitional unfolding of `Papers.arxiv_2302_04779.korovkinQuadExpr`. -/
theorem korovkinQuadExpr_def {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} {X : Type*}
    [TopologicalSpace X] (T A : C(K, ℝ) → C(X, ℝ)) :
    korovkinQuadExpr T A =
      T (sumCoordProjSq K) * A 1 -
        (2 : ℝ) • ∑ k : Fin N, A (-coordProj K k) * T (-coordProj K k) +
        A (sumCoordProjSq K) * T 1 := by
  unfold korovkinQuadExpr
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2302_04779.korovkinQuadExpr`. -/
@[simp, grind =]
theorem korovkinQuadExpr_apply {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} {X : Type*}
    [TopologicalSpace X] (T A : C(K, ℝ) → C(X, ℝ)) (x : X) :
    korovkinQuadExpr T A x =
      T (sumCoordProjSq K) x * A 1 x -
        2 * ∑ k : Fin N, A (-coordProj K k) x * T (-coordProj K k) x +
        A (sumCoordProjSq K) x * T 1 x := by
  simp [korovkinQuadExpr_def]

/-- Quantitative modulus scale $\mu(T, A) = \|\mathrm{korovkinQuadExpr}(T, A)\|^{1/2}$. -/
noncomputable def korovkinModulusScale {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} {X : Type*}
    [TopologicalSpace X] [CompactSpace X] (T A : C(K, ℝ) → C(X, ℝ)) : ℝ :=
  ‖korovkinQuadExpr T A‖ ^ (1 / 2 : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2302_04779.korovkinModulusScale`. -/
theorem korovkinModulusScale_def {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} {X : Type*}
    [TopologicalSpace X] [CompactSpace X] (T A : C(K, ℝ) → C(X, ℝ)) :
    korovkinModulusScale T A = ‖korovkinQuadExpr T A‖ ^ (1 / 2 : ℝ) := by
  unfold korovkinModulusScale
  rfl

/-- Representation of `korovkinModulusScale` via `Real.sqrt`. -/
theorem korovkinModulusScale_eq_sqrt {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} {X : Type*}
    [TopologicalSpace X] [CompactSpace X] (T A : C(K, ℝ) → C(X, ℝ)) :
    korovkinModulusScale T A = √‖korovkinQuadExpr T A‖ :=
  (Real.sqrt_eq_rpow ‖korovkinQuadExpr T A‖).symm

/-- Nonnegativity of `korovkinModulusScale`. -/
theorem korovkinModulusScale_nonneg {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} {X : Type*}
    [TopologicalSpace X] [CompactSpace X] (T A : C(K, ℝ) → C(X, ℝ)) :
    0 ≤ korovkinModulusScale T A :=
  Real.rpow_nonneg (norm_nonneg _) _

/-- Squaring `korovkinModulusScale T A` recovers `‖korovkinQuadExpr T A‖`. -/
theorem korovkinModulusScale_sq {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))} {X : Type*}
    [TopologicalSpace X] [CompactSpace X] (T A : C(K, ℝ) → C(X, ℝ)) :
    korovkinModulusScale T A ^ 2 = ‖korovkinQuadExpr T A‖ := by
  rw [korovkinModulusScale_eq_sqrt, Real.sq_sqrt (norm_nonneg _)]

end KorovkinDefs

/-! ### 4. Shared quadratic operator bound and Theorem 2 -/

section Theorem2

private lemma map_sum_le_of_isSublinearMap {ι E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Preorder F] [AddLeftMono F] [Module ℝ F] {T : E → F}
    (hT : Subadditive.IsSublinearMap T) (s : Finset ι) (g : ι → E) :
    T (∑ i ∈ s, g i) ≤ ∑ i ∈ s, T (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hT.map_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (hT.subadditive (g i) _).trans (add_le_add_right ih (T (g i)))

private lemma abs_apply_sub_apply_one_mul_le_of_quad_bound {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK_nonneg : ∀ y ∈ K, ∀ k : Fin N, 0 ≤ y k)
    {X : Type*} [TopologicalSpace X] (T : C(K, ℝ) → C(X, ℝ))
    (hT_wn : IsWeaklyNonlinear T) (hT_mono : Monotone T)
    (f : C(K, ℝ)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hquad : ∀ u y : K, |f u - f y| ≤ a + b * ‖(u : EuclideanSpace ℝ (Fin N)) - y‖ ^ 2)
    (y : K) (x : X) :
    |T f x - T 1 x * f y| ≤
      a * T 1 x +
        b * (T (sumCoordProjSq K) x +
          (∑ k : Fin N, (-2 * T (-coordProj K k) x) * (-coordProj K k y)) +
          T 1 x * sumCoordProjSq K y) := by
  let Ry : C(K, ℝ) :=
    a • (1 : C(K, ℝ)) +
      b • (sumCoordProjSq K +
        (∑ k : Fin N, (2 * coordProj K k y) • (-coordProj K k)) +
        sumCoordProjSq K y • (1 : C(K, ℝ)))
  have hle_Ry : |f - f y • (1 : C(K, ℝ))| ≤ Ry := by
    refine ContinuousMap.le_def.mpr fun u ↦ ?_
    have hqu := hquad u y
    rw [norm_sub_sq_eq_coordProj u y] at hqu
    have hlhs_u : (|f - f y • (1 : C(K, ℝ))|) u = |f u - f y| := by simp
    have hrhs_u : Ry u = a + b * (sumCoordProjSq K u +
        2 * ∑ k : Fin N, coordProj K k y * (-coordProj K k u) + sumCoordProjSq K y) := by
      simp only [Ry, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.neg_apply, smul_eq_mul, mul_one]
      congr 2
      congr 1
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hlhs_u, hrhs_u]
    exact hqu
  have hTRy_bound : T Ry ≤
      a • T 1 +
        b • (T (sumCoordProjSq K) +
          (∑ k : Fin N, (2 * coordProj K k y) • T (-coordProj K k)) +
          sumCoordProjSq K y • T 1) := by
    have h1 : T Ry ≤ T (a • (1 : C(K, ℝ))) +
        T (b • (sumCoordProjSq K +
          (∑ k : Fin N, (2 * coordProj K k y) • (-coordProj K k)) +
          sumCoordProjSq K y • (1 : C(K, ℝ)))) :=
      hT_wn.subadditive _ _
    rw [hT_wn.map_smul_of_nonneg ha 1, hT_wn.map_smul_of_nonneg hb _] at h1
    have h2 : T (sumCoordProjSq K +
          (∑ k : Fin N, (2 * coordProj K k y) • (-coordProj K k)) +
          sumCoordProjSq K y • (1 : C(K, ℝ))) ≤
        T (sumCoordProjSq K) +
          (∑ k : Fin N, (2 * coordProj K k y) • T (-coordProj K k)) +
          sumCoordProjSq K y • T 1 := by
      have hsum_y_nonneg : 0 ≤ sumCoordProjSq K y := by
        rw [sumCoordProjSq_apply]
        exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _
      rw [hT_wn.map_add_smul_one _ hsum_y_nonneg]
      refine add_le_add_left ((hT_wn.subadditive _ _).trans (add_le_add_right ?_ _)) _
      refine (map_sum_le_of_isSublinearMap hT_wn.isSublinearMap Finset.univ _).trans ?_
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk_nonneg : 0 ≤ 2 * coordProj K k y :=
        mul_nonneg zero_le_two (hK_nonneg y.1 y.2 k)
      exact (hT_wn.map_smul_of_nonneg hk_nonneg (-coordProj K k)).le
    have hb_mono : b • T (sumCoordProjSq K +
          (∑ k : Fin N, (2 * coordProj K k y) • (-coordProj K k)) +
          sumCoordProjSq K y • (1 : C(K, ℝ))) ≤
        b • (T (sumCoordProjSq K) +
          (∑ k : Fin N, (2 * coordProj K k y) • T (-coordProj K k)) +
          sumCoordProjSq K y • T 1) :=
      ContinuousMap.le_def.mpr fun z ↦
        mul_le_mul_of_nonneg_left (ContinuousMap.le_def.mp h2 z) hb
    exact h1.trans (add_le_add_right hb_mono _)
  have hKreinT := ContinuousMap.le_def.mp
    (((hT_wn.abs_apply_sub_smul_apply_one_le hT_mono f (f y)).trans (hT_mono hle_Ry)).trans
      hTRy_bound) x
  have hcomm_lhs : |(T f - f y • T 1) x| = |T f x - T 1 x * f y| := by
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul]
    rw [mul_comm (f y) (T 1 x)]
  rw [ContinuousMap.abs_apply, hcomm_lhs] at hKreinT
  refine hKreinT.trans_eq ?_
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
    Finset.sum_apply, smul_eq_mul]
  congr 2
  rw [mul_comm (sumCoordProjSq K y) (T 1 x)]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Core two-variable operator inequality: if $K \subseteq \mathbb{R}_+^N$ lies in the nonnegative
orthant and $|f(u) - f(y)| \le a + b \|u - y\|_2^2$ for all $u, y \in K$ with $a, b \ge 0$, then
for any weakly nonlinear monotone operators $T, A : C(K, \mathbb{R}) \to C(X, \mathbb{R})$ (with
$X$ compact),
$\|T(f) A(1) - T(1) A(f)\| \le a \|T(1) A(1)\| + b \|\mathrm{korovkinQuadExpr}(T, A)\|$.
This estimate requires neither compactness nor convexity of $K$. -/
theorem norm_apply_mul_one_sub_le_of_quad_bound {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK_nonneg : ∀ y ∈ K, ∀ k : Fin N, 0 ≤ y k)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T A : C(K, ℝ) → C(X, ℝ))
    (hT_wn : IsWeaklyNonlinear T) (hT_mono : Monotone T)
    (hA_wn : IsWeaklyNonlinear A) (hA_mono : Monotone A)
    (f : C(K, ℝ)) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hquad : ∀ u y : K, |f u - f y| ≤ a + b * ‖(u : EuclideanSpace ℝ (Fin N)) - y‖ ^ 2) :
    ‖T f * A 1 - T 1 * A f‖ ≤ a * ‖T 1 * A 1‖ + b * ‖korovkinQuadExpr T A‖ := by
  have hT1_nonneg : 0 ≤ T 1 :=
    hT_wn.apply_nonneg hT_mono (ContinuousMap.le_def.mpr fun _ ↦ zero_le_one)
  have hTsq_nonneg : 0 ≤ T (sumCoordProjSq K) :=
    hT_wn.apply_nonneg hT_mono
      (ContinuousMap.le_def.mpr fun y ↦ by
        rw [sumCoordProjSq_apply]
        exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _)
  have hTneg_nonpos : ∀ k : Fin N, T (-coordProj K k) ≤ 0 := fun k ↦
    hT_wn.apply_nonpos hT_mono
      (ContinuousMap.le_def.mpr fun y ↦ by
        simp only [ContinuousMap.neg_apply, coordProj_apply, ContinuousMap.zero_apply,
           Left.neg_nonpos_iff]
        exact hK_nonneg y.1 y.2 k)
  have hRHS_nonneg : 0 ≤ a * ‖T 1 * A 1‖ + b * ‖korovkinQuadExpr T A‖ :=
    add_nonneg (mul_nonneg ha (norm_nonneg _)) (mul_nonneg hb (norm_nonneg _))
  refine (ContinuousMap.norm_le _ hRHS_nonneg).mpr fun x ↦ ?_
  let Sx : C(K, ℝ) :=
    (a * T 1 x) • (1 : C(K, ℝ)) +
      b • (T (sumCoordProjSq K) x • (1 : C(K, ℝ)) +
        (∑ k : Fin N, (-2 * T (-coordProj K k) x) • (-coordProj K k)) +
        T 1 x • sumCoordProjSq K)
  have hle_Sx : |T 1 x • f - T f x • (1 : C(K, ℝ))| ≤ Sx := by
    refine ContinuousMap.le_def.mpr fun y ↦ ?_
    have hxy := abs_apply_sub_apply_one_mul_le_of_quad_bound hK_nonneg T hT_wn hT_mono f ha hb
      hquad y x
    have habs_eq : (|T 1 x • f - T f x • (1 : C(K, ℝ))|) y = |T f x - T 1 x * f y| := by
      simp only [ContinuousMap.abs_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one]
      exact abs_sub_comm _ _
    rw [habs_eq]
    exact hxy.trans_eq (by
      simp only [Sx, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.neg_apply, smul_eq_mul, mul_one])
  have hT1x_nonneg : 0 ≤ T 1 x := ContinuousMap.le_def.mp hT1_nonneg x
  have haT1x_nonneg : 0 ≤ a * T 1 x := mul_nonneg ha hT1x_nonneg
  have hTsqx_nonneg : 0 ≤ T (sumCoordProjSq K) x := ContinuousMap.le_def.mp hTsq_nonneg x
  have hASx_bound : A Sx ≤
      (a * T 1 x) • A 1 +
        b • (T (sumCoordProjSq K) x • A 1 +
          (∑ k : Fin N, (-2 * T (-coordProj K k) x) • A (-coordProj K k)) +
          T 1 x • A (sumCoordProjSq K)) := by
    have h1 : A Sx ≤ A ((a * T 1 x) • (1 : C(K, ℝ))) +
        A (b • (T (sumCoordProjSq K) x • (1 : C(K, ℝ)) +
          (∑ k : Fin N, (-2 * T (-coordProj K k) x) • (-coordProj K k)) +
          T 1 x • sumCoordProjSq K)) :=
      hA_wn.subadditive _ _
    rw [hA_wn.map_smul_of_nonneg haT1x_nonneg 1, hA_wn.map_smul_of_nonneg hb _] at h1
    have h2 : A (T (sumCoordProjSq K) x • (1 : C(K, ℝ)) +
          (∑ k : Fin N, (-2 * T (-coordProj K k) x) • (-coordProj K k)) +
          T 1 x • sumCoordProjSq K) ≤
        T (sumCoordProjSq K) x • A 1 +
          (∑ k : Fin N, (-2 * T (-coordProj K k) x) • A (-coordProj K k)) +
          T 1 x • A (sumCoordProjSq K) := by
      refine (hA_wn.subadditive _ _).trans ?_
      rw [hA_wn.map_smul_of_nonneg hT1x_nonneg (sumCoordProjSq K)]
      refine add_le_add_left ?_ _
      refine (hA_wn.subadditive _ _).trans ?_
      rw [hA_wn.map_smul_of_nonneg hTsqx_nonneg 1]
      refine add_le_add_right ?_ _
      refine (map_sum_le_of_isSublinearMap hA_wn.isSublinearMap Finset.univ _).trans ?_
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hk_nonneg : 0 ≤ -2 * T (-coordProj K k) x := by
        have hle0 : T (-coordProj K k) x ≤ 0 := ContinuousMap.le_def.mp (hTneg_nonpos k) x
        linarith
      exact (hA_wn.map_smul_of_nonneg hk_nonneg (-coordProj K k)).le
    have hb_mono : b • A (T (sumCoordProjSq K) x • (1 : C(K, ℝ)) +
          (∑ k : Fin N, (-2 * T (-coordProj K k) x) • (-coordProj K k)) +
          T 1 x • sumCoordProjSq K) ≤
        b • (T (sumCoordProjSq K) x • A 1 +
          (∑ k : Fin N, (-2 * T (-coordProj K k) x) • A (-coordProj K k)) +
          T 1 x • A (sumCoordProjSq K)) :=
      ContinuousMap.le_def.mpr fun z ↦
        mul_le_mul_of_nonneg_left (ContinuousMap.le_def.mp h2 z) hb
    exact h1.trans (add_le_add_right hb_mono _)
  have hKreinA := ContinuousMap.le_def.mp
    (((hA_wn.abs_apply_sub_smul_apply_one_le hA_mono (T 1 x • f) (T f x)).trans
      (hA_mono hle_Sx)).trans hASx_bound) x
  rw [hA_wn.map_smul_of_nonneg hT1x_nonneg f] at hKreinA
  have hlhs_eq : (|T 1 x • A f - T f x • A 1|) x = ‖(T f * A 1 - T 1 * A f) x‖ := by
    simp only [ContinuousMap.abs_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.mul_apply, smul_eq_mul, Real.norm_eq_abs]
    exact abs_sub_comm _ _
  have hrhs_eq : ((a * T 1 x) • A 1 +
      b • (T (sumCoordProjSq K) x • A 1 +
        (∑ k : Fin N, (-2 * T (-coordProj K k) x) • A (-coordProj K k)) +
        T 1 x • A (sumCoordProjSq K))) x =
      a * ((T 1 * A 1) x) + b * korovkinQuadExpr T A x := by
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.coe_sum,
      Finset.sum_apply, ContinuousMap.mul_apply, korovkinQuadExpr_apply, smul_eq_mul]
    congr 1
    · ring
    · congr 1
      have hsum_eq : ∑ k : Fin N, -2 * T (-coordProj K k) x * A (-coordProj K k) x =
          -(2 * ∑ k : Fin N, A (-coordProj K k) x * T (-coordProj K k) x) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum_eq]
      ring
  rw [hlhs_eq, hrhs_eq] at hKreinA
  exact hKreinA.trans (add_le_add
    (mul_le_mul_of_nonneg_left ((T 1 * A 1).apply_le_norm x) ha)
    (mul_le_mul_of_nonneg_left ((korovkinQuadExpr T A).apply_le_norm x) hb))

/-- Lower-bound reduction by `A 1`: for any topological space $K$ and nonempty compact space $X$,
if $A(1)(x) > 0$ for all $x \in X$, then
$(\mathrm{korovkinConst}\,A)^{-1} \|T_n(f) - A(f)\| \le \|(T_n(f) - A(f)) A(1)\|$ for all
$f \in C(K, \mathbb{R})$ and $n \in \mathbb{N}$. -/
theorem inv_korovkinConst_mul_norm_sub_le {K X : Type*} [TopologicalSpace K] [TopologicalSpace X]
    [CompactSpace X] [Nonempty X] (T : ℕ → C(K, ℝ) → C(X, ℝ)) (A : C(K, ℝ) → C(X, ℝ))
    (hA_pos : ∀ x : X, 0 < A 1 x) (f : C(K, ℝ)) (n : ℕ) :
    (korovkinConst A)⁻¹ * ‖T n f - A f‖ ≤ ‖(T n f - A f) * A 1‖ := by
  rw [korovkinConst_def, inv_inv]
  let m : ℝ := sInf (Set.range (A 1))
  have hm_pos : 0 < m := sInf_range_pos_of_forall_pos hA_pos
  have hm_le : ∀ x : X, m ≤ A 1 x := fun x ↦
    csInf_le (isCompact_range (A 1).continuous).bddBelow ⟨x, rfl⟩
  have hnorm_smul : m * ‖T n f - A f‖ = ‖m • (T n f - A f)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hm_pos.le]
  rw [hnorm_smul]
  refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun x ↦ ?_
  have hpt : ‖(m • (T n f - A f)) x‖ ≤ ‖((T n f - A f) * A 1) x‖ := by
    simp only [ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_of_pos hm_pos, abs_of_pos (hA_pos x)]
    rw [mul_comm |(T n f - A f) x| (A 1 x)]
    exact mul_le_mul_of_nonneg_right (hm_le x) (abs_nonneg _)
  exact hpt.trans (((T n f - A f) * A 1).norm_coe_le_norm x)

/-- Parameterized modulus-of-continuity cross-product bound: for weakly nonlinear monotone
operators $T_n, A : C(K, \mathbb{R}) \to C(X, \mathbb{R})$ on a compact convex subset
$K \subseteq \mathbb{R}_+^N$ and a compact space $X$, every $f \in C(K, \mathbb{R})$,
$n \in \mathbb{N}$, and $\delta > 0$ satisfy
$\|T_n(f) A(1) - T_n(1) A(f)\| \le
\bigl(\|T_n(1) A(1)\| + \delta^{-2} \|\mathrm{korovkinQuadExpr}(T_n, A)\|\bigr) \omega(f, \delta)$.
-/
theorem norm_apply_mul_one_sub_le {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hK_conv : Convex ℝ K) (hK_nonneg : ∀ y ∈ K, ∀ k : Fin N, 0 ≤ y k)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : ℕ → C(K, ℝ) → C(X, ℝ)) (A : C(K, ℝ) → C(X, ℝ))
    (hT_wn : ∀ n, IsWeaklyNonlinear (T n)) (hT_mono : ∀ n, Monotone (T n))
    (hA_wn : IsWeaklyNonlinear A) (hA_mono : Monotone A)
    (f : C(K, ℝ)) (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ‖T n f * A 1 - T n 1 * A f‖ ≤
      (‖T n 1 * A 1‖ + δ⁻¹ ^ 2 * ‖korovkinQuadExpr (T n) A‖) *
        Metric.modulusOfContinuity f δ := by
  have hω : 0 ≤ Metric.modulusOfContinuity f δ := Metric.modulusOfContinuity_nonneg f δ
  have hbound := norm_apply_mul_one_sub_le_of_quad_bound hK_nonneg (T n) A
    (hT_wn n) (hT_mono n) hA_wn hA_mono f hω (mul_nonneg (sq_nonneg δ⁻¹) hω)
    fun u y ↦ (abs_sub_le_one_add_norm_sq_mul_modulusOfContinuity hK hK_conv f u y hδ).trans_eq
      (by ring)
  exact hbound.trans_eq (by ring)

/-- Weighted approximation bound at the canonical modulus scale
$\mu_n = \mathrm{korovkinModulusScale}(T_n, A)$: for weakly nonlinear monotone operators
$T_n, A : C(K, \mathbb{R}) \to C(X, \mathbb{R})$ on a compact convex subset
$K \subseteq \mathbb{R}_+^N$ and a compact space $X$,
$\|(T_n(f) - A(f)) A(1)\| \le \|T_n(1) - A(1)\| \|A(f)\| + (\|T_n(1) A(1)\| + 1) \omega(f, \mu_n)$.
-/
theorem norm_sub_mul_one_le {N : ℕ} {K : Set (EuclideanSpace ℝ (Fin N))}
    (hK : IsCompact K) (hK_conv : Convex ℝ K) (hK_nonneg : ∀ y ∈ K, ∀ k : Fin N, 0 ≤ y k)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : ℕ → C(K, ℝ) → C(X, ℝ)) (A : C(K, ℝ) → C(X, ℝ))
    (hT_wn : ∀ n, IsWeaklyNonlinear (T n)) (hT_mono : ∀ n, Monotone (T n))
    (hA_wn : IsWeaklyNonlinear A) (hA_mono : Monotone A)
    (f : C(K, ℝ)) (n : ℕ) :
    ‖(T n f - A f) * A 1‖ ≤
      ‖T n 1 - A 1‖ * ‖A f‖ +
        (‖T n 1 * A 1‖ + 1) *
          Metric.modulusOfContinuity f (korovkinModulusScale (T n) A) := by
  let μ : ℝ := korovkinModulusScale (T n) A
  have hcross : ‖T n f * A 1 - T n 1 * A f‖ ≤
      (‖T n 1 * A 1‖ + 1) * Metric.modulusOfContinuity f μ := by
    rcases eq_or_lt_of_le (korovkinModulusScale_nonneg (T n) A) with hμ0 | hμ_pos
    · have hquad0 : ‖korovkinQuadExpr (T n) A‖ = 0 := by
        rw [← korovkinModulusScale_sq, ← hμ0, zero_pow two_ne_zero]
      let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
      have hlim : Tendsto (fun δ : ℝ ↦ ‖T n 1 * A 1‖ * Metric.modulusOfContinuity f δ)
          (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using
          tendsto_const_nhds.mul (Metric.tendsto_modulusOfContinuity_of_compactSpace f)
      have hev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
          ‖T n f * A 1 - T n 1 * A f‖ ≤ ‖T n 1 * A 1‖ * Metric.modulusOfContinuity f δ := by
        filter_upwards [self_mem_nhdsWithin] with δ hδ
        have hδ0 : 0 < δ := hδ
        simpa only [hquad0, mul_zero, add_zero] using
          norm_apply_mul_one_sub_le hK hK_conv hK_nonneg T A hT_wn hT_mono hA_wn hA_mono f n hδ0
      have hle0 : ‖T n f * A 1 - T n 1 * A f‖ ≤ 0 := ge_of_tendsto hlim hev
      exact hle0.trans (mul_nonneg (by positivity) (Metric.modulusOfContinuity_nonneg f μ))
    · have hδ := norm_apply_mul_one_sub_le hK hK_conv hK_nonneg T A hT_wn hT_mono hA_wn hA_mono
        f n hμ_pos
      have hcancel : μ⁻¹ ^ 2 * ‖korovkinQuadExpr (T n) A‖ = 1 := by
        rw [← korovkinModulusScale_sq, ← mul_pow, inv_mul_cancel₀ hμ_pos.ne', one_pow]
      simpa only [μ, hcancel] using hδ
  have hsplit : (T n f - A f) * A 1 = (T n f * A 1 - T n 1 * A f) + (T n 1 - A 1) * A f := by
    ring
  calc ‖(T n f - A f) * A 1‖
      = ‖(T n f * A 1 - T n 1 * A f) + (T n 1 - A 1) * A f‖ := by rw [hsplit]
    _ ≤ ‖T n f * A 1 - T n 1 * A f‖ + ‖(T n 1 - A 1) * A f‖ := norm_add_le _ _
    _ ≤ (‖T n 1 * A 1‖ + 1) * Metric.modulusOfContinuity f μ + ‖T n 1 - A 1‖ * ‖A f‖ :=
        add_le_add hcross (norm_mul_le _ _)
    _ = ‖T n 1 - A 1‖ * ‖A f‖ + (‖T n 1 * A 1‖ + 1) * Metric.modulusOfContinuity f μ :=
        add_comm _ _

/-- Quantitative nonlinear Shisha–Mond–Korovkin estimate: for weakly nonlinear monotone operators
$T_n, A : C(K, \mathbb{R}) \to C(X, \mathbb{R})$ on a compact convex subset
$K \subseteq \mathbb{R}_+^N$ and a nonempty compact space $X$ with $A(1)(x) > 0$ for all $x \in X$,
$\|T_n(f) - A(f)\| \le M \bigl(\|T_n(1) - A(1)\| \|A(f)\| +
(\|T_n(1) A(1)\| + 1) \omega(f, \mu_n)\bigr)$, where $M = \mathrm{korovkinConst}\,A$ and
$\mu_n = \mathrm{korovkinModulusScale}(T_n, A)$. -/
theorem norm_sub_le_korovkin_quantitative {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_nonneg : ∀ y ∈ K, ∀ k : Fin N, 0 ≤ y k)
    {X : Type*} [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (T : ℕ → C(K, ℝ) → C(X, ℝ)) (A : C(K, ℝ) → C(X, ℝ))
    (hT_wn : ∀ n, IsWeaklyNonlinear (T n)) (hT_mono : ∀ n, Monotone (T n))
    (hA_wn : IsWeaklyNonlinear A) (hA_mono : Monotone A)
    (hA_pos : ∀ x : X, 0 < A 1 x) (f : C(K, ℝ)) (n : ℕ) :
    ‖T n f - A f‖ ≤
      korovkinConst A *
        (‖T n 1 - A 1‖ * ‖A f‖ +
          (‖T n 1 * A 1‖ + 1) *
            Metric.modulusOfContinuity f (korovkinModulusScale (T n) A)) := by
  have hM : 0 < korovkinConst A := korovkinConst_pos hA_pos
  calc ‖T n f - A f‖
      = korovkinConst A * ((korovkinConst A)⁻¹ * ‖T n f - A f‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hM.ne', one_mul]
    _ ≤ korovkinConst A * ‖(T n f - A f) * A 1‖ :=
        mul_le_mul_of_nonneg_left (inv_korovkinConst_mul_norm_sub_le T A hA_pos f n) hM.le
    _ ≤ korovkinConst A *
        (‖T n 1 - A 1‖ * ‖A f‖ +
          (‖T n 1 * A 1‖ + 1) *
            Metric.modulusOfContinuity f (korovkinModulusScale (T n) A)) :=
        mul_le_mul_of_nonneg_left
          (norm_sub_mul_one_le hK hK_conv hK_nonneg T A hT_wn hT_mono hA_wn hA_mono f n) hM.le

/-- Unital quantitative nonlinear Korovkin estimate: for unital weakly nonlinear monotone operators
$T_n, A : C(K, \mathbb{R}) \to C(X, \mathbb{R})$ on a compact convex subset
$K \subseteq \mathbb{R}_+^N$ and a compact space $X$,
$\|T_n(f) - A(f)\| \le 2 \omega\bigl(f, \mathrm{korovkinModulusScale}(T_n, A)\bigr)$ for all
$f \in C(K, \mathbb{R})$ and $n \in \mathbb{N}$. -/
theorem norm_sub_le_two_mul_modulusOfContinuity {N : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) (hK_conv : Convex ℝ K)
    (hK_nonneg : ∀ y ∈ K, ∀ k : Fin N, 0 ≤ y k)
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (T : ℕ → C(K, ℝ) → C(X, ℝ)) (A : C(K, ℝ) → C(X, ℝ))
    (hT_wn : ∀ n, IsWeaklyNonlinear (T n)) (hT_mono : ∀ n, Monotone (T n))
    (hA_wn : IsWeaklyNonlinear A) (hA_mono : Monotone A)
    (hTn1 : ∀ n, IsUnital (T n)) (hA1 : IsUnital A) (f : C(K, ℝ)) (n : ℕ) :
    ‖T n f - A f‖ ≤
      2 * Metric.modulusOfContinuity f (korovkinModulusScale (T n) A) := by
  rcases isEmpty_or_nonempty X with hEmpty | hNonempty
  · have hnorm0 : ‖T n f - A f‖ ≤ 0 :=
      (ContinuousMap.norm_le _ le_rfl).mpr fun x ↦ isEmptyElim x
    exact hnorm0.trans
      (mul_nonneg zero_le_two (Metric.modulusOfContinuity_nonneg f _))
  · have hA_pos : ∀ x : X, 0 < A 1 x := fun x ↦ by
      rw [hA1.map_one]
      exact zero_lt_one
    have hmain := norm_sub_le_korovkin_quantitative hK hK_conv hK_nonneg T A
      hT_wn hT_mono hA_wn hA_mono hA_pos f n
    rw [korovkinConst_of_isUnital hA1, (hTn1 n).map_one, hA1.map_one, sub_self, norm_zero,
      zero_mul, zero_add, mul_one, norm_one] at hmain
    linarith

end Theorem2

attribute [nolint defsWithUnderscore]
  coordProj sumCoordProjSq korovkinConst korovkinQuadExpr korovkinModulusScale

end Papers.arxiv_2302_04779
