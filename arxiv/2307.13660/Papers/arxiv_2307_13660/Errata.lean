module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladyslav Oles, "Computing the
   Gromov--Hausdorff distance using gradient methods", arXiv:2307.13660 (v4),
   https://arxiv.org/abs/2307.13660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_13660.Defs
public import Papers.arxiv_2307_13660.FrankWolfe
public import Papers.arxiv_2307_13660.StationaryPoints
public import Papers.arxiv_2307_13660.Nonconvexity
public import Papers.arxiv_2307_13660.ModelSpaces
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Counterexamples for Unguarded Theorem 3, Un-Doubled Theorem 4, and Hemisphere Covering Bound

This module formalizes three explicit mathematical counterexamples demonstrating why the repairs
incorporated into `Papers.arxiv_2307_13660.StationaryPoints`,
`Papers.arxiv_2307_13660.Nonconvexity`, and `Papers.arxiv_2307_13660.ModelSpaces` are
necessary for `arXiv:2307.13660v4`:

1. **Unguarded Theorem 3 (`sections/3_minimization.tex` lines 22--27)**:
   Without a non-degeneracy hypothesis such as `NonDegenerateGradDiff` on
   $(\mathbf{S}^*, \mathbf{Y}, c)$, the linear minimization subproblem
   $\min_{\mathbf{S} \in \mathcal{S}} \langle \mathbf{S}, \nabla\sigma_c(\mathbf{S}^*) \rangle$ can
   fail to have a unique solution for **every** metric on $X$ (hence with probability $1$ under
   every continuous pairwise distance distribution on $X$). Specifically, for any finite metric
   space $X$ with $|X| \ge 2$, the two-point discrete space $Y = \mathrm{Fin}\,2$ with
   $d_Y(0, 1) = 1$, $c = 2$, and the bi-mapping polytope centroid
   $\mathbf{S}^* = \mathrm{centroidBiMapping}\,X\,(\mathrm{Fin}\,2) \in \mathcal{S}$, the
   upper-left block of $\nabla\sigma_2(\mathbf{S}^*)$ has constant rows
   (`gradRelaxObj_centroid_finTwo_const_row`), so the set of linear minimizers over $\mathcal{S}$
   is never a subsingleton (`counterexample_thm_one_minimizer`).

2. **Omitted factor of $2$ in Theorem 4 (`sections/3_minimization.tex` line 60 vs.
   `sections/A_proofs.tex` line 195)**:
   On $X = \mathrm{Fin}\,2$ and $Y = \mathrm{Fin}\,2$ with $d_X(0, 1) = d_Y(0, 1) = 1$ at
   $c = 100$, we have $d_{\max} = 1$, $\|\mathbf{W}\|_1 = \|\mathbf{W}\|_2^2 = 4$, and
   $p_{\max} < 910$, making the un-doubled radicand
   $16(n + m)^4 + (c^{d_{\max}} + c^{-d_{\max}} - 2)p_{\max} -
   \frac{16}{(n + m)^4}\|c^{\mathbf{W}}\|_1^2\|c^{-\mathbf{W}}\|_1^2$ from
   `sections/3_minimization.tex` (line 60) strictly negative
   (`undoubledRadicand_finTwo_hundred_lt_zero`), so the real square root is not even defined
   there, while $\mathrm{nconv}(\sigma_{100}) > 1/4$ (`nconv_finTwo_hundred_gt_quarter`).
   Moreover, restricting strictly to parameters with nonnegative un-doubled radicand still
   does not save the un-doubled bound: on $X = \mathrm{Fin}\,2$ (discrete $0$-$1$ metric) and
   $Y = \mathrm{DiscreteQuarterFin6}$ (a $6$-point discrete metric space with distance $1/4$),
   $d_{\max} = 1$, $p_{\max} > 5467$, and the un-doubled radicand is strictly positive at
   $c = 16$ and strictly negative at $c = 256$; hence by continuity there exists $c \in [16, 256]$
   where the un-doubled radicand equals $0 \ge 0$, giving the genuine real solution $\alpha = 0$
   while $0 < \mathrm{nconv}(\sigma_c)$ (`counterexample_thm_nonconvexity_undoubled`). With the
   doubled exponent $2d_{\max}$ derived in `sections/A_proofs.tex` (line 195), the radicand on
   $X = \mathrm{Fin}\,2, Y = \mathrm{Fin}\,2$ at $c = 100$ is strictly positive and yields a
   valid $\alpha \in [0, 1/2)$ satisfying $\mathrm{nconv}(\sigma_{100}) \le \alpha$
   (`corrected_thm_nonconvexity_finTwo_hundred`).

3. **Cosine-angle formula and covering-radius upper bound (`sections/4_numerical.tex`
   lines 71--79)**:
   Line 71--72 equates $|\cos\angle\mathbf{x}\mathbf{y}\mathbf{z}|$ with the unnormalized inner
   product $|\langle \mathbf{x} - \mathbf{y}, \mathbf{y} - \mathbf{z}\rangle| =
   \sin\theta_i |\sin\theta_i - \sin\theta| \cos(\varphi - \varphi_j(\theta_i))$, whereas the
   exact inner product is $\sin\theta_i (\sin\theta - \sin\theta_i)(1 - \cos(\varphi - \varphi_j))$
   (`inner_spherePoint_diff_eq`, refuted at $\theta = \pi / 4, \theta_i = \pi / 6, \varphi =
   \varphi_j = 0$ by `counterexample_hemisphere_inner_formula`). Substituting the resulting
   expression into line 79 introduces an extra factor of
   $2\sin\theta_i\sqrt{1 - \cos(\delta/2)}\sqrt{1 - \cos(\delta/(2\sin\theta_i))}$ in the cross
   term, so the stated upper bound on $\varepsilon^2$ fails at $\delta = \pi / 6$,
   $\theta_i = \pi / 4$, $\theta = \pi / 3$, $\varphi = 0$, $\varphi_j = \delta / (2\sin\theta_i)$
   (`counterexample_hemisphere_net_bound`).

## Main declarations

- `Papers.arxiv_2307_13660.centroidBiMapping`: centroid matrix $\mathbf{S}^* \in \mathcal{S}$
  with uniform rows $1/|Y|$ in the $X \times Y$ block and $1/|X|$ in the $Y \times X$ block.
- `Papers.arxiv_2307_13660.gradRelaxObjOfDist_centroid_finTwo_const_row`,
  `Papers.arxiv_2307_13660.gradRelaxObj_centroid_finTwo_const_row`: row constancy of
  $\nabla\sigma_c(\mathbf{S}^*)$ on $X \times \mathrm{Fin}\,2$ for arbitrary pairwise distances
  on $X$.
- `Papers.arxiv_2307_13660.not_nonDegenerateGradDiff_centroid_finTwo`,
  `Papers.arxiv_2307_13660.counterexample_thm_one_minimizer`: failure of `NonDegenerateGradDiff`
  and non-subsingleton linear minimizer set for every metric space $X$ with $2 \le |X|$.
- `Papers.arxiv_2307_13660.DiscreteQuarterFin6`,
  `Papers.arxiv_2307_13660.undoubledRadicand_finTwo_hundred_lt_zero`,
  `Papers.arxiv_2307_13660.counterexample_thm_nonconvexity_undoubled`,
  `Papers.arxiv_2307_13660.corrected_thm_nonconvexity_finTwo_hundred`: explicit refutations of
  the un-doubled exponent in Theorem 4 (negative radicand on `Fin 2 × Fin 2` at $c = 100$ and
  non-totalized zero-radicand counterexample on `Fin 2 × DiscreteQuarterFin6`) and verification of
  the corrected bound with strictly positive doubled radicand.
- `Papers.arxiv_2307_13660.inner_spherePoint_diff_eq`,
  `Papers.arxiv_2307_13660.counterexample_hemisphere_inner_formula`,
  `Papers.arxiv_2307_13660.counterexample_hemisphere_net_bound`: explicit refutations of the
  cosine-angle formula (`sections/4_numerical.tex` line 72) and covering-radius bound (line 79).
-/

public section

open Filter Metric Set
open scoped Matrix InnerProductSpace

namespace Papers.arxiv_2307_13660

/-! ### 1. Two-Point Discrete Metric Space and Bi-Mapping Polytope Centroid -/

section CentroidAndDiscreteFinTwo

variable {X Y : Type*}

/-- Scoped discrete $0$-$1$ metric on `Fin 2` with `dist 0 1 = 1`. -/
@[nolint defsWithUnderscore]
scoped instance instMetricSpaceFin2 : MetricSpace (Fin 2) where
  dist i j := if i = j then 0 else 1
  dist_self i := by simp
  dist_comm i j := by simp [eq_comm]
  dist_triangle i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> norm_num
  eq_of_dist_eq_zero {i j} h := by
    by_contra hne
    simp [hne] at h

private lemma discreteFin2_dist_zero_one : dist (0 : Fin 2) 1 = 1 := rfl

private lemma discreteFin2_dist_one_zero : dist (1 : Fin 2) 0 = 1 := rfl

/-- Centroid matrix $\mathbf{S}^* = \mathrm{diag}\big(\frac{1}{|Y|}\mathbf{1}_{X \times Y},\,
\frac{1}{|X|}\mathbf{1}_{Y \times X}\big) \in \mathcal{S}$ of the bi-mapping polytope. -/
@[nolint defsWithUnderscore, expose]
noncomputable def centroidBiMapping (X Y : Type*) [Fintype X] [Fintype Y] :
    Matrix (X ⊕ Y) (Y ⊕ X) ℝ :=
  blockMatrixOfPair
    (Matrix.of fun _ _ ↦ (1 : ℝ) / Fintype.card Y)
    (Matrix.of fun _ _ ↦ (1 : ℝ) / Fintype.card X)

/-- Definitional formula for `centroidBiMapping`. -/
theorem centroidBiMapping_def (X Y : Type*) [Fintype X] [Fintype Y] :
    centroidBiMapping X Y =
      blockMatrixOfPair
        (Matrix.of fun _ _ ↦ (1 : ℝ) / Fintype.card Y)
        (Matrix.of fun _ _ ↦ (1 : ℝ) / Fintype.card X) :=
  rfl

@[simp]
theorem centroidBiMapping_inl_inl [Fintype X] [Fintype Y] (x : X) (y : Y) :
    centroidBiMapping X Y (Sum.inl x) (Sum.inl y) = (1 : ℝ) / Fintype.card Y :=
  rfl

@[simp]
theorem centroidBiMapping_inl_inr [Fintype X] [Fintype Y] (x x' : X) :
    centroidBiMapping X Y (Sum.inl x) (Sum.inr x') = 0 :=
  rfl

@[simp]
theorem centroidBiMapping_inr_inl [Fintype X] [Fintype Y] (y y' : Y) :
    centroidBiMapping X Y (Sum.inr y) (Sum.inl y') = 0 :=
  rfl

@[simp]
theorem centroidBiMapping_inr_inr [Fintype X] [Fintype Y] (y : Y) (x : X) :
    centroidBiMapping X Y (Sum.inr y) (Sum.inr x) = (1 : ℝ) / Fintype.card X :=
  rfl

/-- For finite nonempty spaces $X, Y$, `centroidBiMapping X Y` lies in the bi-mapping polytope
$\mathcal{S}$. -/
theorem centroidBiMapping_mem_biMappingPolytope (X Y : Type*) [Fintype X] [Fintype Y]
    [Nonempty X] [Nonempty Y] :
    centroidBiMapping X Y ∈ biMappingPolytope X Y := by
  have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hY : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [centroidBiMapping_def, blockMatrixOfPair_mem_biMappingPolytope_iff]
  refine ⟨fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _),
    fun _ _ ↦ div_nonneg zero_le_one (Nat.cast_nonneg _), fun _ ↦ ?_, fun _ ↦ ?_⟩
  · simp [Finset.sum_const, nsmul_eq_mul, hY]
  · simp [Finset.sum_const, nsmul_eq_mul, hX]

/-! ### 2. Counterexample 1 to Unguarded Theorem 3 (`thm:one_minimizer`) -/

private lemma term1_centroid_finTwo [Fintype X] (dX : Matrix X X ℝ) (c : ℝ) (x : X) (y : Fin 2) :
    (entrywisePow c (blockVOfDist dX (Fin 2)) * centroidBiMapping X (Fin 2) *
      entrywisePow c (-blockUOfDist dX (Fin 2))) (Sum.inl x) (Sum.inl y) =
      ((1 : ℝ) / 2) * ∑ x' : X, c ^ dX x x' * (∑ y' : Fin 2, c ^ (-dist y' y)) +
        (1 / (Fintype.card X : ℝ)) * ∑ _y' : Fin 2, ∑ _x' : X, (1 : ℝ) := by
  simp only [Matrix.mul_apply, entrywisePow_apply, Matrix.neg_apply, Fintype.sum_sum_type,
    blockVOfDist_def, blockUOfDist_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, distMatrix_apply, centroidBiMapping_inl_inl,
    centroidBiMapping_inl_inr, centroidBiMapping_inr_inl, centroidBiMapping_inr_inr,
    Fintype.card_fin, Nat.cast_ofNat, neg_zero, Real.rpow_zero, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, one_mul, mul_one, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun y' _ ↦ by ring
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

private lemma term2_centroid_finTwo [Fintype X] (dX : Matrix X X ℝ) (c : ℝ) (x : X) (y : Fin 2) :
    (entrywisePow c (-blockVOfDist dX (Fin 2)) * centroidBiMapping X (Fin 2) *
      entrywisePow c (blockUOfDist dX (Fin 2))) (Sum.inl x) (Sum.inl y) =
      ((1 : ℝ) / 2) * ∑ x' : X, c ^ (-dX x x') * (∑ y' : Fin 2, c ^ dist y' y) +
        (1 / (Fintype.card X : ℝ)) * ∑ _y' : Fin 2, ∑ _x' : X, (1 : ℝ) := by
  simp only [Matrix.mul_apply, entrywisePow_apply, Matrix.neg_apply, Fintype.sum_sum_type,
    blockVOfDist_def, blockUOfDist_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, distMatrix_apply, centroidBiMapping_inl_inl,
    centroidBiMapping_inl_inr, centroidBiMapping_inr_inl, centroidBiMapping_inr_inr,
    Fintype.card_fin, Nat.cast_ofNat, neg_zero, Real.rpow_zero, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, one_mul, mul_one, Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun y' _ ↦ by ring
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

private lemma term3_centroid_finTwo [Fintype X] (dX : Matrix X X ℝ) (c : ℝ) (x : X) (y : Fin 2) :
    (entrywisePow c (blockWOfDist dX (Fin 2)) * centroidBiMapping X (Fin 2) *
      entrywisePow c (-blockWOfDist dX (Fin 2)))ᵀ (Sum.inl x) (Sum.inl y) =
      ((1 : ℝ) / 2) * ∑ _y' : Fin 2, ∑ _x' : X, (1 : ℝ) +
        (1 / (Fintype.card X : ℝ)) *
          ∑ x' : X, (∑ y' : Fin 2, c ^ dist y y') * c ^ (-dX x' x) := by
  simp only [Matrix.transpose_apply, Matrix.mul_apply, entrywisePow_apply, Matrix.neg_apply,
    Fintype.sum_sum_type, blockWOfDist_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, distMatrix_apply, centroidBiMapping_inl_inl,
    centroidBiMapping_inl_inr, centroidBiMapping_inr_inl, centroidBiMapping_inr_inr,
    Fintype.card_fin, Nat.cast_ofNat, neg_zero, Real.rpow_zero, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, one_mul, mul_one, Finset.sum_mul]
  congr 1
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun y' _ ↦ by ring

private lemma term4_centroid_finTwo [Fintype X] (dX : Matrix X X ℝ) (c : ℝ) (x : X) (y : Fin 2) :
    (entrywisePow c (-blockWOfDist dX (Fin 2)) * centroidBiMapping X (Fin 2) *
      entrywisePow c (blockWOfDist dX (Fin 2)))ᵀ (Sum.inl x) (Sum.inl y) =
      ((1 : ℝ) / 2) * ∑ _y' : Fin 2, ∑ _x' : X, (1 : ℝ) +
        (1 / (Fintype.card X : ℝ)) *
          ∑ x' : X, (∑ y' : Fin 2, c ^ (-dist y y')) * c ^ dX x' x := by
  simp only [Matrix.transpose_apply, Matrix.mul_apply, entrywisePow_apply, Matrix.neg_apply,
    Fintype.sum_sum_type, blockWOfDist_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, distMatrix_apply, centroidBiMapping_inl_inl,
    centroidBiMapping_inl_inr, centroidBiMapping_inr_inl, centroidBiMapping_inr_inr,
    Fintype.card_fin, Nat.cast_ofNat, neg_zero, Real.rpow_zero, mul_zero,
    Finset.sum_const_zero, add_zero, zero_add, one_mul, mul_one, Finset.sum_mul]
  congr 1
  · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  · simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ ↦ Finset.sum_congr rfl fun y' _ ↦ by ring

/-- For **every** pairwise distance matrix $d_X \in \mathbb{R}^{X \times X}$ on $X$, every $c \in
\mathbb{R}$, and every $x \in X$, the upper-left row $x$ of $\nabla\sigma_c(\mathbf{S}^*)$ at
$\mathbf{S}^* = \mathrm{centroidBiMapping}\,X\,(\mathrm{Fin}\,2)$ takes the same value in columns
$0$ and $1$. -/
theorem gradRelaxObjOfDist_centroid_finTwo_const_row [Fintype X]
    (dX : Matrix X X ℝ) (c : ℝ) (x : X) :
    gradRelaxObjOfDist dX (Fin 2) c (centroidBiMapping X (Fin 2)) (Sum.inl x) (Sum.inl 0) =
      gradRelaxObjOfDist dX (Fin 2) c (centroidBiMapping X (Fin 2)) (Sum.inl x) (Sum.inl 1) := by
  have h1 : ∀ a : ℝ, (∑ y' : Fin 2, c ^ (a * dist y' 0)) = ∑ y' : Fin 2, c ^ (a * dist y' 1) := by
    intro a
    simp only [Fin.sum_univ_two, dist_self, discreteFin2_dist_one_zero, discreteFin2_dist_zero_one,
      mul_zero, add_comm]
  have h2 : ∀ a : ℝ, (∑ y' : Fin 2, c ^ (a * dist 0 y')) = ∑ y' : Fin 2, c ^ (a * dist 1 y') := by
    intro a
    simp only [Fin.sum_univ_two, dist_self, discreteFin2_dist_zero_one, discreteFin2_dist_one_zero,
      mul_zero, add_comm]
  have hneg1 : (∑ y' : Fin 2, c ^ (-dist y' 0)) = ∑ y' : Fin 2, c ^ (-dist y' 1) := by
    simpa [neg_one_mul] using h1 (-1)
  have hpos1 : (∑ y' : Fin 2, c ^ dist y' 0) = ∑ y' : Fin 2, c ^ dist y' 1 := by
    simpa [one_mul] using h1 1
  have hpos2 : (∑ y' : Fin 2, c ^ dist 0 y') = ∑ y' : Fin 2, c ^ dist 1 y' := by
    simpa [one_mul] using h2 1
  have hneg2 : (∑ y' : Fin 2, c ^ (-dist 0 y')) = ∑ y' : Fin 2, c ^ (-dist 1 y') := by
    simpa [neg_one_mul] using h2 (-1)
  simp only [gradRelaxObjOfDist_def, Matrix.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.transpose_add, term1_centroid_finTwo, term2_centroid_finTwo, term3_centroid_finTwo,
    term4_centroid_finTwo, hneg1, hpos1, hpos2, hneg2]

/-- For **every** pseudometric space $X$, every $c \in \mathbb{R}$, and every $x \in X$, the
gradient $\nabla\sigma_c(\mathbf{S}^*)$ at the centroid $\mathbf{S}^* =
\mathrm{centroidBiMapping}\,X\,(\mathrm{Fin}\,2)$ satisfies
$\nabla\sigma_c(\mathbf{S}^*)_{(x, 0)} = \nabla\sigma_c(\mathbf{S}^*)_{(x, 1)}$. -/
theorem gradRelaxObj_centroid_finTwo_const_row (X : Type*) [Fintype X] [PseudoMetricSpace X]
    (c : ℝ) (x : X) :
    gradRelaxObj X (Fin 2) c (centroidBiMapping X (Fin 2)) (Sum.inl x) (Sum.inl 0) =
      gradRelaxObj X (Fin 2) c (centroidBiMapping X (Fin 2)) (Sum.inl x) (Sum.inl 1) := by
  rw [← gradRelaxObjOfDist_distMatrix]
  exact gradRelaxObjOfDist_centroid_finTwo_const_row (distMatrix X) c x

/-- For every finite nonempty type $X$, the centroid $\mathbf{S}^* =
\mathrm{centroidBiMapping}\,X\,(\mathrm{Fin}\,2)$ violates the non-degeneracy condition
`NonDegenerateGradDiff X (Fin 2) 2 S*`. -/
theorem not_nonDegenerateGradDiff_centroid_finTwo (X : Type*) [Fintype X] [Nonempty X] :
    ¬ NonDegenerateGradDiff X (Fin 2) 2 (centroidBiMapping X (Fin 2)) := by
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  intro hnd
  obtain ⟨dX, _, _, hne⟩ := hnd (Sum.inl x₀) (Sum.inl 0) (Sum.inl 1)
    (activeCol_inl_inl x₀ 0) (activeCol_inl_inl x₀ 1)
    (Sum.inl.inj.mt (by decide))
  exact hne (gradRelaxObjOfDist_centroid_finTwo_const_row dX 2 x₀)

/-- **Counterexample 1 to unguarded Theorem 3 (`sections/3_minimization.tex`
lines 22--27)**: for **every** finite metric space $X$ with
$2 \le |X|$, $Y = \mathrm{Fin}\,2$ with $d_Y(0, 1) = 1$, $c = 2 > 1$, and
$\mathbf{S}^* = \mathrm{centroidBiMapping}\,X\,(\mathrm{Fin}\,2) \in \mathcal{S}$, the set of
linear minimizers $\argmin_{\mathbf{D} \in \mathcal{S}} \langle \mathbf{D},
\nabla\sigma_2(\mathbf{S}^*) \rangle$ contains at least two distinct vertices and is therefore
not a subsingleton—regardless of the metric on $X$. -/
theorem counterexample_thm_one_minimizer (X : Type*) [Fintype X] [MetricSpace X]
    (hcard : 2 ≤ Fintype.card X) :
    ¬ {S ∈ biMappingPolytope X (Fin 2) |
        IsMinOn (fun D ↦ frobInner D (gradRelaxObj X (Fin 2) 2 (centroidBiMapping X (Fin 2))))
          (biMappingPolytope X (Fin 2)) S}.Subsingleton := by
  classical
  have hX_ne : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀⟩ := hX_ne
  have : Nonempty X := ⟨x₀⟩
  let S_star := centroidBiMapping X (Fin 2)
  let G := gradRelaxObj X (Fin 2) 2 S_star
  obtain ⟨R₀, hR₀_vert, hR₀_min⟩ :=
    exists_vertex_isMinOn_frobInner_grad (X := X) (Y := Fin 2) 2 S_star
  let fg₀ := (mappingPairEquivBiMappingVertices X (Fin 2)).symm ⟨R₀, hR₀_vert⟩
  have hfg₀_eq : mappingPairToMatrix fg₀ = R₀ := by
    rw [← mappingPairEquivBiMappingVertices_apply]
    exact congrArg Subtype.val
      ((mappingPairEquivBiMappingVertices X (Fin 2)).apply_symm_apply ⟨R₀, hR₀_vert⟩)
  let f₁ : X → Fin 2 := fun x ↦ if fg₀.1 x = 0 then 1 else 0
  let R₁ := mappingPairToMatrix (f₁, fg₀.2)
  have hR₁_mem : R₁ ∈ biMappingPolytope X (Fin 2) :=
    biMappingVertices_subset_biMappingPolytope X (Fin 2)
      (mappingPairToMatrix_mem_biMappingVertices _)
  have hfrob_pair : ∀ (f : X → Fin 2) (g : Fin 2 → X),
      frobInner (mappingPairToMatrix (f, g)) G =
        (∑ x : X, G (Sum.inl x) (Sum.inl (f x))) +
          (∑ y : Fin 2, G (Sum.inr y) (Sum.inr (g y))) := by
    intro f g
    simp only [frobInner_def, Fintype.sum_sum_type, Fin.sum_univ_two, mappingPairToMatrix_def,
      blockMatrixOfPair_inl_inl, blockMatrixOfPair_inl_inr, blockMatrixOfPair_inr_inl,
      blockMatrixOfPair_inr_inr, oneHotMatrix_apply, zero_mul, Finset.sum_const_zero, add_zero,
      zero_add]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ ↦ ?_) ?_
    · rcases Fin.exists_fin_two.mp ⟨f x, rfl⟩ with h | h <;> simp [h]
    · simp
  have hrow_eq :
      ∀ x : X, G (Sum.inl x) (Sum.inl (f₁ x)) = G (Sum.inl x) (Sum.inl (fg₀.1 x)) := by
    intro x
    dsimp [f₁, G, S_star]
    rcases Fin.exists_fin_two.mp ⟨fg₀.1 x, rfl⟩ with hfx | hfx
    · simp [hfx, gradRelaxObj_centroid_finTwo_const_row X 2 x]
    · simp [hfx, gradRelaxObj_centroid_finTwo_const_row X 2 x]
  have hval_eq : frobInner R₁ G = frobInner R₀ G := by
    rw [← hfg₀_eq]
    change frobInner (mappingPairToMatrix (f₁, fg₀.2)) G = frobInner (mappingPairToMatrix fg₀) G
    rw [hfrob_pair, hfrob_pair]
    simp_rw [hrow_eq]
    rfl
  have hR₁_min : IsMinOn (fun D ↦ frobInner D G) (biMappingPolytope X (Fin 2)) R₁ := by
    intro D hD
    change frobInner R₁ G ≤ frobInner D G
    rw [hval_eq]
    exact hR₀_min hD
  intro hsub
  have heq : R₀ = R₁ := hsub ⟨hR₀_vert.1, hR₀_min⟩ ⟨hR₁_mem, hR₁_min⟩
  have hentry := congrFun (congrFun heq (Sum.inl x₀)) (Sum.inl (fg₀.1 x₀))
  rw [← hfg₀_eq] at hentry
  dsimp [R₁, f₁] at hentry
  simp only [mappingPairToMatrix_def, blockMatrixOfPair_inl_inl, oneHotMatrix_apply, ↓reduceIte]
    at hentry
  rcases Fin.exists_fin_two.mp ⟨fg₀.1 x₀, rfl⟩ with hfx | hfx
  · simp [hfx] at hentry
  · simp [hfx] at hentry

/-! ### 3. Counterexample 2 to Omitted Factor of 2 in Theorem 4 (`thm:nonconvexity`) -/

private lemma diam_finTwo : Metric.diam (Set.univ : Set (Fin 2)) = 1 := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le zero_le_one fun x _ y _ ↦ ?_
    fin_cases x <;> fin_cases y <;>
      simp [discreteFin2_dist_zero_one, discreteFin2_dist_one_zero]
  · simpa [discreteFin2_dist_zero_one] using
      Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
        (Set.mem_univ (0 : Fin 2)) (Set.mem_univ (1 : Fin 2))

/-- Maximum diameter
$d_{\max} = \max\{\mathrm{diam}(\mathrm{Fin}\,2), \mathrm{diam}(\mathrm{Fin}\,2)\} = 1$
for the discrete two-point spaces. -/
theorem maxDiam_finTwo_finTwo : maxDiam (Fin 2) (Fin 2) = 1 := by
  simp [maxDiam_def, diam_finTwo]

private lemma entrywiseOneNorm_blockW_finTwo :
    entrywiseOneNorm (blockW (Fin 2) (Fin 2)) = 4 := by
  simp only [entrywiseOneNorm_def, Fintype.sum_sum_type, Fin.sum_univ_two, blockW_inl_inl,
    blockW_inl_inr, blockW_inr_inl, blockW_inr_inr, dist_self, discreteFin2_dist_zero_one,
    discreteFin2_dist_one_zero, abs_zero, abs_one]
  norm_num

private lemma entrywiseFrobNormSq_blockW_finTwo :
    entrywiseFrobNormSq (blockW (Fin 2) (Fin 2)) = 4 := by
  simp only [entrywiseFrobNormSq_def, Fintype.sum_sum_type, Fin.sum_univ_two, blockW_inl_inl,
    blockW_inl_inr, blockW_inr_inl, blockW_inr_inr, dist_self, discreteFin2_dist_zero_one,
    discreteFin2_dist_one_zero]
  norm_num

/-- Exact value of the parameter $p_{\max}$ on $X = \mathrm{Fin}\,2, Y = \mathrm{Fin}\,2$. -/
theorem nonconvCoeff_finTwo_finTwo :
    nonconvCoeff (Fin 2) (Fin 2) = (2 * Real.sqrt 2 + 4) * 16 * Real.sqrt 48 + 6 := by
  have hcard : (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) = 4 := by norm_num
  rw [nonconvCoeff_def, maxDiam_finTwo_finTwo, entrywiseFrobNormSq_blockW_finTwo,
    entrywiseOneNorm_blockW_finTwo, hcard, div_one]
  norm_num

private lemma nonconvCoeff_finTwo_finTwo_bounds :
    500 < nonconvCoeff (Fin 2) (Fin 2) ∧ nonconvCoeff (Fin 2) (Fin 2) < 910 := by
  rw [nonconvCoeff_finTwo_finTwo]
  have h2_gt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' zero_lt_two]
    norm_num
  have h48_gt : 6 < Real.sqrt 48 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h48_lt : Real.sqrt 48 < 7 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> nlinarith

private lemma entrywiseOneNorm_pow_blockW_finTwo {c : ℝ} (hc : 0 < c) :
    entrywiseOneNorm (entrywisePow c (blockW (Fin 2) (Fin 2))) = 4 * c + 12 := by
  have hc_nonneg : 0 ≤ c := hc.le
  simp only [entrywiseOneNorm_def, entrywisePow_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
    blockW_inl_inl, blockW_inl_inr, blockW_inr_inl, blockW_inr_inr, dist_self,
    discreteFin2_dist_zero_one, discreteFin2_dist_one_zero, Real.rpow_zero, Real.rpow_one,
    abs_one, abs_of_nonneg hc_nonneg]
  ring

private lemma entrywiseOneNorm_pow_neg_blockW_finTwo {c : ℝ} (hc : 0 < c) :
    entrywiseOneNorm (entrywisePow c (-blockW (Fin 2) (Fin 2))) = 4 * c⁻¹ + 12 := by
  have hinv_nonneg : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  simp only [entrywiseOneNorm_def, entrywisePow_apply, Matrix.neg_apply, Fintype.sum_sum_type,
    Fin.sum_univ_two, blockW_inl_inl, blockW_inl_inr, blockW_inr_inl, blockW_inr_inr, dist_self,
    discreteFin2_dist_zero_one, discreteFin2_dist_one_zero, neg_zero, Real.rpow_zero,
    Real.rpow_neg_one, abs_one, abs_of_nonneg hinv_nonneg]
  ring

private noncomputable def negQuadTestMatrixOf {Y : Type*} [DecidableEq Y] (y₀ : Y) :
    Matrix (Fin 2 ⊕ Y) (Y ⊕ Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = Sum.inl 0 ∧ j = Sum.inl y₀ then 1
    else if i = Sum.inl 1 ∧ j = Sum.inl y₀ then -1
    else 0

private lemma relaxObj_negQuadTestMatrixOf {Y : Type*} [Fintype Y] [DecidableEq Y]
    [PseudoMetricSpace Y] (y₀ : Y) (c : ℝ) :
    relaxObj (Fin 2) Y c (negQuadTestMatrixOf y₀) = -2 * (c + c⁻¹ - 2) := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hquad :=
    quadForm_relaxHessian_eq_two_relaxObj (X := Fin 2) (Y := Y) c (negQuadTestMatrixOf y₀)
  let p₀ : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2) := (Sum.inl 0, Sum.inl y₀)
  let p₁ : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2) := (Sum.inl 1, Sum.inl y₀)
  have hp01 : p₀ ≠ p₁ := by
    intro h
    have := congrArg Prod.fst h
    simp [p₀, p₁] at this
  have hM_eq : ∀ p : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2),
      negQuadTestMatrixOf y₀ p.1 p.2 =
        if p = p₀ then 1 else if p = p₁ then -1 else 0 := by
    intro ⟨i, j⟩
    simp only [negQuadTestMatrixOf, Matrix.of_apply, Prod.mk.injEq, p₀, p₁]
  have hsum_inner : ∀ p : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2),
      (∑ q : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2),
        relaxHessian (Fin 2) Y c p q * negQuadTestMatrixOf y₀ q.1 q.2) =
        relaxHessian (Fin 2) Y c p p₀ - relaxHessian (Fin 2) Y c p p₁ := by
    intro p
    simp_rw [hM_eq]
    rw [Finset.sum_eq_add p₀ p₁ hp01
      (fun q _ ⟨hq0, hq1⟩ ↦ by simp [hq0, hq1])
      (fun h ↦ absurd (Finset.mem_univ p₀) h)
      (fun h ↦ absurd (Finset.mem_univ p₁) h)]
    simp [hp01.symm, sub_eq_add_neg]
  have hcalc :
      (∑ p : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2), ∑ q : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2),
        negQuadTestMatrixOf y₀ p.1 p.2 * relaxHessian (Fin 2) Y c p q *
          negQuadTestMatrixOf y₀ q.1 q.2) = -4 * (c + c⁻¹ - 2) := by
    have hre :
        (∑ p : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2), ∑ q : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2),
          negQuadTestMatrixOf y₀ p.1 p.2 * relaxHessian (Fin 2) Y c p q *
            negQuadTestMatrixOf y₀ q.1 q.2) =
          ∑ p : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2),
            negQuadTestMatrixOf y₀ p.1 p.2 *
              (relaxHessian (Fin 2) Y c p p₀ - relaxHessian (Fin 2) Y c p p₁) := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← hsum_inner p, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hre]
    simp_rw [hM_eq]
    rw [Finset.sum_eq_add p₀ p₁ hp01
      (fun p _ ⟨hp0, hp1⟩ ↦ by simp [hp0, hp1])
      (fun h ↦ absurd (Finset.mem_univ p₀) h)
      (fun h ↦ absurd (Finset.mem_univ p₁) h)]
    simp only [↓reduceIte, hp01.symm, one_mul, neg_one_mul]
    simp only [p₀, p₁, relaxHessian_apply, blockV_inl_inl, blockU_inl_inl, blockW_inl_inl,
      dist_self, discreteFin2_dist_zero_one, discreteFin2_dist_one_zero, neg_zero,
      Real.rpow_zero, Real.rpow_one, Real.rpow_neg_one]
    ring
  linarith

private lemma negEigSum_finTwo_ge_of (Y : Type*) [Fintype Y] [Nonempty Y] [DecidableEq Y]
    [PseudoMetricSpace Y] (c : ℝ) :
    2 * (c + c⁻¹ - 2) ≤ negEigSum (Fin 2) Y c := by
  let y₀ : Y := Classical.arbitrary Y
  let M := negQuadTestMatrixOf y₀
  let hH := isHermitian_relaxHessian (Fin 2) Y c
  let v : EuclideanSpace ℝ ((Fin 2 ⊕ Y) × (Y ⊕ Fin 2)) := WithLp.toLp 2 fun p ↦ M p.1 p.2
  let coef : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2) → ℝ := fun r ↦ (hH.eigenvectorBasis.repr v).ofLp r
  have hv_repr : v = ∑ r, coef r • hH.eigenvectorBasis r :=
    (hH.eigenvectorBasis.sum_repr v).symm
  let p₀ : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2) := (Sum.inl 0, Sum.inl y₀)
  let p₁ : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2) := (Sum.inl 1, Sum.inl y₀)
  have hp01 : p₀ ≠ p₁ := by
    intro h
    have := congrArg Prod.fst h
    simp [p₀, p₁] at this
  have hM_eq : ∀ p : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2),
      M p.1 p.2 = if p = p₀ then 1 else if p = p₁ then -1 else 0 := by
    intro ⟨i, j⟩
    simp only [M, negQuadTestMatrixOf, Matrix.of_apply, Prod.mk.injEq, p₀, p₁]
  have hnorm_v : ∑ r, ‖coef r‖ ^ 2 = 2 := by
    have hparseval : ‖v‖ ^ 2 = ∑ r, ‖coef r‖ ^ 2 := by
      have h1 : ⟪v, v⟫_ℝ = ∑ r, ‖coef r‖ ^ 2 := by
        conv_lhs => rw [hv_repr]
        rw [hH.eigenvectorBasis.orthonormal.inner_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [Real.norm_eq_abs, sq]
      rwa [real_inner_self_eq_norm_sq] at h1
    have hv_sq : ‖v‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp only [v, RCLike.inner_apply, conj_trivial]
      have hsq : ∀ p : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2),
          M p.1 p.2 * M p.1 p.2 = if p = p₀ then 1 else if p = p₁ then 1 else 0 := by
        intro p
        rw [hM_eq p]
        split_ifs <;> ring
      simp_rw [hsq]
      rw [Finset.sum_eq_add p₀ p₁ hp01
        (fun p _ ⟨hp0, hp1⟩ ↦ by simp [hp0, hp1])
        (fun h ↦ absurd (Finset.mem_univ p₀) h)
        (fun h ↦ absurd (Finset.mem_univ p₁) h)]
      simp [hp01.symm]; norm_num
    linarith
  have hquad_spec :
      ⟪v, (relaxHessian (Fin 2) Y c).toEuclideanLin v⟫_ℝ =
        ∑ r, hH.eigenvalues r * ‖coef r‖ ^ 2 := by
    conv_lhs => rw [hv_repr]
    simpa using hH.inner_toEuclideanLin_sum_smul_eigenvectorBasis coef
  have hquad_val :
      ⟪v, (relaxHessian (Fin 2) Y c).toEuclideanLin v⟫_ℝ = -4 * (c + c⁻¹ - 2) := by
    rw [PiLp.inner_apply]
    simp only [v, RCLike.inner_apply, conj_trivial, WithLp.ofLp_toLp,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hq := quadForm_relaxHessian_eq_two_relaxObj (X := Fin 2) (Y := Y) c M
    have heq :
        (∑ x : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2),
          (∑ x_1 : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2),
            relaxHessian (Fin 2) Y c x x_1 * M x_1.1 x_1.2) * M x.1 x.2) =
        ∑ p : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2), ∑ q : (Fin 2 ⊕ Y) × (Y ⊕ Fin 2),
          M p.1 p.2 * relaxHessian (Fin 2) Y c p q * M q.1 q.2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    rw [heq, hq, relaxObj_negQuadTestMatrixOf y₀ c]
    ring
  have heig_ge : ∀ r, -negEigSum (Fin 2) Y c ≤ hH.eigenvalues r := by
    intro r
    have hle1 : -hH.eigenvalues r ≤ max (-hH.eigenvalues r) 0 := le_max_left _ 0
    have hle2 : max (-hH.eigenvalues r) 0 ≤ negEigSum (Fin 2) Y c := by
      rw [negEigSum_def]
      exact Finset.single_le_sum
        (f := fun i ↦ max (-((isHermitian_relaxHessian (Fin 2) Y c).eigenvalues i)) 0)
        (fun i _ ↦ le_max_right _ 0) (Finset.mem_univ r)
    linarith
  have hsum_ge :
      (-negEigSum (Fin 2) Y c) * ∑ r, ‖coef r‖ ^ 2 ≤
        ∑ r, hH.eigenvalues r * ‖coef r‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_right (heig_ge r) (sq_nonneg _)
  rw [hnorm_v, ← hquad_spec, hquad_val] at hsum_ge
  linarith

/-- Lower bound on the negative eigenvalue magnitude sum $\lambda^- \ge 2(c + c^{-1} - 2)$ on
$X = \mathrm{Fin}\,2, Y = \mathrm{Fin}\,2$ for every $c \in \mathbb{R}$. -/
theorem negEigSum_finTwo_ge (c : ℝ) :
    2 * (c + c⁻¹ - 2) ≤ negEigSum (Fin 2) (Fin 2) c :=
  negEigSum_finTwo_ge_of (Fin 2) c

/-- At $c = 100$, the normalized non-convexity measure on $X = \mathrm{Fin}\,2, Y = \mathrm{Fin}\,2$
satisfies $\mathrm{nconv}(\sigma_{100}) > 1/4$. -/
theorem nconv_finTwo_hundred_gt_quarter :
    (1 / 4 : ℝ) < nconv (Fin 2) (Fin 2) 100 := by
  have hneg_ge : 196 ≤ negEigSum (Fin 2) (Fin 2) 100 := by
    have h := negEigSum_finTwo_ge 100
    linarith [show (196 : ℝ) ≤ 2 * ((100 : ℝ) + (100 : ℝ)⁻¹ - 2) by norm_num]
  have hcard : (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) = 4 := by norm_num
  rw [nconv_eq_negEigSum (X := Fin 2) (Y := Fin 2) (by norm_num), hcard]
  have hden : 0 < 2 * negEigSum (Fin 2) (Fin 2) 100 + 8 * (4 : ℝ) ^ 2 := by linarith
  rw [lt_div_iff₀ hden]
  linarith

/-- Direct refutation of real well-definedness of `sections/3_minimization.tex` line 60 on
$X = \mathrm{Fin}\,2, Y = \mathrm{Fin}\,2$ at $c = 100$: the un-doubled radicand is strictly
negative (in fact $< 0$, around $-1.46 \times 10^6$), so its real square root is undefined
without totalization. -/
theorem undoubledRadicand_finTwo_hundred_lt_zero :
    16 * ((Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) ^ 4) +
      ((100 : ℝ) ^ maxDiam (Fin 2) (Fin 2) +
        (100 : ℝ) ^ (-maxDiam (Fin 2) (Fin 2)) - 2) *
        nonconvCoeff (Fin 2) (Fin 2) -
      (16 / ((Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) ^ 4)) *
        (entrywiseOneNorm (entrywisePow (100 : ℝ) (blockW (Fin 2) (Fin 2)))) ^ 2 *
        (entrywiseOneNorm (entrywisePow (100 : ℝ) (-blockW (Fin 2) (Fin 2)))) ^ 2 < 0 := by
  have hcard : (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) = 4 := by norm_num
  have hp_lt : nonconvCoeff (Fin 2) (Fin 2) < 910 := nonconvCoeff_finTwo_finTwo_bounds.2
  rw [hcard, maxDiam_finTwo_finTwo, entrywiseOneNorm_pow_blockW_finTwo (by norm_num),
    entrywiseOneNorm_pow_neg_blockW_finTwo (by norm_num)]
  simp only [Real.rpow_one, Real.rpow_neg_one]
  nlinarith

/-- Six-point discrete metric space with pairwise distance $1/4$ between distinct points. -/
@[ext]
structure DiscreteQuarterFin6 where
  /-- Underlying `Fin 6` index. -/
  val : Fin 6

attribute [nolint defsWithUnderscore] DiscreteQuarterFin6.val

/-- Decidable equality on `DiscreteQuarterFin6` inherited from `Fin 6`. -/
@[nolint defsWithUnderscore]
scoped instance instDecidableEqDiscreteQuarterFin6 : DecidableEq DiscreteQuarterFin6 :=
  fun x y ↦ decidable_of_iff (x.val = y.val) DiscreteQuarterFin6.ext_iff.symm

/-- Nonemptiness of `DiscreteQuarterFin6`. -/
scoped instance instNonemptyDiscreteQuarterFin6 : Nonempty DiscreteQuarterFin6 := ⟨⟨0⟩⟩

/-- Finiteness of `DiscreteQuarterFin6` via equivalence with `Fin 6`. -/
@[nolint defsWithUnderscore]
scoped instance instFintypeDiscreteQuarterFin6 : Fintype DiscreteQuarterFin6 :=
  Fintype.ofEquiv (Fin 6) ⟨fun i ↦ ⟨i⟩, fun y ↦ y.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Discrete metric with pairwise distance $1/4$ on `DiscreteQuarterFin6`. -/
@[nolint defsWithUnderscore]
noncomputable scoped instance instMetricSpaceDiscreteQuarterFin6 :
    MetricSpace DiscreteQuarterFin6 where
  dist i j := if i = j then 0 else 1 / 4
  dist_self i := by simp
  dist_comm i j := by simp [eq_comm]
  dist_triangle i j k := by
    by_cases hij : i = j <;> by_cases hjk : j = k <;> by_cases hik : i = k <;>
      simp_all
  eq_of_dist_eq_zero {i j} h := by
    by_contra hne
    simp [hne] at h

private lemma discreteQuarterFin6_dist_eq (y y' : DiscreteQuarterFin6) :
    dist y y' = if y = y' then 0 else 1 / 4 :=
  rfl

private lemma card_discreteQuarterFin6 : Fintype.card DiscreteQuarterFin6 = 6 :=
  (Fintype.card_congr
    ⟨DiscreteQuarterFin6.val, DiscreteQuarterFin6.mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩).trans
    (Fintype.card_fin 6)

private lemma diam_discreteQuarterFin6 :
    Metric.diam (Set.univ : Set DiscreteQuarterFin6) = 1 / 4 := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun y _ y' _ ↦ ?_
    rw [discreteQuarterFin6_dist_eq]
    split_ifs <;> norm_num
  · have h01 : (⟨0⟩ : DiscreteQuarterFin6) ≠ ⟨1⟩ := by decide
    have hd : dist (⟨0⟩ : DiscreteQuarterFin6) ⟨1⟩ = 1 / 4 := by
      simp [discreteQuarterFin6_dist_eq, h01]
    simpa [hd] using
      Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
        (Set.mem_univ (⟨0⟩ : DiscreteQuarterFin6)) (Set.mem_univ (⟨1⟩ : DiscreteQuarterFin6))

private lemma maxDiam_finTwo_quarterFin6 :
    maxDiam (Fin 2) DiscreteQuarterFin6 = 1 := by
  rw [maxDiam_def, diam_finTwo, diam_discreteQuarterFin6]
  norm_num

private lemma sum_discreteQuarterFin6_ite (a : ℝ) :
    (∑ y : DiscreteQuarterFin6, ∑ y' : DiscreteQuarterFin6,
      if y = y' then (0 : ℝ) else a) = 30 * a := by
  have h1 : ∀ y : DiscreteQuarterFin6,
      (∑ y' : DiscreteQuarterFin6, if y = y' then (0 : ℝ) else a) = 5 * a := by
    intro y
    have hite : ∀ y' : DiscreteQuarterFin6,
        (if y = y' then (0 : ℝ) else a) = a - (if y' = y then a else 0) := by
      intro y'
      by_cases hy : y = y'
      · subst hy; simp
      · simp [hy, Ne.symm hy]
    simp_rw [hite, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      card_discreteQuarterFin6, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
    ring
  simp_rw [h1, Finset.sum_const, Finset.card_univ, card_discreteQuarterFin6, nsmul_eq_mul]
  norm_num
  ring

private lemma sum_discreteQuarterFin6_ite_one (a : ℝ) :
    (∑ y : DiscreteQuarterFin6, ∑ y' : DiscreteQuarterFin6,
      if y = y' then (1 : ℝ) else a) = 30 * a + 6 := by
  have h1 : ∀ y : DiscreteQuarterFin6,
      (∑ y' : DiscreteQuarterFin6, if y = y' then (1 : ℝ) else a) = 5 * a + 1 := by
    intro y
    have hite : ∀ y' : DiscreteQuarterFin6,
        (if y = y' then (1 : ℝ) else a) = a + (if y' = y then (1 - a) else 0) := by
      intro y'
      by_cases hy : y = y'
      · subst hy; simp
      · simp [hy, Ne.symm hy]
    simp_rw [hite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      card_discreteQuarterFin6, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num
    ring
  simp_rw [h1, Finset.sum_const, Finset.card_univ, card_discreteQuarterFin6, nsmul_eq_mul]
  norm_num
  ring

private lemma entrywiseOneNorm_blockW_quarterFin6 :
    entrywiseOneNorm (blockW (Fin 2) DiscreteQuarterFin6) = 19 / 2 := by
  simp only [entrywiseOneNorm_def, Fintype.sum_sum_type, blockW_inl_inl, blockW_inl_inr,
    blockW_inr_inl, blockW_inr_inr, abs_zero, Finset.sum_const_zero, add_zero, zero_add]
  have hX : (∑ x : Fin 2, ∑ x' : Fin 2, |dist x x'|) = 2 := by
    simp [Fin.sum_univ_two, dist_self, discreteFin2_dist_zero_one, discreteFin2_dist_one_zero]
    norm_num
  have hY : (∑ y : DiscreteQuarterFin6, ∑ y' : DiscreteQuarterFin6, |dist y y'|) = 15 / 2 := by
    have hite : ∀ y y' : DiscreteQuarterFin6,
        |dist y y'| = if y = y' then (0 : ℝ) else 1 / 4 := by
      intro y y'
      rw [discreteQuarterFin6_dist_eq]
      split_ifs <;> norm_num
    simp_rw [hite]
    rw [sum_discreteQuarterFin6_ite (1 / 4)]
    norm_num
  rw [hY, hX]
  norm_num

private lemma entrywiseFrobNormSq_blockW_quarterFin6 :
    entrywiseFrobNormSq (blockW (Fin 2) DiscreteQuarterFin6) = 31 / 8 := by
  simp only [entrywiseFrobNormSq_def, Fintype.sum_sum_type, blockW_inl_inl, blockW_inl_inr,
    blockW_inr_inl, blockW_inr_inr, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, add_zero, zero_add]
  have hX : (∑ x : Fin 2, ∑ x' : Fin 2, dist x x' ^ 2) = 2 := by
    simp [Fin.sum_univ_two, dist_self, discreteFin2_dist_zero_one, discreteFin2_dist_one_zero]
    norm_num
  have hY : (∑ y : DiscreteQuarterFin6, ∑ y' : DiscreteQuarterFin6, dist y y' ^ 2) = 15 / 8 := by
    have hite : ∀ y y' : DiscreteQuarterFin6,
        dist y y' ^ 2 = if y = y' then (0 : ℝ) else 1 / 16 := by
      intro y y'
      rw [discreteQuarterFin6_dist_eq]
      split_ifs <;> norm_num
    simp_rw [hite]
    rw [sum_discreteQuarterFin6_ite (1 / 16)]
    norm_num
  rw [hY, hX]
  norm_num

private lemma nonconvCoeff_quarterFin6_bounds :
    5467 < nonconvCoeff (Fin 2) DiscreteQuarterFin6 ∧
      nonconvCoeff (Fin 2) DiscreteQuarterFin6 < 6662 := by
  have hcard : (Fintype.card (Fin 2 ⊕ DiscreteQuarterFin6) : ℝ) = 8 := by
    simp [card_discreteQuarterFin6]
  rw [nonconvCoeff_def, maxDiam_finTwo_quarterFin6, entrywiseFrobNormSq_blockW_quarterFin6,
    entrywiseOneNorm_blockW_quarterFin6, hcard, div_one]
  have hrad : (8 : ℝ) ^ 2 * (31 / 8) - (19 / 2) ^ 2 = 631 / 4 := by norm_num
  rw [hrad, show (631 / 4 : ℝ) = 631 * (1 / 2) ^ 2 by norm_num,
    Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have h2_gt : (14 / 10 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h2_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' zero_lt_two]; norm_num
  have h631_gt : (251 / 10 : ℝ) < Real.sqrt 631 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h631_lt : Real.sqrt 631 < 26 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> nlinarith

private lemma entrywiseOneNorm_pow_blockW_quarterFin6 {c : ℝ} (hc : 0 < c) :
    entrywiseOneNorm (entrywisePow c (blockW (Fin 2) DiscreteQuarterFin6)) =
      2 * c + 30 * c ^ (1 / 4 : ℝ) + 32 := by
  have hc0 : 0 ≤ c := hc.le
  simp only [entrywiseOneNorm_def, entrywisePow_apply, Fintype.sum_sum_type, blockW_inl_inl,
    blockW_inl_inr, blockW_inr_inl, blockW_inr_inr, Real.rpow_zero, abs_one,
    Finset.sum_add_distrib]
  have hXY : (∑ _y : DiscreteQuarterFin6, ∑ _x : Fin 2, (1 : ℝ)) = 12 := by
    simp [card_discreteQuarterFin6]; norm_num
  have hYX : (∑ _x : Fin 2, ∑ _y : DiscreteQuarterFin6, (1 : ℝ)) = 12 := by
    simp [card_discreteQuarterFin6]; norm_num
  have hX : (∑ x : Fin 2, ∑ x' : Fin 2, |c ^ dist x x'|) = 2 * c + 2 := by
    simp [Fin.sum_univ_two, dist_self, discreteFin2_dist_zero_one, discreteFin2_dist_one_zero,
      Real.rpow_zero, Real.rpow_one, abs_one, abs_of_nonneg hc0]
    ring
  have hY : (∑ y : DiscreteQuarterFin6, ∑ y' : DiscreteQuarterFin6, |c ^ dist y y'|) =
      30 * c ^ (1 / 4 : ℝ) + 6 := by
    have hite : ∀ y y' : DiscreteQuarterFin6,
        |c ^ dist y y'| = if y = y' then (1 : ℝ) else c ^ (1 / 4 : ℝ) := by
      intro y y'
      rw [discreteQuarterFin6_dist_eq]
      by_cases hy : y = y'
      · simp [hy]
      · simp only [hy, ↓reduceIte, abs_of_nonneg (Real.rpow_nonneg hc0 _)]
    simp_rw [hite]
    exact sum_discreteQuarterFin6_ite_one _
  rw [hXY, hY, hX, hYX]
  ring

private lemma entrywiseOneNorm_pow_neg_blockW_quarterFin6 {c : ℝ} (hc : 0 < c) :
    entrywiseOneNorm (entrywisePow c (-blockW (Fin 2) DiscreteQuarterFin6)) =
      2 * c⁻¹ + 30 * c ^ (-(1 / 4 : ℝ)) + 32 := by
  have hinv0 : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  simp only [entrywiseOneNorm_def, entrywisePow_apply, Matrix.neg_apply, Fintype.sum_sum_type,
    blockW_inl_inl, blockW_inl_inr, blockW_inr_inl, blockW_inr_inr, neg_zero, Real.rpow_zero,
    abs_one, Finset.sum_add_distrib]
  have hXY : (∑ _y : DiscreteQuarterFin6, ∑ _x : Fin 2, (1 : ℝ)) = 12 := by
    simp [card_discreteQuarterFin6]; norm_num
  have hYX : (∑ _x : Fin 2, ∑ _y : DiscreteQuarterFin6, (1 : ℝ)) = 12 := by
    simp [card_discreteQuarterFin6]; norm_num
  have hX : (∑ x : Fin 2, ∑ x' : Fin 2, |c ^ (-dist x x')|) = 2 * c⁻¹ + 2 := by
    simp [Fin.sum_univ_two, dist_self, discreteFin2_dist_zero_one, discreteFin2_dist_one_zero,
      neg_zero, Real.rpow_zero, Real.rpow_neg_one, abs_one, abs_of_nonneg hinv0]
    ring
  have hY : (∑ y : DiscreteQuarterFin6, ∑ y' : DiscreteQuarterFin6, |c ^ (-dist y y')|) =
      30 * c ^ (-(1 / 4 : ℝ)) + 6 := by
    have hite : ∀ y y' : DiscreteQuarterFin6,
        |c ^ (-dist y y')| = if y = y' then (1 : ℝ) else c ^ (-(1 / 4 : ℝ)) := by
      intro y y'
      rw [discreteQuarterFin6_dist_eq]
      by_cases hy : y = y'
      · simp [hy]
      · simp only [hy, ↓reduceIte, abs_of_nonneg (Real.rpow_nonneg hc.le _)]
    simp_rw [hite]
    exact sum_discreteQuarterFin6_ite_one _
  rw [hXY, hY, hX, hYX]
  ring

/-- **Counterexample 2 to the omitted factor of $2$ in Theorem 4
(`sections/3_minimization.tex` line 60)** without square-root totalization: on
$X = \mathrm{Fin}\,2$ (discrete $0$-$1$ metric) and $Y = \mathrm{DiscreteQuarterFin6}$
(six-point discrete metric with pairwise distance $1/4$), $d_{\max} = 1 > 0$ and there exists
$c \ge 1$ (in fact $c \in [16, 256]$) where the un-doubled radicand vanishes (hence is genuinely
nonnegative), yielding the true real solution $\alpha = 0 \in [0, 1/2)$ to the un-doubled
equation while $0 < \mathrm{nconv}(\sigma_c)$, refuting $\mathrm{nconv}(\sigma_c) \le \alpha$. -/
theorem counterexample_thm_nonconvexity_undoubled :
    ∃ (c : ℝ) (α : ℝ), 1 ≤ c ∧ 0 < maxDiam (Fin 2) DiscreteQuarterFin6 ∧
      0 ≤ 16 * ((Fintype.card (Fin 2 ⊕ DiscreteQuarterFin6) : ℝ) ^ 4) +
        (c ^ maxDiam (Fin 2) DiscreteQuarterFin6 +
          c ^ (-maxDiam (Fin 2) DiscreteQuarterFin6) - 2) *
          nonconvCoeff (Fin 2) DiscreteQuarterFin6 -
        (16 / ((Fintype.card (Fin 2 ⊕ DiscreteQuarterFin6) : ℝ) ^ 4)) *
          (entrywiseOneNorm (entrywisePow c (blockW (Fin 2) DiscreteQuarterFin6))) ^ 2 *
          (entrywiseOneNorm (entrywisePow c (-blockW (Fin 2) DiscreteQuarterFin6))) ^ 2 ∧
      α ∈ Set.Ico (0 : ℝ) (1 / 2) ∧
      2 * α / (1 / 2 - α) =
        Real.sqrt (16 * ((Fintype.card (Fin 2 ⊕ DiscreteQuarterFin6) : ℝ) ^ 4) +
          (c ^ maxDiam (Fin 2) DiscreteQuarterFin6 +
            c ^ (-maxDiam (Fin 2) DiscreteQuarterFin6) - 2) *
            nonconvCoeff (Fin 2) DiscreteQuarterFin6 -
          (16 / ((Fintype.card (Fin 2 ⊕ DiscreteQuarterFin6) : ℝ) ^ 4)) *
            (entrywiseOneNorm (entrywisePow c (blockW (Fin 2) DiscreteQuarterFin6))) ^ 2 *
            (entrywiseOneNorm (entrywisePow c (-blockW (Fin 2) DiscreteQuarterFin6))) ^ 2) /
          (Fintype.card (Fin 2 ⊕ DiscreteQuarterFin6) : ℝ) ∧
      α < nconv (Fin 2) DiscreteQuarterFin6 c := by
  have hcard : (Fintype.card (Fin 2 ⊕ DiscreteQuarterFin6) : ℝ) = 8 := by
    simp [card_discreteQuarterFin6]
  let p : ℝ := nonconvCoeff (Fin 2) DiscreteQuarterFin6
  have hp_gt : 5467 < p := nonconvCoeff_quarterFin6_bounds.1
  have hp_lt : p < 6662 := nonconvCoeff_quarterFin6_bounds.2
  let f : ℝ → ℝ := fun c ↦
    16 * (8 : ℝ) ^ 4 + (c + c⁻¹ - 2) * p -
      (16 / (8 : ℝ) ^ 4) *
        (2 * c + 30 * c ^ (1 / 4 : ℝ) + 32) ^ 2 *
        (2 * c⁻¹ + 30 * c ^ (-(1 / 4 : ℝ)) + 32) ^ 2
  have hf_eq : ∀ {c : ℝ}, 0 < c →
      16 * ((Fintype.card (Fin 2 ⊕ DiscreteQuarterFin6) : ℝ) ^ 4) +
        (c ^ maxDiam (Fin 2) DiscreteQuarterFin6 +
          c ^ (-maxDiam (Fin 2) DiscreteQuarterFin6) - 2) *
          nonconvCoeff (Fin 2) DiscreteQuarterFin6 -
        (16 / ((Fintype.card (Fin 2 ⊕ DiscreteQuarterFin6) : ℝ) ^ 4)) *
          (entrywiseOneNorm (entrywisePow c (blockW (Fin 2) DiscreteQuarterFin6))) ^ 2 *
          (entrywiseOneNorm (entrywisePow c (-blockW (Fin 2) DiscreteQuarterFin6))) ^ 2 =
      f c := by
    intro c hc
    rw [hcard, maxDiam_finTwo_quarterFin6, entrywiseOneNorm_pow_blockW_quarterFin6 hc,
      entrywiseOneNorm_pow_neg_blockW_quarterFin6 hc, Real.rpow_one, Real.rpow_neg hc.le,
      Real.rpow_one]
  have hf16 : 0 < f 16 := by
    have h16_4 : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul zero_le_two]
      norm_num
    have h16_neg4 : (16 : ℝ) ^ (-(1 / 4 : ℝ)) = 2⁻¹ := by
      rw [Real.rpow_neg (by norm_num), h16_4]
    dsimp [f]
    rw [h16_4, h16_neg4]
    nlinarith
  have hf256 : f 256 < 0 := by
    have h256_4 : (256 : ℝ) ^ (1 / 4 : ℝ) = 4 := by
      rw [show (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num)]
      norm_num
    have h256_neg4 : (256 : ℝ) ^ (-(1 / 4 : ℝ)) = 4⁻¹ := by
      rw [Real.rpow_neg (by norm_num), h256_4]
    dsimp [f]
    rw [h256_4, h256_neg4]
    nlinarith
  have hcont : ContinuousOn f (Set.Icc (16 : ℝ) 256) := by
    have hne : ∀ c ∈ Set.Icc (16 : ℝ) 256, c ≠ 0 := fun c hc ↦ by linarith [hc.1]
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.add continuousOn_const ?_
      refine ContinuousOn.mul ?_ continuousOn_const
      exact (continuousOn_id.add (continuousOn_id.inv₀ hne)).sub continuousOn_const
    · refine ContinuousOn.mul (ContinuousOn.mul continuousOn_const ?_) ?_
      · refine ContinuousOn.pow ?_ 2
        refine ContinuousOn.add (ContinuousOn.add (continuousOn_const.mul continuousOn_id) ?_)
          continuousOn_const
        exact continuousOn_const.mul (continuousOn_id.rpow_const fun c hc ↦ Or.inl (hne c hc))
      · refine ContinuousOn.pow ?_ 2
        refine ContinuousOn.add
          (ContinuousOn.add (continuousOn_const.mul (continuousOn_id.inv₀ hne)) ?_)
          continuousOn_const
        exact continuousOn_const.mul (continuousOn_id.rpow_const fun c hc ↦ Or.inl (hne c hc))
  obtain ⟨c, hc_mem, hc_root⟩ :=
    intermediate_value_Icc' (by norm_num : (16 : ℝ) ≤ 256) hcont ⟨hf256.le, hf16.le⟩
  have hc_one : 1 ≤ c := by linarith [hc_mem.1]
  have hc_pos : 0 < c := by linarith [hc_mem.1]
  have hrad_zero := (hf_eq hc_pos).trans hc_root
  refine ⟨c, 0, hc_one, by simp [maxDiam_finTwo_quarterFin6], hrad_zero.ge, ?_, ?_, ?_⟩
  · exact ⟨le_rfl, by norm_num⟩
  · rw [hrad_zero, Real.sqrt_zero, zero_div]
    norm_num
  · have hneg_pos : 0 < negEigSum (Fin 2) DiscreteQuarterFin6 c := by
      have h := negEigSum_finTwo_ge_of DiscreteQuarterFin6 c
      have hcc : 0 < c + c⁻¹ - 2 := by
        have hsq : 0 < (c - 1) ^ 2 := sq_pos_of_pos (by linarith [hc_mem.1])
        have hdiv : c + c⁻¹ - 2 = (c - 1) ^ 2 / c := by
          field_simp [hc_pos.ne']
          ring
        rw [hdiv]
        exact div_pos hsq hc_pos
      linarith
    rw [nconv_eq_negEigSum (X := Fin 2) (Y := DiscreteQuarterFin6) hc_pos]
    have hden : 0 < 2 * negEigSum (Fin 2) DiscreteQuarterFin6 c +
        8 * ((Fintype.card (Fin 2 ⊕ DiscreteQuarterFin6) : ℝ) ^ 2) := by
      positivity
    exact div_pos hneg_pos hden

/-- **Corrected Theorem 4 (`sections/A_proofs.tex` line 195) on $X = \mathrm{Fin}\,2, Y =
\mathrm{Fin}\,2$ at $c = 100$**: restoring the factor of $2$ in the exponent $2d_{\max}$ makes
the radicand strictly positive and produces a valid $\alpha \in [0, 1/2)$ with
$\mathrm{nconv}(\sigma_{100}) \le \alpha$. -/
theorem corrected_thm_nonconvexity_finTwo_hundred :
    0 < 16 * ((Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) ^ 4) +
      ((100 : ℝ) ^ (2 * maxDiam (Fin 2) (Fin 2)) +
        (100 : ℝ) ^ (-(2 * maxDiam (Fin 2) (Fin 2))) - 2) *
        nonconvCoeff (Fin 2) (Fin 2) -
      (16 / ((Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) ^ 4)) *
        (entrywiseOneNorm (entrywisePow (100 : ℝ) (blockW (Fin 2) (Fin 2)))) ^ 2 *
        (entrywiseOneNorm (entrywisePow (100 : ℝ) (-blockW (Fin 2) (Fin 2)))) ^ 2 ∧
    ∃ α ∈ Set.Ico (0 : ℝ) (1 / 2),
      (2 * α / (1 / 2 - α) =
        Real.sqrt (16 * ((Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) ^ 4) +
          ((100 : ℝ) ^ (2 * maxDiam (Fin 2) (Fin 2)) +
            (100 : ℝ) ^ (-(2 * maxDiam (Fin 2) (Fin 2))) - 2) *
            nonconvCoeff (Fin 2) (Fin 2) -
          (16 / ((Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) ^ 4)) *
            (entrywiseOneNorm (entrywisePow (100 : ℝ) (blockW (Fin 2) (Fin 2)))) ^ 2 *
            (entrywiseOneNorm (entrywisePow (100 : ℝ) (-blockW (Fin 2) (Fin 2)))) ^ 2) /
          (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ)) ∧
      nconv (Fin 2) (Fin 2) 100 ≤ α := by
  have hcard : (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) = 4 := by norm_num
  have hp_gt : 500 < nonconvCoeff (Fin 2) (Fin 2) := nonconvCoeff_finTwo_finTwo_bounds.1
  let D : ℝ := 16 * ((Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) ^ 4) +
    ((100 : ℝ) ^ (2 * maxDiam (Fin 2) (Fin 2)) +
      (100 : ℝ) ^ (-(2 * maxDiam (Fin 2) (Fin 2))) - 2) *
      nonconvCoeff (Fin 2) (Fin 2) -
    (16 / ((Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) ^ 4)) *
      (entrywiseOneNorm (entrywisePow (100 : ℝ) (blockW (Fin 2) (Fin 2)))) ^ 2 *
      (entrywiseOneNorm (entrywisePow (100 : ℝ) (-blockW (Fin 2) (Fin 2)))) ^ 2
  have hD_pos : 0 < D := by
    dsimp [D]
    rw [hcard, maxDiam_finTwo_finTwo, entrywiseOneNorm_pow_blockW_finTwo (by norm_num),
      entrywiseOneNorm_pow_neg_blockW_finTwo (by norm_num)]
    have hpow2 : (100 : ℝ) ^ (2 * (1 : ℝ)) = 10000 := by
      rw [mul_one, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast]
      norm_num
    have hpow_neg2 : (100 : ℝ) ^ (-(2 * (1 : ℝ))) = (10000 : ℝ)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), hpow2]
    rw [hpow2, hpow_neg2]
    nlinarith
  let r : ℝ := Real.sqrt D / (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ)
  have hr_pos : 0 < r := div_pos (Real.sqrt_pos.mpr hD_pos) (by norm_num [hcard])
  let α : ℝ := r / (2 * (r + 2))
  have hα_mem : α ∈ Set.Ico (0 : ℝ) (1 / 2) := by
    refine ⟨by positivity, ?_⟩
    dsimp [α]
    rw [div_lt_div_iff₀ (by linarith) zero_lt_two]
    linarith
  have heq : 2 * α / (1 / 2 - α) = Real.sqrt D / (Fintype.card (Fin 2 ⊕ Fin 2) : ℝ) := by
    have h1 : 1 / 2 - α = 1 / (r + 2) := by
      dsimp [α]
      field_simp [show r + 2 ≠ 0 by linarith]
      ring
    have h2 : 2 * α = r / (r + 2) := by
      dsimp [α]
      field_simp [show r + 2 ≠ 0 by linarith]
    rw [h1, h2]
    dsimp [r]
    field_simp [hcard, show r + 2 ≠ 0 by linarith]
  refine ⟨hD_pos, α, hα_mem, heq, ?_⟩
  exact nconv_le_of_eq (by simp [maxDiam_finTwo_finTwo]) hα_mem (by norm_num) heq

end CentroidAndDiscreteFinTwo

/-! ### 3. Hemisphere Covering-Radius Derivation (`sections/4_numerical.tex` lines 71--79) -/

section HemisphereNetBound

/-- Exact inner product between the polar step $\mathbf{x} - \mathbf{y}$ and the azimuthal
step $\mathbf{y} - \mathbf{z}$ on $S^2 \subset \mathbb{R}^3$. -/
theorem inner_spherePoint_diff_eq (θ θᵢ φ φⱼ : ℝ) :
    @inner ℝ _ _ (spherePoint θ φ - spherePoint θᵢ φ)
      (spherePoint θᵢ φ - spherePoint θᵢ φⱼ) =
      Real.sin θᵢ * (Real.sin θ - Real.sin θᵢ) * (1 - Real.cos (φ - φⱼ)) := by
  rw [PiLp.inner_apply]
  simp only [Fin.sum_univ_three, PiLp.sub_apply, spherePoint_zero, spherePoint_one,
    spherePoint_two, RCLike.inner_apply, conj_trivial, sub_self]
  calc (Real.sin θᵢ * Real.cos φ - Real.sin θᵢ * Real.cos φⱼ) *
          (Real.sin θ * Real.cos φ - Real.sin θᵢ * Real.cos φ) +
        (Real.sin θᵢ * Real.sin φ - Real.sin θᵢ * Real.sin φⱼ) *
          (Real.sin θ * Real.sin φ - Real.sin θᵢ * Real.sin φ) +
        0 * (Real.cos θ - Real.cos θᵢ)
      = Real.sin θᵢ * (Real.sin θ - Real.sin θᵢ) *
          ((Real.cos φ ^ 2 + Real.sin φ ^ 2) -
            (Real.cos φ * Real.cos φⱼ + Real.sin φ * Real.sin φⱼ)) := by ring
    _ = Real.sin θᵢ * (Real.sin θ - Real.sin θᵢ) * (1 - Real.cos (φ - φⱼ)) := by
        rw [Real.cos_sq_add_sin_sq, Real.cos_sub]

/-- **Counterexample to the inner-product identity in `sections/4_numerical.tex` (line 72)**:
at $\theta = \pi / 4, \theta_i = \pi / 6, \varphi = \varphi_j = 0$, the actual inner product
$|\langle \mathbf{x} - \mathbf{y}, \mathbf{y} - \mathbf{z}\rangle|$ equals $0$ (since
$\mathbf{y} = \mathbf{z}$), whereas the paper's expression
$\sin\theta_i |\sin\theta_i - \sin\theta| \cos(\varphi - \varphi_j)$ is strictly positive. -/
theorem counterexample_hemisphere_inner_formula :
    let θ := Real.pi / 4
    let θᵢ := Real.pi / 6
    let φ := (0 : ℝ)
    let φⱼ := (0 : ℝ)
    |@inner ℝ _ _ (spherePoint θ φ - spherePoint θᵢ φ)
        (spherePoint θᵢ φ - spherePoint θᵢ φⱼ)| = 0 ∧
      0 < Real.sin θᵢ * |Real.sin θᵢ - Real.sin θ| * Real.cos (φ - φⱼ) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [inner_spherePoint_diff_eq]
    simp
  · rw [sub_self, Real.cos_zero, mul_one, Real.sin_pi_div_six, Real.sin_pi_div_four]
    have hlt : (1 : ℝ) / 2 < Real.sqrt 2 / 2 := by
      have hsq : (1 : ℝ) ^ 2 < Real.sqrt 2 ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have habs : |(1 : ℝ) / 2 - Real.sqrt 2 / 2| = Real.sqrt 2 / 2 - 1 / 2 :=
      (abs_of_neg (sub_neg.mpr hlt)).trans (neg_sub _ _)
    have hdiff_pos : 0 < Real.sqrt 2 / 2 - 1 / 2 := sub_pos.mpr hlt
    rw [habs]
    positivity

private lemma one_sub_cos_le_sq_div_two {x : ℝ} (hx : 0 ≤ x) (hpi : x / 2 ≤ Real.pi) :
    1 - Real.cos x ≤ x ^ 2 / 2 := by
  have hcos : Real.cos x = 1 - 2 * Real.sin (x / 2) ^ 2 := by
    have hadd := Real.cos_add (x / 2) (x / 2)
    have hhalf : x / 2 + x / 2 = x := add_halves x
    rw [hhalf] at hadd
    have hsc := Real.sin_sq_add_cos_sq (x / 2)
    linarith
  have hsin : Real.sin (x / 2) ≤ x / 2 := Real.sin_le (by linarith)
  have hsin_nn : 0 ≤ Real.sin (x / 2) :=
    Real.sin_nonneg_of_mem_Icc ⟨by linarith, hpi⟩
  have hsq : Real.sin (x / 2) ^ 2 ≤ (x / 2) ^ 2 := by nlinarith
  linarith

/-- **Counterexample to the covering-radius bound in `sections/4_numerical.tex` (line 79)**:
for $\delta = \pi / 6$, $\theta_i = \pi / 4$, $\theta = \pi / 3$, $\varphi = 0$, and
$\varphi_j = \delta / (2\sin\theta_i)$, all grid-cell bounds $|\theta - \theta_i| \le \delta / 2$
and $|\varphi - \varphi_j| \le \delta / (2\sin\theta_i)$ hold, yet the true squared distance
$\|\mathbf{x} - \mathbf{z}\|^2$ strictly exceeds the paper's claimed upper bound on
$\varepsilon^2$. -/
theorem counterexample_hemisphere_net_bound :
    let δ := Real.pi / 6
    let θᵢ := Real.pi / 4
    let θ := Real.pi / 3
    let φ := (0 : ℝ)
    let φⱼ := δ / (2 * Real.sin θᵢ)
    0 ≤ θᵢ ∧ θᵢ ≤ Real.pi / 2 ∧
      0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧
      |θ - θᵢ| ≤ δ / 2 ∧
      |φ - φⱼ| ≤ δ / (2 * Real.sin θᵢ) ∧
      2 * (1 - Real.cos (δ / 2)) +
        2 * Real.sin θᵢ ^ 2 * (1 - Real.cos (δ / (2 * Real.sin θᵢ))) *
          (1 + 2 * Real.sqrt (1 - Real.cos (δ / 2)) *
            Real.sqrt (1 - Real.cos (δ / (2 * Real.sin θᵢ))) *
            (Real.sin θᵢ * (1 - Real.cos (δ / 2)) +
              Real.cos θᵢ * Real.sin (δ / 2))) <
        ‖spherePoint θ φ - spherePoint θᵢ φⱼ‖ ^ 2 := by
  dsimp only
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hsin4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
  have hcos4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
  have hsin3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hφⱼ_pos : 0 < Real.pi / 6 / (2 * Real.sin (Real.pi / 4)) := by
    rw [hsin4]; positivity
  refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_⟩
  · have hsub : Real.pi / 3 - Real.pi / 4 = Real.pi / 6 / 2 := by ring
    rw [hsub, abs_of_pos (by linarith)]
  · rw [zero_sub, abs_neg, abs_of_pos hφⱼ_pos]
  · set a : ℝ := Real.pi / 6 / (2 * Real.sin (Real.pi / 4))
    set u : ℝ := 1 - Real.cos a
    set v : ℝ := 1 - Real.cos (Real.pi / 6 / 2)
    have ha_eq : a = Real.pi / (6 * Real.sqrt 2) := by
      dsimp [a]; rw [hsin4]; field_simp [hsqrt2_pos.ne']
    have ha_pos : 0 < a := hφⱼ_pos
    have ha_lt_one : a < 1 := by
      rw [ha_eq, div_lt_one (by positivity)]
      nlinarith
    have hu_pos : 0 < u := by
      dsimp [u]
      have hcos_lt : Real.cos a < 1 := by
        rw [← Real.cos_zero]
        exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) ha_pos
      linarith
    have hu_le : u ≤ 1 / 9 := by
      have h1 := one_sub_cos_le_sq_div_two ha_pos.le (by linarith)
      have ha_sq : a ^ 2 = Real.pi ^ 2 / 72 := by
        rw [ha_eq, div_pow, mul_pow, hsqrt2_sq]; ring
      dsimp [u]
      nlinarith
    have hv_nn : 0 ≤ v := by
      dsimp [v]; linarith [Real.cos_le_one (Real.pi / 6 / 2)]
    have hv_le : v ≤ 1 / 18 := by
      have h1 := one_sub_cos_le_sq_div_two (show 0 ≤ Real.pi / 6 / 2 by linarith) (by linarith)
      dsimp [v]
      nlinarith
    have hsqrt_u_le : Real.sqrt u ≤ 1 / 3 := by
      rw [show (1 : ℝ) / 3 = Real.sqrt (1 / 9) by
        rw [show (1 : ℝ) / 9 = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hu_le
    have hsqrt_v_le : Real.sqrt v ≤ 1 / 4 := by
      rw [show (1 : ℝ) / 4 = Real.sqrt (1 / 16) by
        rw [show (1 : ℝ) / 16 = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have hsin_half_le : Real.sin (Real.pi / 6 / 2) ≤ 1 / 3 := by
      have h1 := Real.sin_le (show 0 ≤ Real.pi / 6 / 2 by linarith)
      linarith
    have hsplit : spherePoint (Real.pi / 3) 0 - spherePoint (Real.pi / 4) a =
        (spherePoint (Real.pi / 3) 0 - spherePoint (Real.pi / 4) 0) +
          (spherePoint (Real.pi / 4) 0 - spherePoint (Real.pi / 4) a) := by
      abel
    have hnorm_add : ‖spherePoint (Real.pi / 3) 0 - spherePoint (Real.pi / 4) a‖ ^ 2 =
        ‖spherePoint (Real.pi / 3) 0 - spherePoint (Real.pi / 4) 0‖ ^ 2 +
          2 * @inner ℝ _ _ (spherePoint (Real.pi / 3) 0 - spherePoint (Real.pi / 4) 0)
            (spherePoint (Real.pi / 4) 0 - spherePoint (Real.pi / 4) a) +
          ‖spherePoint (Real.pi / 4) 0 - spherePoint (Real.pi / 4) a‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real]
    have hp_eq : ‖spherePoint (Real.pi / 3) 0 - spherePoint (Real.pi / 4) 0‖ ^ 2 = 2 * v := by
      have h1 := (hemisphere_polar_dist_sq
        (θ := Real.pi / 3) (θᵢ := Real.pi / 4) (φ := 0) (δ := Real.pi / 6)
        (by rw [show Real.pi / 3 - Real.pi / 4 = Real.pi / 6 / 2 by ring,
          abs_of_pos (by linarith)]) (by linarith)).1
      rw [show Real.pi / 3 - Real.pi / 4 = Real.pi / 6 / 2 by ring] at h1
      exact h1
    have ha_dist_eq : ‖spherePoint (Real.pi / 4) 0 - spherePoint (Real.pi / 4) a‖ ^ 2 =
        2 * Real.sin (Real.pi / 4) ^ 2 * u := by
      have h1 := (hemisphere_azimuthal_dist_sq
        (θᵢ := Real.pi / 4) (φ := 0) (φⱼ := a) (δ := Real.pi / 6)
        (by rw [zero_sub, abs_neg, abs_of_pos ha_pos]) (by linarith)).1
      rw [zero_sub, Real.cos_neg] at h1
      exact h1
    have hinner_eq : @inner ℝ _ _ (spherePoint (Real.pi / 3) 0 - spherePoint (Real.pi / 4) 0)
        (spherePoint (Real.pi / 4) 0 - spherePoint (Real.pi / 4) a) =
        Real.sin (Real.pi / 4) * (Real.sin (Real.pi / 3) - Real.sin (Real.pi / 4)) * u := by
      rw [inner_spherePoint_diff_eq, zero_sub, Real.cos_neg]
    rw [hnorm_add, hp_eq, ha_dist_eq, hinner_eq]
    have hsin4_sq : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
      rw [hsin4]; ring_nf; rw [hsqrt2_sq]; norm_num
    rw [hsin4_sq, hsin4, hcos4, hsin3]
    have hbracket_le :
        Real.sqrt 2 / 2 * v + Real.sqrt 2 / 2 * Real.sin (Real.pi / 6 / 2) ≤
          (7 / 18) * (Real.sqrt 2 / 2) := by
      have hsum : v + Real.sin (Real.pi / 6 / 2) ≤ 7 / 18 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ Real.sqrt 2 / 2)
      linarith
    have hprod_le :
        2 * Real.sqrt v * Real.sqrt u *
          (Real.sqrt 2 / 2 * v + Real.sqrt 2 / 2 * Real.sin (Real.pi / 6 / 2)) ≤
          (7 / 108) * (Real.sqrt 2 / 2) := by
      have h1 : 2 * Real.sqrt v * Real.sqrt u ≤ 1 / 6 := by
        have hvu := mul_le_mul hsqrt_v_le hsqrt_u_le (Real.sqrt_nonneg u) (by norm_num)
        linarith
      have hsin_nn : 0 ≤ Real.sin (Real.pi / 6 / 2) :=
        Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
      have h2 : 0 ≤ Real.sqrt 2 / 2 * v + Real.sqrt 2 / 2 * Real.sin (Real.pi / 6 / 2) := by
        positivity
      have h3 := mul_le_mul h1 hbracket_le h2 (by norm_num)
      linarith
    have hsqrt_gap : (7 / 108 : ℝ) < 2 * (Real.sqrt 3 / 2 - Real.sqrt 2 / 2) := by
      have hs3 : (17 : ℝ) / 10 < Real.sqrt 3 := by
        have hsq : ((17 : ℝ) / 10) ^ 2 < Real.sqrt 3 ^ 2 := by rw [hsqrt3_sq]; norm_num
        nlinarith [Real.sqrt_nonneg 3]
      have hs2 : Real.sqrt 2 < (15 : ℝ) / 10 := by
        have hsq : Real.sqrt 2 ^ 2 < ((15 : ℝ) / 10) ^ 2 := by rw [hsqrt2_sq]; norm_num
        nlinarith
      linarith
    have hstep1 :
        2 * v + 2 * (1 / 2) * u *
          (1 + 2 * Real.sqrt v * Real.sqrt u *
            (Real.sqrt 2 / 2 * v + Real.sqrt 2 / 2 * Real.sin (Real.pi / 6 / 2))) ≤
        2 * v + u * (1 + (7 / 108) * (Real.sqrt 2 / 2)) := by
      have hm := mul_le_mul_of_nonneg_left (add_le_add_right hprod_le 1) hu_pos.le
      linarith
    have hstep2 :
        u * ((7 / 108) * (Real.sqrt 2 / 2)) <
        u * (2 * (Real.sqrt 3 / 2 - Real.sqrt 2 / 2) * (Real.sqrt 2 / 2)) := by
      have hm1 : (7 / 108 : ℝ) * (Real.sqrt 2 / 2) <
          (2 * (Real.sqrt 3 / 2 - Real.sqrt 2 / 2)) * (Real.sqrt 2 / 2) :=
        mul_lt_mul_of_pos_right hsqrt_gap (by positivity)
      exact mul_lt_mul_of_pos_left hm1 hu_pos
    linarith

end HemisphereNetBound

end Papers.arxiv_2307_13660

end
