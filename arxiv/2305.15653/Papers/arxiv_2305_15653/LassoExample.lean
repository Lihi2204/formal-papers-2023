module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hui Ouyang,
"Alternating Subgradient Methods for Convex-Concave Saddle-Point Problems",
arXiv:2305.15653 (v1), https://arxiv.org/abs/2305.15653.
Original paper copyright (c) 2023 Hui Ouyang, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md.
-/

public import PaperLib.Optimization.Minimax.SaddleSubdiff

import PaperLib.Optimization.TrustRegion.ProjectedGradient
import Papers.arxiv_2305_15653.Preliminaries

/-!
# Split $\ell_1$-Regularized Least-Squares Saddle Problem and Step (`arXiv:2305.15653v1`)

Lean 4 formalization (under standard Lean axioms) of Example 2.2(iii) and Example 3.1
of Hui Ouyang, *Alternating Subgradient Methods for Convex-Concave Saddle-Point Problems*
(`ccspp_subgradient.tex`, `arXiv:2305.15653v1`).

## Main declarations

- **$\ell_1$ norm and split-LASSO Lagrangian**:
  `Papers.arxiv_2305_15653.l1Norm`, `Papers.arxiv_2305_15653.lassoSplitLagrangian`,
  `Papers.arxiv_2305_15653.lassoDualFeasibleSet`,
  `Papers.arxiv_2305_15653.iInf_l1Norm_add_inner`,
  `Papers.arxiv_2305_15653.iInf_quad_sub_inner`,
  `Papers.arxiv_2305_15653.iInf_lassoSplitLagrangian`,
  `Papers.arxiv_2305_15653.IsLassoSplitPrimalOptimal`,
  `Papers.arxiv_2305_15653.IsLassoDualOptimal`,
  `Papers.arxiv_2305_15653.IsLassoLiteralDualOptimal`,
  `Papers.arxiv_2305_15653.exists_lassoLiteralDual_not_saddlePoint`,
  `Papers.arxiv_2305_15653.lassoSplit_strong_duality`,
  `Papers.arxiv_2305_15653.isSaddlePointOn_lassoSplitLagrangian`,
  `Papers.arxiv_2305_15653.minimax_lassoSplitLagrangian`,
  `Papers.arxiv_2305_15653.exists_nontrivial_lassoSplit_primal_dual_optimal`.
- **Subgradient oracle and explicit alternating step**:
  `Papers.arxiv_2305_15653.coordSign`,
  `Papers.arxiv_2305_15653.mem_hilbertSubdiff_l1Norm_coordSign`,
  `Papers.arxiv_2305_15653.lassoSplitSubgradX`,
  `Papers.arxiv_2305_15653.lassoSplitSubgradU`,
  `Papers.arxiv_2305_15653.lassoSplitSubgradY`,
  `Papers.arxiv_2305_15653.mem_saddleSubdiffOn_lassoSplitLagrangian`,
  `Papers.arxiv_2305_15653.lassoSplit_asm_step_eq`.

## Source correspondence

Anchored to `ccspp_subgradient.tex` (`arXiv:2305.15653v1`):
- Example 2.2(iii): `lassoSplitLagrangian`,
  `iInf_lassoSplitLagrangian`, `exists_lassoLiteralDual_not_saddlePoint`,
  `lassoSplit_strong_duality`, `isSaddlePointOn_lassoSplitLagrangian`,
  `minimax_lassoSplitLagrangian`.
- Example 3.1: `coordSign`,
  `mem_hilbertSubdiff_l1Norm_coordSign`, `lassoSplitSubgradX`, `lassoSplitSubgradU`,
  `lassoSplitSubgradY`, `mem_saddleSubdiffOn_lassoSplitLagrangian`, `lassoSplit_asm_step_eq`.

## Formalization Notes

- **Sign slip in the dual objective of Example 2.2(iii)** (`arXiv:2305.15653v1`,
  `ccspp_subgradient.tex`, lines 577–585): lines 570–574 compute
  $\inf_{u \in \mathbb{R}^m} (-y^\top u + \frac{1}{2}\|u\|_2^2) = -\frac{1}{2}\|y\|_2^2$, and
  lines 561–566 compute $\inf_{x \in \mathbb{R}^n} ((A^\top y)^\top x + \gamma \|x\|_1) = 0$ when
  $\|A^\top y\|_\infty \le \gamma$. Substituting both into line 556 gives
  $-b^\top y - \frac{1}{2}\|y\|_2^2$ (`iInf_lassoSplitLagrangian`), whereas line 577 and `(D₃)`
  (line 583) write $-b^\top y + \frac{1}{2}\|y\|_2^2$. Under the literal `+ \frac{1}{2}\|y\|_2^2`
  objective (`IsLassoLiteralDualOptimal`), the infimum formula and saddle-point claim fail on
  $m = n = 1$, $A = 1$, $b = 0$, $\gamma = 1$ at $(x^*, u^*) = (0, 0)$ and $y^* = 1$
  (`exists_lassoLiteralDual_not_saddlePoint`). Replacing `+ \frac{1}{2}\|y\|_2^2` with
  `- \frac{1}{2}\|y\|_2^2` (`IsLassoDualOptimal`) restores strong duality, saddle-point
  optimality, and minimax equality (`lassoSplit_strong_duality`,
  `isSaddlePointOn_lassoSplitLagrangian`, `minimax_lassoSplitLagrangian`).
-/

public section

open Set BigOperators Optimization
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2305_15653

private lemma biInf_univ_eq' {α β : Type*} [CompleteLattice β] (g : α → β) :
    (⨅ x ∈ (Set.univ : Set α), g x) = ⨅ x, g x := by simp

private lemma biSup_univ_eq' {α β : Type*} [CompleteLattice β] (g : α → β) :
    (⨆ x ∈ (Set.univ : Set α), g x) = ⨆ x, g x := by simp

/-! ### 1. Split $\ell_1$-regularized least-squares Lagrangian duality -/

section LassoSplitExample

/-- The $\ell_1$-norm `l1Norm x = ∑ i : Fin n, |x i|` on `EuclideanSpace ℝ (Fin n)`. -/
@[nolint defsWithUnderscore]
def l1Norm {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∑ i : Fin n, |x i|

/-- Definitional unfolding of `l1Norm`. -/
theorem l1Norm_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : l1Norm x = ∑ i : Fin n, |x i| := by rfl

@[simp] theorem l1Norm_zero (n : ℕ) : l1Norm (0 : EuclideanSpace ℝ (Fin n)) = 0 := by
  simp [l1Norm_def]

/-- Nonnegativity of `l1Norm` on `EuclideanSpace ℝ (Fin n)`. -/
theorem l1Norm_nonneg {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ l1Norm x :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (x i)

/-- Absolute homogeneity of `l1Norm` under scalar multiplication. -/
theorem l1Norm_smul {n : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    l1Norm (c • x) = |c| * l1Norm x := by
  rw [l1Norm_def, l1Norm_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp [abs_mul]

/-- Subadditivity of `l1Norm` on `EuclideanSpace ℝ (Fin n)`. -/
theorem l1Norm_add_le {n : ℕ} (x z : EuclideanSpace ℝ (Fin n)) :
    l1Norm (x + z) ≤ l1Norm x + l1Norm z := by
  rw [l1Norm_def, l1Norm_def, l1Norm_def, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by simpa using abs_add_le (x i) (z i)

/-- Global convexity of `l1Norm` on `EuclideanSpace ℝ (Fin n)`. -/
theorem convexOn_l1Norm (n : ℕ) : ConvexOn ℝ Set.univ (l1Norm (n := n)) := by
  refine ⟨convex_univ, fun x _ z _ a b ha hb _ ↦ ?_⟩
  calc l1Norm (a • x + b • z)
      ≤ l1Norm (a • x) + l1Norm (b • z) := l1Norm_add_le (a • x) (b • z)
    _ = a * l1Norm x + b * l1Norm z := by
        rw [l1Norm_smul, l1Norm_smul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma l1Norm_single_one {n : ℕ} (j : Fin n) :
    l1Norm (EuclideanSpace.single j (1 : ℝ)) = 1 := by
  rw [l1Norm_def, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Lagrangian of `min {(1 / 2) * ‖u‖ ^ 2 + γ * l1Norm x : u = A x - b}`. -/
@[nolint defsWithUnderscore]
noncomputable def lassoSplitLagrangian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (y : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2) * ‖xu.snd‖ ^ 2 + γ * l1Norm xu.fst +
    ⟪y, WithLp.toLp 2 (A *ᵥ xu.fst.ofLp) - b - xu.snd⟫_ℝ

/-- Definitional unfolding of `lassoSplitLagrangian`. -/
theorem lassoSplitLagrangian_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (γ : ℝ) :
    lassoSplitLagrangian A b γ = fun xu y ↦
      (1 / 2) * ‖xu.snd‖ ^ 2 + γ * l1Norm xu.fst +
        ⟪y, WithLp.toLp 2 (A *ᵥ xu.fst.ofLp) - b - xu.snd⟫_ℝ := by rfl

@[simp, grind =] theorem lassoSplitLagrangian_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (y : EuclideanSpace ℝ (Fin m)) :
    lassoSplitLagrangian A b γ xu y =
      (1 / 2) * ‖xu.snd‖ ^ 2 + γ * l1Norm xu.fst +
        ⟪y, WithLp.toLp 2 (A *ᵥ xu.fst.ofLp) - b - xu.snd⟫_ℝ := by rfl

private lemma euclidean_inner_mulVec_eq_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    ⟪y, WithLp.toLp 2 (A *ᵥ x.ofLp)⟫_ℝ = ⟪WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp), x⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  have hdot : y.ofLp ⬝ᵥ (A *ᵥ x.ofLp) = (Aᵀ *ᵥ y.ofLp) ⬝ᵥ x.ofLp := by
    rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  simpa only [dotProduct, RCLike.inner_apply, conj_trivial, mul_comm] using hdot

/-- Separable primal-variable decomposition of `lassoSplitLagrangian` into `x` and `u` terms. -/
theorem lassoSplitLagrangian_eq_decomposed {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)))
    (y : EuclideanSpace ℝ (Fin m)) :
    lassoSplitLagrangian A b γ xu y =
      -⟪b, y⟫_ℝ + (⟪WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp), xu.fst⟫_ℝ + γ * l1Norm xu.fst) +
        (-⟪y, xu.snd⟫_ℝ + (1 / 2) * ‖xu.snd‖ ^ 2) := by
  rw [lassoSplitLagrangian_apply, inner_sub_right, inner_sub_right,
    euclidean_inner_mulVec_eq_transpose, real_inner_comm y b]
  ring

/-- For `0 ≤ γ`, `xu ↦ lassoSplitLagrangian A b γ xu y` is convex on `Set.univ`. -/
theorem convexOn_lassoSplitLagrangian_left {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 ≤ γ) (y : EuclideanSpace ℝ (Fin m)) :
    ConvexOn ℝ Set.univ (fun xu ↦ lassoSplitLagrangian A b γ xu y) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ s t hs ht hst ↦ ?_⟩
  simp only [smul_eq_mul, lassoSplitLagrangian_eq_decomposed]
  have hc := (convexOn_l1Norm n).2 (Set.mem_univ z₁.fst) (Set.mem_univ z₂.fst) hs ht hst
  simp only [smul_eq_mul] at hc
  have hl1 : γ * l1Norm ((s • z₁ + t • z₂).fst) ≤
      s * (γ * l1Norm z₁.fst) + t * (γ * l1Norm z₂.fst) := by
    change γ * l1Norm (s • z₁.fst + t • z₂.fst) ≤ _
    linarith [mul_le_mul_of_nonneg_left hc hγ]
  have ht' : t = 1 - s := by linarith
  have hnorm : ‖(s • z₁ + t • z₂).snd‖ ^ 2 ≤ s * ‖z₁.snd‖ ^ 2 + t * ‖z₂.snd‖ ^ 2 := by
    change ‖s • z₁.snd + t • z₂.snd‖ ^ 2 ≤ s * ‖z₁.snd‖ ^ 2 + t * ‖z₂.snd‖ ^ 2
    have hdiff : s * ‖z₁.snd‖ ^ 2 + t * ‖z₂.snd‖ ^ 2 - ‖s • z₁.snd + t • z₂.snd‖ ^ 2 =
        s * t * ‖z₁.snd - z₂.snd‖ ^ 2 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht,
        real_inner_smul_left, real_inner_smul_right, norm_sub_sq_real, ht']
      ring
    linarith [show 0 ≤ s * t * ‖z₁.snd - z₂.snd‖ ^ 2 by positivity]
  have hlin₁ : ⟪WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp), (s • z₁ + t • z₂).fst⟫_ℝ =
      s * ⟪WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp), z₁.fst⟫_ℝ +
        t * ⟪WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp), z₂.fst⟫_ℝ := by
    change ⟪WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp), s • z₁.fst + t • z₂.fst⟫_ℝ = _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hlin₂ : ⟪y, (s • z₁ + t • z₂).snd⟫_ℝ = s * ⟪y, z₁.snd⟫_ℝ + t * ⟪y, z₂.snd⟫_ℝ := by
    change ⟪y, s • z₁.snd + t • z₂.snd⟫_ℝ = _
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hconst : -⟪b, y⟫_ℝ = s * (-⟪b, y⟫_ℝ) + t * (-⟪b, y⟫_ℝ) := by rw [ht']; ring
  linarith

/-- For every `xu`, `y ↦ lassoSplitLagrangian A b γ xu y` is concave on `Set.univ`. -/
theorem concaveOn_lassoSplitLagrangian_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (γ : ℝ)
    (xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m))) :
    ConcaveOn ℝ Set.univ (fun y ↦ lassoSplitLagrangian A b γ xu y) := by
  refine ⟨convex_univ, fun y₁ _ y₂ _ s t _ _ hst ↦ ?_⟩
  simp only [smul_eq_mul, lassoSplitLagrangian_apply, inner_add_left, real_inner_smul_left]
  have ht' : t = 1 - s := by linarith
  rw [ht']; linarith

/-- Dual feasible set `{y : EuclideanSpace ℝ (Fin m) | ∀ j : Fin n, |(Aᵀ *ᵥ y.ofLp) j| ≤ γ}`. -/
@[nolint defsWithUnderscore]
def lassoDualFeasibleSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) :
    Set (EuclideanSpace ℝ (Fin m)) := {y | ∀ j : Fin n, |(Aᵀ *ᵥ y.ofLp) j| ≤ γ}

/-- Definitional unfolding of `lassoDualFeasibleSet`. -/
theorem lassoDualFeasibleSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) :
    lassoDualFeasibleSet A γ = {y | ∀ j : Fin n, |(Aᵀ *ᵥ y.ofLp) j| ≤ γ} := by rfl

@[grind =] theorem mem_lassoDualFeasibleSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {γ : ℝ} {y : EuclideanSpace ℝ (Fin m)} :
    y ∈ lassoDualFeasibleSet A γ ↔ ∀ j : Fin n, |(Aᵀ *ᵥ y.ofLp) j| ≤ γ := by exact Iff.rfl

/-- Classical membership decidability for `lassoDualFeasibleSet`. -/
@[nolint defsWithUnderscore]
noncomputable local instance instDecidablePredMemLassoDualFeasibleSet {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) : DecidablePred (· ∈ lassoDualFeasibleSet A γ) :=
  Classical.decPred _

/-- Convexity of `lassoDualFeasibleSet A γ`. -/
theorem convex_lassoDualFeasibleSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ) :
    Convex ℝ (lassoDualFeasibleSet A γ) := by
  intro y₁ hy₁ y₂ hy₂ s t hs ht hst j
  change |(Aᵀ *ᵥ (s • y₁.ofLp + t • y₂.ofLp)) j| ≤ γ
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  calc |s * (Aᵀ *ᵥ y₁.ofLp) j + t * (Aᵀ *ᵥ y₂.ofLp) j|
      ≤ |s * (Aᵀ *ᵥ y₁.ofLp) j| + |t * (Aᵀ *ᵥ y₂.ofLp) j| := abs_add_le _ _
    _ = s * |(Aᵀ *ᵥ y₁.ofLp) j| + t * |(Aᵀ *ᵥ y₂.ofLp) j| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht]
    _ ≤ s * γ + t * γ :=
        add_le_add (mul_le_mul_of_nonneg_left (hy₁ j) hs) (mul_le_mul_of_nonneg_left (hy₂ j) ht)
    _ = γ := by rw [← add_mul, hst, one_mul]

private lemma ereal_eq_bot_of_forall_le_coe {z : EReal} (h : ∀ M : ℝ, z ≤ (M : EReal)) :
    z = ⊥ := by
  cases z with
  | bot => rfl
  | coe r => linarith [EReal.coe_le_coe_iff.mp (h (r - 1))]
  | top => exact absurd (h 0) (by simp)

/-- Conjugate $\ell_1$-norm partial infimum formula: for `0 < γ`,
`(⨅ x, ((⟪WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp), x⟫_ℝ + γ * l1Norm x : ℝ) : EReal))` equals `0` when
`y ∈ lassoDualFeasibleSet A γ` and `⊥` (`-∞`) otherwise. -/
theorem iInf_l1Norm_add_inner {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ) :
    (⨅ x : EuclideanSpace ℝ (Fin n),
        ((⟪WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp), x⟫_ℝ + γ * l1Norm x : ℝ) : EReal)) =
      if y ∈ lassoDualFeasibleSet A γ then 0 else ⊥ := by
  let w : Fin n → ℝ := Aᵀ *ᵥ y.ofLp
  by_cases hy : y ∈ lassoDualFeasibleSet A γ
  · rw [ite_eq_left hy]
    refine le_antisymm (iInf_le_of_le 0 (by simp [l1Norm_zero])) (le_iInf fun x ↦ ?_)
    change ((0 : ℝ) : EReal) ≤ _
    rw [EReal.coe_le_coe_iff, PiLp.inner_apply, l1Norm_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_nonneg fun j _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    have hprod : -(w j * x j) ≤ |w j| * |x j| := by rw [← abs_mul]; exact neg_le_abs _
    have hle : |w j| * |x j| ≤ γ * |x j| := mul_le_mul_of_nonneg_right (hy j) (abs_nonneg _)
    have hcomm : x j * (WithLp.toLp 2 w) j = w j * x j := mul_comm _ _
    linarith
  · rw [ite_eq_right hy]
    rw [mem_lassoDualFeasibleSet_iff] at hy; push Not at hy
    obtain ⟨j, hj⟩ := hy
    change γ < |w j| at hj
    have hgap : 0 < γ * (|w j| / γ - 1) := mul_pos hγ (sub_pos.mpr ((one_lt_div hγ).mpr hj))
    refine ereal_eq_bot_of_forall_le_coe fun M ↦ ?_
    let s : ℝ := if 0 ≤ w j then -1 else 1
    have hs_abs : |s| = 1 := by dsimp [s]; split_ifs <;> norm_num
    have hs_mul : s * w j = -|w j| := by
      dsimp [s]; split_ifs with hw0
      · rw [abs_of_nonneg hw0]; ring
      · rw [abs_of_neg (lt_of_not_ge hw0)]; ring
    let t : ℝ := max 0 ((-M) / (γ * (|w j| / γ - 1)))
    have ht0 : 0 ≤ t := le_max_left _ _
    have htM : -M ≤ t * (γ * (|w j| / γ - 1)) := (div_le_iff₀ hgap).mp (le_max_right _ _)
    have hmul_div : γ * (|w j| / γ - 1) = |w j| - γ := by
      rw [mul_sub, mul_div_cancel₀ _ hγ.ne', mul_one]
    rw [hmul_div, mul_sub] at htM
    let x : EuclideanSpace ℝ (Fin n) := (t * s) • EuclideanSpace.single j (1 : ℝ)
    refine iInf_le_of_le x (EReal.coe_le_coe_iff.mpr ?_)
    have hinner : ⟪WithLp.toLp 2 w, x⟫_ℝ = -t * |w j| := by
      simp only [x, real_inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
      calc t * s * (WithLp.toLp 2 w) j = t * (s * w j) := by ring
        _ = -t * |w j| := by rw [hs_mul]; ring
    have hl1 : l1Norm x = t := by
      rw [l1Norm_smul, abs_mul, abs_of_nonneg ht0, hs_abs, mul_one, l1Norm_single_one, mul_one]
    change ⟪WithLp.toLp 2 w, x⟫_ℝ + γ * l1Norm x ≤ M
    rw [hinner, hl1]; linarith

/-- Quadratic conjugate partial infimum formula:
`(⨅ u : EuclideanSpace ℝ (Fin m), ((-⟪y, u⟫_ℝ + (1 / 2) * ‖u‖ ^ 2 : ℝ) : EReal)) =
(-(1 / 2) * ‖y‖ ^ 2 : EReal)`. -/
theorem iInf_quad_sub_inner {m : ℕ} (y : EuclideanSpace ℝ (Fin m)) :
    (⨅ u : EuclideanSpace ℝ (Fin m), ((-⟪y, u⟫_ℝ + (1 / 2) * ‖u‖ ^ 2 : ℝ) : EReal)) =
      ((-(1 / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := by
  have hsq (u : EuclideanSpace ℝ (Fin m)) :
      -⟪y, u⟫_ℝ + (1 / 2) * ‖u‖ ^ 2 = (1 / 2) * ‖u - y‖ ^ 2 - (1 / 2) * ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm u y]; ring
  refine le_antisymm ?_ (le_iInf fun u ↦ EReal.coe_le_coe_iff.mpr ?_)
  · refine iInf_le_of_le y (EReal.coe_le_coe_iff.mpr ?_)
    rw [hsq, sub_self, norm_zero]; norm_num
  · rw [hsq]; linarith [sq_nonneg ‖u - y‖]

/-- Repaired joint primal infimum of `lassoSplitLagrangian`: for `0 < γ`,
`(⨅ xu, (lassoSplitLagrangian A b γ xu y : EReal))` equals `(-⟪b, y⟫_ℝ - (1 / 2) * ‖y‖ ^ 2 : EReal)`
when `y ∈ lassoDualFeasibleSet A γ` and `⊥` (`-∞`) otherwise. -/
theorem iInf_lassoSplitLagrangian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ) :
    (⨅ xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
        (lassoSplitLagrangian A b γ xu y : EReal)) =
      if y ∈ lassoDualFeasibleSet A γ then
        ((-⟪b, y⟫_ℝ - (1 / 2) * ‖y‖ ^ 2 : ℝ) : EReal)
      else ⊥ := by
  have hl1 := iInf_l1Norm_add_inner A y hγ
  have hquad := iInf_quad_sub_inner y
  by_cases hy : y ∈ lassoDualFeasibleSet A γ
  · rw [ite_eq_left hy] at hl1 ⊢
    refine le_antisymm ?_ (le_iInf fun xu ↦ EReal.coe_le_coe_iff.mpr ?_)
    · refine iInf_le_of_le (WithLp.toLp 2 (0, y)) (EReal.coe_le_coe_iff.mpr ?_)
      rw [lassoSplitLagrangian_eq_decomposed]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_right, l1Norm_zero, mul_zero,
        add_zero, real_inner_self_eq_norm_sq]
      linarith
    · have hx_nn : 0 ≤ ⟪WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp), xu.fst⟫_ℝ + γ * l1Norm xu.fst :=
        EReal.coe_le_coe_iff.mp (by simpa only [EReal.coe_zero, ← hl1] using iInf_le _ xu.fst)
      have hu_lb : -(1 / 2) * ‖y‖ ^ 2 ≤ -⟪y, xu.snd⟫_ℝ + (1 / 2) * ‖xu.snd‖ ^ 2 :=
        EReal.coe_le_coe_iff.mp (by rw [← hquad]; exact iInf_le _ xu.snd)
      rw [lassoSplitLagrangian_eq_decomposed]; linarith
  · rw [ite_eq_right hy] at hl1 ⊢
    refine ereal_eq_bot_of_forall_le_coe fun M ↦ ?_
    obtain ⟨x, hx⟩ := iInf_lt_iff.mp
      (show (⨅ x : EuclideanSpace ℝ (Fin n),
          ((⟪WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp), x⟫_ℝ + γ * l1Norm x : ℝ) : EReal)) <
          ((M + ⟪b, y⟫_ℝ : ℝ) : EReal) by rw [hl1]; exact EReal.bot_lt_coe _)
    have hx' := EReal.coe_lt_coe_iff.mp hx
    refine iInf_le_of_le (WithLp.toLp 2 (x, 0)) (EReal.coe_le_coe_iff.mpr ?_)
    rw [lassoSplitLagrangian_eq_decomposed]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, inner_zero_right, norm_zero]
    linarith

/-- Primal optimality for `min {(1 / 2) * ‖u‖ ^ 2 + γ * l1Norm x : u = A x - b}`. -/
@[nolint defsWithUnderscore]
def IsLassoSplitPrimalOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (γ : ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (uStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  uStar = WithLp.toLp 2 (A *ᵥ xStar.ofLp) - b ∧
    ∀ x u, u = WithLp.toLp 2 (A *ᵥ x.ofLp) - b →
      (1 / 2) * ‖uStar‖ ^ 2 + γ * l1Norm xStar ≤ (1 / 2) * ‖u‖ ^ 2 + γ * l1Norm x

/-- Definitional unfolding of `IsLassoSplitPrimalOptimal`. -/
theorem isLassoSplitPrimalOptimal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (γ : ℝ) (xStar : EuclideanSpace ℝ (Fin n))
    (uStar : EuclideanSpace ℝ (Fin m)) :
    IsLassoSplitPrimalOptimal A b γ xStar uStar =
      (uStar = WithLp.toLp 2 (A *ᵥ xStar.ofLp) - b ∧ ∀ x u, u = WithLp.toLp 2 (A *ᵥ x.ofLp) - b →
        (1 / 2) * ‖uStar‖ ^ 2 + γ * l1Norm xStar ≤ (1 / 2) * ‖u‖ ^ 2 + γ * l1Norm x) := by rfl

@[grind =] theorem isLassoSplitPrimalOptimal_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {γ : ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    {uStar : EuclideanSpace ℝ (Fin m)} :
    IsLassoSplitPrimalOptimal A b γ xStar uStar ↔
      uStar = WithLp.toLp 2 (A *ᵥ xStar.ofLp) - b ∧ ∀ x u, u = WithLp.toLp 2 (A *ᵥ x.ofLp) - b →
        (1 / 2) * ‖uStar‖ ^ 2 + γ * l1Norm xStar ≤ (1 / 2) * ‖u‖ ^ 2 + γ * l1Norm x := by
  exact Iff.rfl

/-- Repaired dual optimality (`(D₃')`):
`max {-⟪b, y⟫_ℝ - (1 / 2) * ‖y‖ ^ 2 : y ∈ lassoDualFeasibleSet A γ}`. -/
@[nolint defsWithUnderscore]
def IsLassoDualOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (γ : ℝ) (yStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  yStar ∈ lassoDualFeasibleSet A γ ∧ ∀ y ∈ lassoDualFeasibleSet A γ,
    -⟪b, y⟫_ℝ - (1 / 2) * ‖y‖ ^ 2 ≤ -⟪b, yStar⟫_ℝ - (1 / 2) * ‖yStar‖ ^ 2

/-- Definitional unfolding of `IsLassoDualOptimal`. -/
theorem isLassoDualOptimal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (γ : ℝ) (yStar : EuclideanSpace ℝ (Fin m)) :
    IsLassoDualOptimal A b γ yStar =
      (yStar ∈ lassoDualFeasibleSet A γ ∧ ∀ y ∈ lassoDualFeasibleSet A γ,
        -⟪b, y⟫_ℝ - (1 / 2) * ‖y‖ ^ 2 ≤ -⟪b, yStar⟫_ℝ - (1 / 2) * ‖yStar‖ ^ 2) := by rfl

@[grind =] theorem isLassoDualOptimal_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {γ : ℝ} {yStar : EuclideanSpace ℝ (Fin m)} :
    IsLassoDualOptimal A b γ yStar ↔
      yStar ∈ lassoDualFeasibleSet A γ ∧ ∀ y ∈ lassoDualFeasibleSet A γ,
        -⟪b, y⟫_ℝ - (1 / 2) * ‖y‖ ^ 2 ≤ -⟪b, yStar⟫_ℝ - (1 / 2) * ‖yStar‖ ^ 2 := by exact Iff.rfl

/-- Literal dual optimality (`(D₃)` as printed with `+ (1 / 2) * ‖y‖ ^ 2`). -/
@[nolint defsWithUnderscore]
def IsLassoLiteralDualOptimal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (γ : ℝ) (yStar : EuclideanSpace ℝ (Fin m)) : Prop :=
  yStar ∈ lassoDualFeasibleSet A γ ∧ ∀ y ∈ lassoDualFeasibleSet A γ,
    -⟪b, y⟫_ℝ + (1 / 2) * ‖y‖ ^ 2 ≤ -⟪b, yStar⟫_ℝ + (1 / 2) * ‖yStar‖ ^ 2

/-- Definitional unfolding of `IsLassoLiteralDualOptimal`. -/
theorem isLassoLiteralDualOptimal_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (γ : ℝ) (yStar : EuclideanSpace ℝ (Fin m)) :
    IsLassoLiteralDualOptimal A b γ yStar =
      (yStar ∈ lassoDualFeasibleSet A γ ∧ ∀ y ∈ lassoDualFeasibleSet A γ,
        -⟪b, y⟫_ℝ + (1 / 2) * ‖y‖ ^ 2 ≤ -⟪b, yStar⟫_ℝ + (1 / 2) * ‖yStar‖ ^ 2) := by rfl

@[grind =] theorem isLassoLiteralDualOptimal_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {γ : ℝ} {yStar : EuclideanSpace ℝ (Fin m)} :
    IsLassoLiteralDualOptimal A b γ yStar ↔
      yStar ∈ lassoDualFeasibleSet A γ ∧ ∀ y ∈ lassoDualFeasibleSet A γ,
        -⟪b, y⟫_ℝ + (1 / 2) * ‖y‖ ^ 2 ≤ -⟪b, yStar⟫_ℝ + (1 / 2) * ‖yStar‖ ^ 2 := by exact Iff.rfl

/-- **Counterexample to the literal `+ (1 / 2) * ‖y‖ ^ 2` dual objective**: on `m = 1, n = 1` with
`A = 1`, `b = 0`, `γ = 1 > 0`, `xStar = 0`, `uStar = 0`, and `yStar = 1`, both
`IsLassoSplitPrimalOptimal` and `IsLassoLiteralDualOptimal` hold, yet neither the literal partial
infimum formula `-⟪b, yStar⟫_ℝ + (1 / 2) * ‖yStar‖ ^ 2` nor the saddle-point property holds. -/
theorem exists_lassoLiteralDual_not_saddlePoint :
    ∃ (A : Matrix (Fin 1) (Fin 1) ℝ) (b : EuclideanSpace ℝ (Fin 1)) (γ : ℝ)
      (xStar : EuclideanSpace ℝ (Fin 1)) (uStar yStar : EuclideanSpace ℝ (Fin 1)),
      0 < γ ∧ IsLassoSplitPrimalOptimal A b γ xStar uStar ∧
        IsLassoLiteralDualOptimal A b γ yStar ∧
        (⨅ xu : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)),
            (lassoSplitLagrangian A b γ xu yStar : EReal)) ≠
          ((-⟪b, yStar⟫_ℝ + (1 / 2) * ‖yStar‖ ^ 2 : ℝ) : EReal) ∧
        ¬ IsSaddlePointOn Set.univ Set.univ (lassoSplitLagrangian A b γ)
            (WithLp.toLp 2 (xStar, uStar)) yStar := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := 1
  let yStar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  have hyStar_norm : ‖yStar‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [yStar]
  have hyStar_feas : yStar ∈ lassoDualFeasibleSet A 1 := fun j ↦ by
    fin_cases j; simp [A, yStar]
  refine ⟨A, 0, 1, 0, 0, yStar, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · refine ⟨by ext i; simp [A], fun x u _ ↦ ?_⟩
    simp only [norm_zero, l1Norm_zero, one_mul]; linarith [sq_nonneg ‖u‖, l1Norm_nonneg x]
  · refine ⟨hyStar_feas, fun y hy ↦ ?_⟩
    have hy0 : |y 0| ≤ 1 := by simpa [A] using hy 0
    have hynorm : ‖y‖ ^ 2 ≤ 1 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp only [Fin.sum_univ_one, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_abs (y 0), abs_nonneg (y 0)]
    simp only [inner_zero_left, neg_zero, zero_add, hyStar_norm]; linarith
  · rw [iInf_lassoSplitLagrangian A 0 yStar zero_lt_one, ite_eq_left hyStar_feas]
    intro heq
    have hreal := EReal.coe_eq_coe_iff.mp heq
    simp only [inner_zero_left, neg_zero, zero_sub, zero_add, hyStar_norm] at hreal
    norm_num at hreal
  · intro hsp
    have hineq := hsp (WithLp.toLp 2 (0, yStar)) (Set.mem_univ _) 0 (Set.mem_univ _)
    simp only [lassoSplitLagrangian_apply, WithLp.toLp_fst, WithLp.toLp_snd, norm_zero,
      l1Norm_zero, inner_zero_left, hyStar_norm] at hineq
    have h0 : WithLp.toLp 2 (A *ᵥ (0 : EuclideanSpace ℝ (Fin 1)).ofLp) = 0 := by ext i; simp [A]
    rw [h0, sub_zero, zero_sub, inner_neg_right, real_inner_self_eq_norm_sq, hyStar_norm] at hineq
    norm_num at hineq

private lemma lassoSplit_first_order_optimality {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {γ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)}
    (hγ : 0 < γ) (hx : IsLassoSplitPrimalOptimal A b γ xStar uStar) :
    uStar ∈ lassoDualFeasibleSet A γ ∧
      -⟪b, uStar⟫_ℝ - (1 / 2) * ‖uStar‖ ^ 2 = (1 / 2) * ‖uStar‖ ^ 2 + γ * l1Norm xStar := by
  have hvar (x : EuclideanSpace ℝ (Fin n)) :
      0 ≤ ⟪WithLp.toLp 2 (Aᵀ *ᵥ uStar.ofLp), x - xStar⟫_ℝ +
        γ * l1Norm x - γ * l1Norm xStar := by
    let d : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A *ᵥ (x - xStar).ofLp)
    have hstep (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
        0 ≤ (⟪uStar, d⟫_ℝ + γ * l1Norm x - γ * l1Norm xStar) + (1 / 2) * t * ‖d‖ ^ 2 := by
      let xt : EuclideanSpace ℝ (Fin n) := (1 - t) • xStar + t • x
      let ut : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A *ᵥ xt.ofLp) - b
      have hut : ut = uStar + t • d := by
        ext i
        have hxt : xt.ofLp = xStar.ofLp + t • (x - xStar).ofLp := by
          ext j; change (1 - t) * xStar j + t * x j = xStar j + t * (x j - xStar j); ring
        have hlin : (A *ᵥ xt.ofLp) i = (A *ᵥ xStar.ofLp) i + t * (A *ᵥ (x - xStar).ofLp) i := by
          rw [hxt, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have huStar_i := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v i) hx.1
        change (A *ᵥ xt.ofLp) i - b i = uStar i + t * (A *ᵥ (x - xStar).ofLp) i
        change uStar i = (A *ᵥ xStar.ofLp) i - b i at huStar_i
        linarith
      have hopt := hx.2 xt ut rfl
      rw [hut, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht0.le] at hopt
      have hc := (convexOn_l1Norm n).2 (Set.mem_univ xStar) (Set.mem_univ x)
        (sub_nonneg.mpr ht1.le) ht0.le (by ring)
      simp only [smul_eq_mul] at hc
      have hl1 : γ * l1Norm xt ≤ γ * l1Norm xStar + t * (γ * l1Norm x - γ * l1Norm xStar) := by
        linarith [mul_le_mul_of_nonneg_left hc hγ.le]
      exact nonneg_of_mul_nonneg_right
        (show 0 ≤ t * ((⟪uStar, d⟫_ℝ + γ * l1Norm x - γ * l1Norm xStar) + (1 / 2) * t * ‖d‖ ^ 2) by
          nlinarith) ht0
    rw [← euclidean_inner_mulVec_eq_transpose A (x - xStar) uStar]
    by_contra hneg; push Not at hneg
    set δ : ℝ := -(⟪uStar, d⟫_ℝ + γ * l1Norm x - γ * l1Norm xStar)
    have hδ : 0 < δ := neg_pos.mpr hneg
    have hdenom : 0 < ‖d‖ ^ 2 + 1 := by positivity
    let t : ℝ := min (1 / 2) (δ / (‖d‖ ^ 2 + 1))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ hdenom)
    have ht1 : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hmul1 : t * ‖d‖ ^ 2 ≤ δ / (‖d‖ ^ 2 + 1) * ‖d‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg ‖d‖)
    have hmul2 : δ / (‖d‖ ^ 2 + 1) * ‖d‖ ^ 2 ≤ δ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hdenom]; nlinarith [sq_nonneg ‖d‖]
    linarith [hstep t ht0 ht1]
  have h0 := hvar 0
  simp only [zero_sub, inner_neg_right, l1Norm_zero, mul_zero, add_zero] at h0
  have h2 := hvar ((2 : ℝ) • xStar)
  have h2sub : (2 : ℝ) • xStar - xStar = xStar := by rw [two_smul, add_sub_cancel_right]
  rw [h2sub, l1Norm_smul] at h2; norm_num at h2
  have heq_inner : ⟪WithLp.toLp 2 (Aᵀ *ᵥ uStar.ofLp), xStar⟫_ℝ = -γ * l1Norm xStar := by linarith
  have hall (x : EuclideanSpace ℝ (Fin n)) :
      0 ≤ ⟪WithLp.toLp 2 (Aᵀ *ᵥ uStar.ofLp), x⟫_ℝ + γ * l1Norm x := by
    have hx_var := hvar x; rw [inner_sub_right, heq_inner] at hx_var; linarith
  refine ⟨fun j ↦ abs_le.mpr ⟨?_, ?_⟩, ?_⟩
  · have hj := hall (EuclideanSpace.single j (1 : ℝ))
    rw [EuclideanSpace.inner_single_right, l1Norm_single_one] at hj
    simp only [conj_trivial, one_mul] at hj; linarith
  · have hj := hall (-(EuclideanSpace.single j (1 : ℝ)))
    have hl1_neg : l1Norm (-(EuclideanSpace.single j (1 : ℝ))) = 1 := by
      rw [← neg_one_smul ℝ, l1Norm_smul, l1Norm_single_one]; norm_num
    rw [inner_neg_right, EuclideanSpace.inner_single_right, hl1_neg] at hj
    simp only [conj_trivial, one_mul] at hj; linarith
  · have hb : b = WithLp.toLp 2 (A *ᵥ xStar.ofLp) - uStar := by rw [hx.1]; abel
    rw [hb, inner_sub_left, real_inner_comm uStar (WithLp.toLp 2 (A *ᵥ xStar.ofLp)),
      euclidean_inner_mulVec_eq_transpose, heq_inner, real_inner_self_eq_norm_sq]
    ring

/-- **Repaired strong duality for split $\ell_1$-regularized least squares**: for `0 < γ`, if
`(xStar, uStar)` is primal optimal and `yStar` is repaired dual optimal, then
`(1 / 2) * ‖uStar‖ ^ 2 + γ * l1Norm xStar = -⟪b, yStar⟫_ℝ - (1 / 2) * ‖yStar‖ ^ 2`. -/
theorem lassoSplit_strong_duality {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {γ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar yStar : EuclideanSpace ℝ (Fin m)}
    (hγ : 0 < γ) (hx : IsLassoSplitPrimalOptimal A b γ xStar uStar)
    (hy : IsLassoDualOptimal A b γ yStar) :
    (1 / 2) * ‖uStar‖ ^ 2 + γ * l1Norm xStar = -⟪b, yStar⟫_ℝ - (1 / 2) * ‖yStar‖ ^ 2 := by
  obtain ⟨huStar_feas, huStar_val⟩ := lassoSplit_first_order_optimality hγ hx
  have hle1 : (1 / 2) * ‖uStar‖ ^ 2 + γ * l1Norm xStar ≤
      -⟪b, yStar⟫_ℝ - (1 / 2) * ‖yStar‖ ^ 2 := by rw [← huStar_val]; exact hy.2 uStar huStar_feas
  have hinf := iInf_lassoSplitLagrangian A b yStar hγ
  rw [ite_eq_left hy.1] at hinf
  have hpt : ((-⟪b, yStar⟫_ℝ - (1 / 2) * ‖yStar‖ ^ 2 : ℝ) : EReal) ≤
      (lassoSplitLagrangian A b γ (WithLp.toLp 2 (xStar, uStar)) yStar : EReal) := by
    rw [← hinf]; exact iInf_le _ (WithLp.toLp 2 (xStar, uStar))
  have hzero : WithLp.toLp 2 (A *ᵥ xStar.ofLp) - b - uStar = 0 := by rw [hx.1, sub_self]
  refine le_antisymm hle1 ?_
  simpa only [lassoSplitLagrangian_apply, WithLp.toLp_fst, WithLp.toLp_snd, hzero,
    inner_zero_right, add_zero] using EReal.coe_le_coe_iff.mp hpt

/-- **Repaired saddle-point theorem for split $\ell_1$-regularized least squares**: for `0 < γ`,
any primal optimal `(xStar, uStar)` and repaired dual optimal `yStar` form a global saddle point
`(WithLp.toLp 2 (xStar, uStar), yStar)` of `lassoSplitLagrangian A b γ`. -/
theorem isSaddlePointOn_lassoSplitLagrangian {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {γ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar yStar : EuclideanSpace ℝ (Fin m)}
    (hγ : 0 < γ) (hx : IsLassoSplitPrimalOptimal A b γ xStar uStar)
    (hy : IsLassoDualOptimal A b γ yStar) :
    IsSaddlePointOn Set.univ Set.univ (lassoSplitLagrangian A b γ)
        (WithLp.toLp 2 (xStar, uStar)) yStar ∧
      lassoSplitLagrangian A b γ (WithLp.toLp 2 (xStar, uStar)) yStar =
        (1 / 2) * ‖uStar‖ ^ 2 + γ * l1Norm xStar := by
  have hsd := lassoSplit_strong_duality hγ hx hy
  have hzero : WithLp.toLp 2 (A *ᵥ xStar.ofLp) - b - uStar = 0 := by rw [hx.1, sub_self]
  have hval_left (y : EuclideanSpace ℝ (Fin m)) :
      lassoSplitLagrangian A b γ (WithLp.toLp 2 (xStar, uStar)) y =
        (1 / 2) * ‖uStar‖ ^ 2 + γ * l1Norm xStar := by simp [lassoSplitLagrangian_apply, hzero]
  refine ⟨fun xu _ y _ ↦ ?_, hval_left yStar⟩
  rw [hval_left y, hsd]
  have hinf := iInf_lassoSplitLagrangian A b yStar hγ
  rw [ite_eq_left hy.1] at hinf
  exact EReal.coe_le_coe_iff.mp (by rw [← hinf]; exact iInf_le _ xu)

/-- **Repaired minimax and maximin equality for split $\ell_1$-regularized least squares**: for
`0 < γ`, at any primal optimal `(xStar, uStar)` and repaired dual optimal `yStar`, both
`⨆ y, ⨅ xu, lassoSplitLagrangian A b γ xu y` and `⨅ xu, ⨆ y, lassoSplitLagrangian A b γ xu y` equal
`lassoSplitLagrangian A b γ (WithLp.toLp 2 (xStar, uStar)) yStar` in `EReal`. -/
theorem minimax_lassoSplitLagrangian {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin m)} {γ : ℝ}
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar yStar : EuclideanSpace ℝ (Fin m)}
    (hγ : 0 < γ) (hx : IsLassoSplitPrimalOptimal A b γ xStar uStar)
    (hy : IsLassoDualOptimal A b γ yStar) :
    (⨆ y : EuclideanSpace ℝ (Fin m),
        ⨅ xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
          (lassoSplitLagrangian A b γ xu y : EReal)) =
        (lassoSplitLagrangian A b γ (WithLp.toLp 2 (xStar, uStar)) yStar : EReal) ∧
      (⨅ xu : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)),
          ⨆ y : EuclideanSpace ℝ (Fin m),
            (lassoSplitLagrangian A b γ xu y : EReal)) =
        (lassoSplitLagrangian A b γ (WithLp.toLp 2 (xStar, uStar)) yStar : EReal) := by
  obtain ⟨hmaximin, hminimax⟩ :=
    minimax_ereal_eq_of_isSaddlePointOn (Set.mem_univ _) (Set.mem_univ _)
      (isSaddlePointOn_lassoSplitLagrangian hγ hx hy).1
  simp only [biInf_univ_eq', biSup_univ_eq'] at hmaximin hminimax
  exact ⟨hmaximin, hminimax⟩

/-- **Non-vacuity witness for repaired Example 2.2(iii)**: on `m = 2, n = 2` with `A = 1`,
`b = (2, -2)`, `γ = 1 > 0`, `xStar = (1, -1)`, `uStar = (-1, 1)`, and `yStar = (-1, 1)`,
both `IsLassoSplitPrimalOptimal` and the repaired `IsLassoDualOptimal` hold jointly on nonzero
vectors. -/
theorem exists_nontrivial_lassoSplit_primal_dual_optimal :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (b : EuclideanSpace ℝ (Fin 2)) (γ : ℝ)
      (xStar : EuclideanSpace ℝ (Fin 2)) (uStar yStar : EuclideanSpace ℝ (Fin 2)),
      0 < γ ∧ A ≠ 0 ∧ b ≠ 0 ∧ xStar ≠ 0 ∧ uStar ≠ 0 ∧ yStar ≠ 0 ∧
      IsLassoSplitPrimalOptimal A b γ xStar uStar ∧
      IsLassoDualOptimal A b γ yStar := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -2]
  let xStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
  let uStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  let yStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]
  have hb0 : b ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [b] at this
  have hx0 : xStar ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [xStar] at this
  have hu0 : uStar ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [uStar] at this
  have hy0 : yStar ≠ 0 := by
    intro h; have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h; norm_num [yStar] at this
  refine ⟨A, b, 1, xStar, uStar, yStar, zero_lt_one, one_ne_zero, hb0, hx0, hu0, hy0, ?_, ?_⟩
  · refine ⟨by ext i; fin_cases i <;> norm_num [A, b, xStar, uStar], fun x u hu ↦ ?_⟩
    have hu_eq : ∀ i : Fin 2, u i = x i - b i := fun i ↦ by
      have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) hu
      simpa [A] using this
    have hu0_sq : ‖uStar‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [Fin.sum_univ_two, uStar]; norm_num
    have hl1_xStar : l1Norm xStar = 2 := by
      simp [l1Norm_def, Fin.sum_univ_two, xStar]; norm_num
    have hu_sq : ‖u‖ ^ 2 = (x 0 - 2) ^ 2 + (x 1 + 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      have h0 := hu_eq 0; have h1 := hu_eq 1
      simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      change u 0 * u 0 + u 1 * u 1 = (x 0 - 2) ^ 2 + (x 1 + 2) ^ 2
      rw [h0, h1]
      ring
    have hl1_x : l1Norm x = |x 0| + |x 1| := by simp [l1Norm_def, Fin.sum_univ_two]
    have h0_ge := le_abs_self (x 0)
    have h1_ge := neg_le_abs (x 1)
    rw [hu0_sq, hl1_xStar, hu_sq, hl1_x]
    nlinarith [sq_nonneg (x 0 - 1), sq_nonneg (x 1 + 1)]
  · refine ⟨fun j ↦ by fin_cases j <;> norm_num [A, yStar], fun y hy ↦ ?_⟩
    have hy0_abs : |y 0| ≤ 1 := by simpa [A] using hy 0
    have hy1_abs : |y 1| ≤ 1 := by simpa [A] using hy 1
    have hy0_le : -1 ≤ y 0 := (abs_le.mp hy0_abs).1
    have hy1_le : y 1 ≤ 1 := (abs_le.mp hy1_abs).2
    have hby : ⟪b, y⟫_ℝ = 2 * y 0 - 2 * y 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [b]; ring
    have hy_sq : ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [sq]
    have hbyStar : ⟪b, yStar⟫_ℝ = -4 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [b, yStar]; norm_num
    have hyStar_sq : ‖yStar‖ ^ 2 = 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_two]
      simp [yStar]; norm_num
    rw [hby, hy_sq, hbyStar, hyStar_sq]
    nlinarith [sq_nonneg (y 0 + 1), sq_nonneg (y 1 - 1)]

end LassoSplitExample

/-! ### 2. Subgradient oracle and explicit alternating step (Example 3.1) -/

section LassoSplitSubgradient

/-- Coordinatewise sign vector `coordSign x ∈ EuclideanSpace ℝ (Fin n)` taking values `1`, `0`, or
`-1` according to the sign of `x i`. -/
@[nolint defsWithUnderscore]
noncomputable def coordSign {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ if 0 < x i then (1 : ℝ) else if x i = 0 then 0 else -1

/-- Definitional unfolding of `coordSign`. -/
theorem coordSign_def {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    coordSign x = WithLp.toLp 2 fun i ↦ if 0 < x i then (1 : ℝ) else if x i = 0 then 0 else -1 := by
  rfl

@[simp] theorem coordSign_apply_pos {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hi : 0 < x i) : coordSign x i = 1 := by
  simp [coordSign_def, hi]

@[simp] theorem coordSign_apply_zero {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hi : x i = 0) : coordSign x i = 0 := by
  simp [coordSign_def, hi]

@[simp] theorem coordSign_apply_neg {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hi : x i < 0) : coordSign x i = -1 := by
  have h1 : ¬ 0 < x i := not_lt.mpr hi.le
  have h2 : x i ≠ 0 := hi.ne
  simp [coordSign_def, h1, h2]

/-- `coordSign x` belongs to the subdifferential `hilbertSubdiff l1Norm x` for every `x`. -/
theorem mem_hilbertSubdiff_l1Norm_coordSign {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    coordSign x ∈ hilbertSubdiff (l1Norm (n := n)) x := by
  rw [mem_hilbertSubdiff_iff]
  intro z
  rw [l1Norm_def, l1Norm_def, PiLp.inner_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
  rcases lt_trichotomy (x i) 0 with hneg | hzero | hpos
  · rw [coordSign_apply_neg hneg, abs_of_neg hneg]
    linarith [neg_le_abs (z i)]
  · rw [coordSign_apply_zero hzero, hzero, abs_zero]
    linarith [abs_nonneg (z i)]
  · rw [coordSign_apply_pos hpos, abs_of_pos hpos]
    linarith [le_abs_self (z i)]

/-- `x`-component subgradient `Aᵀ y + γ • coordSign x` of `lassoSplitLagrangian`. -/
@[nolint defsWithUnderscore]
noncomputable def lassoSplitSubgradX {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp) + γ • coordSign x

/-- Definitional unfolding of `lassoSplitSubgradX`. -/
theorem lassoSplitSubgradX_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (γ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m)) :
    lassoSplitSubgradX A γ x y = WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp) + γ • coordSign x := by rfl

/-- `u`-component gradient `-y + u` of `lassoSplitLagrangian`. -/
@[nolint defsWithUnderscore]
def lassoSplitSubgradU {m : ℕ} (u y : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  -y + u

/-- Definitional unfolding of `lassoSplitSubgradU`. -/
theorem lassoSplitSubgradU_def {m : ℕ} (u y : EuclideanSpace ℝ (Fin m)) :
    lassoSplitSubgradU u y = -y + u := by rfl

/-- `y`-component gradient `-A x + u + b` of `-lassoSplitLagrangian`. -/
@[nolint defsWithUnderscore]
noncomputable def lassoSplitSubgradY {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  -WithLp.toLp 2 (A *ᵥ x.ofLp) + u + b

/-- Definitional unfolding of `lassoSplitSubgradY`. -/
theorem lassoSplitSubgradY_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    lassoSplitSubgradY A b x u = -WithLp.toLp 2 (A *ᵥ x.ofLp) + u + b := by rfl

/-- For `0 ≤ γ`, `(lassoSplitSubgradX A γ x y, lassoSplitSubgradU u y)` and
`lassoSplitSubgradY A b x u` belong to the saddle subdifferential of `lassoSplitLagrangian A b γ`
at `((x, u), y)`. -/
theorem mem_saddleSubdiffOn_lassoSplitLagrangian {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 ≤ γ)
    (x : EuclideanSpace ℝ (Fin n)) (u y : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (WithLp.toLp 2 (lassoSplitSubgradX A γ x y, lassoSplitSubgradU u y),
        lassoSplitSubgradY A b x u) ∈
      saddleSubdiffOn Set.univ Set.univ (lassoSplitLagrangian A b γ)
        (WithLp.toLp 2 (WithLp.toLp 2 (x, u), y)) := by
  rw [mem_saddleSubdiffOn_toLp_iff, subdiffOn_univ, subdiffOn_univ, mem_hilbertSubdiff_iff,
    mem_hilbertSubdiff_iff]
  refine ⟨fun xu' ↦ ?_, fun y' ↦ ?_⟩
  · have hl1 := (mem_hilbertSubdiff_iff.mp (mem_hilbertSubdiff_l1Norm_coordSign x)) xu'.fst
    have hl1_scaled : γ * l1Norm x + ⟪γ • coordSign x, xu'.fst - x⟫_ℝ ≤ γ * l1Norm xu'.fst := by
      rw [real_inner_smul_left]
      linarith [mul_le_mul_of_nonneg_left hl1 hγ]
    have hquad : (1 / 2) * ‖u‖ ^ 2 - ⟪y, u⟫_ℝ + ⟪-y + u, xu'.snd - u⟫_ℝ ≤
        (1 / 2) * ‖xu'.snd‖ ^ 2 - ⟪y, xu'.snd⟫_ℝ := by
      have hsq := norm_add_sq_real u (xu'.snd - u)
      rw [add_sub_cancel] at hsq
      have hlin1 : ⟪-y + u, xu'.snd - u⟫_ℝ = -⟪y, xu'.snd - u⟫_ℝ + ⟪u, xu'.snd - u⟫_ℝ := by
        rw [inner_add_left, inner_neg_left]
      have hlin2 : ⟪y, xu'.snd - u⟫_ℝ = ⟪y, xu'.snd⟫_ℝ - ⟪y, u⟫_ℝ := inner_sub_right _ _ _
      linarith [sq_nonneg ‖xu'.snd - u‖]
    have hinner_prod :
        ⟪WithLp.toLp 2 (lassoSplitSubgradX A γ x y, lassoSplitSubgradU u y),
            xu' - WithLp.toLp 2 (x, u)⟫_ℝ =
          ⟪WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp), xu'.fst - x⟫_ℝ +
            ⟪γ • coordSign x, xu'.fst - x⟫_ℝ + ⟪-y + u, xu'.snd - u⟫_ℝ := by
      rw [WithLp.prod_inner_apply]
      simp only [lassoSplitSubgradX_def, lassoSplitSubgradU_def, inner_add_left]
      rfl
    have hlin_x : ⟪WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp), xu'.fst - x⟫_ℝ =
        ⟪WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp), xu'.fst⟫_ℝ -
          ⟪WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp), x⟫_ℝ := inner_sub_right _ _ _
    rw [lassoSplitLagrangian_eq_decomposed, lassoSplitLagrangian_eq_decomposed,
      WithLp.toLp_fst, WithLp.toLp_snd, hinner_prod, hlin_x]
    linarith
  · rw [lassoSplitLagrangian_apply, lassoSplitLagrangian_apply, WithLp.toLp_fst, WithLp.toLp_snd]
    have hinner : ⟪lassoSplitSubgradY A b x u, y' - y⟫_ℝ =
        -⟪y' - y, WithLp.toLp 2 (A *ᵥ x.ofLp) - b - u⟫_ℝ := by
      rw [lassoSplitSubgradY_def, real_inner_comm]
      have heq : -WithLp.toLp 2 (A *ᵥ x.ofLp) + u + b =
          -(WithLp.toLp 2 (A *ᵥ x.ofLp) - b - u) := by abel
      rw [heq, inner_neg_right]
    rw [hinner, inner_sub_left]
    linarith

/-- Explicit alternating subgradient update formulas for `lassoSplitLagrangian A b γ` on
`Set.univ × Set.univ`: one step with step size `t` updates `(x, u)` to
`(x - t • (WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp) + γ • coordSign x), u - t • (-y + u))` and `y` to
`y - t • (-WithLp.toLp 2 (A *ᵥ x.ofLp) + u + b)`. -/
theorem lassoSplit_asm_step_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (γ t : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u y : EuclideanSpace ℝ (Fin m)) :
    metricProj Set.univ
        (WithLp.toLp 2 (x, u) -
          t • WithLp.toLp 2 (lassoSplitSubgradX A γ x y, lassoSplitSubgradU u y)) =
      WithLp.toLp 2
        (x - t • (WithLp.toLp 2 (Aᵀ *ᵥ y.ofLp) + γ • coordSign x),
         u - t • (-y + u)) ∧
    metricProj Set.univ (y - t • lassoSplitSubgradY A b x u) =
      y - t • (-WithLp.toLp 2 (A *ᵥ x.ofLp) + u + b) := by
  refine ⟨?_, ?_⟩
  · rw [metricProj_eq_self (Set.mem_univ _)]
    rfl
  · rw [metricProj_eq_self (Set.mem_univ _), lassoSplitSubgradY_def]

end LassoSplitSubgradient

end Papers.arxiv_2305_15653
