

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moslem Zamani, François Glineur, "Exact
   convergence rate of the last iterate in subgradient methods", arXiv:2307.11134v1,
   https://arxiv.org/abs/2307.11134v1. Original paper copyright (c) 2023 Moslem Zamani, François
   Glineur, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_11134.ConstantStepSize

/-!
# Tightness of Constant Step-Size Projected Subgradient Convergence

Exactness of the worst-case last-iterate convergence rate `B * R * constStepLastRate N h` for the
constant normalized step-size projected subgradient method (`constNormStep B R h`) in both the
short-step regime `0 < h ≤ ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹` (univariate absolute-value instance
on `ℝ` and lifted Euclidean instances on `EuclideanSpace ℝ (Fin d)`) and the long-step regime
`((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h` (`1 ≤ N`, via the corrected multi-dimensional max-affine
construction on `EuclideanSpace ℝ (Fin (N + 1))`), together with the unified exactness theorem,
the `N = 1` specialization on `EuclideanSpace ℝ (Fin 3)`, and companion counterexamples for the
Section 3.3 Example 1 intercept formula and horizon condition.

## Main declarations

- **Short-step tightness**:
  `Papers.arxiv_2307_11134.exists_constNormStep_short_tight_real`,
  `Papers.arxiv_2307_11134.exists_constNormStep_short_tight_euclidean`.
- **Long-step worst-case construction**:
  `Papers.arxiv_2307_11134.longStepGamma`, `Papers.arxiv_2307_11134.longStepGamma_def`,
  `Papers.arxiv_2307_11134.longStepGamma_zero`, `Papers.arxiv_2307_11134.longStepGamma_one`,
  `Papers.arxiv_2307_11134.longStepGamma_succ`, `Papers.arxiv_2307_11134.longStepGamma_pos`,
  `Papers.arxiv_2307_11134.longStepGamma_nonneg`,
  `Papers.arxiv_2307_11134.longStepGamma_succ_self`,
  `Papers.arxiv_2307_11134.longStepGamma_sq_succ`,
  `Papers.arxiv_2307_11134.sum_longStepGamma_sq_div_pow_four_add`,
  `Papers.arxiv_2307_11134.longStepSlope`, `Papers.arxiv_2307_11134.longStepSlope_def`,
  `Papers.arxiv_2307_11134.longStepSlope_zero`, `Papers.arxiv_2307_11134.longStepSlope_apply`,
  `Papers.arxiv_2307_11134.norm_longStepSlope_eq_one`,
  `Papers.arxiv_2307_11134.inner_longStepSlope_of_lt`,
  `Papers.arxiv_2307_11134.longStepIter`, `Papers.arxiv_2307_11134.longStepIter_def`,
  `Papers.arxiv_2307_11134.longStepIter_zero`, `Papers.arxiv_2307_11134.longStepIter_one`,
  `Papers.arxiv_2307_11134.longStepIter_succ`, `Papers.arxiv_2307_11134.longStepIntercept`,
  `Papers.arxiv_2307_11134.longStepIntercept_def`,
  `Papers.arxiv_2307_11134.longStepIntercept_zero`,
  `Papers.arxiv_2307_11134.longStepIntercept_one`,
  `Papers.arxiv_2307_11134.longStepIntercept_last`,
  `Papers.arxiv_2307_11134.longStepIntercept_pos`,
  `Papers.arxiv_2307_11134.inner_longStepSlope_longStepIter_of_le`,
  `Papers.arxiv_2307_11134.inner_longStepSlope_longStepIter_lt`,
  `Papers.arxiv_2307_11134.longStepObj`, `Papers.arxiv_2307_11134.longStepObj_def`,
  `Papers.arxiv_2307_11134.longStepObj_apply_zero`,
  `Papers.arxiv_2307_11134.longStepObj_eq_maxAffineFun_intercept`,
  `Papers.arxiv_2307_11134.convexOn_longStepObj`,
  `Papers.arxiv_2307_11134.isSubdifferentiableOn_longStepObj`,
  `Papers.arxiv_2307_11134.hasBoundedSubgradOn_longStepObj`,
  `Papers.arxiv_2307_11134.isMinOn_longStepObj_zero`,
  `Papers.arxiv_2307_11134.longStepObj_longStepIter_eq`,
  `Papers.arxiv_2307_11134.longStepSlope_mem_hilbertSubdiff_longStepObj`,
  `Papers.arxiv_2307_11134.isProjSubgradTraj_longStepObj`,
  `Papers.arxiv_2307_11134.exists_constNormStep_long_tight_euclidean`.
- **Unified tightness and `N = 1` specialization**:
  `Papers.arxiv_2307_11134.exists_constNormStep_tight_instance`,
  `Papers.arxiv_2307_11134.exists_oneStep_tight_fin3`.
- **Counterexamples**:
  `Papers.arxiv_2307_11134.literalExample35_counterexample`,
  `Papers.arxiv_2307_11134.not_exists_constNormStep_tight_zero_of_one_lt`.

## Source correspondence

Read against Section 3.3 (lines 410–461) of
`subgradient-last-arxiv.tex`
(Moslem Zamani and François Glineur, *Exact convergence rate of the last iterate in subgradient
methods*, arXiv:2307.11134v1); see `README.md#formalization-notes` for details on the Section 3.3
Example 1 intercept formula and `1 ≤ N` condition:
- Short-step tightness (`0 < h ≤ 1 / s_{N+1}^2`, line 414):
  `Papers.arxiv_2307_11134.exists_constNormStep_short_tight_real`,
  `Papers.arxiv_2307_11134.exists_constNormStep_short_tight_euclidean`.
- Long-step construction (Section 3.3, Example 1, lines 418–461, Eq. (3.3)):
  `Papers.arxiv_2307_11134.longStepGamma`, `Papers.arxiv_2307_11134.longStepSlope`,
  `Papers.arxiv_2307_11134.longStepIter`, `Papers.arxiv_2307_11134.longStepIntercept`,
  `Papers.arxiv_2307_11134.longStepObj`, `Papers.arxiv_2307_11134.norm_longStepSlope_eq_one`,
  `Papers.arxiv_2307_11134.inner_longStepSlope_of_lt`,
  `Papers.arxiv_2307_11134.exists_constNormStep_long_tight_euclidean`.
- Exactness of Theorem 3.4:
  `Papers.arxiv_2307_11134.exists_constNormStep_tight_instance`,
  `Papers.arxiv_2307_11134.exists_oneStep_tight_fin3`.
-/

public section

open Set BigOperators Optimization
open scoped InnerProductSpace

namespace Papers.arxiv_2307_11134

private lemma finset_Icc_one_succ_tight (m : ℕ) :
    Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private lemma stdRecipStepSeq_pos (k : ℕ) : 0 < stdRecipStepSeq k :=
  recipStepSeq_pos zero_lt_one k

private lemma one_le_stdRecipStepSeq (k : ℕ) : 1 ≤ stdRecipStepSeq k := by
  induction k with
  | zero => exact le_rfl
  | succ m ih =>
    cases m with
    | zero => exact le_rfl
    | succ n =>
      rw [stdRecipStepSeq_def, recipStepSeq_add_two]
      exact ih.trans (le_add_of_nonneg_right
        (inv_nonneg.mpr (recipStepSeq_pos zero_lt_one (n + 1)).le))

private lemma one_lt_stdRecipStepSeq {k : ℕ} (hk : 2 ≤ k) : 1 < stdRecipStepSeq k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [stdRecipStepSeq_succ (by omega)]
    exact ih.trans (lt_add_of_pos_right _ (inv_pos.mpr (stdRecipStepSeq_pos m)))

private lemma one_add_two_mul_le_stdRecipStepSeq_succ_sq (k : ℕ) :
    1 + 2 * (k : ℝ) ≤ (stdRecipStepSeq (k + 1)) ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hs_pos : 0 < stdRecipStepSeq (m + 1) := stdRecipStepSeq_pos (m + 1)
    rw [stdRecipStepSeq_succ (Nat.succ_pos m), add_sq, mul_assoc, mul_inv_cancel₀ hs_pos.ne',
      mul_one]
    push_cast
    linarith [sq_nonneg (stdRecipStepSeq (m + 1))⁻¹]

private lemma euclidean_inner_eq_sum_tight {n : ℕ} (u v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, v⟫_ℝ = ∑ j : Fin n, u j * v j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, mul_comm]

private lemma inner_single_one_left_tight {n : ℕ} (i : Fin n) (y : EuclideanSpace ℝ (Fin n)) :
    ⟪EuclideanSpace.single i (1 : ℝ), y⟫_ℝ = y i := by
  rw [euclidean_inner_eq_sum_tight]
  simp [EuclideanSpace.single, PiLp.single_apply]

private lemma sum_fin_val_eq_add_sum_Icc {N : ℕ} (F : ℕ → ℝ) :
    ∑ j : Fin (N + 1), F j.1 = F 0 + ∑ m ∈ Finset.Icc 1 N, F m := by
  rw [Fin.sum_univ_succ]
  congr 1
  refine Finset.sum_bij (fun (i : Fin N) _ ↦ i.1 + 1)
    (fun i _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos i.1, i.2⟩)
    (fun i₁ _ i₂ _ h ↦ Fin.ext (by omega))
    (fun m hm ↦ ⟨⟨m - 1, by have := Finset.mem_Icc.mp hm; omega⟩, Finset.mem_univ _,
      by have := Finset.mem_Icc.mp hm; dsimp; omega⟩)
    (fun i _ ↦ rfl)

/-! ### 1. Short-step tightness (`0 < h ≤ ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹`) -/

section ShortStepTightness

private lemma abs_mul_subgrad_nonneg {B y₀ : ℝ} (hB : 0 ≤ B) (hy₀ : 0 ≤ y₀) :
    B ∈ hilbertSubdiff (fun y : ℝ ↦ B * |y|) y₀ := by
  rw [mem_hilbertSubdiff_iff]
  intro y
  rw [abs_of_nonneg hy₀, RCLike.inner_apply, conj_trivial]
  linarith [mul_le_mul_of_nonneg_left (le_abs_self y) hB]

private lemma abs_mul_subgrad_nonpos {B y₀ : ℝ} (hB : 0 ≤ B) (hy₀ : y₀ ≤ 0) :
    -B ∈ hilbertSubdiff (fun y : ℝ ↦ B * |y|) y₀ := by
  rw [mem_hilbertSubdiff_iff]
  intro y
  rw [abs_of_nonpos hy₀, RCLike.inner_apply, conj_trivial]
  linarith [mul_le_mul_of_nonneg_left (neg_le_abs y) hB]

private lemma abs_mul_isSubdifferentiableOn {B : ℝ} (hB : 0 ≤ B) :
    IsSubdifferentiableOn Set.univ (fun y : ℝ ↦ B * |y|) := by
  rw [isSubdifferentiableOn_iff]
  intro y _
  rcases le_total 0 y with hy | hy
  · exact ⟨B, abs_mul_subgrad_nonneg hB hy⟩
  · exact ⟨-B, abs_mul_subgrad_nonpos hB hy⟩

private lemma abs_mul_hasBoundedSubgradOn {B : ℝ} (hB : 0 ≤ B) :
    HasBoundedSubgradOn Set.univ (fun y : ℝ ↦ B * |y|) B := by
  rw [hasBoundedSubgradOn_iff]
  intro y₀ _ g hg
  have h1 := mem_hilbertSubdiff_iff.mp hg (y₀ + 1)
  have h2 := mem_hilbertSubdiff_iff.mp hg (y₀ - 1)
  rw [add_sub_cancel_left, RCLike.inner_apply, conj_trivial, one_mul] at h1
  rw [sub_sub_cancel_left, RCLike.inner_apply, conj_trivial] at h2
  have ha1 : |y₀ + 1| - |y₀| ≤ 1 := by
    have h := abs_sub_abs_le_abs_sub (y₀ + 1) y₀
    rwa [add_sub_cancel_left, abs_one] at h
  have ha2 : |y₀ - 1| - |y₀| ≤ 1 := by
    have h := abs_sub_abs_le_abs_sub (y₀ - 1) y₀
    rwa [sub_sub_cancel_left, abs_neg, abs_one] at h
  have hb1 : B * |y₀ + 1| - B * |y₀| ≤ B := by nlinarith
  have hb2 : B * |y₀ - 1| - B * |y₀| ≤ B := by nlinarith
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Short-step tightness on `ℝ`**: for any `N : ℕ`, `0 ≤ B`, `0 ≤ R`, and
`0 < h ≤ ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹`, the univariate objective `f y = B * |y|` with
minimizer `0` and initial iterate `x 1 = R` realizes a constant normalized step-size trajectory
achieving `f (x (N + 1)) - f 0 = B * R * (1 - N * h)`. -/
theorem exists_constNormStep_short_tight_real {N : ℕ} {B R h : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hh : 0 < h)
    (hh_le : h ≤ ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹) :
    let f : ℝ → ℝ := fun y ↦ B * |y|
    ∃ x g : ℕ → ℝ,
      ConvexOn ℝ Set.univ f ∧ IsSubdifferentiableOn Set.univ f ∧
        HasBoundedSubgradOn Set.univ f B ∧ IsMinOn f Set.univ (0 : ℝ) ∧
        x 1 = R ∧ ‖x 1 - 0‖ ≤ R ∧
        IsProjSubgradTraj Set.univ f N (constNormStep B R h) x g ∧
        f (x (N + 1)) - f 0 = B * R * (1 - (N : ℝ) * h) := by
  intro f
  have hsub : IsSubdifferentiableOn Set.univ f := abs_mul_isSubdifferentiableOn hB
  have hconv : ConvexOn ℝ Set.univ f := hsub.convexOn convex_univ
  have hbnd : HasBoundedSubgradOn Set.univ f B := abs_mul_hasBoundedSubgradOn hB
  have hmin : IsMinOn f Set.univ (0 : ℝ) := fun y _ ↦ by
    dsimp [f]; rw [abs_zero, mul_zero]; exact mul_nonneg hB (abs_nonneg y)
  have hs_pos : 0 < (stdRecipStepSeq (N + 1)) ^ 2 :=
    sq_pos_of_pos (stdRecipStepSeq_pos (N + 1))
  have hs_ge : 1 + 2 * (N : ℝ) ≤ (stdRecipStepSeq (N + 1)) ^ 2 :=
    one_add_two_mul_le_stdRecipStepSeq_succ_sq N
  have hNh_lt : (N : ℝ) * h < 1 := by
    have hmul : (N : ℝ) * h ≤ (N : ℝ) * ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left hh_le (Nat.cast_nonneg N)
    have hlt : (N : ℝ) * ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hs_pos]
      linarith [Nat.cast_nonneg (α := ℝ) N]
    exact hmul.trans_lt hlt
  let x : ℕ → ℝ := fun k ↦ if B = 0 then R else R * (1 - ((k - 1 : ℕ) : ℝ) * h)
  let g : ℕ → ℝ := fun _ ↦ B
  have hx_nonneg : ∀ k ≤ N + 1, 0 ≤ x k := fun k hk ↦ by
    dsimp [x]
    split_ifs
    · exact hR
    · have hk1 : ((k - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show k - 1 ≤ N by omega)
      have hkh : ((k - 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hk1 hh.le
      exact mul_nonneg hR (by linarith)
  have hx1 : x 1 = R := by dsimp [x]; split_ifs <;> simp
  have hx1_norm : ‖x 1 - 0‖ ≤ R := by rw [hx1, sub_zero, Real.norm_of_nonneg hR]
  have htraj : IsProjSubgradTraj Set.univ f N (constNormStep B R h) x g := by
    refine isProjSubgradTraj_iff.mpr ⟨mem_univ _, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · exact abs_mul_subgrad_nonneg hB (hx_nonneg k (by have := Finset.mem_Icc.mp hk; omega))
    · have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [projSubgradStep_univ, constNormStep_apply]
      dsimp [x, g]
      by_cases hB0 : B = 0
      · simp [hB0]
      · simp only [hB0, ↓reduceIte]
        have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          have h1 : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast Nat.sub_add_cancel hk1
          linarith
        rw [hk_cast]
        field_simp [hB0]
        ring
  refine ⟨x, g, hconv, hsub, hbnd, hmin, hx1, hx1_norm, htraj, ?_⟩
  dsimp [f, x]
  by_cases hB0 : B = 0
  · simp [hB0]
  · simp only [hB0, ↓reduceIte, abs_zero, mul_zero, sub_zero]
    rw [abs_of_nonneg (mul_nonneg hR (by linarith))]
    ring

/-- **Short-step tightness on `EuclideanSpace ℝ (Fin d)` (`d ≠ 0`)**: embedding the univariate
instance along the first coordinate yields a globally convex subdifferentiable function `f` with
`B`-bounded subgradients, minimizer `xStar`, and trajectory achieving
`f (x (N + 1)) - f xStar = B * R * (1 - N * h)` whenever
`0 < h ≤ ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹`. -/
theorem exists_constNormStep_short_tight_euclidean (d : ℕ) [NeZero d] {N : ℕ} {B R h : ℝ}
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hh : 0 < h)
    (hh_le : h ≤ ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹) :
    ∃ (f : EuclideanSpace ℝ (Fin d) → ℝ) (xStar : EuclideanSpace ℝ (Fin d))
      (x g : ℕ → EuclideanSpace ℝ (Fin d)),
      ConvexOn ℝ Set.univ f ∧ IsSubdifferentiableOn Set.univ f ∧
        HasBoundedSubgradOn Set.univ f B ∧ IsMinOn f Set.univ xStar ∧ ‖x 1 - xStar‖ ≤ R ∧
        IsProjSubgradTraj Set.univ f N (constNormStep B R h) x g ∧
        f (x (N + 1)) - f xStar = B * R * (1 - (N : ℝ) * h) := by
  obtain ⟨x₀, g₀, -, -, -, -, hx₀1, -, htraj₀, hgap₀⟩ :=
    exists_constNormStep_short_tight_real hB hR hh hh_le
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let f : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ B * |z 0|
  have hsub : IsSubdifferentiableOn Set.univ f := by
    rw [isSubdifferentiableOn_iff]
    intro z _
    rcases le_total 0 (z 0) with hz0 | hz0
    · refine ⟨B • e₀, mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
      dsimp [f]
      rw [real_inner_smul_left, inner_single_one_left_tight, PiLp.sub_apply, abs_of_nonneg hz0]
      linarith [mul_le_mul_of_nonneg_left (le_abs_self (y 0)) hB]
    · refine ⟨(-B) • e₀, mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
      dsimp [f]
      rw [real_inner_smul_left, inner_single_one_left_tight, PiLp.sub_apply, abs_of_nonpos hz0]
      linarith [mul_le_mul_of_nonneg_left (neg_le_abs (y 0)) hB]
  have hconv : ConvexOn ℝ Set.univ f := hsub.convexOn convex_univ
  have hlip : LipschitzWith ⟨B, hB⟩ f := LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [Real.dist_eq, dist_eq_norm]
    dsimp [f]
    rw [← mul_sub, abs_mul, abs_of_nonneg hB]
    have hcoord : |(|z₁ 0| - |z₂ 0|)| ≤ ‖z₁ - z₂‖ := by
      have h1 : |(|z₁ 0| - |z₂ 0|)| ≤ |z₁ 0 - z₂ 0| := abs_abs_sub_abs_le_abs_sub _ _
      have h2 : |z₁ 0 - z₂ 0| = |⟪e₀, z₁ - z₂⟫_ℝ| := by
        rw [inner_single_one_left_tight, PiLp.sub_apply]
      have h3 : |⟪e₀, z₁ - z₂⟫_ℝ| ≤ ‖z₁ - z₂‖ := by
        simpa [he₀_norm] using abs_real_inner_le_norm e₀ (z₁ - z₂)
      exact h1.trans (h2 ▸ h3)
    exact mul_le_mul_of_nonneg_left hcoord hB
  have hbnd : HasBoundedSubgradOn Set.univ f B :=
    hasBoundedSubgradOn_univ_of_lipschitzWith hlip
  have hmin : IsMinOn f Set.univ (0 : EuclideanSpace ℝ (Fin d)) := fun y _ ↦ by
    simp only [f, PiLp.zero_apply, abs_zero, mul_zero]
    exact mul_nonneg hB (abs_nonneg (y 0))
  let x : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ x₀ k • e₀
  let g : ℕ → EuclideanSpace ℝ (Fin d) := fun k ↦ g₀ k • e₀
  have htraj : IsProjSubgradTraj Set.univ f N (constNormStep B R h) x g := by
    refine isProjSubgradTraj_iff.mpr ⟨mem_univ _, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hg₀ := mem_hilbertSubdiff_iff.mp ((isProjSubgradTraj_iff.mp htraj₀).2.1 k hk)
      refine mem_hilbertSubdiff_iff.mpr fun y ↦ ?_
      have hcoord : (x k) 0 = x₀ k := by simp [x, e₀, EuclideanSpace.single]
      dsimp [f, g]
      rw [hcoord, real_inner_smul_left, inner_single_one_left_tight, PiLp.sub_apply, hcoord,
        mul_comm (g₀ k)]
      simpa [RCLike.inner_apply, conj_trivial] using hg₀ (y 0)
    · have hstep₀ := (isProjSubgradTraj_iff.mp htraj₀).2.2 k hk
      rw [projSubgradStep_univ, constNormStep_apply, smul_eq_mul] at hstep₀
      rw [projSubgradStep_univ, constNormStep_apply]
      dsimp [x, g]
      rw [hstep₀, sub_smul, smul_smul]
  have hx1_norm : ‖x 1 - 0‖ ≤ R := by
    rw [sub_zero]; dsimp [x]; rw [hx₀1, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg hR]
  refine ⟨f, 0, x, g, hconv, hsub, hbnd, hmin, hx1_norm, htraj, ?_⟩
  have hcoordN : (x (N + 1)) 0 = x₀ (N + 1) := by simp [x, e₀, EuclideanSpace.single]
  simpa [f, hcoordN] using hgap₀

end ShortStepTightness

/-! ### 2. Long-step worst-case construction (`1 ≤ N`, `((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h`) -/

section LongStepConstruction

/-- Recursive weight sequence `γ_k` for the long-step hard instance: `γ_0 = γ_1 = 1` and
`γ_{k + 1} = γ_k * √(1 - 1 / s_{N + 1 - k} ^ 4)` for `1 ≤ k`. -/
@[expose] noncomputable def longStepGamma (N : ℕ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | k + 2 => longStepGamma N (k + 1) * Real.sqrt (1 - 1 / (stdRecipStepSeq (N - k)) ^ 4)

/-- Definitional case-split characterization of `longStepGamma`. -/
theorem longStepGamma_def (N k : ℕ) :
    longStepGamma N k =
      if k ≤ 1 then 1
      else longStepGamma N (k - 1) * Real.sqrt (1 - 1 / (stdRecipStepSeq (N + 2 - k)) ^ 4) := by
  match k with
  | 0 | 1 => simp [longStepGamma]
  | m + 2 =>
    have hidx : N + 2 - (m + 2) = N - m := by omega
    simp [longStepGamma, hidx]

@[simp, grind =]
theorem longStepGamma_zero (N : ℕ) : longStepGamma N 0 = 1 := rfl

@[simp, grind =]
theorem longStepGamma_one (N : ℕ) : longStepGamma N 1 = 1 := rfl

/-- One-step recurrence for `longStepGamma` at `1 ≤ k`. -/
theorem longStepGamma_succ {N k : ℕ} (hk : 1 ≤ k) :
    longStepGamma N (k + 1) =
      longStepGamma N k * Real.sqrt (1 - 1 / (stdRecipStepSeq (N + 1 - k)) ^ 4) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show N + 1 - (m + 1) = N - m by omega]
  rfl

/-- Strict positivity of `longStepGamma N k` for `k ≤ N`. -/
theorem longStepGamma_pos {N k : ℕ} (hk : k ≤ N) : 0 < longStepGamma N k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [longStepGamma_succ (by omega)]
      have hs_gt : 1 < stdRecipStepSeq (N + 1 - m) := one_lt_stdRecipStepSeq (by omega)
      have hs4_gt : 1 < (stdRecipStepSeq (N + 1 - m)) ^ 4 := one_lt_pow₀ hs_gt (by norm_num)
      have hrad_pos : 0 < 1 - 1 / (stdRecipStepSeq (N + 1 - m)) ^ 4 := by
        rw [sub_pos, div_lt_one (by positivity)]; exact hs4_gt
      exact mul_pos (ih (by omega)) (Real.sqrt_pos.mpr hrad_pos)

/-- Nonnegativity of `longStepGamma N k` for every `N k : ℕ`. -/
theorem longStepGamma_nonneg (N k : ℕ) : 0 ≤ longStepGamma N k := by
  induction k with
  | zero => simp
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · rw [longStepGamma_succ (by omega)]
      exact mul_nonneg ih (Real.sqrt_nonneg _)

/-- Vanishing of `longStepGamma N (N + 1)` whenever `1 ≤ N`. -/
theorem longStepGamma_succ_self {N : ℕ} (hN : 1 ≤ N) : longStepGamma N (N + 1) = 0 := by
  rw [longStepGamma_succ hN, Nat.add_sub_cancel_left, stdRecipStepSeq_one]
  norm_num

/-- Quadratic one-step recurrence for `(longStepGamma N (k + 1)) ^ 2` at `1 ≤ k`. -/
theorem longStepGamma_sq_succ {N k : ℕ} (hk : 1 ≤ k) :
    (longStepGamma N (k + 1)) ^ 2 =
      (longStepGamma N k) ^ 2 * (1 - 1 / (stdRecipStepSeq (N + 1 - k)) ^ 4) := by
  rw [longStepGamma_succ hk, mul_pow]
  have hs_ge : 1 ≤ stdRecipStepSeq (N + 1 - k) := one_le_stdRecipStepSeq (N + 1 - k)
  have hs4_ge : 1 ≤ (stdRecipStepSeq (N + 1 - k)) ^ 4 := one_le_pow₀ hs_ge
  have hrad_nn : 0 ≤ 1 - 1 / (stdRecipStepSeq (N + 1 - k)) ^ 4 := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact hs4_ge
  rw [Real.sq_sqrt hrad_nn]

/-- Telescoping identity for `longStepGamma`:
`∑ i ∈ Finset.Icc 1 (k - 1), (longStepGamma N i) ^ 2 / (stdRecipStepSeq (N + 1 - i)) ^ 4 +
(longStepGamma N k) ^ 2 = 1` for every `1 ≤ k`. -/
theorem sum_longStepGamma_sq_div_pow_four_add (N : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    (∑ i ∈ Finset.Icc 1 (k - 1),
        (longStepGamma N i) ^ 2 / (stdRecipStepSeq (N + 1 - i)) ^ 4) +
      (longStepGamma N k) ^ 2 = 1 := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Nat.add_sub_cancel, show m = (m - 1) + 1 by omega, finset_Icc_one_succ_tight (m - 1),
      Finset.sum_insert (by simp), show (m - 1) + 1 = m by omega, longStepGamma_sq_succ hm]
    linarith [show (longStepGamma N m) ^ 2 / (stdRecipStepSeq (N + 1 - m)) ^ 4 +
      (longStepGamma N m) ^ 2 * (1 - 1 / (stdRecipStepSeq (N + 1 - m)) ^ 4) =
      (longStepGamma N m) ^ 2 by ring, ih]

/-- Slopes `ξ^k ∈ EuclideanSpace ℝ (Fin (N + 1))` of the long-step hard instance (`ξ^0 = 0`). -/
@[expose] noncomputable def longStepSlope (N : ℕ) (h : ℝ) (k : ℕ) :
    EuclideanSpace ℝ (Fin (N + 1)) :=
  if k = 0 then 0
  else WithLp.toLp 2 fun j : Fin (N + 1) ↦
    if j.1 = 0 then 1 / (h * (stdRecipStepSeq (N + 1)) ^ 2)
    else if j.1 < k then
      Real.sqrt (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4)) *
        longStepGamma N j.1 / (stdRecipStepSeq (N + 1 - j.1)) ^ 2
    else if j.1 = k then
      -Real.sqrt (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4)) * longStepGamma N k
    else 0

/-- Definitional unfolding of `longStepSlope`. -/
theorem longStepSlope_def (N : ℕ) (h : ℝ) (k : ℕ) :
    longStepSlope N h k =
      if k = 0 then 0
      else WithLp.toLp 2 fun j : Fin (N + 1) ↦
        if j.1 = 0 then 1 / (h * (stdRecipStepSeq (N + 1)) ^ 2)
        else if j.1 < k then
          Real.sqrt (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4)) *
            longStepGamma N j.1 / (stdRecipStepSeq (N + 1 - j.1)) ^ 2
        else if j.1 = k then
          -Real.sqrt (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4)) * longStepGamma N k
        else 0 := rfl

@[simp, grind =]
theorem longStepSlope_zero (N : ℕ) (h : ℝ) : longStepSlope N h 0 = 0 := by
  simp [longStepSlope_def]

/-- Coordinate evaluation of `longStepSlope N h k` for `1 ≤ k`. -/
theorem longStepSlope_apply {N : ℕ} {h : ℝ} {k : ℕ} (hk : 1 ≤ k) (j : Fin (N + 1)) :
    longStepSlope N h k j =
      if j.1 = 0 then 1 / (h * (stdRecipStepSeq (N + 1)) ^ 2)
      else if j.1 < k then
        Real.sqrt (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4)) *
          longStepGamma N j.1 / (stdRecipStepSeq (N + 1 - j.1)) ^ 2
      else if j.1 = k then
        -Real.sqrt (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4)) * longStepGamma N k
      else 0 := by
  have hk0 : k ≠ 0 := by omega
  simp only [longStepSlope_def, hk0, ↓reduceIte]

private noncomputable def longStepSlopeCoord (N : ℕ) (h : ℝ) (k m : ℕ) : ℝ :=
  if m = 0 then 1 / (h * (stdRecipStepSeq (N + 1)) ^ 2)
  else if m < k then
    Real.sqrt (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4)) *
      longStepGamma N m / (stdRecipStepSeq (N + 1 - m)) ^ 2
  else if m = k then
    -Real.sqrt (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4)) * longStepGamma N k
  else 0

private lemma longStep_rho_sq {N : ℕ} {h : ℝ} (hh : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h) :
    0 < h ∧ 1 < h * (stdRecipStepSeq (N + 1)) ^ 2 ∧
      0 < 1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4) ∧
      (Real.sqrt (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4))) ^ 2 =
        1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4) := by
  have hs_pos : 0 < (stdRecipStepSeq (N + 1)) ^ 2 := sq_pos_of_pos (stdRecipStepSeq_pos (N + 1))
  have hh_pos : 0 < h := (inv_pos.mpr hs_pos).trans hh
  have hu_gt : 1 < h * (stdRecipStepSeq (N + 1)) ^ 2 := by
    rwa [← inv_lt_iff_one_lt_mul₀ hs_pos]
  have hu2_gt : 1 < h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4 := by
    rw [show h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4 =
      (h * (stdRecipStepSeq (N + 1)) ^ 2) ^ 2 by ring]
    nlinarith
  have hrad_pos : 0 < 1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4) := by
    rw [sub_pos, div_lt_one (by positivity)]; exact hu2_gt
  exact ⟨hh_pos, hu_gt, hrad_pos, Real.sq_sqrt hrad_pos.le⟩

/-- Every nonzero long-step slope `longStepSlope N h k` (`1 ≤ k ≤ N + 1`) has Euclidean norm `1`
when `1 ≤ N` and `((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h`. -/
theorem norm_longStepSlope_eq_one {N : ℕ} {h : ℝ} (hN : 1 ≤ N)
    (hh : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h) {k : ℕ}
    (hk : k ∈ Finset.Icc 1 (N + 1)) :
    ‖longStepSlope N h k‖ = 1 := by
  obtain ⟨hk1, hkN1⟩ := Finset.mem_Icc.mp hk
  obtain ⟨-, -, -, hrho_sq⟩ := longStep_rho_sq hh
  set ρ : ℝ := Real.sqrt (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4))
  have hinner_self : ⟪longStepSlope N h k, longStepSlope N h k⟫_ℝ = 1 := by
    rw [euclidean_inner_eq_sum_tight]
    have hsum : ∑ j : Fin (N + 1), longStepSlope N h k j * longStepSlope N h k j =
        ∑ j : Fin (N + 1), (longStepSlopeCoord N h k j.1) ^ 2 :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [longStepSlope_apply hk1 j, ← sq]; rfl
    rw [hsum, sum_fin_val_eq_add_sum_Icc (fun m ↦ (longStepSlopeCoord N h k m) ^ 2)]
    have h0 : (longStepSlopeCoord N h k 0) ^ 2 =
        1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4) := by
      simp [longStepSlopeCoord]; ring
    have htail : ∑ m ∈ Finset.Icc 1 N, (longStepSlopeCoord N h k m) ^ 2 =
        ρ ^ 2 * ((∑ i ∈ Finset.Icc 1 (k - 1),
          (longStepGamma N i) ^ 2 / (stdRecipStepSeq (N + 1 - i)) ^ 4) +
          (longStepGamma N k) ^ 2) := by
      have hterm : ∀ m ∈ Finset.Icc 1 N, (longStepSlopeCoord N h k m) ^ 2 =
          (if m < k then ρ ^ 2 * ((longStepGamma N m) ^ 2 / (stdRecipStepSeq (N + 1 - m)) ^ 4)
            else 0) +
          (if m = k then ρ ^ 2 * (longStepGamma N k) ^ 2 else 0) := fun m hm ↦ by
        have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
        by_cases hmk : m < k
        · simp [longStepSlopeCoord, hm0, hmk, hmk.ne, ρ]; ring
        · by_cases heq : m = k
          · subst heq; simp [longStepSlopeCoord, hm0, ρ]; ring
          · simp [longStepSlopeCoord, hm0, hmk, heq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have hpart1 : ∑ m ∈ Finset.Icc 1 N,
            (if m < k then ρ ^ 2 * ((longStepGamma N m) ^ 2 / (stdRecipStepSeq (N + 1 - m)) ^ 4)
              else 0) =
          ρ ^ 2 * ∑ i ∈ Finset.Icc 1 (k - 1),
            (longStepGamma N i) ^ 2 / (stdRecipStepSeq (N + 1 - i)) ^ 4 := by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext m; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      have hpart2 : ∑ m ∈ Finset.Icc 1 N,
            (if m = k then ρ ^ 2 * (longStepGamma N k) ^ 2 else 0) =
          ρ ^ 2 * (longStepGamma N k) ^ 2 := by
        rcases eq_or_lt_of_le hkN1 with rfl | hkN
        · rw [longStepGamma_succ_self hN]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            ite_self, Finset.sum_const_zero]
        · rw [Finset.sum_ite_eq']
          simp [Finset.mem_Icc, hk1, show k ≤ N by omega]
      rw [hpart1, hpart2]; ring
    rw [h0, htail, sum_longStepGamma_sq_div_pow_four_add N hk1, mul_one]
    dsimp [ρ]; rw [hrho_sq]; ring
  rw [norm_eq_sqrt_real_inner, hinner_self, Real.sqrt_one]

/-- Exact inner-product identity for distinct long-step slopes (`1 ≤ k < j ≤ N + 1`). -/
theorem inner_longStepSlope_of_lt {N : ℕ} {h : ℝ} (hN : 1 ≤ N)
    (hh : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h) {k j : ℕ}
    (hk : 1 ≤ k) (hkj : k < j) (hj : j ≤ N + 1) :
    ⟪longStepSlope N h k, longStepSlope N h j⟫_ℝ =
      1 - (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4)) *
        (longStepGamma N k) ^ 2 * (1 + 1 / (stdRecipStepSeq (N + 1 - k)) ^ 2) := by
  obtain ⟨-, -, -, hrho_sq⟩ := longStep_rho_sq hh
  have hnorm_k := norm_longStepSlope_eq_one hN hh (Finset.mem_Icc.mpr ⟨hk, by omega⟩)
  have hself_k : ⟪longStepSlope N h k, longStepSlope N h k⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hnorm_k, one_pow]
  let k₀ : Fin (N + 1) := ⟨k, by omega⟩
  have hdiff : ⟪longStepSlope N h k, longStepSlope N h k⟫_ℝ -
      ⟪longStepSlope N h k, longStepSlope N h j⟫_ℝ =
      (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4)) *
        (longStepGamma N k) ^ 2 * (1 + 1 / (stdRecipStepSeq (N + 1 - k)) ^ 2) := by
    rw [← inner_sub_right, euclidean_inner_eq_sum_tight, Finset.sum_eq_single k₀]
    · simp only [PiLp.sub_apply, k₀]
      rw [longStepSlope_apply hk k₀, longStepSlope_apply (by omega : 1 ≤ j) k₀]
      have hk0 : k ≠ 0 := by omega
      simp only [k₀, hk0, ↓reduceIte, lt_self_iff_false, hkj]
      set ρ : ℝ := Real.sqrt (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4))
      calc (-ρ * longStepGamma N k) *
            (-ρ * longStepGamma N k -
              ρ * longStepGamma N k / (stdRecipStepSeq (N + 1 - k)) ^ 2)
          = ρ ^ 2 * (longStepGamma N k) ^ 2 * (1 + 1 / (stdRecipStepSeq (N + 1 - k)) ^ 2) := by
            ring
        _ = (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4)) *
              (longStepGamma N k) ^ 2 * (1 + 1 / (stdRecipStepSeq (N + 1 - k)) ^ 2) := by
            rw [hrho_sq]
    · intro m _ hm
      have hm_ne : m.1 ≠ k := fun hmk ↦ hm (Fin.ext hmk)
      simp only [PiLp.sub_apply]
      rw [longStepSlope_apply hk m, longStepSlope_apply (by omega : 1 ≤ j) m]
      by_cases hm0 : m.1 = 0
      · simp [hm0]
      · rcases lt_or_gt_of_ne hm_ne with hmk | hmk
        · simp [hm0, hmk, hmk.trans hkj]
        · simp [hm0, not_lt_of_gt hmk, hm_ne]
    · intro hk₀; exact False.elim (hk₀ (Finset.mem_univ k₀))
  linarith

private lemma gamma_sq_mul_strictMono {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    (longStepGamma N k) ^ 2 * (1 + 1 / (stdRecipStepSeq (N + 1 - k)) ^ 2) <
      (longStepGamma N (k + 1)) ^ 2 * (1 + 1 / (stdRecipStepSeq (N + 1 - (k + 1))) ^ 2) := by
  set a : ℝ := stdRecipStepSeq (N + 1 - k)
  set b : ℝ := stdRecipStepSeq (N - k)
  have hab : a = b + b⁻¹ := by
    simpa [a, b, show N + 1 - k = (N - k) + 1 by omega] using stdRecipStepSeq_succ (by omega)
  have hb_pos : 0 < b := stdRecipStepSeq_pos (N - k)
  have ha_pos : 0 < a := stdRecipStepSeq_pos (N + 1 - k)
  have ha_sq : a ^ 2 = b ^ 2 + 2 + 1 / b ^ 2 := by
    rw [hab]; field_simp [hb_pos.ne']; ring
  have hpoly : 0 < (a ^ 2 - 1) * (b ^ 2 + 1) - a ^ 2 * b ^ 2 := by
    have hid : (a ^ 2 - 1) * (b ^ 2 + 1) - a ^ 2 * b ^ 2 = a ^ 2 - b ^ 2 - 1 := by ring
    have hinv_pos : 0 < 1 / b ^ 2 := by positivity
    linarith
  have hratio_gt : 1 < (1 - 1 / a ^ 2) * (1 + 1 / b ^ 2) := by
    have hrew : (1 - 1 / a ^ 2) * (1 + 1 / b ^ 2) - 1 =
        ((a ^ 2 - 1) * (b ^ 2 + 1) - a ^ 2 * b ^ 2) / (a ^ 2 * b ^ 2) := by
      field_simp [ha_pos.ne', hb_pos.ne']
    linarith [div_pos hpoly (by positivity : 0 < a ^ 2 * b ^ 2)]
  have hγ_pos : 0 < (longStepGamma N k) ^ 2 * (1 + 1 / a ^ 2) :=
    mul_pos (sq_pos_of_pos (longStepGamma_pos (by omega))) (by positivity)
  have hmul := mul_lt_mul_of_pos_left hratio_gt hγ_pos
  have hid2 : (longStepGamma N k) ^ 2 * (1 + 1 / a ^ 2) * ((1 - 1 / a ^ 2) * (1 + 1 / b ^ 2)) =
      ((longStepGamma N k) ^ 2 * (1 - 1 / a ^ 4)) * (1 + 1 / b ^ 2) := by
    field_simp [ha_pos.ne', hb_pos.ne']; ring
  rw [mul_one, hid2] at hmul
  rw [longStepGamma_sq_succ hk1, show N + 1 - (k + 1) = N - k by omega]
  exact hmul

private lemma one_lt_gamma_sq_mul_one_add_inv_sq {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    1 < (longStepGamma N k) ^ 2 * (1 + 1 / (stdRecipStepSeq (N + 1 - k)) ^ 2) := by
  induction k, hk1 using Nat.le_induction with
  | base =>
    rw [longStepGamma_one, one_pow, one_mul, lt_add_iff_pos_right]
    have hs_pos : 0 < stdRecipStepSeq (N + 1 - 1) := stdRecipStepSeq_pos (N + 1 - 1)
    positivity
  | succ m hm ih =>
    exact (ih (by omega)).trans (gamma_sq_mul_strictMono hm (by omega))

private lemma longStep_A_sub_succ {N i : ℕ} (hi1 : 1 ≤ i) (hiN : i ≤ N) :
    (1 / 2) * (longStepGamma N i) ^ 2 * (stdRecipStepSeq (N + 2 - i)) ^ 2 -
      (1 / 2) * (longStepGamma N (i + 1)) ^ 2 * (stdRecipStepSeq (N + 2 - (i + 1))) ^ 2 =
      (longStepGamma N i) ^ 2 * (1 + 1 / (stdRecipStepSeq (N + 1 - i)) ^ 2) := by
  set a : ℝ := stdRecipStepSeq (N + 1 - i)
  have ha_pos : 0 < a := stdRecipStepSeq_pos (N + 1 - i)
  have hrec : stdRecipStepSeq (N + 2 - i) = a + a⁻¹ := by
    simpa [a, show N + 2 - i = (N + 1 - i) + 1 by omega] using
      stdRecipStepSeq_succ (k := N + 1 - i) (by omega)
  rw [show N + 2 - (i + 1) = N + 1 - i by omega, hrec, longStepGamma_sq_succ hi1]
  change (1 / 2) * (longStepGamma N i) ^ 2 * (a + a⁻¹) ^ 2 -
      (1 / 2) * ((longStepGamma N i) ^ 2 * (1 - 1 / a ^ 4)) * a ^ 2 =
    (longStepGamma N i) ^ 2 * (1 + 1 / a ^ 2)
  field_simp [ha_pos.ne']; ring

private lemma sum_longStep_gamma_sq_mul_eq {N m : ℕ} (hm1 : 1 ≤ m) (hmN : m ≤ N + 1) :
    ∑ i ∈ Finset.Icc 1 (m - 1),
        (longStepGamma N i) ^ 2 * (1 + 1 / (stdRecipStepSeq (N + 1 - i)) ^ 2) =
      (1 / 2) * (stdRecipStepSeq (N + 1)) ^ 2 -
        (1 / 2) * (longStepGamma N m) ^ 2 * (stdRecipStepSeq (N + 2 - m)) ^ 2 := by
  revert hmN
  induction m, hm1 using Nat.le_induction with
  | base => intro _; simp [show N + 2 - 1 = N + 1 by omega]
  | succ r hr ih =>
    intro hr_le
    rw [Nat.add_sub_cancel, show r = (r - 1) + 1 by omega, finset_Icc_one_succ_tight (r - 1),
      Finset.sum_insert (by simp), show (r - 1) + 1 = r by omega, ih (by omega)]
    linarith [longStep_A_sub_succ (N := N) hr (by omega)]

/-- Iterates `z^k ∈ EuclideanSpace ℝ (Fin (N + 1))` of the long-step hard instance (`z^0 = 0`,
`z^1 = e_0`, `z^{k + 1} = z^k - h • ξ^k`). -/
@[expose] noncomputable def longStepIter (N : ℕ) (h : ℝ) (k : ℕ) : EuclideanSpace ℝ (Fin (N + 1)) :=
  if k = 0 then 0
  else EuclideanSpace.single 0 (1 : ℝ) - h • ∑ i ∈ Finset.Icc 1 (k - 1), longStepSlope N h i

/-- Definitional unfolding of `longStepIter`. -/
theorem longStepIter_def (N : ℕ) (h : ℝ) (k : ℕ) :
    longStepIter N h k =
      if k = 0 then 0
      else EuclideanSpace.single 0 (1 : ℝ) -
        h • ∑ i ∈ Finset.Icc 1 (k - 1), longStepSlope N h i := rfl

@[simp, grind =]
theorem longStepIter_zero (N : ℕ) (h : ℝ) : longStepIter N h 0 = 0 := by
  simp [longStepIter_def]

@[simp, grind =]
theorem longStepIter_one (N : ℕ) (h : ℝ) :
    longStepIter N h 1 = EuclideanSpace.single 0 (1 : ℝ) := by
  simp [longStepIter_def]

/-- One-step recursion `longStepIter N h (k + 1) = longStepIter N h k - h • longStepSlope N h k`
for `1 ≤ k`. -/
theorem longStepIter_succ {N : ℕ} {h : ℝ} {k : ℕ} (hk : 1 ≤ k) :
    longStepIter N h (k + 1) = longStepIter N h k - h • longStepSlope N h k := by
  have hk0 : k ≠ 0 := by omega
  simp only [longStepIter_def, Nat.succ_ne_zero, hk0, ↓reduceIte, Nat.add_sub_cancel]
  rw [show k = (k - 1) + 1 by omega, finset_Icc_one_succ_tight (k - 1),
    Finset.sum_insert (by simp), show (k - 1) + 1 = k by omega, smul_add]
  abel

/-- Corrected intercept sequence `f^k := ⟪ξ^k, z^k⟫_ℝ` of the long-step max-affine instance
(`f^0 = 0`). -/
@[expose] noncomputable def longStepIntercept (N : ℕ) (h : ℝ) (k : ℕ) : ℝ :=
  if k = 0 then 0
  else 1 / (h * (stdRecipStepSeq (N + 1)) ^ 2) - ((k : ℝ) - 1) * h +
    h * (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4)) *
      ∑ i ∈ Finset.Icc 1 (k - 1),
        (longStepGamma N i) ^ 2 * (1 + 1 / (stdRecipStepSeq (N + 1 - i)) ^ 2)

/-- Definitional unfolding of `longStepIntercept`. -/
theorem longStepIntercept_def (N : ℕ) (h : ℝ) (k : ℕ) :
    longStepIntercept N h k =
      if k = 0 then 0
      else 1 / (h * (stdRecipStepSeq (N + 1)) ^ 2) - ((k : ℝ) - 1) * h +
        h * (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4)) *
          ∑ i ∈ Finset.Icc 1 (k - 1),
            (longStepGamma N i) ^ 2 * (1 + 1 / (stdRecipStepSeq (N + 1 - i)) ^ 2) := rfl

@[simp, grind =]
theorem longStepIntercept_zero (N : ℕ) (h : ℝ) : longStepIntercept N h 0 = 0 := by
  simp [longStepIntercept_def]

@[simp, grind =]
theorem longStepIntercept_one (N : ℕ) (h : ℝ) :
    longStepIntercept N h 1 = 1 / (h * (stdRecipStepSeq (N + 1)) ^ 2) := by
  simp [longStepIntercept_def]

/-- Inner product `⟪ξ^k, z^m⟫_ℝ` equals `longStepIntercept N h m` for all `1 ≤ m ≤ k ≤ N + 1`. -/
theorem inner_longStepSlope_longStepIter_of_le {N : ℕ} {h : ℝ} (hN : 1 ≤ N)
    (hh : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h) {m k : ℕ}
    (hm : 1 ≤ m) (hmk : m ≤ k) (hk : k ≤ N + 1) :
    ⟪longStepSlope N h k, longStepIter N h m⟫_ℝ = longStepIntercept N h m := by
  have hm0 : m ≠ 0 := by omega
  have hk1 : 1 ≤ k := hm.trans hmk
  simp only [longStepIter_def, longStepIntercept_def, hm0, ↓reduceIte]
  rw [inner_sub_right, real_inner_smul_right, inner_sum]
  have he0 : ⟪longStepSlope N h k, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ =
      1 / (h * (stdRecipStepSeq (N + 1)) ^ 2) := by
    rw [real_inner_comm, inner_single_one_left_tight, longStepSlope_apply hk1 0]; simp
  have hsum : ∑ i ∈ Finset.Icc 1 (m - 1), ⟪longStepSlope N h k, longStepSlope N h i⟫_ℝ =
      ∑ i ∈ Finset.Icc 1 (m - 1),
        (1 - (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4)) *
          (longStepGamma N i) ^ 2 * (1 + 1 / (stdRecipStepSeq (N + 1 - i)) ^ 2)) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
    rw [real_inner_comm]
    exact inner_longStepSlope_of_lt hN hh hi1 (by omega) hk
  have hcard : ((Finset.Icc 1 (m - 1)).card : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    have hreal : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
    linarith
  rw [he0, hsum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, mul_one]
  simp_rw [mul_assoc (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4))]
  rw [← Finset.mul_sum]
  ring

/-- Final long-step intercept `longStepIntercept N h (N + 1)` equals the long-step convergence
rate `constStepLastRate N h` whenever `1 ≤ N` and `((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h`. -/
theorem longStepIntercept_last {N : ℕ} {h : ℝ} (hN : 1 ≤ N)
    (hh : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h) :
    longStepIntercept N h (N + 1) = constStepLastRate N h := by
  have hh_pos : 0 < h := (inv_pos.mpr (sq_pos_of_pos (stdRecipStepSeq_pos (N + 1)))).trans hh
  have hs_pos : 0 < stdRecipStepSeq (N + 1) := stdRecipStepSeq_pos (N + 1)
  have hsum := sum_longStep_gamma_sq_mul_eq (N := N) (m := N + 1) (by omega) le_rfl
  rw [Nat.add_sub_cancel, longStepGamma_succ_self hN, zero_pow two_ne_zero,
    mul_zero, zero_mul, sub_zero] at hsum
  simp only [longStepIntercept_def, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [hsum, constStepLastRate_of_ge hh.le]
  push_cast
  field_simp [hh_pos.ne', hs_pos.ne']
  ring

/-- Strict positivity of `longStepIntercept N h m` for all `1 ≤ m ≤ N + 1` when
`((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h`. -/
theorem longStepIntercept_pos {N : ℕ} {h : ℝ}
    (hh : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h) {m : ℕ}
    (hm1 : 1 ≤ m) (hmN : m ≤ N + 1) :
    0 < longStepIntercept N h m := by
  have hs_pos : 0 < (stdRecipStepSeq (N + 1)) ^ 2 := sq_pos_of_pos (stdRecipStepSeq_pos (N + 1))
  have hh_pos : 0 < h := (inv_pos.mpr hs_pos).trans hh
  set S : ℝ := (stdRecipStepSeq (N + 1)) ^ 2
  set T : ℝ := ∑ i ∈ Finset.Icc 1 (m - 1),
    (longStepGamma N i) ^ 2 * (1 + 1 / (stdRecipStepSeq (N + 1 - i)) ^ 2)
  have hT_eq : T = (1 / 2) * S -
      (1 / 2) * (longStepGamma N m) ^ 2 * (stdRecipStepSeq (N + 2 - m)) ^ 2 :=
    sum_longStep_gamma_sq_mul_eq hm1 hmN
  have hT_le : T ≤ (1 / 2) * S := by
    have hnn : 0 ≤ (1 / 2) * (longStepGamma N m) ^ 2 * (stdRecipStepSeq (N + 2 - m)) ^ 2 := by
      positivity
    linarith
  have hT_ge : (m : ℝ) - 1 ≤ T := by
    have hcard : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      have hreal : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm1
      linarith
    have hle_sum : ∑ _i ∈ Finset.Icc 1 (m - 1), (1 : ℝ) ≤ T := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hi_mem := Finset.mem_Icc.mp hi
      exact (one_lt_gamma_sq_mul_one_add_inv_sq hi_mem.1 (by omega)).le
    simpa [Nat.card_Icc, hcard] using hle_sum
  have hm0 : m ≠ 0 := by omega
  simp only [longStepIntercept_def, hm0, ↓reduceIte]
  have hS2 : (stdRecipStepSeq (N + 1)) ^ 4 = S ^ 2 := by dsimp [S]; ring
  have hrew : 1 / (h * S) - ((m : ℝ) - 1) * h + h * (1 - 1 / (h ^ 2 * S ^ 2)) * T =
      (1 - T / S) / (h * S) + h * (T - ((m : ℝ) - 1)) := by
    field_simp [hh_pos.ne', hs_pos.ne']; ring
  change 0 < 1 / (h * S) - ((m : ℝ) - 1) * h +
    h * (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4)) * T
  rw [hS2, hrew]
  have h1 : 0 < 1 - T / S := by
    have hdiv : T / S ≤ 1 / 2 := by rw [div_le_div_iff₀ hs_pos (by norm_num)]; linarith
    linarith
  have h2 : 0 ≤ h * (T - ((m : ℝ) - 1)) := mul_nonneg hh_pos.le (by linarith)
  linarith [div_pos h1 (mul_pos hh_pos hs_pos)]

/-- Strict domination `⟪ξ^k, z^m⟫_ℝ < longStepIntercept N h m` for `1 ≤ k < m ≤ N + 1`. -/
theorem inner_longStepSlope_longStepIter_lt {N : ℕ} {h : ℝ} (hN : 1 ≤ N)
    (hh : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h) {k m : ℕ}
    (hk1 : 1 ≤ k) (hkm : k < m) (hmN : m ≤ N + 1) :
    ⟪longStepSlope N h k, longStepIter N h m⟫_ℝ < longStepIntercept N h m := by
  obtain ⟨hh_pos, -, hrho_pos, -⟩ := longStep_rho_sq hh
  have hm1 : 1 ≤ m := hk1.trans hkm.le
  rw [← inner_longStepSlope_longStepIter_of_le hN hh hm1 le_rfl hmN]
  have hm0 : m ≠ 0 := by omega
  simp only [longStepIter_def, hm0, ↓reduceIte]
  rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    inner_sum, inner_sum]
  have he0_m : ⟪longStepSlope N h m, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ =
      1 / (h * (stdRecipStepSeq (N + 1)) ^ 2) := by
    rw [real_inner_comm, inner_single_one_left_tight, longStepSlope_apply hm1 0]; simp
  have he0_k : ⟪longStepSlope N h k, EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ =
      1 / (h * (stdRecipStepSeq (N + 1)) ^ 2) := by
    rw [real_inner_comm, inner_single_one_left_tight, longStepSlope_apply hk1 0]; simp
  set δ : ℕ → ℝ := fun i ↦
    (1 - 1 / (h ^ 2 * (stdRecipStepSeq (N + 1)) ^ 4)) *
      ((longStepGamma N i) ^ 2 * (1 + 1 / (stdRecipStepSeq (N + 1 - i)) ^ 2))
  have hδ_pos : ∀ i ∈ Finset.Icc 1 N, 0 < δ i := fun i hi ↦ by
    have hi_mem := Finset.mem_Icc.mp hi
    exact mul_pos hrho_pos
      (zero_lt_one.trans (one_lt_gamma_sq_mul_one_add_inv_sq hi_mem.1 hi_mem.2))
  have hδ_mono : ∀ i j, 1 ≤ i → i < j → j ≤ N → δ i < δ j := fun i j hi hij hjN ↦ by
    revert hjN
    induction j, hij using Nat.le_induction with
    | base => intro hjN; exact mul_lt_mul_of_pos_left (gamma_sq_mul_strictMono hi hjN) hrho_pos
    | succ r hr ih =>
      intro hrN
      exact (ih (by omega)).trans
        (mul_lt_mul_of_pos_left (gamma_sq_mul_strictMono (by omega) (by omega)) hrho_pos)
  have hterm_nn : ∀ i ∈ Finset.Icc 1 (m - 1),
      0 ≤ ⟪longStepSlope N h k, longStepSlope N h i⟫_ℝ -
        ⟪longStepSlope N h m, longStepSlope N h i⟫_ℝ := fun i hi ↦ by
    obtain ⟨hi1, him⟩ := Finset.mem_Icc.mp hi
    rcases lt_trichotomy i k with hik | rfl | hki
    · rw [real_inner_comm (longStepSlope N h i) (longStepSlope N h k),
        inner_longStepSlope_of_lt hN hh hi1 hik (by omega),
        real_inner_comm (longStepSlope N h i) (longStepSlope N h m),
        inner_longStepSlope_of_lt hN hh hi1 (hik.trans hkm) hmN, sub_self]
    · rw [real_inner_self_eq_norm_sq,
        norm_longStepSlope_eq_one hN hh (Finset.mem_Icc.mpr ⟨hk1, by omega⟩), one_pow,
        real_inner_comm (longStepSlope N h i) (longStepSlope N h m),
        inner_longStepSlope_of_lt hN hh hk1 hkm hmN]
      have hδi : 0 < δ i := hδ_pos i (Finset.mem_Icc.mpr ⟨hk1, by omega⟩)
      dsimp [δ] at hδi; linarith
    · rw [inner_longStepSlope_of_lt hN hh hk1 hki (by omega),
        real_inner_comm (longStepSlope N h i) (longStepSlope N h m),
        inner_longStepSlope_of_lt hN hh hi1 (by omega) hmN]
      have hlt := hδ_mono k i hk1 hki (by omega)
      dsimp [δ] at hlt; linarith
  have hk_mem : k ∈ Finset.Icc 1 (m - 1) := Finset.mem_Icc.mpr ⟨hk1, by omega⟩
  have hterm_k : ⟪longStepSlope N h k, longStepSlope N h k⟫_ℝ -
      ⟪longStepSlope N h m, longStepSlope N h k⟫_ℝ = δ k := by
    rw [real_inner_self_eq_norm_sq,
      norm_longStepSlope_eq_one hN hh (Finset.mem_Icc.mpr ⟨hk1, by omega⟩), one_pow,
      real_inner_comm (longStepSlope N h k) (longStepSlope N h m),
      inner_longStepSlope_of_lt hN hh hk1 hkm hmN]
    dsimp [δ]; ring
  have hsum_pos : 0 < ∑ i ∈ Finset.Icc 1 (m - 1),
      (⟪longStepSlope N h k, longStepSlope N h i⟫_ℝ -
        ⟪longStepSlope N h m, longStepSlope N h i⟫_ℝ) :=
    lt_of_lt_of_le (hterm_k ▸ hδ_pos k (Finset.mem_Icc.mpr ⟨hk1, by omega⟩))
      (Finset.single_le_sum hterm_nn hk_mem)
  rw [Finset.sum_sub_distrib] at hsum_pos
  rw [he0_m, he0_k]
  nlinarith

/-- Support max-affine objective `longStepObj N h x = max_{0 ≤ j ≤ N + 1} ⟪ξ^j, x⟫_ℝ` of the
long-step hard instance on `EuclideanSpace ℝ (Fin (N + 1))`. -/
@[expose] noncomputable def longStepObj (N : ℕ) (h : ℝ) : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
  TauCeti.maxAffineFun Finset.univ Finset.univ_nonempty (fun _ ↦ (0 : ℝ))
    (fun j : Fin (N + 2) ↦ longStepSlope N h j.1) (fun _ ↦ 0)

/-- Definitional unfolding of `longStepObj`. -/
theorem longStepObj_def (N : ℕ) (h : ℝ) :
    longStepObj N h =
      TauCeti.maxAffineFun Finset.univ Finset.univ_nonempty (fun _ ↦ (0 : ℝ))
        (fun j : Fin (N + 2) ↦ longStepSlope N h j.1) (fun _ ↦ 0) := rfl

@[simp, grind =]
theorem longStepObj_apply_zero (N : ℕ) (h : ℝ) : longStepObj N h 0 = 0 := by
  rw [longStepObj_def]
  simpa using
    (maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty (fun _ ↦ (0 : ℝ))
      (fun j : Fin (N + 2) ↦ longStepSlope N h j.1) (fun _ ↦ 0) (x := 0) (i := 0)
      (Finset.mem_univ 0) (fun j _ ↦ by simp)).1

/-- Equivalence between `longStepObj N h` and the explicit max-affine envelope built from the
repaired intercepts `longStepIntercept N h` and iterates `longStepIter N h`. -/
theorem longStepObj_eq_maxAffineFun_intercept {N : ℕ} {h : ℝ} (hN : 1 ≤ N)
    (hh : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h) (x : EuclideanSpace ℝ (Fin (N + 1))) :
    longStepObj N h x =
      TauCeti.maxAffineFun Finset.univ Finset.univ_nonempty
        (fun j : Fin (N + 2) ↦ longStepIntercept N h j.1)
        (fun j : Fin (N + 2) ↦ longStepSlope N h j.1)
        (fun j : Fin (N + 2) ↦ longStepIter N h j.1) x := by
  have hj_id : ∀ j : Fin (N + 2),
      longStepIntercept N h j.1 + ⟪longStepSlope N h j.1, x - longStepIter N h j.1⟫_ℝ =
        0 + ⟪longStepSlope N h j.1, x - 0⟫_ℝ := fun j ↦ by
    simp only [sub_zero, zero_add]
    by_cases hj0 : j.1 = 0
    · simp [hj0]
    · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
      have hjN : j.1 ≤ N + 1 := Nat.le_of_lt_succ j.2
      rw [inner_sub_right, inner_longStepSlope_longStepIter_of_le hN hh hj1 le_rfl hjN]
      ring
  rw [longStepObj_def]
  refine le_antisymm ?_ ?_
  · rw [TauCeti.maxAffineFun_le_iff]
    intro j hj
    rw [← hj_id j]
    exact TauCeti.le_maxAffineFun Finset.univ_nonempty
      (fun j : Fin (N + 2) ↦ longStepIntercept N h j.1)
      (fun j : Fin (N + 2) ↦ longStepSlope N h j.1)
      (fun j : Fin (N + 2) ↦ longStepIter N h j.1) hj x
  · rw [TauCeti.maxAffineFun_le_iff]
    intro j hj
    rw [hj_id j]
    exact TauCeti.le_maxAffineFun Finset.univ_nonempty (fun _ ↦ (0 : ℝ))
      (fun j : Fin (N + 2) ↦ longStepSlope N h j.1) (fun _ ↦ 0) hj x

/-- Global convexity of `longStepObj N h`. -/
theorem convexOn_longStepObj (N : ℕ) (h : ℝ) : ConvexOn ℝ Set.univ (longStepObj N h) := by
  rw [longStepObj_def]
  exact TauCeti.convexOn_maxAffineFun Finset.univ_nonempty _ _ _

/-- Global subdifferentiability of `longStepObj N h`. -/
theorem isSubdifferentiableOn_longStepObj (N : ℕ) (h : ℝ) :
    IsSubdifferentiableOn Set.univ (longStepObj N h) := by
  rw [longStepObj_def]
  exact isSubdifferentiableOn_maxAffineFun Finset.univ_nonempty _ _ _ Set.univ

/-- Global `1`-boundedness of subgradients of `longStepObj N h` for `1 ≤ N` and
`((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h`. -/
theorem hasBoundedSubgradOn_longStepObj {N : ℕ} {h : ℝ} (hN : 1 ≤ N)
    (hh : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h) :
    HasBoundedSubgradOn Set.univ (longStepObj N h) 1 := by
  rw [longStepObj_def]
  refine hasBoundedSubgradOn_univ_maxAffineFun Finset.univ_nonempty _ _ _ zero_le_one fun j _ ↦ ?_
  by_cases hj0 : j.1 = 0
  · simp [hj0]
  · exact (norm_longStepSlope_eq_one hN hh
      (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0, Nat.le_of_lt_succ j.2⟩)).le

/-- Global optimality of `0` for `longStepObj N h`. -/
theorem isMinOn_longStepObj_zero (N : ℕ) (h : ℝ) :
    IsMinOn (longStepObj N h) Set.univ 0 := by
  rw [isMinOn_iff_zero_mem_subdiffOn (mem_univ 0), longStepObj_def]
  have hact :=
    maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty (fun _ ↦ (0 : ℝ))
      (fun j : Fin (N + 2) ↦ longStepSlope N h j.1) (fun _ ↦ 0) (x := 0) (i := 0)
      (Finset.mem_univ 0) (fun j _ ↦ by simp)
  simpa using mem_subdiffOn_maxAffineFun_of_mem_activeMaxAffineSet Finset.univ_nonempty
    (fun _ ↦ (0 : ℝ)) (fun j : Fin (N + 2) ↦ longStepSlope N h j.1) (fun _ ↦ 0)
    (mem_univ 0) hact.2

private lemma longStepIter_active {N : ℕ} {h : ℝ} (hN : 1 ≤ N)
    (hh : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 (N + 1)) :
    longStepObj N h (longStepIter N h m) = longStepIntercept N h m ∧
      ⟨m, Nat.lt_succ_of_le (Finset.mem_Icc.mp hm).2⟩ ∈
        TauCeti.activeMaxAffineSet Finset.univ Finset.univ_nonempty (fun _ ↦ (0 : ℝ))
          (fun j : Fin (N + 2) ↦ longStepSlope N h j.1) (fun _ ↦ 0) (longStepIter N h m) := by
  obtain ⟨hm1, hmN⟩ := Finset.mem_Icc.mp hm
  let m₀ : Fin (N + 2) := ⟨m, Nat.lt_succ_of_le hmN⟩
  have hact :=
    maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty (fun _ ↦ (0 : ℝ))
      (fun j : Fin (N + 2) ↦ longStepSlope N h j.1) (fun _ ↦ 0) (x := longStepIter N h m) (i := m₀)
      (Finset.mem_univ m₀) (fun j _ ↦ by
        simp only [sub_zero, zero_add]
        rw [inner_longStepSlope_longStepIter_of_le hN hh hm1 le_rfl hmN]
        by_cases hj0 : j.1 = 0
        · simp only [hj0, longStepSlope_zero, inner_zero_left]
          exact (longStepIntercept_pos hh hm1 hmN).le
        · have hj1 : 1 ≤ j.1 := Nat.pos_of_ne_zero hj0
          have hjN : j.1 ≤ N + 1 := Nat.le_of_lt_succ j.2
          rcases le_or_gt m j.1 with hmj | hjm
          · rw [inner_longStepSlope_longStepIter_of_le hN hh hm1 hmj hjN]
          · exact (inner_longStepSlope_longStepIter_lt hN hh hj1 hjm hmN).le)
  have hm_eq : ⟪longStepSlope N h m, longStepIter N h m⟫_ℝ = longStepIntercept N h m :=
    inner_longStepSlope_longStepIter_of_le hN hh hm1 le_rfl hmN
  rw [longStepObj_def]
  simpa [m₀, hm_eq] using hact

/-- Evaluation `longStepObj N h (longStepIter N h m) = longStepIntercept N h m` for
`1 ≤ m ≤ N + 1` when `1 ≤ N` and `((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h`. -/
theorem longStepObj_longStepIter_eq {N : ℕ} {h : ℝ} (hN : 1 ≤ N)
    (hh : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 (N + 1)) :
    longStepObj N h (longStepIter N h m) = longStepIntercept N h m :=
  (longStepIter_active hN hh hm).1

/-- Subgradient membership `longStepSlope N h m ∈ hilbertSubdiff (longStepObj N h)
(longStepIter N h m)` for `1 ≤ m ≤ N + 1`. -/
theorem longStepSlope_mem_hilbertSubdiff_longStepObj {N : ℕ} {h : ℝ} (hN : 1 ≤ N)
    (hh : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h) {m : ℕ}
    (hm : m ∈ Finset.Icc 1 (N + 1)) :
    longStepSlope N h m ∈ hilbertSubdiff (longStepObj N h) (longStepIter N h m) := by
  rw [longStepObj_def]
  exact mem_hilbertSubdiff_maxAffineFun_of_mem_activeMaxAffineSet Finset.univ_nonempty
    (fun _ ↦ (0 : ℝ)) (fun j : Fin (N + 2) ↦ longStepSlope N h j.1) (fun _ ↦ 0)
    (longStepIter_active hN hh hm).2

/-- Trajectory verification for the unscaled long-step hard instance (`B = 1`, `R = 1`). -/
theorem isProjSubgradTraj_longStepObj {N : ℕ} {h : ℝ} (hN : 1 ≤ N)
    (hh : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h) :
    IsProjSubgradTraj Set.univ (longStepObj N h) N (constNormStep 1 1 h)
      (longStepIter N h) (longStepSlope N h) := by
  refine isProjSubgradTraj_iff.mpr ⟨mem_univ _, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · exact longStepSlope_mem_hilbertSubdiff_longStepObj hN hh
      (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩)
  · rw [projSubgradStep_univ, constNormStep_apply, mul_one, div_one]
    exact longStepIter_succ (Finset.mem_Icc.mp hk).1

/-- **Long-step tightness on `EuclideanSpace ℝ (Fin (N + 1))`**: for any `1 ≤ N`, `0 ≤ B`, `0 ≤ R`,
and `((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h`, there exist a globally convex subdifferentiable
function `f` with `B`-bounded subgradients, minimizer `xStar`, and trajectory achieving the
long-step bound `B * R * (((1 / 2) * (stdRecipStepSeq (N + 1)) ^ 2 - N) * h +
1 / (2 * (stdRecipStepSeq (N + 1)) ^ 2 * h))`. -/
theorem exists_constNormStep_long_tight_euclidean {N : ℕ} {B R h : ℝ} (hN : 1 ≤ N)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hh : ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ < h) :
    ∃ (f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (xStar : EuclideanSpace ℝ (Fin (N + 1)))
      (x g : ℕ → EuclideanSpace ℝ (Fin (N + 1))),
      ConvexOn ℝ Set.univ f ∧ IsSubdifferentiableOn Set.univ f ∧
        HasBoundedSubgradOn Set.univ f B ∧ IsMinOn f Set.univ xStar ∧ ‖x 1 - xStar‖ ≤ R ∧
        IsProjSubgradTraj Set.univ f N (constNormStep B R h) x g ∧
        f (x (N + 1)) - f xStar =
          B * R * (((1 / 2) * (stdRecipStepSeq (N + 1)) ^ 2 - (N : ℝ)) * h +
            1 / (2 * (stdRecipStepSeq (N + 1)) ^ 2 * h)) := by
  rcases eq_or_lt_of_le hB with rfl | hB_pos
  · let f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ := fun _ ↦ 0
    have hsub : IsSubdifferentiableOn Set.univ f := fun z _ ↦
      ⟨0, mem_hilbertSubdiff_iff.mpr fun y ↦ by simp [f]⟩
    have hconv : ConvexOn ℝ Set.univ f := ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [f]⟩
    have hbnd : HasBoundedSubgradOn Set.univ f 0 := fun z _ v hv ↦ by
      have hv_le := mem_hilbertSubdiff_iff.mp hv (z + v)
      rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at hv_le
      dsimp [f] at hv_le
      exact (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg ‖v‖))).le
    have hmin : IsMinOn f Set.univ 0 := fun _ _ ↦ le_rfl
    have htraj : IsProjSubgradTraj Set.univ f N (constNormStep 0 R h) (fun _ ↦ 0) (fun _ ↦ 0) :=
      isProjSubgradTraj_iff.mpr ⟨mem_univ _, fun _ _ ↦
        mem_hilbertSubdiff_iff.mpr fun y ↦ by simp [f],
        fun _ _ ↦ by simp [constNormStep_apply]⟩
    exact ⟨f, 0, fun _ ↦ 0, fun _ ↦ 0, hconv, hsub, hbnd, hmin, by simpa using hR, htraj,
      by simp [f]⟩
  · let ξ : Fin (N + 2) → EuclideanSpace ℝ (Fin (N + 1)) := fun j ↦ B • longStepSlope N h j.1
    let f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ :=
      TauCeti.maxAffineFun Finset.univ Finset.univ_nonempty (fun _ ↦ (0 : ℝ)) ξ (fun _ ↦ 0)
    have hconv : ConvexOn ℝ Set.univ f := TauCeti.convexOn_maxAffineFun Finset.univ_nonempty _ _ _
    have hsub : IsSubdifferentiableOn Set.univ f :=
      isSubdifferentiableOn_maxAffineFun Finset.univ_nonempty _ _ _ Set.univ
    have hbnd : HasBoundedSubgradOn Set.univ f B := by
      refine hasBoundedSubgradOn_univ_maxAffineFun Finset.univ_nonempty _ _ _ hB fun j _ ↦ ?_
      dsimp [ξ]; rw [norm_smul, Real.norm_of_nonneg hB]
      by_cases hj0 : j.1 = 0
      · simpa [hj0] using hB
      · have hj_mem : j.1 ∈ Finset.Icc 1 (N + 1) :=
          Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hj0, Nat.le_of_lt_succ j.2⟩
        rw [norm_longStepSlope_eq_one hN hh hj_mem, mul_one]
    have h0_act :=
      maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty (fun _ ↦ (0 : ℝ))
        ξ (fun _ ↦ 0) (x := 0) (i := 0) (Finset.mem_univ 0) (fun j _ ↦ by simp)
    have hf0 : f 0 = 0 := by simpa [f] using h0_act.1
    have hmin : IsMinOn f Set.univ 0 := by
      rw [isMinOn_iff_zero_mem_subdiffOn (mem_univ 0)]
      have h0 := mem_subdiffOn_maxAffineFun_of_mem_activeMaxAffineSet Finset.univ_nonempty
        (fun _ ↦ (0 : ℝ)) ξ (fun _ ↦ 0) (mem_univ 0) h0_act.2
      simpa [f, ξ] using h0
    let x : ℕ → EuclideanSpace ℝ (Fin (N + 1)) := fun k ↦ R • longStepIter N h k
    let g : ℕ → EuclideanSpace ℝ (Fin (N + 1)) := fun k ↦ B • longStepSlope N h k
    have hx1_norm : ‖x 1 - 0‖ ≤ R := by
      rw [sub_zero]; dsimp [x]
      rw [longStepIter_one, norm_smul, Real.norm_of_nonneg hR, PiLp.norm_single,
        Real.norm_of_nonneg zero_le_one, mul_one]
    have hact_iter : ∀ (k : ℕ) (hk : k ∈ Finset.Icc 1 (N + 1)),
        f (x k) = B * R * longStepIntercept N h k ∧
          ⟨k, Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2⟩ ∈
            TauCeti.activeMaxAffineSet Finset.univ Finset.univ_nonempty (fun _ ↦ (0 : ℝ))
              ξ (fun _ ↦ 0) (x k) := by
      intro k hk
      obtain ⟨hk1, hkN1⟩ := Finset.mem_Icc.mp hk
      let k₀ : Fin (N + 2) := ⟨k, Nat.lt_succ_of_le hkN1⟩
      have hbase := longStepIter_active hN hh hk
      have hle_j : ∀ j ∈ (Finset.univ : Finset (Fin (N + 2))),
          0 + ⟪ξ j, x k - 0⟫_ℝ ≤ 0 + ⟪ξ k₀, x k - 0⟫_ℝ := fun j _ ↦ by
        simp only [sub_zero, zero_add, ξ, x, real_inner_smul_left, real_inner_smul_right]
        have hbase_le : ⟪longStepSlope N h j.1, longStepIter N h k⟫_ℝ ≤
            ⟪longStepSlope N h k, longStepIter N h k⟫_ℝ := by
          have hle := TauCeti.le_maxAffineFun Finset.univ_nonempty (fun _ ↦ (0 : ℝ))
            (fun i : Fin (N + 2) ↦ longStepSlope N h i.1) (fun _ ↦ 0) (Finset.mem_univ j)
            (longStepIter N h k)
          simp only [sub_zero, zero_add] at hle
          rw [← longStepObj_def, hbase.1,
            ← inner_longStepSlope_longStepIter_of_le hN hh hk1 le_rfl hkN1] at hle
          exact hle
        have hBR : 0 ≤ B * R := mul_nonneg hB hR
        nlinarith [mul_le_mul_of_nonneg_left hbase_le hBR]
      have hact :=
        maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty (fun _ ↦ (0 : ℝ))
          ξ (fun _ ↦ 0) (x := x k) (i := k₀) (Finset.mem_univ k₀) hle_j
      have hval : 0 + ⟪ξ k₀, x k - 0⟫_ℝ = B * R * longStepIntercept N h k := by
        simp only [sub_zero, zero_add, ξ, x, k₀, real_inner_smul_left, real_inner_smul_right,
          inner_longStepSlope_longStepIter_of_le hN hh hk1 le_rfl hkN1]
        ring
      exact ⟨hval ▸ hact.1, hact.2⟩
    have htraj : IsProjSubgradTraj Set.univ f N (constNormStep B R h) x g := by
      refine isProjSubgradTraj_iff.mpr ⟨mem_univ _, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
      · have hk_mem : k ∈ Finset.Icc 1 (N + 1) :=
          Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, by have := (Finset.mem_Icc.mp hk).2; omega⟩
        exact mem_hilbertSubdiff_maxAffineFun_of_mem_activeMaxAffineSet Finset.univ_nonempty
          (fun _ ↦ (0 : ℝ)) ξ (fun _ ↦ 0) (hact_iter k hk_mem).2
      · rw [projSubgradStep_univ, constNormStep_apply]
        dsimp [x, g]
        rw [longStepIter_succ (Finset.mem_Icc.mp hk).1, smul_sub, smul_smul, smul_smul,
          show (h * R / B) * B = R * h by field_simp [hB_pos.ne']]
    refine ⟨f, 0, x, g, hconv, hsub, hbnd, hmin, hx1_norm, htraj, ?_⟩
    have hlast := (hact_iter (N + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos N, le_rfl⟩)).1
    rw [hlast, hf0, sub_zero, longStepIntercept_last hN hh, constStepLastRate_of_ge hh.le]

end LongStepConstruction

/-! ### 3. Unified exactness and `N = 1` specialization on `EuclideanSpace ℝ (Fin 3)` -/

section UnifiedTightness

/-- **Unified exactness of the constant step-size last-iterate convergence rate**: for every
`1 ≤ N`, `0 ≤ B`, `0 ≤ R`, and `0 < h`, there exist a globally convex subdifferentiable function
`f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ` with `B`-bounded subgradients, a global minimizer `xStar`,
and a trajectory `(x, g)` under `constNormStep B R h` with `‖x 1 - xStar‖ ≤ R` achieving equality
`f (x (N + 1)) - f xStar = B * R * constStepLastRate N h`. -/
theorem exists_constNormStep_tight_instance {N : ℕ} {B R h : ℝ} (hN : 1 ≤ N)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hh : 0 < h) :
    ∃ (f : EuclideanSpace ℝ (Fin (N + 1)) → ℝ) (xStar : EuclideanSpace ℝ (Fin (N + 1)))
      (x g : ℕ → EuclideanSpace ℝ (Fin (N + 1))),
      ConvexOn ℝ Set.univ f ∧ IsSubdifferentiableOn Set.univ f ∧
        HasBoundedSubgradOn Set.univ f B ∧ IsMinOn f Set.univ xStar ∧ ‖x 1 - xStar‖ ≤ R ∧
        IsProjSubgradTraj Set.univ f N (constNormStep B R h) x g ∧
        f (x (N + 1)) - f xStar = B * R * constStepLastRate N h := by
  rcases le_or_gt h ((stdRecipStepSeq (N + 1)) ^ 2)⁻¹ with hh_le | hh_gt
  · rw [constStepLastRate_of_le hh_le]
    exact exists_constNormStep_short_tight_euclidean (N + 1) hB hR hh hh_le
  · rw [constStepLastRate_of_ge hh_gt.le]
    exact exists_constNormStep_long_tight_euclidean hN hB hR hh_gt

private def iota23 (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![v 0, v 1, 0]

private def pi32 (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![w 0, w 1]

private lemma pi32_iota23 (v : EuclideanSpace ℝ (Fin 2)) : pi32 (iota23 v) = v := by
  ext i; fin_cases i <;> simp [pi32, iota23]

private lemma inner_iota23_left (v : EuclideanSpace ℝ (Fin 2)) (w : EuclideanSpace ℝ (Fin 3)) :
    ⟪iota23 v, w⟫_ℝ = ⟪v, pi32 w⟫_ℝ := by
  rw [euclidean_inner_eq_sum_tight, euclidean_inner_eq_sum_tight]
  simp [iota23, pi32, Fin.sum_univ_three, Fin.sum_univ_two]

private lemma norm_iota23 (v : EuclideanSpace ℝ (Fin 2)) : ‖iota23 v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_iota23_left, pi32_iota23]

private lemma pi32_add (w₁ w₂ : EuclideanSpace ℝ (Fin 3)) :
    pi32 (w₁ + w₂) = pi32 w₁ + pi32 w₂ := by
  ext i; fin_cases i <;> simp [pi32]

private lemma pi32_sub (w₁ w₂ : EuclideanSpace ℝ (Fin 3)) :
    pi32 (w₁ - w₂) = pi32 w₁ - pi32 w₂ := by
  ext i; fin_cases i <;> simp [pi32]

private lemma pi32_smul (a : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    pi32 (a • w) = a • pi32 w := by
  ext i; fin_cases i <;> simp [pi32]

private lemma iota23_sub (v₁ v₂ : EuclideanSpace ℝ (Fin 2)) :
    iota23 (v₁ - v₂) = iota23 v₁ - iota23 v₂ := by
  ext i; fin_cases i <;> simp [iota23]

private lemma iota23_smul (a : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    iota23 (a • v) = a • iota23 v := by
  ext i; fin_cases i <;> simp [iota23]

/-- **One-step tightness lifted to `EuclideanSpace ℝ (Fin 3)`**: for every `0 < h`, there exist a
globally convex subdifferentiable function `f` on `EuclideanSpace ℝ (Fin 3)` with `1`-bounded
subgradients, a global minimizer `xStar`, and a 1-step constant normalized step-size trajectory
with `‖x 1 - xStar‖ ≤ 1` achieving `f (x 2) - f xStar = constStepLastRate 1 h`. -/
theorem exists_oneStep_tight_fin3 {h : ℝ} (hh : 0 < h) :
    ∃ (f : EuclideanSpace ℝ (Fin 3) → ℝ) (xStar : EuclideanSpace ℝ (Fin 3))
      (x g : ℕ → EuclideanSpace ℝ (Fin 3)),
      ConvexOn ℝ Set.univ f ∧ IsSubdifferentiableOn Set.univ f ∧
        HasBoundedSubgradOn Set.univ f 1 ∧ IsMinOn f Set.univ xStar ∧ ‖x 1 - xStar‖ ≤ 1 ∧
        IsProjSubgradTraj Set.univ f 1 (constNormStep 1 1 h) x g ∧
        f (x 2) - f xStar = constStepLastRate 1 h := by
  obtain ⟨f₀, xStar₀, x₀, g₀, hf₀_conv, hf₀_sub, hf₀_bnd, hf₀_min, hx₀_dist, htraj₀, hgap₀⟩ :=
    exists_constNormStep_tight_instance (N := 1) (B := 1) (R := 1) le_rfl zero_le_one
      zero_le_one hh
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ f₀ (pi32 w)
  have hconv : ConvexOn ℝ Set.univ f :=
    ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ by
      dsimp [f]; rw [pi32_add, pi32_smul, pi32_smul]
      exact hf₀_conv.2 (mem_univ _) (mem_univ _) ha hb hab⟩
  have hsub : IsSubdifferentiableOn Set.univ f := fun w _ ↦ by
    obtain ⟨u, hu⟩ := hf₀_sub (pi32 w) (mem_univ _)
    refine ⟨iota23 u, mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
    dsimp [f]; rw [inner_iota23_left, pi32_sub]
    exact mem_hilbertSubdiff_iff.mp hu (pi32 y)
  have hbnd : HasBoundedSubgradOn Set.univ f 1 := fun w _ ξ hξ ↦ by
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 (1 : ℝ)
    have hξ2_sq : ⟪ξ, (ξ 2) • e₂⟫_ℝ ≤ 0 := by
      have hstep := mem_hilbertSubdiff_iff.mp hξ (w + (ξ 2) • e₂)
      have hpi : pi32 (w + (ξ 2) • e₂) = pi32 w := by
        ext i; fin_cases i <;> simp [pi32, e₂, EuclideanSpace.single]
      have hfeq : f (w + (ξ 2) • e₂) = f w := by simp [f, hpi]
      rw [add_sub_cancel_left] at hstep; linarith
    have hξ2 : ξ 2 = 0 := by
      rw [real_inner_smul_right, real_inner_comm, inner_single_one_left_tight, ← sq] at hξ2_sq
      exact sq_eq_zero_iff.mp (le_antisymm hξ2_sq (sq_nonneg _))
    have hξ_eq : ξ = iota23 (pi32 ξ) := by
      ext i; fin_cases i <;> simp [iota23, pi32, hξ2]
    have hpi_mem : pi32 ξ ∈ hilbertSubdiff f₀ (pi32 w) := by
      refine mem_hilbertSubdiff_iff.mpr fun v ↦ ?_
      have hstep := mem_hilbertSubdiff_iff.mp hξ (w + iota23 (v - pi32 w))
      have hpi : pi32 (w + iota23 (v - pi32 w)) = v := by rw [pi32_add, pi32_iota23]; abel
      have hfeq : f (w + iota23 (v - pi32 w)) = f₀ v := by simp [f, hpi]
      rw [add_sub_cancel_left, real_inner_comm, inner_iota23_left, real_inner_comm, hfeq] at hstep
      exact hstep
    rw [hξ_eq, norm_iota23]
    exact hf₀_bnd (pi32 w) (mem_univ _) (pi32 ξ) hpi_mem
  have hmin : IsMinOn f Set.univ (iota23 xStar₀) := fun y _ ↦ by
    dsimp [f]; rw [pi32_iota23]; exact hf₀_min (mem_univ (pi32 y))
  let x : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ iota23 (x₀ k)
  let g : ℕ → EuclideanSpace ℝ (Fin 3) := fun k ↦ iota23 (g₀ k)
  have htraj : IsProjSubgradTraj Set.univ f 1 (constNormStep 1 1 h) x g := by
    refine isProjSubgradTraj_iff.mpr ⟨mem_univ _, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · have hg₀ := (isProjSubgradTraj_iff.mp htraj₀).2.1 k hk
      refine mem_hilbertSubdiff_iff.mpr fun y ↦ ?_
      dsimp [f, x, g]; rw [pi32_iota23, inner_iota23_left, pi32_sub, pi32_iota23]
      exact mem_hilbertSubdiff_iff.mp hg₀ (pi32 y)
    · have hstep₀ := (isProjSubgradTraj_iff.mp htraj₀).2.2 k hk
      rw [projSubgradStep_univ, constNormStep_apply] at hstep₀
      rw [projSubgradStep_univ, constNormStep_apply]
      dsimp [x, g]; rw [hstep₀, iota23_sub, iota23_smul]
  have hx1_norm : ‖x 1 - iota23 xStar₀‖ ≤ 1 := by
    dsimp [x]; rw [← iota23_sub, norm_iota23]; exact hx₀_dist
  refine ⟨f, iota23 xStar₀, x, g, hconv, hsub, hbnd, hmin, hx1_norm, htraj, ?_⟩
  dsimp [f, x]; rw [pi32_iota23, pi32_iota23]; simpa using hgap₀

end UnifiedTightness

/-! ### 4. Counterexamples (`README.md#formalization-notes`) -/

section Counterexamples

/-- **Refutation of the unscaled intercept formula at `N = 1`, `h = 2`**:
with the unscaled intercepts `f^0 = 0`, `f^1 = 1 / 4`, `f^2 = 71 / 32`, and iterates
`z^0 = 0`, `z^1 = e_0`, `z^2 = e_0 - 2 • ξ^1`, the resulting convex `1`-bounded-subgradient
function `fLit` satisfies `fLit 0 = 5 / 32 ≠ 0` and
`fLit (z 2) = 71 / 32 ≠ 33 / 16 = constStepLastRate 1 2`. -/
theorem literalExample35_counterexample :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let ξ₁ : EuclideanSpace ℝ (Fin 2) := longStepSlope 1 2 1
    let ξ₂ : EuclideanSpace ℝ (Fin 2) := longStepSlope 1 2 2
    let z : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, e₀, e₀ - (2 : ℝ) • ξ₁]
    let ξ : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![0, ξ₁, ξ₂]
    let θ : Fin 3 → ℝ := ![0, 1 / 4, 71 / 32]
    let fLit : EuclideanSpace ℝ (Fin 2) → ℝ :=
      TauCeti.maxAffineFun Finset.univ Finset.univ_nonempty θ ξ z
    (1 : ℕ) < 1 + 1 ∧ ((stdRecipStepSeq 2) ^ 2)⁻¹ < (2 : ℝ) ∧
      θ 1 = 1 / (stdRecipStepSeq 2) ^ 2 ∧
      θ 2 = 1 / (stdRecipStepSeq 2) ^ 2 +
        (1 - 1 / ((2 : ℝ) ^ 2 * (stdRecipStepSeq 2) ^ 4)) *
          ((longStepGamma 1 1) ^ 2 * (1 + 1 / (stdRecipStepSeq 1) ^ 2)) ∧
      ConvexOn ℝ Set.univ fLit ∧ IsSubdifferentiableOn Set.univ fLit ∧
      HasBoundedSubgradOn Set.univ fLit 1 ∧
      fLit 0 = 5 / 32 ∧ fLit 0 ≠ 0 ∧
      fLit (z 2) = 71 / 32 ∧ constStepLastRate 1 2 = 33 / 16 ∧
      fLit (z 2) ≠ constStepLastRate 1 2 := by
  intro e₀ ξ₁ ξ₂ z ξ θ fLit
  have hh_gt : ((stdRecipStepSeq 2) ^ 2)⁻¹ < (2 : ℝ) := by rw [stdRecipStepSeq_two]; norm_num
  have hθ1 : θ 1 = 1 / (stdRecipStepSeq 2) ^ 2 := by
    simp [θ, stdRecipStepSeq_two]; norm_num
  have hθ2 : θ 2 = 1 / (stdRecipStepSeq 2) ^ 2 +
      (1 - 1 / ((2 : ℝ) ^ 2 * (stdRecipStepSeq 2) ^ 4)) *
        ((longStepGamma 1 1) ^ 2 * (1 + 1 / (stdRecipStepSeq 1) ^ 2)) := by
    simp [θ, stdRecipStepSeq_two, stdRecipStepSeq_one, longStepGamma_one]; norm_num
  have hξ_norm : ∀ j ∈ (Finset.univ : Finset (Fin 3)), ‖ξ j‖ ≤ (1 : ℝ) := fun j _ ↦ by
    fin_cases j
    · simp [ξ]
    · exact (norm_longStepSlope_eq_one (N := 1) le_rfl hh_gt
        (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)).le
    · exact (norm_longStepSlope_eq_one (N := 1) le_rfl hh_gt
        (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).le
  have hrate : constStepLastRate 1 2 = 33 / 16 := by
    rw [constStepLastRate_of_ge hh_gt.le, stdRecipStepSeq_two]; norm_num
  have hz2_eq : z 2 = longStepIter 1 2 2 := by
    dsimp [z, e₀]
    rw [longStepIter_def, ite_eq_right_iff.mpr (by omega), show (2 - 1 : ℕ) = 1 by rfl,
      Finset.Icc_self, Finset.sum_singleton]
  have h1_e0 : ⟪ξ₁, e₀⟫_ℝ = 1 / 8 := by
    dsimp [ξ₁, e₀]
    rw [real_inner_comm, inner_single_one_left_tight, longStepSlope_apply le_rfl 0]
    simp [stdRecipStepSeq_two]; norm_num
  have h1_self : ⟪ξ₁, ξ₁⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq,
      norm_longStepSlope_eq_one (N := 1) le_rfl hh_gt (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩),
      one_pow]
  have h2_z2 : ⟪ξ₂, z 2⟫_ℝ = 33 / 16 := by
    rw [hz2_eq]; dsimp [ξ₂]
    rw [inner_longStepSlope_longStepIter_of_le (N := 1) le_rfl hh_gt (by omega) le_rfl le_rfl,
      longStepIntercept_last (N := 1) le_rfl hh_gt, hrate]
  have h2_zero : θ 2 + ⟪ξ 2, 0 - z 2⟫_ℝ = 5 / 32 := by
    have hθ2_val : θ 2 = 71 / 32 := rfl
    have hξ2_val : ξ 2 = ξ₂ := rfl
    rw [hθ2_val, hξ2_val, zero_sub, inner_neg_right, h2_z2]
    norm_num
  have hf0 : fLit 0 = 5 / 32 := by
    have hact :=
      maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty θ ξ z (x := 0) (i := 2)
        (Finset.mem_univ 2) (fun j _ ↦ by
          rw [h2_zero]
          fin_cases j <;> dsimp
          · simp [θ, ξ]; norm_num
          · have hθ1_val : θ 1 = 1 / 4 := rfl
            have hξ1_val : ξ 1 = ξ₁ := rfl
            have hz1_val : z 1 = e₀ := rfl
            rw [hθ1_val, hξ1_val, hz1_val, zero_sub, inner_neg_right, h1_e0]
            norm_num
          · rw [h2_zero])
    rw [show fLit 0 = TauCeti.maxAffineFun Finset.univ Finset.univ_nonempty θ ξ z 0 from rfl,
      hact.1, h2_zero]
  have hfz2 : fLit (z 2) = 71 / 32 := by
    have h2_rhs : θ 2 + ⟪ξ 2, z 2 - z 2⟫_ℝ = 71 / 32 := by
      have hθ2_val : θ 2 = 71 / 32 := rfl
      rw [hθ2_val, sub_self, inner_zero_right, add_zero]
    have hact :=
      maxAffineFun_eq_and_mem_activeMaxAffineSet Finset.univ_nonempty θ ξ z
        (x := z 2) (i := 2) (Finset.mem_univ 2) (fun j _ ↦ by
          rw [h2_rhs]
          fin_cases j <;> dsimp
          · have hθ0_val : θ 0 = 0 := rfl
            have hξ0_val : ξ 0 = 0 := rfl
            rw [hθ0_val, hξ0_val, inner_zero_left, add_zero]
            norm_num
          · have hθ1_val : θ 1 = 1 / 4 := rfl
            have hξ1_val : ξ 1 = ξ₁ := rfl
            have hz1_val : z 1 = e₀ := rfl
            have hz2_val : z 2 = e₀ - (2 : ℝ) • ξ₁ := rfl
            rw [hθ1_val, hξ1_val, hz1_val, hz2_val, sub_sub_cancel_left, inner_neg_right,
              real_inner_smul_right, h1_self]
            norm_num
          · rw [h2_rhs])
    rw [show fLit (z 2) = TauCeti.maxAffineFun Finset.univ Finset.univ_nonempty θ ξ z (z 2) from
      rfl, hact.1, h2_rhs]
  refine ⟨by omega, hh_gt, hθ1, hθ2,
    TauCeti.convexOn_maxAffineFun Finset.univ_nonempty _ _ _,
    isSubdifferentiableOn_maxAffineFun Finset.univ_nonempty _ _ _ Set.univ,
    hasBoundedSubgradOn_univ_maxAffineFun Finset.univ_nonempty _ _ _ zero_le_one hξ_norm,
    hf0, by rw [hf0]; norm_num, hfz2, hrate, by rw [hfz2, hrate]; norm_num⟩

/-- **Necessity of `1 ≤ N` for long-step tightness**: at `N = 0` (`1 < h`, `0 < B`, `0 < R`),
every subdifferentiable function `f` with `B`-bounded subgradients on `X` satisfies
`f (x 1) - f xStar ≤ B * R < B * R * constStepLastRate 0 h` whenever `x 1 ∈ X` and
`‖x 1 - xStar‖ ≤ R`, so equality at step `0` is impossible. -/
theorem not_exists_constNormStep_tight_zero_of_one_lt {H : Type*} [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] {X : Set H} {f : H → ℝ} {xStar : H} {x : ℕ → H}
    {B R h : ℝ} (hB : 0 < B) (hR : 0 < R) (hh : 1 < h)
    (hsub : IsSubdifferentiableOn X f) (hb : HasBoundedSubgradOn X f B)
    (hx1 : x 1 ∈ X) (hdist : ‖x 1 - xStar‖ ≤ R) :
    f (x 1) - f xStar ≤ B * R ∧ B * R < B * R * constStepLastRate 0 h ∧
      f (x 1) - f xStar ≠ B * R * constStepLastRate 0 h := by
  obtain ⟨g₁, hg₁⟩ := hsub (x 1) hx1
  have hsub_ineq := mem_hilbertSubdiff_iff.mp hg₁ xStar
  have hcs : ⟪g₁, x 1 - xStar⟫_ℝ ≤ ‖g₁‖ * ‖x 1 - xStar‖ := real_inner_le_norm g₁ (x 1 - xStar)
  have hg₁_norm : ‖g₁‖ ≤ B := hb (x 1) hx1 g₁ hg₁
  have hmul_le : ‖g₁‖ * ‖x 1 - xStar‖ ≤ B * R :=
    mul_le_mul hg₁_norm hdist (norm_nonneg _) hB.le
  have hgap_le : f (x 1) - f xStar ≤ B * R := by
    have hneg : -⟪g₁, xStar - x 1⟫_ℝ = ⟪g₁, x 1 - xStar⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hhh : ((stdRecipStepSeq (0 + 1)) ^ 2)⁻¹ ≤ h := by
    rw [Nat.zero_add, stdRecipStepSeq_one]; linarith
  have hrate_gt : 1 < constStepLastRate 0 h := by
    rw [constStepLastRate_of_ge hhh, Nat.zero_add, stdRecipStepSeq_one, Nat.cast_zero]
    have hh_pos : 0 < h := zero_lt_one.trans hh
    have hdiff : ((1 / 2 : ℝ) * (1 : ℝ) ^ 2 - 0) * h + 1 / (2 * (1 : ℝ) ^ 2 * h) - 1 =
        (h - 1) ^ 2 / (2 * h) := by
      field_simp [hh_pos.ne']; ring
    have hpos : 0 < (h - 1) ^ 2 / (2 * h) := div_pos (sq_pos_of_pos (by linarith)) (by positivity)
    linarith
  have hBR_pos : 0 < B * R := mul_pos hB hR
  have hBR_lt : B * R < B * R * constStepLastRate 0 h :=
    lt_mul_of_one_lt_right hBR_pos hrate_gt
  exact ⟨hgap_le, hBR_lt, ne_of_lt (hgap_le.trans_lt hBR_lt)⟩

end Counterexamples

end Papers.arxiv_2307_11134
