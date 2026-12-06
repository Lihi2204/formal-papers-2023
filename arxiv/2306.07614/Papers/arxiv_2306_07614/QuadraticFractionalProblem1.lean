module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman proximal alternating linearized minimization algorithm for nonconvex and
   nonsmooth problems", arXiv:2306.07614 (v1), https://arxiv.org/abs/2306.07614v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2306_07614.QuadraticFractional

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Section 4.3 Problem 1, Convexity vs. Nonconvexity, and Splitting Counterexamples

This module formalizes Problem 1 of Section 4.3 (lines 1053–1067 and 1095–1101) of Chenzheng Guo
and Jing Zhao, *"Two-step inertial Bregman proximal alternating linearized minimization algorithm
for nonconvex and nonsmooth problems"*, `arXiv:2306.07614v1`, under standard Lean axioms:

- `Papers.arxiv_2306_07614.problem1Matrix`, `Papers.arxiv_2306_07614.problem1Obj`,
  `Papers.arxiv_2306_07614.posDef_problem1Matrix`,
  `Papers.arxiv_2306_07614.convexOn_qfpHalfspace_problem1Obj`,
  `Papers.arxiv_2306_07614.convexOn_qfpBox_problem1Obj`,
  `Papers.arxiv_2306_07614.exists_posDef_pseudoconvex_not_convexOn_qfpBox`.
- `Papers.arxiv_2306_07614.qfpSplitObj_problem1_notMem_box_eq_top`,
  `Papers.arxiv_2306_07614.literalQfpSplitObj`,
  `Papers.arxiv_2306_07614.problem1_denom_eq_zero_mem_posOrthant`,
  `Papers.arxiv_2306_07614.not_bddBelow_literalQfpSplitObj_problem1`,
  `Papers.arxiv_2306_07614.not_isMinOn_literalQfpSplitObj_problem1`,
  `Papers.arxiv_2306_07614.not_exists_isQfpXSubproblemSol_literal_problem1`,
  `Papers.arxiv_2306_07614.not_exists_isQfpXSubproblemSol_literal_problem1_generators`,
  `Papers.arxiv_2306_07614.halfspaceQfpSplitObj_problem1_not_equiv`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_07614

open Filter InnerProductSpace Matrix Set
open scoped ContDiff Gradient NNReal RealInnerProductSpace Topology

/-! ### Five-dimensional Problem 1 and convexity vs. nonconvexity -/

/-- Fixed `5 × 5` symmetric matrix `M` of Problem 1. -/
@[nolint defsWithUnderscore]
def problem1Matrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![5, -1, 2, 0, 2], ![-1, 6, -1, 3, 0], ![2, -1, 3, 0, 1],
    ![0, 3, 0, 5, 0], ![2, 0, 1, 0, 4]]

/-- Definitional unfolding of `problem1Matrix`. -/
theorem problem1Matrix_def :
    problem1Matrix = Matrix.of ![![5, -1, 2, 0, 2], ![-1, 6, -1, 3, 0], ![2, -1, 3, 0, 1],
      ![0, 3, 0, 5, 0], ![2, 0, 1, 0, 4]] := by rfl

@[simp, grind =] theorem problem1Matrix_apply (i j : Fin 5) :
    problem1Matrix i j = (![![5, -1, 2, 0, 2], ![-1, 6, -1, 3, 0], ![2, -1, 3, 0, 1],
      ![0, 3, 0, 5, 0], ![2, 0, 1, 0, 4]] : Fin 5 → Fin 5 → ℝ) i j := by rfl

/-- Linear numerator vector `a = (1, 2, -1, -2, 1)ᵀ` of Problem 1. -/
@[nolint defsWithUnderscore]
noncomputable def problem1VecA : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 2, -1, -2, 1]

/-- Definitional unfolding of `problem1VecA`. -/
theorem problem1VecA_def : problem1VecA = WithLp.toLp 2 ![1, 2, -1, -2, 1] := by rfl

@[simp, grind =] theorem problem1VecA_apply (i : Fin 5) :
    problem1VecA i = (![1, 2, -1, -2, 1] : Fin 5 → ℝ) i := by rfl

/-- Linear denominator vector `b = (1, 0, -1, 0, 1)ᵀ` of Problem 1. -/
@[nolint defsWithUnderscore]
noncomputable def problem1VecB : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 0, -1, 0, 1]

/-- Definitional unfolding of `problem1VecB`. -/
theorem problem1VecB_def : problem1VecB = WithLp.toLp 2 ![1, 0, -1, 0, 1] := by rfl

@[simp, grind =] theorem problem1VecB_apply (i : Fin 5) :
    problem1VecB i = (![1, 0, -1, 0, 1] : Fin 5 → ℝ) i := by rfl

/-- Objective function of Problem 1 with `c = -2` and `d = 20`. -/
@[nolint defsWithUnderscore]
noncomputable def problem1Obj (x : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  quadFracObj problem1Matrix problem1VecA problem1VecB (-2) 20 x

/-- Definitional unfolding of `problem1Obj`. -/
theorem problem1Obj_def (x : EuclideanSpace ℝ (Fin 5)) :
    problem1Obj x = quadFracObj problem1Matrix problem1VecA problem1VecB (-2) 20 x := by rfl

@[simp, grind =] theorem problem1Obj_zero : problem1Obj 0 = -1 / 10 := by
  norm_num [problem1Obj_def, quadFracObj_zero]

private lemma problem1_quadForm_sos (v : Fin 5 → ℝ) :
    v ⬝ᵥ (problem1Matrix *ᵥ v) =
      5 * (v 0 - 1 / 5 * v 1 + 2 / 5 * v 2 + 2 / 5 * v 4) ^ 2 +
        29 / 5 * (v 1 - 3 / 29 * v 2 + 15 / 29 * v 3 + 2 / 29 * v 4) ^ 2 +
        62 / 29 * (v 2 + 9 / 62 * v 3 + 7 / 62 * v 4) ^ 2 +
        211 / 62 * (v 3 - 15 / 211 * v 4) ^ 2 + 660 / 211 * v 4 ^ 2 := by
  simp only [dotProduct, mulVec, Fin.sum_univ_five, problem1Matrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- `problem1Matrix` is symmetric. -/
theorem isSymm_problem1Matrix : problem1Matrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma five_pos_sq_eq_zero {s₀ s₁ s₂ s₃ s₄ : ℝ}
    (h : 0 = 5 * s₀ ^ 2 + 29 / 5 * s₁ ^ 2 + 62 / 29 * s₂ ^ 2 + 211 / 62 * s₃ ^ 2 +
      660 / 211 * s₄ ^ 2) :
    s₀ = 0 ∧ s₁ = 0 ∧ s₂ = 0 ∧ s₃ = 0 ∧ s₄ = 0 := by
  have h0 : 0 ≤ s₀ ^ 2 := sq_nonneg s₀
  have h1 : 0 ≤ s₁ ^ 2 := sq_nonneg s₁
  have h2 : 0 ≤ s₂ ^ 2 := sq_nonneg s₂
  have h3 : 0 ≤ s₃ ^ 2 := sq_nonneg s₃
  have h4 : 0 ≤ s₄ ^ 2 := sq_nonneg s₄
  exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
    sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
    sq_eq_zero_iff.mp (by linarith)⟩

/-- `problem1Matrix` is symmetric positive definite (`problem1Matrix.PosDef`). -/
theorem posDef_problem1Matrix : problem1Matrix.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  have hHerm : problem1Matrix.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_problem1Matrix
  refine ⟨hHerm, fun v hv ↦ ?_⟩
  simp only [star_trivial]; rw [problem1_quadForm_sos]
  set s₀ := v 0 - 1 / 5 * v 1 + 2 / 5 * v 2 + 2 / 5 * v 4
  set s₁ := v 1 - 3 / 29 * v 2 + 15 / 29 * v 3 + 2 / 29 * v 4
  set s₂ := v 2 + 9 / 62 * v 3 + 7 / 62 * v 4
  set s₃ := v 3 - 15 / 211 * v 4
  refine lt_of_le_of_ne (by positivity) fun hzero ↦ hv ?_
  obtain ⟨hs0, hs1, hs2, hs3, hv4⟩ := five_pos_sq_eq_zero hzero
  dsimp only [s₀, s₁, s₂, s₃] at hs0 hs1 hs2 hs3
  have hv3 : v 3 = 0 := by linarith
  have hv2 : v 2 = 0 := by linarith
  have hv1 : v 1 = 0 := by linarith
  have hv0 : v 0 = 0 := by linarith
  ext i; fin_cases i <;> assumption

/-- For Problem 1, `qfpBox 5 ⊆ qfpHalfspace problem1VecB 20`. -/
theorem qfpBox_subset_problem1_halfspace : qfpBox 5 ⊆ qfpHalfspace problem1VecB 20 := by
  intro x hx
  rw [mem_qfpBox_iff] at hx
  rw [mem_qfpHalfspace_iff, PiLp.inner_apply, Fin.sum_univ_five]
  simp only [problem1VecB_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial]
  linarith [(hx 0).1, (hx 2).2, (hx 4).1]

/-- `problem1Obj` is pseudoconvex on `qfpHalfspace problem1VecB 20`. -/
theorem isPseudoconvexOn_problem1Obj :
    IsPseudoconvexOn (qfpHalfspace problem1VecB 20) problem1Obj :=
  isPseudoconvexOn_quadFracObj posDef_problem1Matrix.posSemidef problem1VecA problem1VecB (-2) 20

private def IsAffineFunc {E : Type*} [AddCommGroup E] [Module ℝ E] (ℓ : E → ℝ) : Prop :=
  ∀ x y : E, ∀ a b : ℝ, a + b = 1 → ℓ (a • x + b • y) = a * ℓ x + b * ℓ y

private lemma isAffineFunc_coord (i : Fin 5) :
    IsAffineFunc (fun x : EuclideanSpace ℝ (Fin 5) ↦ x i) :=
  fun _ _ _ _ _ ↦ by simp [PiLp.add_apply, PiLp.smul_apply]

private lemma isAffineFunc_const {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℝ) :
    IsAffineFunc (fun _ : E ↦ c) := fun _ _ a b hab ↦ by linear_combination -c * hab

private lemma IsAffineFunc.add {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E → ℝ}
    (hf : IsAffineFunc f) (hg : IsAffineFunc g) : IsAffineFunc (fun x ↦ f x + g x) :=
  fun x y a b hab ↦ by dsimp only; rw [hf x y a b hab, hg x y a b hab]; ring

private lemma IsAffineFunc.sub {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E → ℝ}
    (hf : IsAffineFunc f) (hg : IsAffineFunc g) : IsAffineFunc (fun x ↦ f x - g x) :=
  fun x y a b hab ↦ by dsimp only; rw [hf x y a b hab, hg x y a b hab]; ring

private lemma IsAffineFunc.const_mul {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (c : ℝ) (hf : IsAffineFunc f) : IsAffineFunc (fun x ↦ c * f x) :=
  fun x y a b hab ↦ by dsimp only; rw [hf x y a b hab]; ring

private lemma convexOn_sq_affine_div {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) {ℓ u : E → ℝ}
    (hℓ : IsAffineFunc ℓ) (hu : IsAffineFunc u)
    (hu_pos : ∀ x ∈ S, 0 < u x) : ConvexOn ℝ S (fun x ↦ (ℓ x) ^ 2 / u x) := by
  refine ⟨hS, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; rw [hℓ x y a b hab, hu x y a b hab]
  have hux : 0 < u x := hu_pos x hx
  have huy : 0 < u y := hu_pos y hy
  have huc : 0 < a * u x + b * u y := hu x y a b hab ▸ hu_pos _ (hS hx hy ha hb hab)
  have hdiff : a * (ℓ x ^ 2 / u x) + b * (ℓ y ^ 2 / u y) -
      (a * ℓ x + b * ℓ y) ^ 2 / (a * u x + b * u y) =
      a * b * (ℓ x * u y - ℓ y * u x) ^ 2 / (u x * u y * (a * u x + b * u y)) := by
    field_simp [hux.ne', huy.ne', huc.ne']; ring
  linarith [show 0 ≤ a * b * (ℓ x * u y - ℓ y * u x) ^ 2 / (u x * u y * (a * u x + b * u y)) by
    positivity]

/-- `problem1Obj` is convex on the open halfspace `qfpHalfspace problem1VecB 20`. -/
theorem convexOn_qfpHalfspace_problem1Obj :
    ConvexOn ℝ (qfpHalfspace problem1VecB 20) problem1Obj := by
  set S := qfpHalfspace problem1VecB 20
  have hS : Convex ℝ S := convex_qfpHalfspace problem1VecB 20
  let u : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ x 0 - x 2 + x 4 + 20
  have hu_eq : ∀ x, ⟪problem1VecB, x⟫_ℝ + 20 = u x := fun x ↦ by
    simp only [u, PiLp.inner_apply, Fin.sum_univ_five, problem1VecB_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, RCLike.inner_apply, conj_trivial]
    ring
  have hu_pos : ∀ x ∈ S, 0 < u x := fun x hx ↦ hu_eq x ▸ mem_qfpHalfspace_iff.1 hx
  have hu_aff : IsAffineFunc u :=
    (((isAffineFunc_coord 0).sub (isAffineFunc_coord 2)).add (isAffineFunc_coord 4)).add
      (isAffineFunc_const 20)
  let du : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ u x - 2143 / 110
  have hdu : IsAffineFunc du := hu_aff.sub (isAffineFunc_const _)
  let r0 : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ (x 0 - (-53 / 220)) - (119 / 422) * du x
  let r1 : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ (x 1 - (-17 / 44)) - (-25 / 422) * du x
  let r2 : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ (x 2 - 12 / 55) - (-224 / 422) * du x
  let r3 : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ (x 3 - 19 / 44) - (15 / 422) * du x
  let r4 : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ (x 4 - (-13 / 220)) - (79 / 422) * du x
  have hr0 : IsAffineFunc r0 := ((isAffineFunc_coord 0).sub (isAffineFunc_const _)).sub
    (hdu.const_mul _)
  have hr1 : IsAffineFunc r1 := ((isAffineFunc_coord 1).sub (isAffineFunc_const _)).sub
    (hdu.const_mul _)
  have hr2 : IsAffineFunc r2 := ((isAffineFunc_coord 2).sub (isAffineFunc_const _)).sub
    (hdu.const_mul _)
  have hr3 : IsAffineFunc r3 := ((isAffineFunc_coord 3).sub (isAffineFunc_const _)).sub
    (hdu.const_mul _)
  have hr4 : IsAffineFunc r4 := ((isAffineFunc_coord 4).sub (isAffineFunc_const _)).sub
    (hdu.const_mul _)
  let ℓ₀ : EuclideanSpace ℝ (Fin 5) → ℝ :=
    fun x ↦ r0 x - (1 / 5) * r1 x + (2 / 5) * r2 x + (2 / 5) * r4 x
  let ℓ₁ : EuclideanSpace ℝ (Fin 5) → ℝ :=
    fun x ↦ r1 x - (3 / 29) * r2 x + (15 / 29) * r3 x + (2 / 29) * r4 x
  let ℓ₂ : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ r2 x + (9 / 62) * r3 x + (7 / 62) * r4 x
  let ℓ₃ : EuclideanSpace ℝ (Fin 5) → ℝ := fun x ↦ r3 x - (15 / 211) * r4 x
  let aff : EuclideanSpace ℝ (Fin 5) → ℝ :=
    fun x ↦ (165 / 211) * (x 0 - x 2 + x 4) - 3129 / 211
  have hℓ₀ : IsAffineFunc ℓ₀ :=
    ((hr0.sub (hr1.const_mul _)).add (hr2.const_mul _)).add (hr4.const_mul _)
  have hℓ₁ : IsAffineFunc ℓ₁ :=
    ((hr1.sub (hr2.const_mul _)).add (hr3.const_mul _)).add (hr4.const_mul _)
  have hℓ₂ : IsAffineFunc ℓ₂ := (hr2.add (hr3.const_mul _)).add (hr4.const_mul _)
  have hℓ₃ : IsAffineFunc ℓ₃ := hr3.sub (hr4.const_mul _)
  have haff : IsAffineFunc aff :=
    ((((isAffineFunc_coord 0).sub (isAffineFunc_coord 2)).add (isAffineFunc_coord 4)).const_mul
      _).sub (isAffineFunc_const _)
  have hc0 := (convexOn_sq_affine_div hS hℓ₀ hu_aff hu_pos).smul (c := (5 : ℝ)) (by norm_num)
  have hc1 := (convexOn_sq_affine_div hS hℓ₁ hu_aff hu_pos).smul (c := (29 / 5 : ℝ)) (by norm_num)
  have hc2 := (convexOn_sq_affine_div hS hℓ₂ hu_aff hu_pos).smul (c := (62 / 29 : ℝ)) (by norm_num)
  have hc3 := (convexOn_sq_affine_div hS hℓ₃ hu_aff hu_pos).smul (c := (211 / 62 : ℝ)) (by norm_num)
  have hc4 := (convexOn_sq_affine_div hS hr4 hu_aff hu_pos).smul
    (c := (660 / 211 : ℝ)) (by norm_num)
  have hc5 := (convexOn_sq_affine_div hS (isAffineFunc_const (1 : ℝ)) hu_aff hu_pos).smul
    (c := (61975 / 211 : ℝ)) (by norm_num)
  have hc_aff : ConvexOn ℝ S aff := ⟨hS, fun x _ y _ a b _ _ hab ↦ by
    simp only [smul_eq_mul]; exact (haff x y a b hab).le⟩
  refine ((((((hc0.add hc1).add hc2).add hc3).add hc4).add hc5).add hc_aff).congr fun x hx ↦ ?_
  have hux : 0 < u x := hu_pos x hx
  rw [problem1Obj_def, quadFracObj_def, hu_eq x]
  simp only [PiLp.inner_apply, Fin.sum_univ_five, problem1Matrix_apply, problem1VecA_apply,
    mulVec, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    RCLike.inner_apply, conj_trivial, Pi.add_apply, smul_eq_mul,
    du, r0, r1, r2, r3, r4, ℓ₀, ℓ₁, ℓ₂, ℓ₃, aff]
  field_simp [hux.ne']
  dsimp only [u]; ring

/-- `problem1Obj` is convex on `qfpBox 5 = [1, 3]^5`. -/
theorem convexOn_qfpBox_problem1Obj : ConvexOn ℝ (qfpBox 5) problem1Obj :=
  convexOn_qfpHalfspace_problem1Obj.subset qfpBox_subset_problem1_halfspace (convex_qfpBox 5)

/-- Positive-definite nonconvex QFP instance with `c = -2` and `d = 20` on `ℝ^1` (`M = 1`, `a = 0`,
`b = 15`): `M` is SPD, `qfpBox 1 ⊆ qfpHalfspace b 20`, `quadFracObj M a b (-2) 20` is pseudoconvex
on `qfpHalfspace b 20`, and `quadFracObj M a b (-2) 20` is not convex on `qfpBox 1`. -/
theorem exists_posDef_pseudoconvex_not_convexOn_qfpBox :
    ∃ (M : Matrix (Fin 1) (Fin 1) ℝ) (a b : EuclideanSpace ℝ (Fin 1)),
      M.PosDef ∧ qfpBox 1 ⊆ qfpHalfspace b 20 ∧
      IsPseudoconvexOn (qfpHalfspace b 20) (quadFracObj M a b (-2) 20) ∧
      ¬ ConvexOn ℝ (qfpBox 1) (quadFracObj M a b (-2) 20) := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := 1
  let a : EuclideanSpace ℝ (Fin 1) := 0
  let b : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 15)
  have hM : M.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one, fun v hv ↦ ?_⟩
    have hv0 : v 0 ≠ 0 := fun h0 ↦ hv (funext fun i ↦ by fin_cases i; exact h0)
    simp only [M, one_mulVec, dotProduct, Fin.sum_univ_one, star_trivial]
    exact mul_self_pos.mpr hv0
  have hsub : qfpBox 1 ⊆ qfpHalfspace b 20 := fun x hx ↦ by
    rw [mem_qfpBox_iff] at hx
    rw [mem_qfpHalfspace_iff, PiLp.inner_apply, Fin.sum_univ_one]
    simp only [b, RCLike.inner_apply, conj_trivial]; linarith [(hx 0).1]
  refine ⟨M, a, b, hM, hsub, isPseudoconvexOn_quadFracObj hM.posSemidef a b (-2) 20, fun hconv ↦ ?_⟩
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 1)
  let y : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ 3)
  have hx : x ∈ qfpBox 1 := mem_qfpBox_iff.2 fun _ ↦ ⟨by norm_num [x], by norm_num [x]⟩
  have hy : y ∈ qfpBox 1 := mem_qfpBox_iff.2 fun _ ↦ ⟨by norm_num [y], by norm_num [y]⟩
  have hmid := hconv.2 hx hy (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hcomb : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = WithLp.toLp 2 (fun _ ↦ 2) := by
    ext i; simp [x, y]; norm_num
  rw [hcomb] at hmid
  simp only [quadFracObj_def, M, a, b, x, y, one_mulVec, PiLp.inner_apply, Fin.sum_univ_one,
    PiLp.zero_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul] at hmid
  norm_num at hmid

/-! ### Domain-guard check and unrepaired literal splitting counterexamples (`TeX` L1053, L1060) -/

/-- Domain-guard sanity check for Problem 1: vectors outside `qfpBox 5 ∩ qfpHalfspace problem1VecB
20`, including `![0, 0, 20, 0, 0]` (`bᵀ x + d = 0`) and `![0, 0, 20.0001, 0, 0]` (`bᵀ x + d < 0`),
evaluate to `⊤` in `qfpSplitObj`. -/
theorem qfpSplitObj_problem1_notMem_box_eq_top (y : EuclideanSpace ℝ (Fin 5)) :
    qfpSplitObj problem1Matrix problem1VecA problem1VecB (-2) 20 10
        (WithLp.toLp 2 ![0, 0, 20, 0, 0]) y = ⊤ ∧
      qfpSplitObj problem1Matrix problem1VecA problem1VecB (-2) 20 10
        (WithLp.toLp 2 ![0, 0, 200001 / 10000, 0, 0]) y = ⊤ := by
  refine ⟨qfpSplitObj_of_notMem_left _ _ _ _ _ _ (fun h ↦ ?_) y,
    qfpSplitObj_of_notMem_left _ _ _ _ _ _ (fun h ↦ ?_) y⟩
  · have h2 := (mem_qfpBox_iff.1 h.1 2).2
    norm_num at h2
  · have h2 := (mem_qfpBox_iff.1 h.1 2).2
    norm_num at h2

/-- Unrepaired literal Section 4.3 quadratic-penalty splitting objective (`TeX` line 1053):
`f(x) + (γ / 2) ‖x - y‖² + ι_C(y)` without restricting `x` to `qfpBox m ∩ qfpHalfspace b d`. -/
@[nolint defsWithUnderscore]
noncomputable def literalQfpSplitObj {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d γ : ℝ) (x y : EuclideanSpace ℝ (Fin m)) : EReal :=
  (quadFracObj M a b c d x : EReal) + (((γ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) +
    VariationalAnalysis.charIndicator (qfpBox m) y

/-- Definitional unfolding of `literalQfpSplitObj`. -/
theorem literalQfpSplitObj_def {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d γ : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    literalQfpSplitObj M a b c d γ x y =
      (quadFracObj M a b c d x : EReal) + (((γ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (qfpBox m) y := by rfl

@[simp, grind =] theorem literalQfpSplitObj_apply {m : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (a b : EuclideanSpace ℝ (Fin m)) (c d γ : ℝ) (x y : EuclideanSpace ℝ (Fin m)) :
    literalQfpSplitObj M a b c d γ x y =
      (quadFracObj M a b c d x : EReal) + (((γ / 2) * ‖x - y‖ ^ 2 : ℝ) : EReal) +
        VariationalAnalysis.charIndicator (qfpBox m) y := by rfl

private lemma problem1Obj_ray_eval (t : ℝ) :
    problem1Obj (WithLp.toLp 2 ![1, 1, t, 1, 1]) = (3 * t ^ 2 + 3 * t + 28) / (22 - t) := by
  rw [problem1Obj_def, quadFracObj_def]
  simp only [PiLp.inner_apply, Fin.sum_univ_five, problem1Matrix_apply, problem1VecA_apply,
    problem1VecB_apply, mulVec, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, RCLike.inner_apply, conj_trivial]
  ring

private lemma problem1Obj_ray_le {t : ℝ} (ht : 0 < t) :
    problem1Obj (WithLp.toLp 2 ![1, 1, 22 + t, 1, 1]) ≤ -(1 / t) := by
  rw [problem1Obj_ray_eval, show (22 : ℝ) - (22 + t) = -t by ring, div_neg]
  have hnum : 1 ≤ 3 * (22 + t) ^ 2 + 3 * (22 + t) + 28 := by nlinarith
  exact neg_le_neg (div_le_div_of_nonneg_right hnum ht.le)

/-- For Problem 1 (`b = ![1, 0, -1, 0, 1]`, `d = 20`), `bᵀ x + d = 0` at `![0, 0, 20, 0, 0]` and at
`![1, 1, 22, 1, 1] ∈ posOrthant 5` (where the numerator is strictly positive and totalized
`quadFracObj` returns `0`). -/
theorem problem1_denom_eq_zero_mem_posOrthant :
    let xZero : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![0, 0, 20, 0, 0]
    let xPos : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 1, 22, 1, 1]
    ⟪problem1VecB, xZero⟫_ℝ + 20 = 0 ∧
      xPos ∈ posOrthant 5 ∧
      ⟪problem1VecB, xPos⟫_ℝ + 20 = 0 ∧
      0 < ⟪xPos, WithLp.toLp 2 (problem1Matrix *ᵥ xPos.ofLp)⟫_ℝ + ⟪problem1VecA, xPos⟫_ℝ + (-2) ∧
      quadFracObj problem1Matrix problem1VecA problem1VecB (-2) 20 xPos = 0 := by
  dsimp only
  refine ⟨?_, mem_posOrthant_iff.2 fun i ↦ by fin_cases i <;> norm_num, ?_, ?_, ?_⟩
  · simp [PiLp.inner_apply, Fin.sum_univ_five, problem1VecB_apply]
  · simp [PiLp.inner_apply, Fin.sum_univ_five, problem1VecB_apply]
    norm_num
  · simp [PiLp.inner_apply, Fin.sum_univ_five, problem1Matrix_apply, problem1VecA_apply, mulVec,
      dotProduct]
    norm_num
  · rw [quadFracObj_def]
    simp [PiLp.inner_apply, Fin.sum_univ_five, problem1Matrix_apply, problem1VecA_apply,
      problem1VecB_apply, mulVec, dotProduct]
    norm_num

/-- For Problem 1 and any penalty `γ : ℝ`, the unrepaired literal splitting `literalQfpSplitObj`
is unbounded below on `posOrthant 5 × qfpBox 5` along `x = ![1, 1, 22 + ε, 1, 1]` (`ε → 0⁺`)
and `y = ![1, 1, 1, 1, 1] ∈ qfpBox 5`. -/
theorem not_bddBelow_literalQfpSplitObj_problem1 (γ mL : ℝ) :
    ∃ x ∈ posOrthant 5, ∃ y ∈ qfpBox 5,
      literalQfpSplitObj problem1Matrix problem1VecA problem1VecB (-2) 20 γ x y < (mL : EReal) := by
  let B : ℝ := max 1 (|mL| + |γ| * 250 + 2)
  let t : ℝ := 1 / B
  have ht_pos : 0 < t := one_div_pos.2 (by positivity)
  have ht_le : t ≤ 1 := div_le_one_of_le₀ (le_max_left 1 _) (by positivity)
  let x : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 1, 22 + t, 1, 1]
  let y : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 1, 1, 1, 1]
  have hx_pos : x ∈ posOrthant 5 :=
    mem_posOrthant_iff.2 fun i ↦ by fin_cases i <;> simp [x]; linarith
  have hy_box : y ∈ qfpBox 5 := mem_qfpBox_iff.2 fun i ↦ by fin_cases i <;> norm_num [y]
  have hnorm : ‖x - y‖ ^ 2 ≤ 484 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [x, y, Fin.sum_univ_five, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    norm_num
    nlinarith [ht_pos, ht_le]
  have hpen : (γ / 2) * ‖x - y‖ ^ 2 ≤ |γ| * 242 := by
    calc (γ / 2) * ‖x - y‖ ^ 2 ≤ (|γ| / 2) * 484 := by
          nlinarith [le_abs_self γ, abs_nonneg γ, sq_nonneg ‖x - y‖]
      _ = |γ| * 242 := by ring
  have hf_le : problem1Obj x ≤ -B := by
    simpa [x, t, one_div_one_div] using problem1Obj_ray_le ht_pos
  have hval : problem1Obj x + (γ / 2) * ‖x - y‖ ^ 2 < mL := by
    have hmL : -|mL| ≤ mL := neg_abs_le mL
    have hB : |mL| + |γ| * 250 + 2 ≤ B := le_max_right _ _
    linarith [abs_nonneg γ]
  refine ⟨x, hx_pos, y, hy_box, ?_⟩
  rw [literalQfpSplitObj_apply, VariationalAnalysis.charIndicator_of_mem hy_box, add_zero,
    ← EReal.coe_add, EReal.coe_lt_coe_iff]
  simpa [problem1Obj_def] using hval

/-- At the paper's Problem 1 parameter `γ = 10`, the unrepaired literal splitting (`TeX` line 1053)
has no finite lower bound and no global minimizer on `Set.univ` (hence is not equivalent to
`min_{x ∈ qfpBox 5} problem1Obj x`). -/
theorem not_isMinOn_literalQfpSplitObj_problem1 :
    (¬ ∃ mL : ℝ, ∀ x y,
        (mL : EReal) ≤ literalQfpSplitObj problem1Matrix problem1VecA problem1VecB (-2) 20 10 x y) ∧
      ∀ x y : EuclideanSpace ℝ (Fin 5),
        ¬ IsMinOn (fun z : EuclideanSpace ℝ (Fin 5) × EuclideanSpace ℝ (Fin 5) ↦
          literalQfpSplitObj problem1Matrix problem1VecA problem1VecB (-2) 20 10 z.1 z.2)
          Set.univ (x, y) := by
  refine ⟨fun ⟨mL, hmL⟩ ↦ ?_, fun x y hmin ↦ ?_⟩
  · obtain ⟨x, _, y, _, hlt⟩ := not_bddBelow_literalQfpSplitObj_problem1 10 mL
    exact absurd (hmL x y) (not_le_of_gt hlt)
  · by_cases htop :
        literalQfpSplitObj problem1Matrix problem1VecA problem1VecB (-2) 20 10 x y = ⊤
    · obtain ⟨x', _, y', _, hlt⟩ := not_bddBelow_literalQfpSplitObj_problem1 10 0
      have hle :
          literalQfpSplitObj problem1Matrix problem1VecA problem1VecB (-2) 20 10 x y ≤
            literalQfpSplitObj problem1Matrix problem1VecA problem1VecB (-2) 20 10 x' y' :=
        hmin (mem_univ (x', y'))
      rw [htop] at hle
      exact not_lt_of_ge le_top (lt_of_le_of_lt hle hlt)
    · obtain ⟨x', _, y', _, hlt⟩ := not_bddBelow_literalQfpSplitObj_problem1 10
        ((literalQfpSplitObj problem1Matrix problem1VecA problem1VecB (-2) 20 10 x y).toReal - 1)
      have hne_bot :
          literalQfpSplitObj problem1Matrix problem1VecA problem1VecB (-2) 20 10 x y ≠ ⊥ := by
        rw [literalQfpSplitObj_apply]
        exact EReal.add_ne_bot_iff.2
          ⟨EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, EReal.coe_ne_bot _⟩,
            VariationalAnalysis.charIndicator_ne_bot _ y⟩
      have hle :
          literalQfpSplitObj problem1Matrix problem1VecA problem1VecB (-2) 20 10 x y ≤
            literalQfpSplitObj problem1Matrix problem1VecA problem1VecB (-2) 20 10 x' y' :=
        hmin (mem_univ (x', y'))
      have hlt2 :
          ((literalQfpSplitObj problem1Matrix problem1VecA problem1VecB
              (-2) 20 10 x y).toReal : EReal) <
            ((literalQfpSplitObj problem1Matrix problem1VecA problem1VecB
              (-2) 20 10 x y).toReal - 1 : ℝ) := by
        rw [EReal.coe_toReal htop hne_bot]
        exact hle.trans_lt hlt
      rw [EReal.coe_lt_coe_iff] at hlt2
      linarith

/-- For Problem 1, the unrepaired literal `x`-subproblem (`TeX` line 1060) admits no minimizer on
`posOrthant 5` or `Set.univ` for any parameters and any generator `φ₁` continuous on
`posOrthant 5`. -/
theorem not_exists_isQfpXSubproblemSol_literal_problem1 {φ₁ : EuclideanSpace ℝ (Fin 5) → ℝ}
    (hcont : ContinuousOn φ₁ (posOrthant 5)) (γ α₁k α₂k : ℝ)
    (xCurr yCurr xPrev xPrev2 : EuclideanSpace ℝ (Fin 5)) :
    (¬ ∃ xNext, IsQfpXSubproblemSol (posOrthant 5) problem1Obj φ₁ γ α₁k α₂k
        xCurr yCurr xPrev xPrev2 xNext) ∧
      (¬ ∃ xNext, IsQfpXSubproblemSol Set.univ problem1Obj φ₁ γ α₁k α₂k
        xCurr yCurr xPrev xPrev2 xNext) := by
  let seg : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ WithLp.toLp 2 ![1, 1, 22 + t, 1, 1]
  have hseg_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, seg t ∈ posOrthant 5 := fun t ht ↦
    mem_posOrthant_iff.2 fun i ↦ by fin_cases i <;> simp [seg]; linarith [ht.1]
  have hseg_cont : Continuous seg :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 5 ↦ ℝ)).comp
      (continuous_pi fun i ↦ by
        fin_cases i
        · exact continuous_const
        · exact continuous_const
        · exact continuous_const.add continuous_id
        · exact continuous_const
        · exact continuous_const)
  have himg_comp : IsCompact ((φ₁ ∘ seg) '' Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.image_of_continuousOn
      (hcont.comp hseg_cont.continuousOn fun t ht ↦ hseg_pos t ht)
  obtain ⟨Mφ, hMφ⟩ := himg_comp.bddAbove
  let v : EuclideanSpace ℝ (Fin 5) :=
    γ • (xCurr - yCurr) + α₁k • (xPrev - xCurr) + α₂k • (xPrev2 - xPrev)
  let C : ℝ := 24 * ‖v‖ + |φ₁ xCurr| + ‖fderiv ℝ φ₁ xCurr‖ * (24 + ‖xCurr‖)
  have hseg_norm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖seg t‖ ≤ 24 := fun t ht ↦ by
    have hsq : ‖seg t‖ ^ 2 ≤ 24 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [seg, Fin.sum_univ_five, Real.norm_eq_abs, sq_abs]
      norm_num
      nlinarith [ht.1, ht.2]
    exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) (by simpa only [sq] using hsq)
  have hbound : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      qfpXSubObj problem1Obj φ₁ γ α₁k α₂k xCurr yCurr xPrev xPrev2 (seg t) ≤ -(1 / t) + Mφ + C := by
    intro t ht
    have hxt := hseg_norm t ⟨ht.1.le, ht.2.le⟩
    have hφt : φ₁ (seg t) ≤ Mφ := hMφ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩
    have hv1 : ⟪seg t, v⟫_ℝ ≤ 24 * ‖v‖ := by
      calc ⟪seg t, v⟫_ℝ ≤ |⟪seg t, v⟫_ℝ| := le_abs_self _
        _ ≤ ‖seg t‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ 24 * ‖v‖ := mul_le_mul_of_nonneg_right hxt (norm_nonneg _)
    have hv2 : -(fderiv ℝ φ₁ xCurr) (seg t - xCurr) ≤ ‖fderiv ℝ φ₁ xCurr‖ * (24 + ‖xCurr‖) := by
      calc -(fderiv ℝ φ₁ xCurr) (seg t - xCurr) ≤ |(fderiv ℝ φ₁ xCurr) (seg t - xCurr)| :=
            neg_le_abs _
        _ ≤ ‖fderiv ℝ φ₁ xCurr‖ * ‖seg t - xCurr‖ := (fderiv ℝ φ₁ xCurr).le_opNorm _
        _ ≤ ‖fderiv ℝ φ₁ xCurr‖ * (‖seg t‖ + ‖xCurr‖) :=
            mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ ‖fderiv ℝ φ₁ xCurr‖ * (24 + ‖xCurr‖) :=
            mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    have hv3 : -φ₁ xCurr ≤ |φ₁ xCurr| := neg_le_abs _
    have hobj : qfpXSubObj problem1Obj φ₁ γ α₁k α₂k xCurr yCurr xPrev xPrev2 (seg t) =
        problem1Obj (seg t) + φ₁ (seg t) - φ₁ xCurr - (fderiv ℝ φ₁ xCurr) (seg t - xCurr) +
          ⟪seg t, v⟫_ℝ := by
      simp only [qfpXSubObj_def, bregmanDivergence_def, v, inner_add_right, inner_smul_right]
      ring
    have hf := problem1Obj_ray_le ht.1
    rw [hobj]
    dsimp only [C]
    linarith
  have hunbdd : ∀ K : ℝ, ∃ x ∈ posOrthant 5,
      qfpXSubObj problem1Obj φ₁ γ α₁k α₂k xCurr yCurr xPrev xPrev2 x < K := fun K ↦ by
    let B : ℝ := max 2 (|K| + Mφ + C + 2)
    let t : ℝ := 1 / B
    have ht_pos : 0 < t := one_div_pos.2 (by positivity)
    have ht_lt : t < 1 :=
      div_lt_one (by positivity) |>.2 (lt_of_lt_of_le (by norm_num) (le_max_left 2 _))
    refine ⟨seg t, hseg_pos t ⟨ht_pos.le, ht_lt.le⟩, ?_⟩
    have hb := hbound t ⟨ht_pos, ht_lt⟩
    have hB : |K| + Mφ + C + 2 ≤ B := le_max_right _ _
    have ht_inv : -(1 / t) = -B := by simp [t]
    linarith [neg_abs_le K]
  simp only [isQfpXSubproblemSol_iff]
  exact ⟨fun ⟨xNext, _, hxNext⟩ ↦ by
      obtain ⟨x, hx, hlt⟩ := hunbdd _
      exact absurd (hxNext x hx) (not_le_of_gt hlt),
    fun ⟨xNext, _, hxNext⟩ ↦ by
      obtain ⟨x, _, hlt⟩ := hunbdd _
      exact absurd (hxNext x (mem_univ x)) (not_le_of_gt hlt)⟩

/-- Explicit specialization of `not_exists_isQfpXSubproblemSol_literal_problem1` to the three
Section 4.3 Bregman generators `klBregmanGen 36`, `isBregmanGen 36`, and `euclidBregmanGen 36`. -/
theorem not_exists_isQfpXSubproblemSol_literal_problem1_generators
    (γ α₁k α₂k : ℝ) (xCurr yCurr xPrev xPrev2 : EuclideanSpace ℝ (Fin 5)) :
    (¬ ∃ xNext, IsQfpXSubproblemSol (posOrthant 5) problem1Obj (klBregmanGen 36) γ α₁k α₂k
        xCurr yCurr xPrev xPrev2 xNext) ∧
      (¬ ∃ xNext, IsQfpXSubproblemSol (posOrthant 5) problem1Obj (isBregmanGen 36) γ α₁k α₂k
        xCurr yCurr xPrev xPrev2 xNext) ∧
      (¬ ∃ xNext, IsQfpXSubproblemSol Set.univ problem1Obj (euclidBregmanGen 36) γ α₁k α₂k
        xCurr yCurr xPrev xPrev2 xNext) :=
  ⟨(not_exists_isQfpXSubproblemSol_literal_problem1
      (fun _ hx ↦
        (hasGradientAt_klBregmanGen 36 hx).differentiableAt.continuousAt.continuousWithinAt)
      γ α₁k α₂k xCurr yCurr xPrev xPrev2).1,
   (not_exists_isQfpXSubproblemSol_literal_problem1
      (fun _ hx ↦
        (hasGradientAt_isBregmanGen 36 hx).differentiableAt.continuousAt.continuousWithinAt)
      γ α₁k α₂k xCurr yCurr xPrev xPrev2).1,
   (not_exists_isQfpXSubproblemSol_literal_problem1
      (fun x _ ↦
        (hasGradientAt_euclidBregmanGen 36 x).differentiableAt.continuousAt.continuousWithinAt)
      γ α₁k α₂k xCurr yCurr xPrev xPrev2).2⟩

/-- Even restricting `x` to `qfpHalfspace problem1VecB 20` (without `qfpBox 5`) fails equivalence
with `min_{x ∈ qfpBox 5} problem1Obj x` for `0 < γ < 1 / 25`, since `(0, ![1, 1, 1, 1, 1])` lies
strictly below every point `(x, x)` with `x ∈ qfpBox 5`. -/
theorem halfspaceQfpSplitObj_problem1_not_equiv {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1 / 25) :
    let y₀ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![1, 1, 1, 1, 1]
    (0 : EuclideanSpace ℝ (Fin 5)) ∈ qfpHalfspace problem1VecB 20 ∧
      y₀ ∈ qfpBox 5 ∧
      ∀ x ∈ qfpBox 5,
        problem1Obj 0 + (γ / 2) * ‖(0 : EuclideanSpace ℝ (Fin 5)) - y₀‖ ^ 2 < problem1Obj x := by
  intro y₀
  refine ⟨by rw [mem_qfpHalfspace_iff, inner_zero_right]; norm_num,
    mem_qfpBox_iff.2 fun i ↦ by fin_cases i <;> norm_num [y₀], fun x hx ↦ ?_⟩
  have hxb : ∀ i : Fin 5, 1 ≤ x i ∧ x i ≤ 3 := mem_qfpBox_iff.1 hx
  have hden : 0 < ⟪problem1VecB, x⟫_ℝ + 20 :=
    mem_qfpHalfspace_iff.1 (qfpBox_subset_problem1_halfspace hx)
  have hnum_eq : ⟪x, WithLp.toLp 2 (problem1Matrix *ᵥ x.ofLp)⟫_ℝ + ⟪problem1VecA, x⟫_ℝ + (-2) =
      (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + 2 * (x 1 + (3 / 2 : ℝ) * x 3) ^ 2 +
        (2 * x 0 + x 2 + x 4) ^ 2 + (1 / 2 : ℝ) * x 3 ^ 2 + x 2 ^ 2 + 3 * x 4 ^ 2 +
        2 * x 1 ^ 2 + (x 0 + 2 * x 1 - x 2 - 2 * x 3 + x 4 - 2) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_five, problem1Matrix_apply, problem1VecA_apply,
      mulVec, dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      RCLike.inner_apply, conj_trivial]
    ring
  have hfx_pos : 0 < problem1Obj x := by
    rw [problem1Obj_def, quadFracObj_def]
    refine div_pos ?_ hden
    rw [hnum_eq]
    have h4 : 4 ≤ 2 * x 0 + x 2 + x 4 := by linarith [(hxb 0).1, (hxb 2).1, (hxb 4).1]
    have hlin : -7 ≤ x 0 + 2 * x 1 - x 2 - 2 * x 3 + x 4 - 2 := by
      linarith [(hxb 0).1, (hxb 1).1, (hxb 2).2, (hxb 3).2, (hxb 4).1]
    nlinarith [sq_nonneg (x 0 - x 1), sq_nonneg (x 1 - x 2),
      sq_nonneg (x 1 + (3 / 2 : ℝ) * x 3), sq_nonneg (2 * x 0 + x 2 + x 4),
      (hxb 1).1, (hxb 2).1, (hxb 3).1, (hxb 4).1]
  have h0_val : problem1Obj 0 + (γ / 2) * ‖(0 : EuclideanSpace ℝ (Fin 5)) - y₀‖ ^ 2 =
      -(1 / 10 : ℝ) + (5 / 2 : ℝ) * γ := by
    have hnorm0 : ‖(0 : EuclideanSpace ℝ (Fin 5)) - y₀‖ ^ 2 = 5 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [y₀, Fin.sum_univ_five]
      norm_num
    rw [problem1Obj_def, quadFracObj_zero, hnorm0]
    ring
  linarith

end Papers.arxiv_2306_07614
