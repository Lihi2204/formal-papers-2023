module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Huang, Ziyang Meng, Jian Sun, Wei Ren,
   "A Unified Distributed Method for Constrained Networked Optimization via Saddle-Point
   Dynamics", arXiv:2307.07318, https://arxiv.org/abs/2307.07318. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_07318.LagrangianDuality
public import Papers.arxiv_2307_07318.SaddleDynamics

/-!
# Finite-T Ergodic Counterexamples and Numerical Simulation Examples

Counterexamples on `[-10, 10]^2` disproving the finite-$T$ absolute-value ergodic claims in
Theorems 1–2 (Eqs. (12)–(13), lines 432, 442, 748, 788 of `arXiv:2307.07318`),
together with exact analytical verification of the Section V numerical simulation problems.

## Main declarations

- **Erratum 1 counterexamples (`Papers.arxiv_2307_07318`)**: `erratum1_bilinear_box_assumptions`,
  `erratum1_eg_ergodic_abs_counterexample`, `erratum1_ogda_ergodic_abs_counterexample`.
- **Erratum 2 counterexamples (`Papers.arxiv_2307_07318`)**: `erratumDisk`,
  `erratumDisk_def`, `erratumDisk_zero`, `erratumDisk_one`, `erratumLinObj`, `erratumLinObj_def`,
  `erratumLinObj_apply`, `erratumResourceMat`, `erratumResourceMat_def`, `erratumResourceMat_zero`,
  `erratumResourceMat_one`, `isOptimalConsensusSol_erratumDisk_zero`,
  `erratum2_consensus_no_saddle_without_slater`, `isResourceAllocSol_erratumDisk_zero`,
  `erratum2_resource_no_saddle_without_slater`.

## Source correspondence

Anchored to `Saddle_point_TAC_7r.tex` (`arXiv:2307.07318`): Section III.C (Eqs. (12)–(13),
lines 432, 442, 748, 788) and Section V (lines 573–630).
-/

@[expose] public section
noncomputable section

open Filter Set Topology Optimization
open scoped InnerProductSpace Gradient Matrix

namespace Papers.arxiv_2307_07318

/-! ### Erratum 1 Counterexamples (Eqs. (12)–(13)) -/

section Erratum1Counterexamples

private lemma boxIcc_nonempty :
    ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-10 : ℝ) 10}).Nonempty := ⟨0, by simp⟩
private lemma boxIcc_isClosed :
    IsClosed {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-10 : ℝ) 10} :=
  isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)
private lemma boxIcc_convex :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-10 : ℝ) 10} :=
  (convex_Icc (-10 : ℝ) 10).linear_preimage
    (EuclideanSpace.proj (0 : Fin 1) : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))).toLinearMap

private lemma hilbertProjection_boxIcc
    (hne : ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-10 : ℝ) 10}).Nonempty)
    (hcomp : IsComplete {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-10 : ℝ) 10})
    (hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-10 : ℝ) 10})
    (u : EuclideanSpace ℝ (Fin 1)) :
    GameTheory.hilbertProjection {x | x 0 ∈ Set.Icc (-10 : ℝ) 10} hne hcomp hconv u 0 =
      max (-10) (min 10 (u 0)) := by
  let p : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![max (-10) (min 10 (u 0))]
  have hp_eq : p = GameTheory.hilbertProjection {x | x 0 ∈ Set.Icc (-10 : ℝ) 10}
      hne hcomp hconv u := by
    rw [GameTheory.eq_hilbertProjection_iff]; refine ⟨by simp [p, max_le], fun y hy ↦ ?_⟩
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hy
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_one, Fin.isValue, PiLp.sub_apply]
    change (y 0 - max (-10) (min 10 (u 0))) * (u 0 - max (-10) (min 10 (u 0))) ≤ 0
    rcases le_total (u 0) (-10) with hua | hau
    · rw [max_eq_left (min_le_of_right_le hua)]
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1) (sub_nonpos.mpr hua)
    · rcases le_total (u 0) 10 with hub | hbu
      · rw [min_eq_right hub, max_eq_right hau, sub_self, mul_zero]
      · rw [min_eq_left hbu, max_eq_right (by norm_num : (-10 : ℝ) ≤ 10)]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (sub_nonneg.mpr hbu)
  simpa [p] using congrFun (congrArg WithLp.ofLp hp_eq.symm) 0
private lemma hasGradientAt_fin1_mul_fst (x y : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun x' : EuclideanSpace ℝ (Fin 1) ↦ x' 0 * y 0) y x := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  have heq : (fun x' : EuclideanSpace ℝ (Fin 1) ↦ x' 0 * y 0) = fun x' ↦ innerSL ℝ y x' := by
    ext x'; rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [heq]; exact (innerSL ℝ y).hasFDerivAt
private lemma hasGradientAt_fin1_mul_snd (x y : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y' : EuclideanSpace ℝ (Fin 1) ↦ x 0 * y' 0) x y := by
  rw [Optimization.hasGradientAt_iff_hasFDerivAt_innerSL]
  have heq : (fun y' : EuclideanSpace ℝ (Fin 1) ↦ x 0 * y' 0) = fun y' ↦ innerSL ℝ x y' := by
    ext y'; rw [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  rw [heq]; exact (innerSL ℝ x).hasFDerivAt
private lemma grad_fin1_mul_fst (x y : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun x' : EuclideanSpace ℝ (Fin 1) ↦ x' 0 * y 0) x = y :=
  (hasGradientAt_fin1_mul_fst x y).gradient
private lemma grad_fin1_mul_snd (x y : EuclideanSpace ℝ (Fin 1)) :
    ∇ (fun y' : EuclideanSpace ℝ (Fin 1) ↦ x 0 * y' 0) y = x :=
  (hasGradientAt_fin1_mul_snd x y).gradient

/-- Verification of every standing and local hypothesis of Theorems 1 and 2 on
`X = Y = [-10, 10] ⊂ EuclideanSpace ℝ (Fin 1)` with `f(x, y) = x 0 * y 0`. -/
theorem erratum1_bilinear_box_assumptions :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-10 : ℝ) 10}
    let Y : Set (EuclideanSpace ℝ (Fin 1)) := {y | y 0 ∈ Set.Icc (-10 : ℝ) 10}
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x y ↦ x 0 * y 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-5]
    let y₀ : EuclideanSpace ℝ (Fin 1) := 0
    X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ Y.Nonempty ∧ IsClosed Y ∧ Convex ℝ Y ∧
    (∀ y ∈ Y, ConvexOn ℝ X (fun x ↦ f x y)) ∧ (∀ x ∈ X, ConcaveOn ℝ Y (fun y ↦ f x y)) ∧
    (∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun x' ↦ f x' y) x) ∧
    (∀ x ∈ X, ∀ y ∈ Y, DifferentiableAt ℝ (fun y' ↦ f x y') y) ∧
    (∀ x₁ x₂ y, ‖∇ (fun x' ↦ f x' y) x₁ - ∇ (fun x' ↦ f x' y) x₂‖ ≤ 0 * ‖x₁ - x₂‖) ∧
    (∀ x y₁ y₂, ‖∇ (fun x' ↦ f x' y₁) x - ∇ (fun x' ↦ f x' y₂) x‖ ≤ 1 * ‖y₁ - y₂‖) ∧
    (∀ x₁ x₂ y, ‖∇ (fun y' ↦ f x₁ y') y - ∇ (fun y' ↦ f x₂ y') y‖ ≤ 1 * ‖x₁ - x₂‖) ∧
    (∀ x y₁ y₂, ‖∇ (fun y' ↦ f x y') y₁ - ∇ (fun y' ↦ f x y') y₂‖ ≤ 0 * ‖y₁ - y₂‖) ∧
    saddleBlockLipConst 0 1 1 0 = 2 ∧
    x₀ ∈ X ∧ y₀ ∈ Y ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ X ∧ (0 : EuclideanSpace ℝ (Fin 1)) ∈ Y ∧
    f 0 0 = 0 ∧
    (∀ xStar ∈ X, ∀ yStar ∈ Y, IsSaddlePointOn X Y f xStar yStar ↔ xStar = 0 ∧ yStar = 0) := by
  refine ⟨boxIcc_nonempty, boxIcc_isClosed, boxIcc_convex, boxIcc_nonempty, boxIcc_isClosed,
    boxIcc_convex,
    fun y _ ↦ ⟨boxIcc_convex, fun x₁ _ x₂ _ a b _ _ _ ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith⟩,
    fun x _ ↦ ⟨boxIcc_convex, fun y₁ _ y₂ _ a b _ _ _ ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; nlinarith⟩,
    fun x _ y _ ↦ (hasGradientAt_fin1_mul_fst x y).differentiableAt,
    fun x _ y _ ↦ (hasGradientAt_fin1_mul_snd x y).differentiableAt,
    fun x₁ x₂ y ↦ by rw [grad_fin1_mul_fst, grad_fin1_mul_fst, sub_self, norm_zero, zero_mul],
    fun x y₁ y₂ ↦ by rw [grad_fin1_mul_fst, grad_fin1_mul_fst, one_mul],
    fun x₁ x₂ y ↦ by rw [grad_fin1_mul_snd, grad_fin1_mul_snd, one_mul],
    fun x y₁ y₂ ↦ by rw [grad_fin1_mul_snd, grad_fin1_mul_snd, sub_self, norm_zero, zero_mul],
    by rw [saddleBlockLipConst_def]; norm_num, by simp [Set.mem_Icc]; norm_num,
    by simp [Set.mem_Icc], by simp [Set.mem_Icc], by simp [Set.mem_Icc], by simp, ?_⟩
  intro xStar _ yStar _; constructor
  · intro hs
    have hp : WithLp.toLp 2 ![1] ∈ ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-10 : ℝ) 10}) :=
      by simp [Set.mem_Icc]; norm_num
    have hn : WithLp.toLp 2 ![-1] ∈
        ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-10 : ℝ) 10}) := by
      simp [Set.mem_Icc]; norm_num
    have h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈
        ({x : EuclideanSpace ℝ (Fin 1) | x 0 ∈ Set.Icc (-10 : ℝ) 10}) := by simp [Set.mem_Icc]
    have h1 := hs 0 h0 (WithLp.toLp 2 ![1]) hp; have h2 := hs 0 h0 (WithLp.toLp 2 ![-1]) hn
    have h3 := hs (WithLp.toLp 2 ![1]) hp 0 h0; have h4 := hs (WithLp.toLp 2 ![-1]) hn 0 h0
    simp only [PiLp.zero_apply, zero_mul, mul_zero, Matrix.cons_val_zero] at h1 h2 h3 h4
    have hx0 : xStar 0 = 0 := by linarith
    have hy0 : yStar 0 = 0 := by linarith
    exact ⟨by ext i; fin_cases i; exact hx0, by ext i; fin_cases i; exact hy0⟩
  · rintro ⟨rfl, rfl⟩ x _ y _; simp

/-- **Erratum 1 counterexample for EG (Eq. (13), lines 442 and 788 of `arXiv:2307.07318v1`)**:
for `α = 3 / 8` and `T = 3`, `|f (xHat 3) (yHat 3) - f 0 0| = 1501560825 / 134217728 > 100 / 9`. -/
theorem erratum1_eg_ergodic_abs_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-10 : ℝ) 10}
    let hne : X.Nonempty := ⟨0, by norm_num, by norm_num⟩
    let hcomp : IsComplete X :=
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).isComplete
    let hconv : Convex ℝ X := (convex_Icc (-10 : ℝ) 10).linear_preimage
      (EuclideanSpace.proj (0 : Fin 1) : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))).toLinearMap
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x y ↦ x 0 * y 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-5]
    let y₀ : EuclideanSpace ℝ (Fin 1) := 0
    let α : ℝ := 3 / 8
    let xHat : ℕ → EuclideanSpace ℝ (Fin 1) :=
      ergodicAvg (primalDualEgMidX X hne hcomp hconv X hne hcomp hconv f α x₀ y₀)
    let yHat : ℕ → EuclideanSpace ℝ (Fin 1) :=
      ergodicAvg (primalDualEgMidY X hne hcomp hconv X hne hcomp hconv f α x₀ y₀)
    (0 < α ∧ α < 1 / 2) ∧ x₀ ∈ X ∧ y₀ ∈ X ∧ IsSaddlePointOn X X f 0 0 ∧
      (2 * α * (3 : ℝ))⁻¹ * (‖x₀ - 0‖ ^ 2 + ‖y₀ - 0‖ ^ 2) < |f (xHat 3) (yHat 3) - f 0 0| := by
  intro X hne hcomp hconv f x₀ y₀ α xHat yHat
  refine ⟨⟨by norm_num, by norm_num⟩, by simp [X, x₀, Set.mem_Icc]; norm_num,
    by simp [X, y₀, Set.mem_Icc], fun _ _ _ _ ↦ by simp [f], ?_⟩
  let xp := primalDualEgX X hne hcomp hconv X hne hcomp hconv f α x₀ y₀
  let yp := primalDualEgY X hne hcomp hconv X hne hcomp hconv f α x₀ y₀
  let xm := primalDualEgMidX X hne hcomp hconv X hne hcomp hconv f α x₀ y₀
  let ym := primalDualEgMidY X hne hcomp hconv X hne hcomp hconv f α x₀ y₀
  have hxm k : xm k 0 = max (-10) (min 10 (xp k 0 - α * yp k 0)) := by
    dsimp only [xm, f]; rw [primalDualEgMidX_def, hilbertProjection_boxIcc]
    simp only [grad_fin1_mul_fst, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; rfl
  have hym k : ym k 0 = max (-10) (min 10 (yp k 0 + α * xp k 0)) := by
    dsimp only [ym, f]; rw [primalDualEgMidY_def, hilbertProjection_boxIcc]
    simp only [grad_fin1_mul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rfl
  have hxs k : xp (k + 1) 0 = max (-10) (min 10 (xp k 0 - α * ym k 0)) := by
    dsimp only [xp, f]; rw [primalDualEgX_succ, hilbertProjection_boxIcc]
    simp only [grad_fin1_mul_fst, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; rfl
  have hys k : yp (k + 1) 0 = max (-10) (min 10 (yp k 0 + α * xm k 0)) := by
    dsimp only [yp, f]; rw [primalDualEgY_succ, hilbertProjection_boxIcc]
    simp only [grad_fin1_mul_snd, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; rfl
  dsimp only [xHat, yHat, f]; rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [ergodicAvg_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, sub_zero, Fin.sum_univ_one, Fin.isValue]
  change (2 * α * (3 : ℝ))⁻¹ * (‖x₀ 0‖ ^ 2 + ‖y₀ 0‖ ^ 2) <
    |((3 : ℝ)⁻¹ * (xm 0 0 + xm 1 0 + xm 2 0)) * ((3 : ℝ)⁻¹ * (ym 0 0 + ym 1 0 + ym 2 0)) - 0 * 0|
  rw [hxm 2, hym 2, hxs 1, hys 1, hxm 1, hym 1, hxs 0, hys 0, hxm 0, hym 0]
  have hx0 : xp 0 0 = -5 := rfl; have hy0 : yp 0 0 = 0 := rfl
  rw [hx0, hy0]; dsimp only [α, x₀, y₀]; norm_num

/-- **Erratum 1 counterexample for OGDA (Eq. (12), lines 432, 748 of `arXiv:2307.07318v1`)**:
for `α = 17 / 80` and `T = 6`,
`|f (xHat 6) (yHat 6) - f 0 0| = 4876075276271354767 / 483183820800000000 > 500 / 51`. -/
theorem erratum1_ogda_ergodic_abs_counterexample :
    let X : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (-10 : ℝ) 10}
    let hne : X.Nonempty := ⟨0, by norm_num, by norm_num⟩
    let hcomp : IsComplete X :=
      (isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0)).isComplete
    let hconv : Convex ℝ X := (convex_Icc (-10 : ℝ) 10).linear_preimage
      (EuclideanSpace.proj (0 : Fin 1) : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))).toLinearMap
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ := fun x y ↦ x 0 * y 0
    let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-5]
    let y₀ : EuclideanSpace ℝ (Fin 1) := 0
    let α : ℝ := 17 / 80
    let xSeq := primalDualOgdaX X hne hcomp hconv X hne hcomp hconv f α x₀ x₀ y₀ y₀
    let ySeq := primalDualOgdaY X hne hcomp hconv X hne hcomp hconv f α x₀ x₀ y₀ y₀
    let xHat : ℕ → EuclideanSpace ℝ (Fin 1) := ergodicAvg (fun k ↦ xSeq (k + 1))
    let yHat : ℕ → EuclideanSpace ℝ (Fin 1) := ergodicAvg (fun k ↦ ySeq (k + 1))
    (0 < α ∧ α < 1 / 4) ∧ x₀ ∈ X ∧ y₀ ∈ X ∧ IsSaddlePointOn X X f 0 0 ∧
      (2 * α * (6 : ℝ))⁻¹ * (‖x₀ - 0‖ ^ 2 + ‖y₀ - 0‖ ^ 2) < |f (xHat 6) (yHat 6) - f 0 0| := by
  intro X hne hcomp hconv f x₀ y₀ α xs ys xHat yHat
  refine ⟨⟨by norm_num, by norm_num⟩, by simp [X, x₀, Set.mem_Icc]; norm_num,
    by simp [X, y₀, Set.mem_Icc], fun _ _ _ _ ↦ by simp [f], ?_⟩
  have hx1 : xs 1 0 = max (-10) (min 10 (xs 0 0 - α * ys 0 0 - α * (ys 0 0 - y₀ 0))) := by
    dsimp only [xs, f]; rw [primalDualOgdaX_one, hilbertProjection_boxIcc]
    simp only [grad_fin1_mul_fst, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; rfl
  have hy1 : ys 1 0 = max (-10) (min 10 (ys 0 0 + α * xs 0 0 + α * (xs 0 0 - x₀ 0))) := by
    dsimp only [ys, f]; rw [primalDualOgdaY_one, hilbertProjection_boxIcc]
    simp only [grad_fin1_mul_snd, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; rfl
  have hxs k : xs (k + 2) 0 =
      max (-10) (min 10 (xs (k + 1) 0 - α * ys (k + 1) 0 - α * (ys (k + 1) 0 - ys k 0))) := by
    dsimp only [xs, f]; rw [primalDualOgdaX_succ_succ, hilbertProjection_boxIcc]
    simp only [grad_fin1_mul_fst, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; rfl
  have hys k : ys (k + 2) 0 =
      max (-10) (min 10 (ys (k + 1) 0 + α * xs (k + 1) 0 + α * (xs (k + 1) 0 - xs k 0))) := by
    dsimp only [ys, f]; rw [primalDualOgdaY_succ_succ, hilbertProjection_boxIcc]
    simp only [grad_fin1_mul_snd, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; rfl
  dsimp only [xHat, yHat, f]; rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  simp only [ergodicAvg_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, sub_zero, Fin.sum_univ_one, Fin.isValue]
  change (2 * α * (6 : ℝ))⁻¹ * (‖x₀ 0‖ ^ 2 + ‖y₀ 0‖ ^ 2) <
    |((6 : ℝ)⁻¹ * (xs 1 0 + xs 2 0 + xs 3 0 + xs 4 0 + xs 5 0 + xs 6 0)) *
      ((6 : ℝ)⁻¹ * (ys 1 0 + ys 2 0 + ys 3 0 + ys 4 0 + ys 5 0 + ys 6 0)) - 0 * 0|
  rw [hxs 4, hys 4, hxs 3, hys 3, hxs 2, hys 2, hxs 1, hys 1, hxs 0, hys 0, hx1, hy1]
  have hx0 : xs 0 0 = -5 := rfl; have hy0 : ys 0 0 = 0 := rfl
  rw [hx0, hy0]; dsimp only [α, x₀, y₀]; norm_num

end Erratum1Counterexamples

/-! ### 5. Constraint-Qualification Sharpness Counterexamples on Tangent Closed Disks -/

section ErratumCounterexamples
/-- Tangent closed unit disks in `EuclideanSpace ℝ (Fin 2)` centered at `(1, 0)` and `(-1, 0)`. -/
def erratumDisk (i : Fin 2) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall (WithLp.toLp 2 ![if i = 0 then (1 : ℝ) else -1, 0]) 1
theorem erratumDisk_def (i : Fin 2) :
    erratumDisk i = Metric.closedBall (WithLp.toLp 2 ![if i = 0 then (1 : ℝ) else -1, 0]) 1 := rfl
@[simp, grind =] theorem erratumDisk_zero :
    erratumDisk 0 = Metric.closedBall (WithLp.toLp 2 ![(1 : ℝ), 0]) 1 := rfl
@[simp, grind =] theorem erratumDisk_one :
    erratumDisk 1 = Metric.closedBall (WithLp.toLp 2 ![(-1 : ℝ), 0]) 1 := rfl
/-- Smooth linear local objective `erratumLinObj i u = u 1` on `EuclideanSpace ℝ (Fin 2)`. -/
def erratumLinObj (_i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) : ℝ := u 1
theorem erratumLinObj_def (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    erratumLinObj i u = u 1 := rfl
@[simp, grind =] theorem erratumLinObj_apply (i : Fin 2) (u : EuclideanSpace ℝ (Fin 2)) :
    erratumLinObj i u = u 1 := rfl
/-- Coupling matrices `W 0 = 1`, `W 1 = -1` for the two-agent resource allocation counterexample. -/
def erratumResourceMat (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℝ := if i = 0 then 1 else -1
theorem erratumResourceMat_def (i : Fin 2) :
    erratumResourceMat i = if i = 0 then 1 else -1 := rfl
@[simp, grind =] theorem erratumResourceMat_zero : erratumResourceMat 0 = 1 := rfl
@[simp, grind =] theorem erratumResourceMat_one : erratumResourceMat 1 = -1 := rfl
private lemma connected_top_fin_two : (⊤ : SimpleGraph (Fin 2)).Connected :=
  ⟨SimpleGraph.preconnected_top⟩
private lemma eq_zero_of_mem_erratumDisk_both {u : EuclideanSpace ℝ (Fin 2)}
    (hu0 : u ∈ erratumDisk 0) (hu1 : u ∈ erratumDisk 1) : u = 0 := by
  rw [erratumDisk_zero, Metric.mem_closedBall, dist_eq_norm] at hu0
  rw [erratumDisk_one, Metric.mem_closedBall, dist_eq_norm] at hu1
  have hsq0 := pow_le_pow_left₀ (norm_nonneg _) hu0 2
  have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hu1 2
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq0 hsq1
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Real.norm_eq_abs, sq_abs, sub_zero, sub_neg_eq_add] at hsq0 hsq1
  ext k; revert k; rw [Fin.forall_fin_two]; change u 0 = 0 ∧ u 1 = 0
  exact ⟨by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)],
    by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]⟩
private def erratumStereoProfile (s : ℝ) : ConsensusSpace 2 2 :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    WithLp.toLp 2 ![if i = 0 then 2 * s ^ 2 / (1 + s ^ 2) else -2 * s ^ 2 / (1 + s ^ 2),
      -2 * s / (1 + s ^ 2)]
private lemma erratumStereoProfile_mem (s : ℝ) :
    erratumStereoProfile s ∈ piSetLp _ erratumDisk := by
  have hden : (0 : ℝ) < 1 + s ^ 2 := by positivity
  rw [mem_piSetLp_iff]; intro i; rw [erratumDisk_def, Metric.mem_closedBall, dist_eq_norm]
  have hsq : ‖erratumStereoProfile s i -
      WithLp.toLp 2 ![if i = 0 then (1 : ℝ) else -1, 0]‖ ^ 2 = 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    by_cases hi : i = 0 <;>
      simp only [erratumStereoProfile, PiLp.sub_apply, hi, ↓reduceIte, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs, sub_zero] <;>
      field_simp [hden.ne'] <;> ring
  nlinarith [norm_nonneg
    (erratumStereoProfile s i - WithLp.toLp 2 ![if i = 0 then (1 : ℝ) else -1, 0])]
private lemma zero_mem_piSetLp_erratumDisk : (0 : ConsensusSpace 2 2) ∈ piSetLp _ erratumDisk := by
  convert erratumStereoProfile_mem 0 using 1; ext i k; revert i; rw [Fin.forall_fin_two]
  constructor <;> (revert k; rw [Fin.forall_fin_two]; simp [erratumStereoProfile])
private lemma eq_zero_of_consensus_erratumDisk {x : ConsensusSpace 2 2}
    (hx : x ∈ piSetLp _ erratumDisk) (hc : x 0 = x 1) : x = 0 := by
  rw [mem_piSetLp_iff] at hx; have hx0 := eq_zero_of_mem_erratumDisk_both (hx 0) (hc ▸ hx 1)
  ext i k; revert i; rw [Fin.forall_fin_two]; exact ⟨by simp [hx0], by simp [← hc, hx0]⟩
private lemma eq_zero_of_resource_feas_erratumDisk {y : ResourceSpace fun _ : Fin 2 ↦ 2}
    (hy : y ∈ piSetLp _ erratumDisk) (heq : ∑ i : Fin 2,
      Matrix.toEuclideanLin (erratumResourceMat i) (y i) = ∑ i : Fin 2, (0 : ConsensusSpace 2 2) i)
    : y = 0 := by
  simp only [Fin.sum_univ_two, erratumResourceMat_zero, erratumResourceMat_one, Matrix.toLpLin_one,
    LinearMap.id_apply, map_neg, PiLp.zero_apply, add_zero] at heq
  exact eq_zero_of_consensus_erratumDisk hy (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using heq))
/-- `0` is an optimal solution of the constrained consensus problem on `erratumDisk`. -/
theorem isOptimalConsensusSol_erratumDisk_zero :
    IsOptimalConsensusSol (⊤ : SimpleGraph (Fin 2)) erratumDisk erratumLinObj 0 :=
  ⟨zero_mem_piSetLp_erratumDisk, map_zero _, fun x hx hx0 ↦ by
    rw [eq_zero_of_consensus_erratumDisk hx
      ((kronIdMap_lapMatrix_eq_zero_iff connected_top_fin_two).mp hx0 0 1)]⟩
/-- Without a Slater qualification, the two-agent consensus problem on `⊤ : SimpleGraph (Fin 2)`
with tangent closed disks `erratumDisk` and `0`-smooth linear objectives `erratumLinObj` satisfies
all standing assumptions and admits optimal primal solution `0`, yet `consensusAugLag` admits no
saddle point on `piSetLp _ erratumDisk × Set.univ`. -/
theorem erratum2_consensus_no_saddle_without_slater :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      (∀ i, IsClosed (erratumDisk i) ∧ Convex ℝ (erratumDisk i)) ∧
      (∀ i, ConvexOn ℝ (erratumDisk i) (erratumLinObj i) ∧ Differentiable ℝ (erratumLinObj i) ∧
        LipschitzWith 0 (gradient (erratumLinObj i))) ∧
      IsOptimalConsensusSol (⊤ : SimpleGraph (Fin 2)) erratumDisk erratumLinObj 0 ∧
      ¬ ∃ xStar ∈ piSetLp _ erratumDisk, ∃ vStar, IsSaddlePointOn (piSetLp _ erratumDisk) Set.univ
          (consensusAugLag (⊤ : SimpleGraph (Fin 2)) erratumLinObj) xStar vStar := by
  let p1 := PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 2 ↦ ℝ) 1
  have hlin_clm : ∀ i : Fin 2, erratumLinObj i = p1 := fun _ ↦ rfl
  have hgrad_const : ∀ i : Fin 2, ∀ u : EuclideanSpace ℝ (Fin 2),
      gradient (erratumLinObj i) u = WithLp.toLp 2 ![0, 1] := fun i u ↦ by
    refine HasGradientAt.gradient (Optimization.hasGradientAt_iff_hasFDerivAt_innerSL.mpr ?_)
    rw [hlin_clm i]
    exact p1.hasFDerivAt.congr_fderiv (by ext du; simp [p1, PiLp.inner_apply, Fin.sum_univ_two])
  refine ⟨connected_top_fin_two, fun _ ↦ ⟨Metric.isClosed_closedBall, convex_closedBall _ _⟩,
    fun i ↦ ⟨by rw [hlin_clm i]; exact p1.toLinearMap.convexOn (convex_closedBall _ _),
      by rw [hlin_clm i]; exact p1.differentiable, fun _ _ ↦ by simp [edist_dist, hgrad_const]⟩,
    isOptimalConsensusSol_erratumDisk_zero, fun ⟨xStar, hxStar, vStar, hsaddle⟩ ↦ ?_⟩
  obtain ⟨hopt, hval, -⟩ := isOptimalConsensusSol_of_isSaddlePointOn_consensusAugLag hxStar hsaddle
  have hxStar_zero := eq_zero_of_consensus_erratumDisk hxStar
    (hopt.consensus_eq connected_top_fin_two 0 1)
  have hval0 : consensusAugLag (⊤ : SimpleGraph (Fin 2)) erratumLinObj xStar vStar = 0 := by
    rw [hval, hxStar_zero]; simp
  set cv : ℝ := vStar 0 0 - vStar 1 0; set s : ℝ := 1 / (4 * |cv| + 4); have hs_pos : 0 < s := by
    positivity
  have hs_le : s ≤ 1 / 4 := div_le_div_of_nonneg_left zero_le_one (by norm_num) (by
    linarith [abs_nonneg cv])
  have hden_pos : (0 : ℝ) < 1 + s ^ 2 := by positivity
  have hle := hsaddle (erratumStereoProfile s) (erratumStereoProfile_mem s) vStar (Set.mem_univ _)
  rw [hval0] at hle
  have hlap0 : Matrix.kronIdMap ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ)
      (erratumStereoProfile s) 0 = WithLp.toLp 2 ![4 * s ^ 2 / (1 + s ^ 2), 0] := by
    rw [kronIdMap_lapMatrix_apply, (by decide : (⊤ : SimpleGraph (Fin 2)).neighborFinset 0 = {1}),
      Finset.sum_singleton]
    ext k; revert k; rw [Fin.forall_fin_two]; constructor <;> simp [erratumStereoProfile]; ring
  have hlap1 : Matrix.kronIdMap ((⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ)
      (erratumStereoProfile s) 1 = WithLp.toLp 2 ![-4 * s ^ 2 / (1 + s ^ 2), 0] := by
    rw [kronIdMap_lapMatrix_apply, (by decide : (⊤ : SimpleGraph (Fin 2)).neighborFinset 1 = {0}),
      Finset.sum_singleton]
    ext k; revert k; rw [Fin.forall_fin_two]; constructor <;> simp [erratumStereoProfile]; ring
  have heval : consensusAugLag (⊤ : SimpleGraph (Fin 2)) erratumLinObj (erratumStereoProfile s)
      vStar = -4 * s / (1 + s ^ 2) + 4 * cv * s ^ 2 / (1 + s ^ 2) + 8 * s ^ 4 / (1 + s ^ 2) ^ 2 :=
    by rw [consensusAugLag_def, consensusObj_apply, PiLp.inner_apply, PiLp.inner_apply,
         Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hlap0, hlap1]
       simp only [erratumLinObj_apply, erratumStereoProfile, PiLp.inner_apply, Fin.sum_univ_two,
         ↓reduceIte, one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
         Matrix.cons_val_fin_one, RCLike.inner_apply, RCLike.conj_to_real, cv]
       field_simp [hden_pos.ne']; ring
  rw [heval] at hle; have hclear := mul_nonneg (sq_nonneg (1 + s ^ 2)) hle
  have hpoly : (1 + s ^ 2) ^ 2 * (-4 * s / (1 + s ^ 2) + 4 * cv * s ^ 2 / (1 + s ^ 2) +
      8 * s ^ 4 / (1 + s ^ 2) ^ 2) = s * (-4 * (1 + s ^ 2) + 4 * cv * s * (1 + s ^ 2) +
        8 * s ^ 3) := by field_simp [hden_pos.ne']
  rw [hpoly] at hclear
  have hcv_s : cv * s ≤ 1 / 4 := (mul_le_mul_of_nonneg_right (le_abs_self cv) hs_pos.le).trans
    (by dsimp only [s]; rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith [abs_nonneg cv])
  have hterm_cv : 4 * cv * s * (1 + s ^ 2) ≤ 1 + s ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hcv_s hden_pos.le; linarith
  have hparen : -4 * (1 + s ^ 2) + 4 * cv * s * (1 + s ^ 2) + 8 * s ^ 3 < 0 := by
    linarith [sq_nonneg s, show 8 * s ^ 3 ≤ 1 / 8 by nlinarith]
  linarith [mul_neg_of_pos_of_neg hs_pos hparen]
/-- `0` is an optimal solution of the two-agent resource allocation problem on `erratumDisk`. -/
theorem isResourceAllocSol_erratumDisk_zero :
    IsResourceAllocSol erratumDisk erratumLinObj erratumResourceMat 0 0 :=
  ⟨zero_mem_piSetLp_erratumDisk, by simp, fun y hy hy_eq ↦ by
    rw [eq_zero_of_resource_feas_erratumDisk hy hy_eq]⟩
/-- Without a Slater qualification, the two-agent resource allocation problem on `⊤` with tangent
closed disks `erratumDisk`, `W 0 = 1`, `W 1 = -1`, `d = 0`, and `0`-smooth linear objectives
`erratumLinObj` satisfies all standing assumptions and admits optimal primal solution `0`, yet
`resourceModLag` admits no saddle point on the primal-dual feasible domain. -/
theorem erratum2_resource_no_saddle_without_slater :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧
      (∀ i, IsClosed (erratumDisk i) ∧ Convex ℝ (erratumDisk i)) ∧
      (∀ i, ConvexOn ℝ (erratumDisk i) (erratumLinObj i) ∧ Differentiable ℝ (erratumLinObj i) ∧
        LipschitzWith 0 (gradient (erratumLinObj i))) ∧
      IsResourceAllocSol erratumDisk erratumLinObj erratumResourceMat 0 0 ∧
      ¬ ∃ yzStar ∈ prodSetLp (piSetLp _ erratumDisk) Set.univ, ∃ lamStar,
        IsSaddlePointOn (prodSetLp (piSetLp _ erratumDisk) Set.univ) Set.univ
          (resourceModLag (⊤ : SimpleGraph (Fin 2)) erratumLinObj erratumResourceMat 0)
          yzStar lamStar := by
  obtain ⟨hconn, hdisk, hobj, -, -⟩ := erratum2_consensus_no_saddle_without_slater
  refine ⟨hconn, hdisk, hobj, isResourceAllocSol_erratumDisk_zero, ?_⟩
  rintro ⟨yzStar, hyz, lamStar, hs⟩
  obtain ⟨hlam_cons, -, hopt, hval⟩ :=
    isResourceAllocSol_of_isSaddlePointOn_resourceModLag connected_top_fin_two hyz hs
  have hyz_fst_zero := eq_zero_of_resource_feas_erratumDisk hopt.1 hopt.2.1
  have hval0 : resourceModLag (⊤ : SimpleGraph (Fin 2)) erratumLinObj erratumResourceMat 0
      yzStar lamStar = 0 := by rw [hval, hyz_fst_zero]; simp
  have hlam_ker := (kronIdMap_lapMatrix_eq_zero_iff connected_top_fin_two).mpr hlam_cons
  set c := lamStar 0 0; set s : ℝ := 1 / (|c| + 2); have hs_pos : 0 < s := by positivity
  have hden_pos : (0 : ℝ) < 1 + s ^ 2 := by positivity
  let yzTest := WithLp.toLp 2 (erratumStereoProfile s, (0 : ConsensusSpace 2 2))
  have hle := hs yzTest ⟨erratumStereoProfile_mem s, Set.mem_univ _⟩ lamStar (Set.mem_univ _)
  rw [hval0] at hle; have hlam10 : lamStar 1 = lamStar 0 := hlam_cons 1 0
  have heval : resourceModLag (⊤ : SimpleGraph (Fin 2)) erratumLinObj erratumResourceMat 0
      yzTest lamStar = -4 * s / (1 + s ^ 2) + 4 * c * s ^ 2 / (1 + s ^ 2) := by
    have hf : yzTest.fst = erratumStereoProfile s := rfl; have hs' : yzTest.snd = 0 := rfl
    rw [resourceModLag_def, hf, hs', map_zero, sub_zero, sub_zero, hlam_ker, inner_zero_right,
      mul_zero, sub_zero, resourceObj_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      hlam10]
    simp only [erratumLinObj_apply, blockDiagVec_apply, erratumResourceMat_zero,
      erratumResourceMat_one, Matrix.toLpLin_one, LinearMap.neg_apply, LinearMap.id_apply, map_neg,
      PiLp.inner_apply, Fin.sum_univ_two, erratumStereoProfile, PiLp.neg_apply, ↓reduceIte,
      one_ne_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      RCLike.inner_apply, RCLike.conj_to_real, c]; field_simp [hden_pos.ne']; ring
  rw [heval] at hle; have hclear := mul_nonneg hden_pos.le hle
  have hpoly : (1 + s ^ 2) * (-4 * s / (1 + s ^ 2) + 4 * c * s ^ 2 / (1 + s ^ 2)) =
      4 * s * (-1 + c * s) := by field_simp [hden_pos.ne']
  rw [hpoly] at hclear
  have hcs : c * s < 1 := (mul_le_mul_of_nonneg_right (le_abs_self c) hs_pos.le).trans_lt
    (by dsimp only [s]; rw [mul_one_div, div_lt_one (by positivity)]; linarith [abs_nonneg c])
  nlinarith
end ErratumCounterexamples

end Papers.arxiv_2307_07318
