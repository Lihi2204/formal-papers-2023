module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenzheng Guo, Jing Zhao, "Two-step
   inertial Bregman alternating structure-adapted proximal gradient descent algorithm for
   nonconvex and nonsmooth problems", arXiv:2306.04208 (v1), https://arxiv.org/abs/2306.04208.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_04208.LogisticRegression

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Counterexamples and Sharp Repairs for Source Discrepancies (`README.md#formalization-notes`)

This module formalizes genuine-carrier counterexamples and sharp mathematical repairs for the four
mathematical errata documented in `README.md#formalization-notes` for `arXiv:2306.04208v1`:

1. **Errata 1 (`\label{(3.12)}`, line 601, Remark 3.5)**: the literal backtracking stopping
   criterion evaluates `f(ŷ_k)` instead of `f(x̂_k)` on the right-hand side; on `ℝ¹ × ℝ¹` under
   `IsBregmanSplitting` (as well as on `f(x) = ‖x‖²` with `ϕ₁(x) = (1/2)‖x‖²`), the unique
   minimizer `x_{k+1}` of `scaledXSubproblemObj` violates literal `(3.12)` for every `δ > 0` and
   `t > 0` (`errata1_backtracking_rhs_typo_general`, `errata1_backtracking_rhs_typo`), whereas
   replacing `f(ŷ_k)` with `f(x̂_k)` holds whenever `Lf + δ ≤ t * θ₁`
   (`errata1_backtracking_repaired`).
2. **Errata 2 (`\label{th32}(i)`, line 1077)**: under all standing hypotheses of Theorem 3.2(i)
   (`IsBregmanSplitting`, `IsRegularCoupledSplitting`, `IsSubdiffKLFun`, and uniform `θ = 1, C = 2`
   `SatisfiesSubdiffKLOn` at every point), an explicit Algorithm 1 trajectory with constant
   inertial parameter `α_k = 1 / 2`, `β_k = 0` achieves `L(x_k, y_k) = 0` for all `k ≥ 1` while
   `(x_{k+1}, y_{k+1}) ≠ (x_k, y_k)` for every `k ∈ ℕ` (`errata2_th32i_nonstationary_iterates`).
3. **Errata 3 (Section 4(i), line 1160)**: for every `m ≥ 1`, `γ > 0`, and `θ > 0`, the
   Itakura–Saito potential is not globally `θ`-strongly convex on `posOrthant m`
   (`errata3_not_isExtendedStrongConvex_itakuraSaito`,
   `errata3_not_isExtendedStrongConvex_gamma_itakuraSaito`).
4. **Errata 4 (Section 4.2, line 1308)**: on a concrete 1-sample, 1-feature dataset with
   `b_0 = 1 ∈ {-1, 1}`, the penalized capped-`ℓ₁` logistic objective `(4.6)` is bounded above by
   `ln 2 + λ θ` along `(t, t)` as `t → +∞` and is therefore not coercive
   (`errata4_not_isCoercive_sparseLogistic`).

## Main declarations

- Errata 1: `errata1_backtracking_rhs_typo_general`, `errata1_backtracking_rhs_typo`,
  `errata1_backtracking_repaired`.
- Errata 2: `errata2F`, `errata2G`, `errata2H`, `errata2Q`, `errata2X`, `errata2Y`, `errata2XHat`,
  `errata2YHat`, `errata2_isBregmanSplitting`, `errata2_isRegularCoupledSplitting`,
  `errata2_satisfiesSubdiffKLOn_theta_one`, `errata2_isSubdiffKLFun`, `errata2_isTiBASAPTrace`,
  `errata2_th32i_nonstationary_iterates`.
- Errata 3: `errata3_not_isExtendedStrongConvex_itakuraSaito`,
  `errata3_not_isExtendedStrongConvex_gamma_itakuraSaito`.
- Errata 4: `errata4A`, `errata4B`, `errata4_not_isCoercive_sparseLogistic`.

## Source correspondence

- `ABPLM.tex`: line 601, line 1077
  (`\label{th32}(i)`), line 1160 (Section 4(i)), and line 1308 (Section 4.2).
-/

public section

namespace Papers.arxiv_2306_04208

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal

/-! ### Errata 1: Backtracking Stopping Criterion RHS Typo (`\label{(3.12)}`, line 601) -/

section Errata1

/-- **Errata 1 (parametric form, line 601)**: for every `c > 0`, `θ₁ > 0`,
`δ > 0`, and `t > 0`, on `ℝ¹ × ℝ¹` with `f = sqEuclideanPotential c`, `Q = 0`, `g = 0`,
`ϕ₁ = sqEuclideanPotential θ₁`, `xHat = single 0 1`, and `yHat = 0`, the unique global minimizer
`xNext = (1 - c / (t * θ₁)) • xHat` of `scaledXSubproblemObj` violates the literal line-601
inequality containing `f yHat` on the right-hand side. -/
theorem errata1_backtracking_rhs_typo_general {c θ₁ δ t : ℝ}
    (hc : 0 < c) (hθ₁ : 0 < θ₁) (hδ : 0 < δ) (ht : 0 < t) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := sqEuclideanPotential c
    let Q : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → EReal := fun _ ↦ 0
    let ϕ₁ : EuclideanSpace ℝ (Fin 1) → ℝ := sqEuclideanPotential θ₁
    let xHat : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let yHat : EuclideanSpace ℝ (Fin 1) := 0
    let xNext : EuclideanSpace ℝ (Fin 1) := (1 - c / (t * θ₁)) • xHat
    IsMinOn (scaledXSubproblemObj f Q ϕ₁ t xHat yHat) Set.univ xNext ∧
    (∀ x, IsMinOn (scaledXSubproblemObj f Q ϕ₁ t xHat yHat) Set.univ x → x = xNext) ∧
    ¬ ((Q (jointPair xNext yHat)).toReal + f xNext ≤
        (Q (jointPair xHat yHat)).toReal + f yHat - (δ / 2) * ‖xNext - xHat‖ ^ 2) := by
  intro f Q ϕ₁ xHat yHat xNext
  have htθ : 0 < t * θ₁ := mul_pos ht hθ₁
  have hxHat_sq : ‖xHat‖ ^ 2 = 1 := by simp [xHat, EuclideanSpace.norm_sq_eq]
  have hobj : ∀ x : EuclideanSpace ℝ (Fin 1),
      scaledXSubproblemObj f Q ϕ₁ t xHat yHat x =
        (((t * θ₁ / 2) * (x 0 - xNext 0) ^ 2 +
          (c * (1 - c / (2 * (t * θ₁)))) : ℝ) : EReal) := fun x ↦ by
    rw [scaledXSubproblemObj_def, zero_add]
    congr 1
    simp only [f, ϕ₁, xHat, xNext, gradient_sqEuclideanPotential,
      bregmanDivergence_sqEuclideanPotential, PiLp.inner_apply, EuclideanSpace.norm_sq_eq,
      Fin.sum_univ_one, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    field_simp [htθ.ne']; ring
  refine ⟨fun x _ ↦ ?_, fun x hx ↦ ?_, ?_⟩
  · change scaledXSubproblemObj f Q ϕ₁ t xHat yHat xNext ≤
      scaledXSubproblemObj f Q ϕ₁ t xHat yHat x
    rw [hobj xNext, hobj x, EReal.coe_le_coe_iff, sub_self, zero_pow two_ne_zero, mul_zero,
      zero_add]
    linarith [show 0 ≤ (t * θ₁ / 2) * (x 0 - xNext 0) ^ 2 by positivity]
  · have hm : scaledXSubproblemObj f Q ϕ₁ t xHat yHat x ≤
        scaledXSubproblemObj f Q ϕ₁ t xHat yHat xNext := hx (Set.mem_univ xNext)
    rw [hobj x, hobj xNext, EReal.coe_le_coe_iff, sub_self, zero_pow two_ne_zero, mul_zero,
      zero_add] at hm
    have h0 : (x 0 - xNext 0) ^ 2 ≤ 0 := by nlinarith [htθ]
    ext i; fin_cases i
    exact sub_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm h0 (sq_nonneg _)))
  · intro hle
    have hdiff_sq : ‖xNext - xHat‖ ^ 2 = (c / (t * θ₁)) ^ 2 := by
      have hsub : xNext - xHat = (-(c / (t * θ₁))) • xHat := by
        dsimp [xNext]; rw [sub_smul, one_smul, sub_sub_cancel_left, neg_smul]
      rw [hsub, norm_smul, mul_pow, hxHat_sq, mul_one, Real.norm_eq_abs, sq_abs, neg_sq]
    have hf_next : 0 ≤ f xNext := by dsimp [f]; rw [sqEuclideanPotential_def]; positivity
    have hf_yhat : f yHat = 0 := by dsimp [f, yHat]; simp [sqEuclideanPotential_def]
    simp only [Q, EReal.toReal_zero, zero_add, hf_yhat, zero_sub, hdiff_sq] at hle
    have hpos : 0 < (δ / 2) * (c / (t * θ₁)) ^ 2 := by positivity
    linarith

/-- **Errata 1 (standing-assumption instance, line 601)**: both under full
`IsBregmanSplitting` (`f = sqEuclideanPotential (1 / 2)`, `ϕ₁ = sqEuclideanPotential 1`) and for
`f(x) = ‖x‖²` (`sqEuclideanPotential 2`) with `ϕ₁ = sqEuclideanPotential 1`, no `t > 0` satisfies
the literal line-601 stopping inequality for any `δ > 0`. -/
theorem errata1_backtracking_rhs_typo :
    let Q : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) → EReal := fun _ ↦ 0
    let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
    let ϕ : EuclideanSpace ℝ (Fin 1) → ℝ := sqEuclideanPotential 1
    let xHat : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    let yHat : EuclideanSpace ℝ (Fin 1) := 0
    IsBregmanSplitting (sqEuclideanPotential (1 / 2)) Q g ϕ ϕ (1 / 2) 0 1 1 1 1 ∧
    (∀ δ > 0, ∀ t > 0, ∀ xNext,
      IsMinOn (scaledXSubproblemObj (sqEuclideanPotential (1 / 2)) Q ϕ t xHat yHat)
        Set.univ xNext →
      ¬ ((Q (jointPair xNext yHat)).toReal + sqEuclideanPotential (1 / 2) xNext ≤
          (Q (jointPair xHat yHat)).toReal + sqEuclideanPotential (1 / 2) yHat -
            (δ / 2) * ‖xNext - xHat‖ ^ 2)) ∧
    (∀ δ > 0, ∀ t > 0, ∀ xNext,
      IsMinOn (scaledXSubproblemObj (sqEuclideanPotential 2) Q ϕ t xHat yHat) Set.univ xNext →
      ¬ ((Q (jointPair xNext yHat)).toReal + sqEuclideanPotential 2 xNext ≤
          (Q (jointPair xHat yHat)).toReal + sqEuclideanPotential 2 yHat -
            (δ / 2) * ‖xNext - xHat‖ ^ 2)) := by
  intro Q g ϕ xHat yHat
  have hg0 : ∀ y, gradient g y = 0 := fun y ↦
    (show HasGradientAt g 0 y by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const 0 y).gradient
  refine ⟨?_, ?_, ?_⟩
  · refine
      { exists_lower_bound := ⟨0, fun z ↦ by
          rw [objectiveL_def]; dsimp [Q, g]
          rw [add_zero, add_zero, EReal.coe_nonneg, sqEuclideanPotential_def]; positivity⟩
        contDiff_f := contDiff_one_of_differentiable_lip_grad
          (differentiable_sqEuclideanPotential _) (by norm_num : (0 : ℝ) ≤ 1 / 2) fun u v ↦ by
            simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
              norm_gradient_sqEuclideanPotential_sub_le (1 / 2) u v
        contDiff_g := contDiff_const
        nonneg_Lf := by norm_num
        nonneg_Lg := le_rfl
        lip_grad_f := fun u v ↦ by
          simpa [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] using
            norm_gradient_sqEuclideanPotential_sub_le (1 / 2) u v
        lip_grad_g := fun u v ↦ by simp [hg0]
        proper_Q := isProper_iff_nonempty_effDom.2 ⟨fun _ ↦ EReal.zero_ne_bot, ⟨0, by simp [Q]⟩⟩
        lsc_Q := continuous_const.lowerSemicontinuous
        diff_ϕ₁ := differentiable_sqEuclideanPotential 1
        diff_ϕ₂ := differentiable_sqEuclideanPotential 1
        strongConvex_ϕ₁ := strongConvexOn_sqEuclideanPotential 1
        strongConvex_ϕ₂ := strongConvexOn_sqEuclideanPotential 1
        lt_θ₁ := by norm_num
        lt_θ₂ := one_pos
        nonneg_η₁ := zero_le_one
        nonneg_η₂ := zero_le_one
        lip_grad_ϕ₁ := fun u v ↦ by simp [ϕ, gradient_sqEuclideanPotential]
        lip_grad_ϕ₂ := fun u v ↦ by simp [ϕ, gradient_sqEuclideanPotential] }
  · intro δ hδ t ht xNext hmin
    obtain ⟨_, huniq, hnot⟩ :=
      errata1_backtracking_rhs_typo_general (by norm_num : (0 : ℝ) < 1 / 2) one_pos hδ ht
    rwa [huniq xNext hmin]
  · intro δ hδ t ht xNext hmin
    obtain ⟨_, huniq, hnot⟩ :=
      errata1_backtracking_rhs_typo_general two_pos one_pos hδ ht
    rwa [huniq xNext hmin]

/-- **Sharp repair of `(3.12)` (`ABPLM.tex`, line 601)**: with `f xHat` in place of the typo
`f yHat`, any global minimizer `xNext` of `scaledXSubproblemObj f Q ϕ₁ t xHat yHat` satisfies the
backtracking sufficient-decrease bound whenever `0 ≤ t` and `Lf + δ ≤ t * θ₁`. -/
theorem errata1_backtracking_repaired {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {Q : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) → EReal}
    {ϕ₁ : EuclideanSpace ℝ (Fin n) → ℝ} {Lf θ₁ δ t : ℝ}
    (hf : Differentiable ℝ f)
    (hlip : ∀ u v, ‖gradient f u - gradient f v‖ ≤ Lf * ‖u - v‖)
    (hQ_bot : ∀ z, Q z ≠ ⊥)
    (hϕ₁_diff : Differentiable ℝ ϕ₁) (hϕ₁_sc : StrongConvexOn Set.univ θ₁ ϕ₁)
    (ht_nn : 0 ≤ t) (ht : Lf + δ ≤ t * θ₁)
    {xHat xNext : EuclideanSpace ℝ (Fin n)} {yHat : EuclideanSpace ℝ (Fin m)}
    (hdom : jointPair xHat yHat ∈ effDom Q)
    (hmin : IsMinOn (scaledXSubproblemObj f Q ϕ₁ t xHat yHat) Set.univ xNext) :
    (Q (jointPair xNext yHat)).toReal + f xNext ≤
      (Q (jointPair xHat yHat)).toReal + f xHat - (δ / 2) * ‖xNext - xHat‖ ^ 2 := by
  have hle_hat : scaledXSubproblemObj f Q ϕ₁ t xHat yHat xNext ≤
      scaledXSubproblemObj f Q ϕ₁ t xHat yHat xHat := hmin (Set.mem_univ xHat)
  have hhat_top : scaledXSubproblemObj f Q ϕ₁ t xHat yHat xHat ≠ ⊤ := by
    rw [scaledXSubproblemObj_def]
    exact EReal.add_ne_top (mem_effDom_iff.1 hdom) (EReal.coe_ne_top _)
  have hnext_dom : jointPair xNext yHat ∈ effDom Q := by
    rw [mem_effDom_iff]; intro htop
    have hne := ne_top_of_le_ne_top hhat_top hle_hat
    rw [scaledXSubproblemObj_def, htop, EReal.top_add_coe] at hne; exact hne rfl
  rw [scaledXSubproblemObj_def, scaledXSubproblemObj_def,
    ← coe_toReal_of_mem_effDom hQ_bot hnext_dom, ← coe_toReal_of_mem_effDom hQ_bot hdom,
    bregmanDivergence_eq_sub_inner_gradient (hϕ₁_diff xHat) xHat] at hle_hat
  simp only [sub_self, inner_zero_right, mul_zero, add_zero] at hle_hat
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle_hat
  have hbreg := mul_le_mul_of_nonneg_left
    (bregmanDivergence_ge_half_theta_norm_sq hϕ₁_sc (Set.mem_univ xNext) (Set.mem_univ xHat)
      (hϕ₁_diff xHat)) ht_nn
  have hdesc := descent_lemma hf hlip xNext xHat
  have hin : ⟪xNext - xHat, gradient f xHat⟫_ℝ = ⟪gradient f xHat, xNext⟫_ℝ -
      ⟪gradient f xHat, xHat⟫_ℝ := by rw [real_inner_comm, inner_sub_right]
  have hquad : (Lf + δ) * ‖xNext - xHat‖ ^ 2 ≤ (t * θ₁) * ‖xNext - xHat‖ ^ 2 :=
    mul_le_mul_of_nonneg_right ht (sq_nonneg _)
  linarith

end Errata1

/-! ### Errata 2: Theorem 3.2(i) (`\label{th32}`, line 1077) Non-Stationarity under Inertia -/

section Errata2

/-- Smooth `x`-block `f ≡ 0` on `ℝ¹` for the Theorem 3.2(i) counterexample. -/
def errata2F (_ : EuclideanSpace ℝ (Fin 1)) : ℝ := 0

/-- Smooth `y`-block `g ≡ 0` on `ℝ¹` for the Theorem 3.2(i) counterexample. -/
def errata2G (_ : EuclideanSpace ℝ (Fin 1)) : ℝ := 0

/-- Flat-bottomed nonsmooth `x`-penalty `h(x) = max(0, ‖x‖ - 1)` on `ℝ¹`. -/
noncomputable def errata2H (x : EuclideanSpace ℝ (Fin 1)) : ℝ := max 0 (‖x‖ - 1)

/-- Coupled objective block `Q(x, y) = max(0, ‖x‖ - 1) + ‖y‖` on `ℝ¹ × ℝ¹`. -/
noncomputable def errata2Q
    (z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) : EReal :=
  ((errata2H z.fst + ‖z.snd‖ : ℝ) : EReal)

/-- Explicit `x`-iterate sequence `x_k = (-1/2 - (1/2)^k) e_0` (`x_0 = -3/2, x_1 = -1, …`). -/
noncomputable def errata2X (k : ℕ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ -1 / 2 - (1 / 2 : ℝ) ^ k

/-- Explicit `y`-iterate sequence `y_k = 0`. -/
def errata2Y (_ : ℕ) : EuclideanSpace ℝ (Fin 1) := 0

/-- Extrapolated `x̂_k` sequence (`x̂_0 = -3/2`, `x̂_{k+1} = (-1/2 - (1/2)^{k+2}) e_0`). -/
noncomputable def errata2XHat : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => errata2X 0
  | k + 1 => WithLp.toLp 2 fun _ ↦ -1 / 2 - (1 / 2 : ℝ) ^ (k + 2)

/-- Extrapolated `ŷ_k = 0` sequence. -/
def errata2YHat (_ : ℕ) : EuclideanSpace ℝ (Fin 1) := 0

private lemma norm_fin1_eq_abs (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  have hsq : ‖u‖ ^ 2 = |u 0| ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
  nlinarith [norm_nonneg u, abs_nonneg (u 0)]

/-- Standing Assumption 3.1 (`IsBregmanSplitting`) for `(errata2F, errata2Q, errata2G)`. -/
theorem errata2_isBregmanSplitting :
    IsBregmanSplitting errata2F errata2Q errata2G
      (sqEuclideanPotential 1) (sqEuclideanPotential 1) 0 0 1 1 1 1 := by
  have hg0 : ∀ u : EuclideanSpace ℝ (Fin 1), gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) u
      = 0 := fun u ↦ (show HasGradientAt (fun _ : EuclideanSpace ℝ (Fin 1) ↦ (0 : ℝ)) 0 u by
        rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const 0 u).gradient
  have hcont_Q : Continuous errata2Q :=
    continuous_coe_real_ereal.comp <|
      (continuous_const.max (continuous_joint_fst.norm.sub continuous_const)).add
        continuous_joint_snd.norm
  exact
    { exists_lower_bound := ⟨0, fun z ↦ by
        rw [objectiveL_def]; dsimp [errata2F, errata2G, errata2Q, errata2H]
        rw [zero_add, add_zero, ← EReal.coe_add, EReal.coe_nonneg]
        linarith [le_max_left (0 : ℝ) (‖z.fst‖ - 1), norm_nonneg z.snd]⟩
      contDiff_f := contDiff_const
      contDiff_g := contDiff_const
      nonneg_Lf := le_rfl
      nonneg_Lg := le_rfl
      lip_grad_f := fun x₁ x₂ ↦ by have h : errata2F = fun _ ↦ 0 := rfl; simp [h, hg0]
      lip_grad_g := fun y₁ y₂ ↦ by have h : errata2G = fun _ ↦ 0 := rfl; simp [h, hg0]
      proper_Q := isProper_iff_nonempty_effDom.2
        ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, by simp [errata2Q]⟩⟩
      lsc_Q := hcont_Q.lowerSemicontinuous
      diff_ϕ₁ := differentiable_sqEuclideanPotential 1
      diff_ϕ₂ := differentiable_sqEuclideanPotential 1
      strongConvex_ϕ₁ := strongConvexOn_sqEuclideanPotential 1
      strongConvex_ϕ₂ := strongConvexOn_sqEuclideanPotential 1
      lt_θ₁ := one_pos
      lt_θ₂ := one_pos
      nonneg_η₁ := zero_le_one
      nonneg_η₂ := zero_le_one
      lip_grad_ϕ₁ := fun u v ↦ by simp [gradient_sqEuclideanPotential]
      lip_grad_ϕ₂ := fun u v ↦ by simp [gradient_sqEuclideanPotential] }

/-- Standing Assumption 3.2 (`IsRegularCoupledSplitting`) for `(errata2F, errata2Q, errata2G)`. -/
theorem errata2_isRegularCoupledSplitting :
    IsRegularCoupledSplitting errata2F errata2Q errata2G := by
  refine
    { coercive_L := ?_
      isClosed_effDom_Q := by
        have hdom : effDom errata2Q = Set.univ := by ext z; simp [errata2Q]
        exact hdom ▸ isClosed_univ
      subdiff_prod_subset := fun x y hdom px hpx py hpy ↦ by
        have heq : errata2Q = fun z ↦
            ((errata2H z.fst : EReal) + ((‖z.snd‖ : ℝ) : EReal)) + ((0 : ℝ) : EReal) := by
          ext z; simp [errata2Q, EReal.coe_add]
        have hs0 : ∀ u v : EuclideanSpace ℝ (Fin 1),
            HasGradientAt (fun _ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) ↦
              (0 : ℝ)) (jointPair 0 0) (jointPair u v) := fun u v ↦ by
          rw [hasGradientAt_iff_hasFDerivAt]
          exact (hasFDerivAt_const (0 : ℝ) (jointPair u v)).congr_fderiv
            (by ext w; simp [jointPair_def])
        rw [heq] at hdom hpx hpy ⊢
        exact subdiff_prod_subset_of_sep_add_contDiff
          (fun _ ↦ EReal.coe_ne_bot _) (fun _ ↦ EReal.coe_ne_bot _) contDiff_const hs0 hdom hpx hpy
      exists_decomposition :=
        ⟨fun _ y ↦ ‖y‖, fun x ↦ (errata2H x : EReal), fun _ ↦ EReal.coe_ne_bot _,
          fun x y ↦ by simp [errata2Q, EReal.coe_add, add_comm],
          (continuous_coe_real_ereal.comp
            (continuous_const.max (continuous_norm.sub continuous_const))).continuousOn,
          continuous_joint_snd.norm.continuousOn,
          fun _ ↦ contDiff_const,
          fun _ _ _ _ _ ↦ ⟨1, one_pos, fun x _ y _ y' _ ↦ by
            have hg : ∀ c : ℝ, gradient (fun _ : EuclideanSpace ℝ (Fin 1) ↦ c) x = 0 := fun c ↦
              (show HasGradientAt (fun _ : EuclideanSpace ℝ (Fin 1) ↦ c) 0 x by
                rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const c x).gradient
            rw [hg, hg, sub_self, norm_zero]; positivity⟩⟩ }
  rw [VariationalAnalysis.isCoercive_iff_forall_exists]
  intro M
  refine ⟨max 0 (M + 1), fun z hz ↦ ?_⟩
  rw [objectiveL_def]
  dsimp [errata2F, errata2G, errata2Q, errata2H]
  rw [zero_add, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
  have htri : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by simpa using norm_jointPair_le_add z.fst z.snd
  linarith [le_max_right 0 (M + 1), le_max_right (0 : ℝ) (‖z.fst‖ - 1)]

private lemma errata2_norm_ge_one_of_frechet {u w :
    WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))}
    (hw : w ∈ VariationalAnalysis.innerFrechetSubdiff
      (objectiveL errata2F errata2Q errata2G) u)
    (hpos : 0 < (objectiveL errata2F errata2Q errata2G u).toReal) :
    1 ≤ ‖w‖ := by
  let L := objectiveL errata2F errata2Q errata2G
  have hL_val : ∀ z, L z = ((max 0 (|z.fst 0| - 1) + |z.snd 0| : ℝ) : EReal) := fun z ↦ by
    simp [L, objectiveL_def, errata2F, errata2G, errata2Q, errata2H, norm_fin1_eq_abs]
  have hL_toReal : ∀ z, (L z).toReal = max 0 (|z.fst 0| - 1) + |z.snd 0| := fun z ↦ by
    rw [hL_val z, EReal.toReal_coe]
  dsimp only [L] at hL_val hL_toReal
  rw [VariationalAnalysis.mem_innerFrechetSubdiff_iff, VariationalAnalysis.mem_frechetSubdiff_iff]
    at hw
  by_contra hlt; push Not at hlt
  set ε : ℝ := (1 - ‖w‖) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hw.2.2 ε hε)
  have hu_pos : 0 < max 0 (|u.fst 0| - 1) + |u.snd 0| := by rwa [← hL_toReal u]
  by_cases hy : u.snd 0 ≠ 0
  · let s : ℝ := if 0 ≤ u.snd 0 then 1 else -1
    have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    let v : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      jointPair 0 (WithLp.toLp 2 fun _ ↦ s)
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        simp [v, norm_jointPair_sq, EuclideanSpace.norm_sq_eq, hs_sq]
      nlinarith [norm_nonneg v]
    let t : ℝ := min (δ / 2) (|u.snd 0| / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos (abs_pos.2 hy))
    have ht_lt_δ : dist (u - t • v) u < δ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hv_norm, mul_one,
        Real.norm_of_nonneg ht_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hineq := hball ht_lt_δ
    rw [hL_val (u - t • v), hL_toReal u, EReal.coe_le_coe_iff] at hineq
    have hfst : (u - t • v).fst 0 = u.fst 0 := by simp [v]
    have hsnd : |(u - t • v).snd 0| = |u.snd 0| - t := by
      have hval : (u - t • v).snd 0 = u.snd 0 - t * s := by simp [v]
      rw [hval]; dsimp [s]
      have ht_le : t ≤ |u.snd 0| := (min_le_right _ _).trans (half_le_self (abs_nonneg _))
      split_ifs with h0
      · rw [abs_of_nonneg h0] at ht_le ⊢; rw [mul_one, abs_of_nonneg (by linarith)]
      · push Not at h0; rw [abs_of_neg h0] at ht_le ⊢
        rw [mul_neg_one, sub_neg_eq_add, abs_of_nonpos (by linarith)]; ring
    rw [hfst, hsnd, show u - t • v - u = -(t • v) by abel, map_neg, map_smul, norm_neg,
      norm_smul, hv_norm, mul_one, Real.norm_of_nonneg ht_pos.le] at hineq
    change _ + -(t * ⟪w, v⟫_ℝ) - _ ≤ _ at hineq
    have hcs : ⟪w, v⟫_ℝ ≤ ‖w‖ := by
      have := (le_abs_self _).trans (abs_real_inner_le_norm w v)
      rwa [hv_norm, mul_one] at this
    dsimp only [ε] at hineq
    have h1 := mul_le_mul_of_nonneg_left hcs ht_pos.le
    have h2 : 0 < ((1 - ‖w‖) / 2) * t := mul_pos (by linarith) ht_pos
    linarith
  · push Not at hy
    have hx1 : 1 < |u.fst 0| := by
      rw [hy, abs_zero, add_zero] at hu_pos
      by_contra hle; push Not at hle
      rw [max_eq_left (by linarith)] at hu_pos; exact lt_irrefl 0 hu_pos
    let s : ℝ := if 0 ≤ u.fst 0 then 1 else -1
    have hs_sq : s ^ 2 = 1 := by dsimp [s]; split_ifs <;> norm_num
    let v : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :=
      jointPair (WithLp.toLp 2 fun _ ↦ s) 0
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        simp [v, norm_jointPair_sq, EuclideanSpace.norm_sq_eq, hs_sq]
      nlinarith [norm_nonneg v]
    let t : ℝ := min (δ / 2) ((|u.fst 0| - 1) / 2)
    have ht_pos : 0 < t := lt_min (half_pos hδ) (half_pos (by linarith))
    have ht_lt_δ : dist (u - t • v) u < δ := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, hv_norm, mul_one,
        Real.norm_of_nonneg ht_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hineq := hball ht_lt_δ
    rw [hL_val (u - t • v), hL_toReal u, EReal.coe_le_coe_iff] at hineq
    have hsnd : (u - t • v).snd 0 = u.snd 0 := by simp [v]
    have hfst : max 0 (|(u - t • v).fst 0| - 1) = max 0 (|u.fst 0| - 1) - t := by
      have hval : (u - t • v).fst 0 = u.fst 0 - t * s := by simp [v]
      have ht_le : t ≤ |u.fst 0| - 1 := (min_le_right _ _).trans (half_le_self (by linarith))
      have habs : |(u - t • v).fst 0| = |u.fst 0| - t := by
        rw [hval]; dsimp [s]; split_ifs with h0
        · rw [abs_of_nonneg h0] at ht_le ⊢; rw [mul_one, abs_of_nonneg (by linarith)]
        · push Not at h0; rw [abs_of_neg h0] at ht_le ⊢
          rw [mul_neg_one, sub_neg_eq_add, abs_of_nonpos (by linarith)]; ring
      rw [habs, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [hfst, hsnd, show u - t • v - u = -(t • v) by abel, map_neg, map_smul, norm_neg,
      norm_smul, hv_norm, mul_one, Real.norm_of_nonneg ht_pos.le] at hineq
    change _ + -(t * ⟪w, v⟫_ℝ) - _ ≤ _ at hineq
    have hcs : ⟪w, v⟫_ℝ ≤ ‖w‖ := by
      have := (le_abs_self _).trans (abs_real_inner_le_norm w v)
      rwa [hv_norm, mul_one] at this
    dsimp only [ε] at hineq
    have h1 := mul_le_mul_of_nonneg_left hcs ht_pos.le
    have h2 : 0 < ((1 - ‖w‖) / 2) * t := mul_pos (by linarith) ht_pos
    linarith

/-- Uniform `θ = 1, C = 2` Kurdyka–Łojasiewicz inequality (`φ(t) = (2 / 1) * t ^ 1`) for
`objectiveL errata2F errata2Q errata2G` on `Set.univ` around every `zStar`. -/
theorem errata2_satisfiesSubdiffKLOn_theta_one
    (zStar : WithLp 2 (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1))) :
    VariationalAnalysis.SatisfiesSubdiffKLOn (objectiveL errata2F errata2Q errata2G) Set.univ
      (realObjectiveL errata2F errata2Q errata2G zStar) 1
      (fun t ↦ (2 / (1 : ℝ)) * t ^ (1 : ℝ)) := by
  let L := objectiveL errata2F errata2Q errata2G
  have hbot : ∀ z, L z ≠ ⊥ := objectiveL_ne_bot fun _ ↦ EReal.coe_ne_bot _
  rw [satisfiesSubdiffKLOn_power_iff_lojasiewiczProfile one_pos two_pos
    ⟨one_pos, le_rfl⟩, sub_self, VariationalAnalysis.satisfiesSubdiffKLOn_iff]
  refine ⟨TauCeti.isDesingularizingOn_lojasiewiczProfile one_pos two_pos ⟨le_rfl, one_pos⟩,
    fun z _ _ _ hval ξ hξ ↦ ?_⟩
  have hcstar_nn : 0 ≤ realObjectiveL errata2F errata2Q errata2G zStar := by
    rw [realObjectiveL_def, objectiveL_def]
    dsimp [errata2F, errata2G, errata2Q, errata2H]
    rw [zero_add, add_zero, ← EReal.coe_add, EReal.toReal_coe]
    linarith [le_max_left (0 : ℝ) (‖zStar.fst‖ - 1), norm_nonneg zStar.snd]
  have hz_pos : 0 < (L z).toReal := lt_of_le_of_lt hcstar_nn hval.1
  let g := (InnerProductSpace.toDual ℝ _).symm ξ
  have hg_mem : g ∈ VariationalAnalysis.innerLimitingSubdiff L z := by
    rw [VariationalAnalysis.mem_innerLimitingSubdiff_iff]
    change (InnerProductSpace.toDual ℝ _) g ∈ _
    simpa [g] using hξ
  obtain ⟨_, u, w, hwk, _, hf_lim, hw_lim⟩ := (mem_innerLimitingSubdiff_iff_seq hbot).1 hg_mem
  have hev_one : ∀ᶠ k in atTop, 1 ≤ ‖w k‖ := by
    filter_upwards [hf_lim.eventually (lt_mem_nhds hz_pos)] with k hk
    exact errata2_norm_ge_one_of_frechet (hwk k) hk
  have hg_ge : 1 ≤ ‖g‖ := ge_of_tendsto (continuous_norm.tendsto g |>.comp hw_lim) hev_one
  have hξ_ge : 1 ≤ ‖ξ‖ := by simpa [g, LinearIsometryEquiv.norm_map] using hg_ge
  have hderiv : deriv (TauCeti.lojasiewiczProfile 2 0)
      ((L z).toReal - realObjectiveL errata2F errata2Q errata2G zStar) = 2 := by
    rw [TauCeti.deriv_lojasiewiczProfile zero_lt_one (sub_pos.2 hval.1), neg_zero,
      Real.rpow_zero, mul_one]
  rw [hderiv]; linarith

/-- `objectiveL errata2F errata2Q errata2G` is a KŁ function (`IsSubdiffKLFun`). -/
theorem errata2_isSubdiffKLFun :
    VariationalAnalysis.IsSubdiffKLFun (objectiveL errata2F errata2Q errata2G) := by
  have hbot : ∀ z, objectiveL errata2F errata2Q errata2G z ≠ ⊥ :=
    objectiveL_ne_bot fun _ ↦ EReal.coe_ne_bot _
  rw [isSubdiffKLFun_iff_forall_effDom hbot]
  intro z hz
  rw [VariationalAnalysis.hasLocalSubdiffKLAt_iff, ← realObjectiveL_def]
  exact ⟨hbot z, mem_effDom_iff.1 hz, Set.univ, Filter.univ_mem, 1, _,
    errata2_satisfiesSubdiffKLOn_theta_one z⟩

/-- Explicit Algorithm 1 (`IsTiBASAPTrace`) trajectory for `(errata2F, errata2Q, errata2G)` with
`α_k = 1 / 2`, `β_k = 0`. -/
theorem errata2_isTiBASAPTrace :
    IsTiBASAPTrace errata2F errata2Q errata2G
      (sqEuclideanPotential 1) (sqEuclideanPotential 1)
      (errata2X 0) 0 (fun _ ↦ 1 / 2) (fun _ ↦ 0) (1 / 2) 0
      errata2X errata2Y errata2XHat errata2YHat := by
  have hg0 : ∀ u, gradient errata2F u = 0 := fun u ↦
    (show HasGradientAt errata2F 0 u by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const 0 u).gradient
  have hgG0 : ∀ u, gradient errata2G u = 0 := fun u ↦
    (show HasGradientAt errata2G 0 u by
      rw [hasGradientAt_iff_hasFDerivAt, map_zero]; exact hasFDerivAt_const 0 u).gradient
  refine
    { init_mem_effDom := by simp [errata2Q]
      init_xHat := rfl
      init_yHat := rfl
      mem_Icc_α := fun _ ↦ ⟨by norm_num, le_rfl⟩
      mem_Icc_β := fun _ ↦ ⟨le_rfl, le_rfl⟩
      sum_max_lt_one := by norm_num
      isMin_x := fun k ↦ ?_
      isMin_y := fun k ↦ ?_
      step_hat := fun k ↦ ?_ }
  · intro w _
    change xSubproblemObj _ _ _ _ _ (errata2X (k + 1)) ≤ xSubproblemObj _ _ _ _ _ w
    have hxsub : ∀ u v : EuclideanSpace ℝ (Fin 1),
        xSubproblemObj errata2F errata2Q (sqEuclideanPotential 1) u 0 v =
          ((max 0 (|v 0| - 1) + (1 / 2) * (v 0 - u 0) ^ 2 : ℝ) : EReal) := fun u v ↦ by
      rw [xSubproblemObj_def, errata2Q, jointPair_fst, jointPair_snd, hg0, inner_zero_left,
        zero_add, bregmanDivergence_sqEuclideanPotential, norm_zero, add_zero, ← EReal.coe_add]
      congr 1
      simp [errata2H, norm_fin1_eq_abs]
    dsimp [errata2YHat]
    rw [hxsub, hxsub, EReal.coe_le_coe_iff]
    cases k with
    | zero =>
      have hx1 : errata2X 1 0 = -1 := by simp [errata2X]; norm_num
      have hx0 : errata2XHat 0 0 = -3 / 2 := by simp [errata2XHat, errata2X]; norm_num
      rw [hx1, hx0]
      have hlhs : max 0 (|-1| - 1) + (1 / 2 : ℝ) * (-1 - -3 / 2) ^ 2 = 1 / 8 := by norm_num
      rw [hlhs]
      by_cases hw1 : -1 ≤ w 0
      · have hsq : (1 / 2 : ℝ) ^ 2 ≤ (w 0 - -3 / 2) ^ 2 := by nlinarith
        nlinarith [le_max_left (0 : ℝ) (|w 0| - 1)]
      · push Not at hw1
        have habs : |w 0| = -w 0 := abs_of_neg (by linarith)
        have hmax : max 0 (|w 0| - 1) = -w 0 - 1 := by rw [habs]; exact max_eq_right (by linarith)
        rw [hmax]
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (by linarith : w 0 ≤ 0)
          (by linarith : w 0 + 1 ≤ 0)]
    | succ m =>
      have heq_x : errata2X (m + 2) 0 = errata2XHat (m + 1) 0 := rfl
      have hhat_abs : |errata2XHat (m + 1) 0| ≤ 1 := by
        have hval : errata2XHat (m + 1) 0 = -1 / 2 - (1 / 2 : ℝ) ^ (m + 2) := rfl
        have hp : 0 < (1 / 2 : ℝ) ^ (m + 2) := by positivity
        have hp_le : (1 / 2 : ℝ) ^ (m + 2) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        rw [hval, abs_le]; constructor <;> linarith
      rw [heq_x, sub_self, zero_pow two_ne_zero, mul_zero, add_zero,
        max_eq_left (by linarith)]
      linarith [le_max_left (0 : ℝ) (|w 0| - 1), sq_nonneg (w 0 - errata2XHat (m + 1) 0)]
  · intro w _
    change ySubproblemObj _ _ _ _ _ (errata2Y (k + 1)) ≤ ySubproblemObj _ _ _ _ _ w
    dsimp [errata2Y, errata2YHat]
    simp only [ySubproblemObj_def, errata2Q, jointPair_fst, jointPair_snd, hgG0, inner_zero_left,
      zero_add, bregmanDivergence_sqEuclideanPotential, sub_zero, norm_zero, zero_pow two_ne_zero,
      mul_zero, add_zero]
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [norm_nonneg w, sq_nonneg ‖w‖]
  · dsimp only
    let u := twoStepExtrapolate (1 / 2) 0 (errata2X (k + 1)) (errata2X k)
      (prevIterate (errata2X 0) errata2X k)
    let v := twoStepExtrapolate (1 / 2) 0 (errata2Y (k + 1)) (errata2Y k)
      (prevIterate 0 errata2Y k)
    have hu_eq : u = errata2XHat (k + 1) := by
      ext i; fin_cases i
      simp only [u, twoStepExtrapolate_def, zero_smul, add_zero, errata2X, errata2XHat,
        PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, WithLp.ofLp_toLp, smul_eq_mul]
      ring
    have hv_eq : v = 0 := by
      simp [v, twoStepExtrapolate_def, errata2Y]
    have hLu : objectiveL errata2F errata2Q errata2G (jointPair u v) = 0 := by
      rw [hu_eq, hv_eq, objectiveL_jointPair]
      dsimp [errata2F, errata2G, errata2Q, errata2H]
      have hn : ‖errata2XHat (k + 1)‖ ≤ 1 := by
        rw [norm_fin1_eq_abs]
        have hval : errata2XHat (k + 1) 0 = -1 / 2 - (1 / 2 : ℝ) ^ (k + 2) := rfl
        have hp : 0 < (1 / 2 : ℝ) ^ (k + 2) := by positivity
        have hp_le : (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        rw [hval, abs_le]; constructor <;> linarith
      rw [jointPair_fst, jointPair_snd, norm_zero, add_zero, max_eq_left (by linarith)]
      simp
    have hLx : objectiveL errata2F errata2Q errata2G
        (jointPair (errata2X (k + 1)) (errata2Y (k + 1))) = 0 := by
      rw [objectiveL_jointPair]
      dsimp [errata2F, errata2G, errata2Q, errata2H, errata2Y]
      have hn : ‖errata2X (k + 1)‖ ≤ 1 := by
        rw [norm_fin1_eq_abs]
        have hval : errata2X (k + 1) 0 = -1 / 2 - (1 / 2 : ℝ) ^ (k + 1) := rfl
        have hp : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
        have hp_le : (1 / 2 : ℝ) ^ (k + 1) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        rw [hval, abs_le]; constructor <;> linarith
      rw [jointPair_fst, jointPair_snd, norm_zero, add_zero, max_eq_left (by linarith)]
      simp
    change if objectiveL errata2F errata2Q errata2G (jointPair u v) ≤
        objectiveL errata2F errata2Q errata2G
          (jointPair (errata2X (k + 1)) (errata2Y (k + 1))) then
        errata2XHat (k + 1) = u ∧ errata2YHat (k + 1) = v
      else _
    simp only [hLu, hLx, le_rfl, ↓reduceIte]
    exact ⟨hu_eq.symm, hv_eq.symm⟩

/-- **Errata 2 (`\label{th32}(i)`, line 1077)**: all hypotheses of Theorem 3.2(i) hold
simultaneously (`IsBregmanSplitting`, `IsRegularCoupledSplitting`, `IsSubdiffKLFun`, and `θ = 1`
power KŁ profile at every point), `realObjectiveL` stabilizes to `0` from `k = 1` onward, yet
`(x_{k+1}, y_{k+1}) ≠ (x_k, y_k)` for every `k ∈ ℕ`. -/
theorem errata2_th32i_nonstationary_iterates :
    IsBregmanSplitting errata2F errata2Q errata2G
      (sqEuclideanPotential 1) (sqEuclideanPotential 1) 0 0 1 1 1 1 ∧
    IsRegularCoupledSplitting errata2F errata2Q errata2G ∧
    VariationalAnalysis.IsSubdiffKLFun (objectiveL errata2F errata2Q errata2G) ∧
    (∀ zStar ∈ effDom errata2Q, ∃ U ∈ 𝓝 zStar, ∃ η > 0,
      VariationalAnalysis.SatisfiesSubdiffKLOn (objectiveL errata2F errata2Q errata2G) U
        (realObjectiveL errata2F errata2Q errata2G zStar) η
        (fun t ↦ (2 / (1 : ℝ)) * t ^ (1 : ℝ))) ∧
    IsTiBASAPTrace errata2F errata2Q errata2G
      (sqEuclideanPotential 1) (sqEuclideanPotential 1)
      (errata2X 0) 0 (fun _ ↦ 1 / 2) (fun _ ↦ 0) (1 / 2) 0
      errata2X errata2Y errata2XHat errata2YHat ∧
    (∀ k ≥ 1, realObjectiveL errata2F errata2Q errata2G
      (jointPair (errata2X k) (errata2Y k)) = 0) ∧
    (∀ k : ℕ, jointPair (errata2X (k + 1)) (errata2Y (k + 1)) ≠
      jointPair (errata2X k) (errata2Y k)) ∧
    ¬ ∃ k₀ : ℕ, ∀ k ≥ k₀,
      jointPair (errata2X (k + 1)) (errata2Y (k + 1)) = jointPair (errata2X k) (errata2Y k) := by
  have hneq : ∀ k : ℕ, jointPair (errata2X (k + 1)) (errata2Y (k + 1)) ≠
      jointPair (errata2X k) (errata2Y k) := fun k heq ↦ by
    have hx := (jointPair_eq_iff.1 heq).1
    have h0 : errata2X (k + 1) 0 = errata2X k 0 := congrArg (fun u ↦ u 0) hx
    simp only [errata2X, WithLp.ofLp_toLp, pow_succ] at h0
    have hp : 0 < (1 / 2 : ℝ) ^ k := by positivity
    linarith
  refine ⟨errata2_isBregmanSplitting, errata2_isRegularCoupledSplitting, errata2_isSubdiffKLFun,
    fun zStar _ ↦ ⟨Set.univ, Filter.univ_mem, 1, one_pos,
      errata2_satisfiesSubdiffKLOn_theta_one zStar⟩,
    errata2_isTiBASAPTrace, ?_, hneq, fun ⟨k₀, hk₀⟩ ↦ hneq k₀ (hk₀ k₀ le_rfl)⟩
  intro k hk
  rw [realObjectiveL_def, objectiveL_jointPair]
  dsimp [errata2F, errata2G, errata2Q, errata2H, errata2Y]
  have hn : ‖errata2X k‖ ≤ 1 := by
    rw [norm_fin1_eq_abs]
    have hval : errata2X k 0 = -1 / 2 - (1 / 2 : ℝ) ^ k := rfl
    have hp : 0 < (1 / 2 : ℝ) ^ k := by positivity
    have hp_le : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 1 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    rw [hval, abs_le]; constructor <;> linarith
  rw [jointPair_fst, jointPair_snd, norm_zero, add_zero, max_eq_left (by linarith)]
  simp

end Errata2

/-! ### Errata 3: Section 4(i) Itakura–Saito Global Strong Convexity Claim (line 1160) -/

section Errata3

/-- **Errata 3 (Section 4(i), line 1160)**: for every dimension `m ≥ 1`, scale `γ > 0`, and modulus
`θ > 0`, `itakuraSaitoPotential γ` fails to be globally `θ`-strongly convex on `posOrthant m`. -/
theorem errata3_not_isExtendedStrongConvex_itakuraSaito {m : ℕ} (hm : 0 < m)
    {γ θ : ℝ} (hγ : 0 < γ) (hθ : 0 < θ) :
    ¬ IsExtendedStrongConvex θ (itakuraSaitoPotential (m := m) γ) := by
  intro hsc
  let i₀ : Fin m := ⟨0, hm⟩
  let R : ℝ := Real.sqrt (2 * γ / θ) + 1
  have hR_pos : 0 < R := by dsimp [R]; positivity
  let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ if i = i₀ then 2 * R else 1
  let y : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦ if i = i₀ then R else 1
  have hx : x ∈ posOrthant m :=
    mem_posOrthant_iff.2 fun i ↦ by dsimp [x]; split_ifs <;> positivity
  have hy : y ∈ posOrthant m :=
    mem_posOrthant_iff.2 fun i ↦ by dsimp [y]; split_ifs <;> positivity
  have hy_int : y ∈ interior (effDom (itakuraSaitoPotential (m := m) γ)) := by
    rwa [effDom_itakuraSaitoPotential, (isOpen_posOrthant m).interior_eq]
  have hlb := erealBregmanDiv_ge_half_theta_norm_sq hsc
    (by rw [effDom_itakuraSaitoPotential]; exact hx) hy_int
    (hasGradientAt_itakuraSaitoPotential γ hy).differentiableAt
  rw [erealBregmanDiv_itakuraSaitoPotential γ hx hy] at hlb
  have hdiv : ∑ i : Fin m, (x i / y i - Real.log (x i / y i) - 1) = 1 - Real.log 2 := by
    rw [Finset.sum_eq_single i₀]
    · simp only [x, y, ↓reduceIte]
      have h2 : 2 * R / R = 2 := mul_div_cancel_right₀ 2 hR_pos.ne'
      rw [h2]; ring
    · intro i _ hi
      simp [x, y, hi]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  have hnorm_sq : ‖x - y‖ ^ 2 = R ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single i₀]
    · simp only [x, y, PiLp.sub_apply, ↓reduceIte, Real.norm_eq_abs, sq_abs]; ring
    · intro i _ hi; simp [x, y, hi]
    · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
  rw [hdiv, hnorm_sq] at hlb
  have hR_sq : 2 * γ / θ < R ^ 2 := by
    have hlt : Real.sqrt (2 * γ / θ) < R := by dsimp [R]; linarith
    have hsq := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt
    rwa [← sq, ← sq, Real.sq_sqrt (by positivity)] at hsq
  have hθR : γ < (θ / 2) * R ^ 2 := by
    have := (div_lt_iff₀ hθ).1 hR_sq
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  nlinarith

/-- Specialization of `errata3_not_isExtendedStrongConvex_itakuraSaito` to the literal `θ = γ`
claim on line 1160. -/
theorem errata3_not_isExtendedStrongConvex_gamma_itakuraSaito {m : ℕ} (hm : 0 < m)
    {γ : ℝ} (hγ : 0 < γ) :
    ¬ IsExtendedStrongConvex γ (itakuraSaitoPotential (m := m) γ) :=
  errata3_not_isExtendedStrongConvex_itakuraSaito hm hγ hγ

end Errata3

/-! ### Errata 4: Section 4.2 Sparse Logistic Regression Coercivity Claim (line 1308) -/

section Errata4

/-- Single feature vector `a_0 = e_0 ∈ ℝ¹` for the Section 4.2 coercivity counterexample. -/
noncomputable def errata4A : Fin 1 → EuclideanSpace ℝ (Fin 1) :=
  fun _ ↦ WithLp.toLp 2 fun _ ↦ 1

/-- Binary label `b_0 = 1 ∈ {-1, 1}` for the Section 4.2 coercivity counterexample. -/
def errata4B : Fin 1 → ℝ := fun _ ↦ 1

/-- **Errata 4 (Section 4.2, line 1308)**: for `errata4A`, `errata4B` (`b i ∈ {-1, 1}`) and every
`0 ≤ lam`, `0 ≤ θ`, `0 < μ`, the penalized sparse capped-`ℓ₁` logistic objective `(4.6)` is bounded
above by `Real.log 2 + lam * θ` along `(t • e_0, t • e_0)` for all `t ≥ 0`, hence fails to be
coercive (violating Assumption 3.2(i)). -/
theorem errata4_not_isCoercive_sparseLogistic {lam θ μ : ℝ}
    (hlam : 0 ≤ lam) (hθ : 0 ≤ θ) (hμ : 0 < μ) :
    (∀ i, errata4B i = -1 ∨ errata4B i = 1) ∧
    (∀ t ≥ 0,
      realObjectiveL (logisticLoss errata4A errata4B) (sparseLogisticQ lam θ μ) (fun _ ↦ 0)
        (jointPair (WithLp.toLp 2 fun _ ↦ t) (WithLp.toLp 2 fun _ ↦ t)) ≤
      Real.log 2 + lam * θ) ∧
    ¬ VariationalAnalysis.IsCoercive
        (objectiveL (logisticLoss errata4A errata4B) (sparseLogisticQ lam θ μ) (fun _ ↦ 0)) := by
  refine ⟨fun _ ↦ Or.inr rfl, fun t ht ↦ ?_, fun hcoer ↦ ?_⟩
  · rw [realObjectiveL_def, objectiveL_jointPair, sparseLogisticQ_def, jointPair_fst,
      jointPair_snd, EReal.coe_zero, add_zero, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero,
      add_zero, ← EReal.coe_add, EReal.toReal_coe, logisticLoss_def, cappedL1Penalty_def]
    simp only [Nat.cast_one, div_one, one_mul, Fin.sum_univ_one, errata4A, errata4B,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    have hlog : Real.log (1 + Real.exp (-1 * (t * 1))) ≤ Real.log 2 :=
      Real.log_le_log (by positivity) (by linarith [Real.exp_le_one_iff.2 (by linarith :
        -1 * (t * 1) ≤ 0)])
    have hcap : lam * min |t| θ ≤ lam * θ :=
      mul_le_mul_of_nonneg_left (min_le_right |t| θ) hlam
    linarith
  · have hdir := (isCoercive_sparseLogisticObjective_iff errata4A errata4B one_pos hlam hθ hμ).1
      hcoer
    let v : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ 1
    have hv : v ≠ 0 := fun h0 ↦ by
      have : v 0 = 0 := congrArg (fun u ↦ u 0) h0
      simp [v] at this
    obtain ⟨i, hi⟩ := hdir v hv
    fin_cases i
    have hi_eq : errata4B 0 * ⟪errata4A 0, v⟫_ℝ = 1 := by
      simp [errata4A, errata4B, v, EuclideanSpace.norm_sq_eq]
    change errata4B 0 * ⟪errata4A 0, v⟫_ℝ < 0 at hi
    linarith

end Errata4

end Papers.arxiv_2306_04208
