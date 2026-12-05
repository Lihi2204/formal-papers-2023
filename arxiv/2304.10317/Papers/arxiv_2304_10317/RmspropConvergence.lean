module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Kumar Danisetty, Santhosh Reddy
   Mylaram, Pawan Kumar, "Adaptive Consensus Optimization Method for GANs", arXiv:2304.10317
   (v1), https://arxiv.org/abs/2304.10317v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_10317.GameFoundations
public import Papers.arxiv_2304_10317.TaylorAndSpectrum
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Section 3.1.1 & Algorithm 1: ACOM-RMSProp Convergence and Trajectory Invariants

Formalizes Algorithm 1 (`\label{acom}`, `paper_arxiv.tex:407-454`), mixed-Hessian invariance
(`paper_arxiv.tex:148, 373`), and Section 3.1.1 (`paper_arxiv.tex:152-240`) of S. K. Danisetty,
S. R. Mylaram, and P. Kumar (*Adaptive Consensus Optimization Method for GANs*,
`arXiv:2304.10317v1`) under standard Lean axioms. For the full state-lagged iteration retaining
`(x_{t-1}, y_{t-1})` (`Δx = x - xPrev`, `Δy = y - yPrev`), see
`Papers/arxiv_2304_10317/LaggedAcom.lean` and `Papers/arxiv_2304_10317/LaggedAdam.lean`.

## Main declarations

- `acomTrajectory_step`, `acomTrajectory_secondMoment_nonneg`, `acomTrajectory_denom_pos`,
  `acomTrajectory_stationary_invariant`, `acomGradUpdate_mixed_bilinear_invariant`.
- `RmsIterate`, `rmsDomain`, `isOpen_rmsDomain`, `zero_mem_rmsDomain`, `acomRmsMap`,
  `acomRmsMap_isFixedPt_iff`, `acomRmsBlockP`, `acomRmsBlockQTrue`, `acomRmsBlockQPaper`,
  `acomRmsBlockR`, `acomRmsBlockS`, `acomRmsLimitingA`, `acomRmsBlockQ_eq_zero_at_stationary`,
  `one_add_smul_acomRmsLimitingA_eq_blocks`, `acomRmsBlockQ_discrepancy_counterexample`,
  `rmsLinearEquiv`, `hasFDerivAt_acomRmsMap`, `hasFDerivAt_acomRmsMap_at_stationary`.
- `mem_complexifiedSpectrum_acomRmsLimitingA_zeroSum`, `acomRmsLimitingA_hurwitz_zeroSum`,
  `acomRmsMap_frozenZero_local_linear_convergence`, `remark_3_1_counterexample_bilinear`,
  `remark_3_1_counterexample_beta_zero`, `acomRms_convergence_without_hessianXX_negSemidef`,
  `acomRmsMap_frozenZero_dampedBilinear_witness`.

## Source correspondence

- `paper_arxiv.tex:148, 373, 407-454`: `acomTrajectory_step`,
  `acomTrajectory_secondMoment_nonneg`, `acomTrajectory_denom_pos`,
  `acomTrajectory_stationary_invariant`, `acomGradUpdate_mixed_bilinear_invariant`.
- `paper_arxiv.tex:152-236`: `RmsIterate`, `rmsDomain`, `acomRmsMap`, `acomRmsMap_isFixedPt_iff`,
  `acomRmsBlockP..S`, `acomRmsLimitingA`, `hasFDerivAt_acomRmsMap`,
  `hasFDerivAt_acomRmsMap_at_stationary`.
- `paper_arxiv.tex:237-240`: `mem_complexifiedSpectrum_acomRmsLimitingA_zeroSum`,
  `acomRmsLimitingA_hurwitz_zeroSum`, `acomRmsMap_frozenZero_local_linear_convergence`,
  `remark_3_1_counterexample_bilinear`, `remark_3_1_counterexample_beta_zero`,
  `acomRms_convergence_without_hessianXX_negSemidef`,
  `acomRmsMap_frozenZero_dampedBilinear_witness`.

## Formalization Notes

- `paper_arxiv.tex:179, 205, 232`: `(2, 1)` Jacobian blocks write `D_{xy}^2 g` where exact
  differentiation requires `D_{yx}^2 g = (D_{xy}^2 g)ᵀ`; witnessed in `TaylorAndSpectrum.lean`.
- `paper_arxiv.tex:184-188`: off-stationary `Q` writes `-3/2` in place of `-1/2`; witnessed by
  `acomRmsBlockQ_discrepancy_counterexample`.
- `paper_arxiv.tex:163, 238-240`: Remark 3.1 allows `V'` only negative semi-definite and
  `0 ≤ β₁, β₂ ≤ 1`; refuted by `remark_3_1_counterexample_bilinear` and
  `remark_3_1_counterexample_beta_zero`.
- `paper_arxiv.tex:237-238`: claims convergence requires `D_{xx}^2 f ≤ 0` and `D_{yy}^2 f ≥ 0`;
  refuted when `D_{xy}^2 f ≠ 0` by `acomRms_convergence_without_hessianXX_negSemidef`.
-/

public section

namespace Papers.arxiv_2304_10317

open Matrix Filter Asymptotics GameTheory Dynamics
open scoped Topology Gradient InnerProductSpace

section

variable {m n : ℕ} (f g : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ)

/-! ### Part 1: Trajectory Invariants & Mixed-Hessian Independence -/

/-- At iteration `t`, the step counter of `acomTrajectory` equals `t`. -/
@[simp] theorem acomTrajectory_step (α β₁ β₂ ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin m))
    (y₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : (acomTrajectory f α β₁ β₂ ε x₀ y₀ t).step = t :=
  Nat.rec (by rw [acomTrajectory_zero, AcomIterate.init_step]) (fun _ ih ↦ by
    rw [acomTrajectory_succ, acomStep_step, ih]) t

/-- For `0 ≤ β₂ ≤ 1`, the second-moment vectors `(vx, vy)` of `acomTrajectory` remain
componentwise nonnegative at every step `t`. -/
theorem acomTrajectory_secondMoment_nonneg (α β₁ : ℝ) {β₂ : ℝ} (hβ₂_nn : 0 ≤ β₂)
    (hβ₂_le : β₂ ≤ 1) (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin m)) (y₀ : EuclideanSpace ℝ (Fin n))
    (t : ℕ) : (∀ i : Fin m, 0 ≤ (acomTrajectory f α β₁ β₂ ε x₀ y₀ t).vx i) ∧
      (∀ j : Fin n, 0 ≤ (acomTrajectory f α β₁ β₂ ε x₀ y₀ t).vy j) := by
  have h1 : 0 ≤ 1 - β₂ := sub_nonneg.mpr hβ₂_le
  refine Nat.rec (by rw [acomTrajectory_zero]; exact ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩) ?_ t
  intro _ ih
  rw [acomTrajectory_succ]
  exact ⟨fun i ↦ by rw [acomStep_vx]; positivity [ih.1 i],
    fun j ↦ by rw [acomStep_vy]; positivity [ih.2 j]⟩

/-- Under `0 ≤ β₁, β₂ < 1` and `0 < ε`, the bias-correction factors `1 - β_i^{t+1}` and
adaptive step denominators `√(v̂_t + ε)` of `acomStep` are strictly positive (`≥ ε`). -/
theorem acomTrajectory_denom_pos (α : ℝ) {β₁ β₂ ε : ℝ} (hβ₁_nn : 0 ≤ β₁) (hβ₁_lt : β₁ < 1)
    (hβ₂_nn : 0 ≤ β₂) (hβ₂_lt : β₂ < 1) (hε : 0 < ε) (x₀ : EuclideanSpace ℝ (Fin m))
    (y₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    let s' := acomStep f α β₁ β₂ ε (acomTrajectory f α β₁ β₂ ε x₀ y₀ t)
    (0 < 1 - β₁ ^ (t + 1) ∧ 0 < 1 - β₂ ^ (t + 1)) ∧ (∀ i, 0 ≤ s'.vx i / (1 - β₂ ^ (t + 1))) ∧
      (∀ j, 0 ≤ s'.vy j / (1 - β₂ ^ (t + 1))) ∧
      (∀ i, 0 < Real.sqrt (s'.vx i / (1 - β₂ ^ (t + 1))) + ε ∧
        ε ≤ Real.sqrt (s'.vx i / (1 - β₂ ^ (t + 1))) + ε) ∧
      (∀ j, 0 < Real.sqrt (s'.vy j / (1 - β₂ ^ (t + 1))) + ε ∧
        ε ≤ Real.sqrt (s'.vy j / (1 - β₂ ^ (t + 1))) + ε) := by
  have hb2 : 0 < 1 - β₂ ^ (t + 1) := sub_pos.mpr (pow_lt_one₀ hβ₂_nn hβ₂_lt (by omega))
  have hv := acomTrajectory_secondMoment_nonneg f α β₁ hβ₂_nn hβ₂_lt.le ε x₀ y₀ (t + 1)
  rw [acomTrajectory_succ] at hv
  exact ⟨⟨sub_pos.mpr (pow_lt_one₀ hβ₁_nn hβ₁_lt (by omega)), hb2⟩,
    fun i ↦ div_nonneg (hv.1 i) hb2.le, fun j ↦ div_nonneg (hv.2 j) hb2.le,
    fun _ ↦ ⟨by positivity, le_add_of_nonneg_left (by positivity)⟩,
    fun _ ↦ ⟨by positivity, le_add_of_nonneg_left (by positivity)⟩⟩

/-- Any stationary point `(x̄, ȳ)` is an invariant equilibrium of `acomTrajectory`. -/
theorem acomTrajectory_stationary_invariant {f} {xbar : EuclideanSpace ℝ (Fin m)}
    {ybar : EuclideanSpace ℝ (Fin n)} (hgx : ∇ (fun x' ↦ f (x', ybar)) xbar = 0)
    (hgy : ∇ (fun y' ↦ f (xbar, y')) ybar = 0) (α β₁ β₂ ε : ℝ) (t : ℕ) :
    let s := acomTrajectory f α β₁ β₂ ε xbar ybar t
    s.x = xbar ∧ s.xPrev = xbar ∧ s.y = ybar ∧ s.yPrev = ybar ∧ s.mx = 0 ∧ s.vx = 0 ∧ s.my = 0 ∧
      s.vy = 0 := by
  refine Nat.rec (by dsimp only; rw [acomTrajectory_zero]; simp) (fun t ih ↦ ?_) t
  dsimp only at ih ⊢
  rcases ih with ⟨hx, hxP, hy, hyP, hmx, hvx, hmy, hvy⟩
  set s := acomTrajectory f α β₁ β₂ ε xbar ybar t
  rw [acomTrajectory_succ]
  have hdx : acomGradUpdateX f s.x s.y (s.x - s.xPrev).ofLp = 0 := by
    rw [hx, hxP, hy, sub_self, WithLp.ofLp_zero, acomGradUpdateX_zero, gradXVec_def, hgx]; rfl
  have hdy : acomGradUpdateY f s.x s.y (s.y - s.yPrev).ofLp = 0 := by
    rw [hx, hy, hyP, sub_self, WithLp.ofLp_zero, acomGradUpdateY_zero, gradYVec_def, hgy]; rfl
  set s' := acomStep f α β₁ β₂ ε s
  have hm : s'.mx = 0 := by ext; rw [acomStep_mx, hmx, hdx]; simp
  have hv : s'.vx = 0 := by ext; rw [acomStep_vx, hvx, hdx]; simp
  have hn : s'.my = 0 := by ext; rw [acomStep_my, hmy, hdy]; simp
  have hw : s'.vy = 0 := by ext; rw [acomStep_vy, hvy, hdy]; simp
  exact ⟨by ext; rw [acomStep_x_ofLp, hm, hv, hx]; simp, by rw [acomStep_xPrev, hx],
    by ext; rw [acomStep_y_ofLp, hn, hw, hy]; simp, by rw [acomStep_yPrev, hy], hm, hv, hn, hw⟩

/-- Adding `(x' - x)ᵀ M (y' - y)` shifts `hessianXY f x y` by `M` while leaving
`acomGradUpdateX` and `acomGradUpdateY` unchanged. -/
theorem acomGradUpdate_mixed_bilinear_invariant {f} {x : EuclideanSpace ℝ (Fin m)}
    {y : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f (x, y)) (M : Matrix (Fin m) (Fin n) ℝ)
    (Δx : Fin m → ℝ) (Δy : Fin n → ℝ) :
    let fM : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) → ℝ :=
      fun p ↦ f p + (p.1 - x).ofLp ⬝ᵥ (M *ᵥ (p.2 - y).ofLp)
    hessianXY fM x y = hessianXY f x y + M ∧
      acomGradUpdateX fM x y Δx = acomGradUpdateX f x y Δx ∧
      acomGradUpdateY fM x y Δy = acomGradUpdateY f x y Δy := by
  intro fM
  refine ⟨?_,
    by rw [acomGradUpdateX_def, acomGradUpdateX_def, gradXVec_def, gradXVec_def,
      hessianXX_def, hessianXX_def,
      show (fun x' ↦ fM (x', y)) = fun x' ↦ f (x', y) by ext x'; simp [fM]],
    by rw [acomGradUpdateY_def, acomGradUpdateY_def, gradYVec_def, gradYVec_def,
      hessianYY_def, hessianYY_def,
      show (fun y' ↦ fM (x, y')) = fun y' ↦ f (x, y') by ext y'; simp [fM]]⟩
  let L₁ := fun k : Fin m ↦ (EuclideanSpace.proj (𝕜 := ℝ) k).comp (ContinuousLinearMap.fst ℝ
    (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
  let L₂ := fun l : Fin n ↦ (EuclideanSpace.proj (𝕜 := ℝ) l).comp (ContinuousLinearMap.snd ℝ
    (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin n)))
  let ddb := ∑ k, ∑ l, M k l • ((L₂ l).smulRight (L₁ k) + (L₁ k).smulRight (L₂ l))
  have hb_fd : ∀ p, HasFDerivAt (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
      (q.1 - x).ofLp ⬝ᵥ (M *ᵥ (q.2 - y).ofLp)) (ddb p - ddb (x, y)) p := fun p ↦ by
    have hfn : (fun q : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦ (q.1 - x).ofLp ⬝ᵥ
        (M *ᵥ (q.2 - y).ofLp)) = fun q ↦ ∑ k, ∑ l, M k l * ((L₁ k q - x.ofLp k) * (L₂ l q -
        y.ofLp l)) := funext fun _ ↦ (by
      simp only [L₁, L₂, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', EuclideanSpace.coe_proj, dotProduct, mulVec, Finset.mul_sum,
        WithLp.ofLp_sub, Pi.sub_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
    rw [hfn]
    refine (HasFDerivAt.fun_sum fun k _ ↦ HasFDerivAt.fun_sum fun l _ ↦ ((((L₁
      k).hasFDerivAt (x := p)).sub_const (x.ofLp k)).mul ((L₂ l).hasFDerivAt (x := p).sub_const
      (y.ofLp l))).const_mul (M k l)).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ (by
      simp only [ddb, L₁, L₂, sub_apply, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
        Pi.smul_apply, add_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
        ContinuousLinearMap.coe_snd', ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
        EuclideanSpace.coe_proj, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring))
  have hfM2 : HasFDerivAt (fderiv ℝ fM) (fderiv ℝ (fderiv ℝ f) (x, y) + ddb) (x, y) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero |>.hasFDerivAt.add
      ((ddb.hasFDerivAt (x := (x, y))).sub_const (ddb (x, y)))).congr_of_eventuallyEq
      (((hf.eventually (by simp)).mono fun _ hp ↦ hp.differentiableAt (by norm_num)).mono fun p
        hp ↦ (hp.hasFDerivAt.add (hb_fd p)).fderiv)
  ext i j
  rw [hessianXY_apply, Matrix.add_apply, hessianXY_apply, hfM2.fderiv, _root_.add_apply,
    _root_.add_apply, add_right_inj]
  simp [ddb, L₁, L₂]

/-! ### Part 2: ACOM-RMSProp Fixed-Point Map (Fixed-Increment Form) & Domain -/

/-- State space `(x, y, v_x, v_y)` of the fixed-increment ACOM-RMSProp iteration. -/
abbrev RmsIterate (m n : ℕ) :=
  EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) × (Fin m → ℝ) × (Fin n → ℝ)

/-- Open domain where all square-root denominators of `acomRmsMap` are strictly positive. -/
def rmsDomain (m n : ℕ) (ε : ℝ) : Set (RmsIterate m n) :=
  { q | (∀ i : Fin m, 0 < q.2.2.1 i + ε) ∧ (∀ j : Fin n, 0 < q.2.2.2 j + ε) }

theorem rmsDomain_def (m n : ℕ) (ε : ℝ) :
    rmsDomain m n ε = { q | (∀ i, 0 < q.2.2.1 i + ε) ∧ (∀ j, 0 < q.2.2.2 j + ε) } := by rfl

@[simp] theorem mem_rmsDomain_iff {m n : ℕ} {ε : ℝ} {q : RmsIterate m n} :
    q ∈ rmsDomain m n ε ↔ (∀ i, 0 < q.2.2.1 i + ε) ∧ (∀ j, 0 < q.2.2.2 j + ε) := by rfl

/-- `rmsDomain m n ε` is an open subset of `RmsIterate m n`. -/
theorem isOpen_rmsDomain (m n : ℕ) (ε : ℝ) : IsOpen (rmsDomain m n ε) := by
  rw [show rmsDomain m n ε = (⋂ i, { q : RmsIterate m n | 0 < q.2.2.1 i + ε }) ∩ (⋂ j,
      { q : RmsIterate m n | 0 < q.2.2.2 j + ε }) by ext; simp [mem_rmsDomain_iff]]
  exact (isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const (by fun_prop)).inter
    (isOpen_iInter_of_finite fun _ ↦ isOpen_lt continuous_const (by fun_prop))

private lemma zero_moments_mem_rmsDomain (x : EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin n)) {ε : ℝ} (hε : 0 < ε) :
    ((x, y, 0, 0) : RmsIterate m n) ∈ rmsDomain m n ε := ⟨fun _ ↦ by simpa, fun _ ↦ by simpa⟩

/-- When `0 < ε`, the origin `0 : RmsIterate m n` lies in `rmsDomain m n ε`. -/
theorem zero_mem_rmsDomain (m n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (0 : RmsIterate m n) ∈ rmsDomain m n ε := zero_moments_mem_rmsDomain 0 0 hε

/-- Fixed-increment ACOM-RMSProp update map `F(x, y, v_x, v_y)` parameterized by static
increments `(Δx, Δy)`. -/
noncomputable def acomRmsMap (h β₁ β₂ ε : ℝ) (Δx : Fin m → ℝ) (Δy : Fin n → ℝ) (q : RmsIterate m n)
    : RmsIterate m n :=
  (WithLp.toLp 2 fun i ↦ q.1.ofLp i + h * acomGradUpdateX f q.1 q.2.1 Δx i /
      Real.sqrt (q.2.2.1 i + ε),
    WithLp.toLp 2 fun j ↦ q.2.1.ofLp j + h * acomGradUpdateY g q.1 q.2.1 Δy j /
      Real.sqrt (q.2.2.2 j + ε),
    fun i ↦ (1 - β₁) * q.2.2.1 i + β₁ * (acomGradUpdateX f q.1 q.2.1 Δx i) ^ 2,
    fun j ↦ (1 - β₂) * q.2.2.2 j + β₂ * (acomGradUpdateY g q.1 q.2.1 Δy j) ^ 2)

theorem acomRmsMap_def (h β₁ β₂ ε : ℝ) (Δx : Fin m → ℝ) (Δy : Fin n → ℝ) (q : RmsIterate m n) :
    acomRmsMap f g h β₁ β₂ ε Δx Δy q =
      (WithLp.toLp 2 fun i ↦ q.1.ofLp i + h * acomGradUpdateX f q.1 q.2.1 Δx i /
          Real.sqrt (q.2.2.1 i + ε),
        WithLp.toLp 2 fun j ↦ q.2.1.ofLp j + h * acomGradUpdateY g q.1 q.2.1 Δy j /
          Real.sqrt (q.2.2.2 j + ε),
        fun i ↦ (1 - β₁) * q.2.2.1 i + β₁ * (acomGradUpdateX f q.1 q.2.1 Δx i) ^ 2,
        fun j ↦ (1 - β₂) * q.2.2.2 j + β₂ * (acomGradUpdateY g q.1 q.2.1 Δy j) ^ 2) := by rfl

@[simp] theorem acomRmsMap_fst_ofLp (h β₁ β₂ ε : ℝ) (Δx : Fin m → ℝ) (Δy : Fin n → ℝ)
    (q : RmsIterate m n) (i : Fin m) : (acomRmsMap f g h β₁ β₂ ε Δx Δy q).1.ofLp i =
      q.1.ofLp i + h * acomGradUpdateX f q.1 q.2.1 Δx i / Real.sqrt (q.2.2.1 i + ε) := by rfl

@[simp] theorem acomRmsMap_snd_fst_ofLp (h β₁ β₂ ε : ℝ) (Δx : Fin m → ℝ) (Δy : Fin n → ℝ)
    (q : RmsIterate m n) (j : Fin n) : (acomRmsMap f g h β₁ β₂ ε Δx Δy q).2.1.ofLp j =
      q.2.1.ofLp j + h * acomGradUpdateY g q.1 q.2.1 Δy j / Real.sqrt (q.2.2.2 j + ε) := by rfl

@[simp] theorem acomRmsMap_vx (h β₁ β₂ ε : ℝ) (Δx : Fin m → ℝ) (Δy : Fin n → ℝ)
    (q : RmsIterate m n) (i : Fin m) : (acomRmsMap f g h β₁ β₂ ε Δx Δy q).2.2.1 i =
      (1 - β₁) * q.2.2.1 i + β₁ * (acomGradUpdateX f q.1 q.2.1 Δx i) ^ 2 := by rfl

@[simp] theorem acomRmsMap_vy (h β₁ β₂ ε : ℝ) (Δx : Fin m → ℝ) (Δy : Fin n → ℝ)
    (q : RmsIterate m n) (j : Fin n) : (acomRmsMap f g h β₁ β₂ ε Δx Δy q).2.2.2 j =
      (1 - β₂) * q.2.2.2 j + β₂ * (acomGradUpdateY g q.1 q.2.1 Δy j) ^ 2 := by rfl

/-- Fixed-point characterization of the frozen-increment map `acomRmsMap f g h β₁ β₂ ε 0 0` on
`rmsDomain m n ε` when `h ≠ 0`, `0 < β₁`, and `0 < β₂`. -/
theorem acomRmsMap_isFixedPt_iff {h β₁ β₂ ε : ℝ} (hh : h ≠ 0) (hβ₁ : 0 < β₁) (hβ₂ : 0 < β₂)
    {q : RmsIterate m n} (hq : q ∈ rmsDomain m n ε) : Function.IsFixedPt (acomRmsMap f g h β₁ β₂
      ε 0 0) q ↔ twoPlayerVectorField f g (q.1, q.2.1) = 0 ∧ q.2.2.1 = 0 ∧ q.2.2.2 = 0 := by
  rw [mem_rmsDomain_iff] at hq
  refine ⟨fun hfix ↦ ?_, fun ⟨hv0, hvx0, hvy0⟩ ↦ ?_⟩
  · have hgx : ∀ i, gradXVec f q.1 q.2.1 i = 0 := fun i ↦ by
      have hi := congrArg (fun r : RmsIterate m n ↦ r.1.ofLp i) hfix
      simp only [acomRmsMap_fst_ofLp, acomGradUpdateX_zero, add_eq_left, div_eq_zero_iff,
        mul_eq_zero] at hi
      exact (hi.resolve_right (Real.sqrt_ne_zero'.mpr (hq.1 i))).resolve_left hh
    have hgy : ∀ j, gradYVec g q.1 q.2.1 j = 0 := fun j ↦ by
      have hj := congrArg (fun r : RmsIterate m n ↦ r.2.1.ofLp j) hfix
      simp only [acomRmsMap_snd_fst_ofLp, acomGradUpdateY_zero, add_eq_left, div_eq_zero_iff,
        mul_eq_zero] at hj
      exact (hj.resolve_right (Real.sqrt_ne_zero'.mpr (hq.2 j))).resolve_left hh
    exact ⟨Prod.ext (by ext i; rw [twoPlayerVectorField_fst, ← gradXVec_apply, hgx i]; simp)
      (by ext j; rw [twoPlayerVectorField_snd, ← gradYVec_apply, hgy j]; simp),
      funext fun i ↦ by
        have hi := congrArg (fun r : RmsIterate m n ↦ r.2.2.1 i) hfix
        rw [acomRmsMap_vx, acomGradUpdateX_zero, hgx i] at hi
        simp at hi ⊢; nlinarith,
      funext fun j ↦ by
        have hj := congrArg (fun r : RmsIterate m n ↦ r.2.2.2 j) hfix
        rw [acomRmsMap_vy, acomGradUpdateY_zero, hgy j] at hj
        simp at hj ⊢; nlinarith⟩
  · have hgx : ∀ i, gradXVec f q.1 q.2.1 i = 0 := fun _ ↦ by
      rw [gradXVec_apply, ← twoPlayerVectorField_fst f g (q.1, q.2.1), hv0]; rfl
    have hgy : ∀ j, gradYVec g q.1 q.2.1 j = 0 := fun _ ↦ by
      rw [gradYVec_apply, ← twoPlayerVectorField_snd f g (q.1, q.2.1), hv0]; rfl
    exact Prod.ext (by ext i; rw [acomRmsMap_fst_ofLp, acomGradUpdateX_zero, hgx i]; simp)
      (Prod.ext (by ext j; rw [acomRmsMap_snd_fst_ofLp, acomGradUpdateY_zero, hgy j]; simp)
        (Prod.ext (by ext i; rw [acomRmsMap_vx, acomGradUpdateX_zero, hgx i, hvx0]; simp)
          (by ext j; rw [acomRmsMap_vy, acomGradUpdateY_zero, hgy j, hvy0]; simp)))

/-! ### Part 3: Jacobian Blocks `(P, Q, R, S)`, Full `C^3` Derivative & Stationary Linearization -/

section Blocks

variable (h β₁ β₂ ε : ℝ) (x : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin n))
  (vx : Fin m → ℝ) (vy : Fin n → ℝ) (Δx : Fin m → ℝ) (Δy : Fin n → ℝ)

/-- Top-left Jacobian block `P` of `acomRmsMap`. -/
noncomputable def acomRmsBlockP : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  fromBlocks
    (1 + of fun i k ↦ h * (hessianXX f x y i k +
      fderiv ℝ (fun x' ↦ (hessianXX f x' y *ᵥ Δx) i) x (EuclideanSpace.single k 1)) /
        Real.sqrt (vx i + ε))
    (of fun i l ↦ h * (hessianXY f x y i l +
      fderiv ℝ (fun y' ↦ (hessianXX f x y' *ᵥ Δx) i) y (EuclideanSpace.single l 1)) /
        Real.sqrt (vx i + ε))
    (of fun j k ↦ h * (hessianYX g x y j k +
      fderiv ℝ (fun x' ↦ (hessianYY g x' y *ᵥ Δy) j) x (EuclideanSpace.single k 1)) /
        Real.sqrt (vy j + ε))
    (1 + of fun j l ↦ h * (hessianYY g x y j l +
      fderiv ℝ (fun y' ↦ (hessianYY g x y' *ᵥ Δy) j) y (EuclideanSpace.single l 1)) /
        Real.sqrt (vy j + ε))

theorem acomRmsBlockP_def : acomRmsBlockP f g h ε x y vx vy Δx Δy =
    fromBlocks
      (1 + of fun i k ↦ h * (hessianXX f x y i k +
        fderiv ℝ (fun x' ↦ (hessianXX f x' y *ᵥ Δx) i) x (EuclideanSpace.single k 1)) /
          Real.sqrt (vx i + ε))
      (of fun i l ↦ h * (hessianXY f x y i l +
        fderiv ℝ (fun y' ↦ (hessianXX f x y' *ᵥ Δx) i) y (EuclideanSpace.single l 1)) /
          Real.sqrt (vx i + ε))
      (of fun j k ↦ h * (hessianYX g x y j k +
        fderiv ℝ (fun x' ↦ (hessianYY g x' y *ᵥ Δy) j) x (EuclideanSpace.single k 1)) /
          Real.sqrt (vy j + ε))
      (1 + of fun j l ↦ h * (hessianYY g x y j l +
        fderiv ℝ (fun y' ↦ (hessianYY g x y' *ᵥ Δy) j) y (EuclideanSpace.single l 1)) /
          Real.sqrt (vy j + ε)) := by rfl

/-- True off-stationary Jacobian block `Q` of `acomRmsMap` carrying exact coefficient `-1/2`. -/
noncomputable def acomRmsBlockQTrue : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := fromBlocks
  (diagonal fun i ↦ -(h * acomGradUpdateX f x y Δx i) / (2 * (vx i + ε) ^ ((3 : ℝ) / 2))) 0 0
  (diagonal fun j ↦ -(h * acomGradUpdateY g x y Δy j) / (2 * (vy j + ε) ^ ((3 : ℝ) / 2)))

theorem acomRmsBlockQTrue_def : acomRmsBlockQTrue f g h ε x y vx vy Δx Δy = fromBlocks
    (diagonal fun i ↦ -(h * acomGradUpdateX f x y Δx i) / (2 * (vx i + ε) ^ ((3 : ℝ) / 2))) 0 0
    (diagonal fun j ↦ -(h * acomGradUpdateY g x y Δy j) / (2 * (vy j + ε) ^ ((3 : ℝ) / 2))) :=
  by rfl

/-- Candidate off-stationary Jacobian block `Q` carrying coefficient `-3/2` instead of `-1/2`. -/
noncomputable def acomRmsBlockQPaper : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := fromBlocks
  (diagonal fun i ↦ -(3 * h * acomGradUpdateX f x y Δx i) / (2 * (vx i + ε) ^ ((3 : ℝ) / 2))) 0
  0 (diagonal fun j ↦ -(3 * h * acomGradUpdateY g x y Δy j) / (2 * (vy j + ε) ^ ((3 : ℝ) / 2)))

theorem acomRmsBlockQPaper_def : acomRmsBlockQPaper f g h ε x y vx vy Δx Δy = fromBlocks
    (diagonal fun i ↦ -(3 * h * acomGradUpdateX f x y Δx i) / (2 * (vx i + ε) ^ ((3 : ℝ) / 2))) 0
    0 (diagonal fun j ↦ -(3 * h * acomGradUpdateY g x y Δy j) / (2 * (vy j + ε) ^ ((3 : ℝ) / 2)))
    := by rfl

/-- Bottom-left Jacobian block `R` of `acomRmsMap`. -/
noncomputable def acomRmsBlockR : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ := fromBlocks
  (of fun i k ↦ 2 * β₁ * acomGradUpdateX f x y Δx i * (hessianXX f x y i k +
    fderiv ℝ (fun x' ↦ (hessianXX f x' y *ᵥ Δx) i) x (EuclideanSpace.single k 1)))
  (of fun i l ↦ 2 * β₁ * acomGradUpdateX f x y Δx i * (hessianXY f x y i l +
    fderiv ℝ (fun y' ↦ (hessianXX f x y' *ᵥ Δx) i) y (EuclideanSpace.single l 1)))
  (of fun j k ↦ 2 * β₂ * acomGradUpdateY g x y Δy j * (hessianYX g x y j k +
    fderiv ℝ (fun x' ↦ (hessianYY g x' y *ᵥ Δy) j) x (EuclideanSpace.single k 1)))
  (of fun j l ↦ 2 * β₂ * acomGradUpdateY g x y Δy j * (hessianYY g x y j l +
    fderiv ℝ (fun y' ↦ (hessianYY g x y' *ᵥ Δy) j) y (EuclideanSpace.single l 1)))

theorem acomRmsBlockR_def : acomRmsBlockR f g β₁ β₂ x y Δx Δy = fromBlocks
    (of fun i k ↦ 2 * β₁ * acomGradUpdateX f x y Δx i * (hessianXX f x y i k +
      fderiv ℝ (fun x' ↦ (hessianXX f x' y *ᵥ Δx) i) x (EuclideanSpace.single k 1)))
    (of fun i l ↦ 2 * β₁ * acomGradUpdateX f x y Δx i * (hessianXY f x y i l +
      fderiv ℝ (fun y' ↦ (hessianXX f x y' *ᵥ Δx) i) y (EuclideanSpace.single l 1)))
    (of fun j k ↦ 2 * β₂ * acomGradUpdateY g x y Δy j * (hessianYX g x y j k +
      fderiv ℝ (fun x' ↦ (hessianYY g x' y *ᵥ Δy) j) x (EuclideanSpace.single k 1)))
    (of fun j l ↦ 2 * β₂ * acomGradUpdateY g x y Δy j * (hessianYY g x y j l +
      fderiv ℝ (fun y' ↦ (hessianYY g x y' *ᵥ Δy) j) y (EuclideanSpace.single l 1))) := by rfl

end Blocks

/-- Bottom-right Jacobian block `S = diag((1 - β₁) I_m, (1 - β₂) I_n)` of `acomRmsMap`. -/
def acomRmsBlockS (m n : ℕ) (β₁ β₂ : ℝ) : Matrix (Fin m ⊕ Fin n) (Fin m ⊕ Fin n) ℝ :=
  fromBlocks ((1 - β₁) • 1) 0 0 ((1 - β₂) • 1)

theorem acomRmsBlockS_def (m n : ℕ) (β₁ β₂ : ℝ) :
    acomRmsBlockS m n β₁ β₂ = fromBlocks ((1 - β₁) • 1) 0 0 ((1 - β₂) • 1) := by rfl

/-- Stationary limiting matrix `A` in `I + h A` for the frozen-increment (`Δx = 0, Δy = 0`)
ACOM-RMSProp linearization. -/
noncomputable def acomRmsLimitingA (h β₁ β₂ ε : ℝ) (xbar : EuclideanSpace ℝ (Fin m))
    (ybar : EuclideanSpace ℝ (Fin n)) : Matrix ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n))
      ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n)) ℝ :=
  fromBlocks ((1 / Real.sqrt ε) • twoPlayerJacobian f g xbar ybar) 0 0
    (fromBlocks ((-(β₁ / h)) • 1) 0 0 ((-(β₂ / h)) • 1))

theorem acomRmsLimitingA_def (h β₁ β₂ ε : ℝ) (xbar : EuclideanSpace ℝ (Fin m))
    (ybar : EuclideanSpace ℝ (Fin n)) :
    acomRmsLimitingA f g h β₁ β₂ ε xbar ybar =
      fromBlocks ((1 / Real.sqrt ε) • twoPlayerJacobian f g xbar ybar) 0 0
        (fromBlocks ((-(β₁ / h)) • 1) 0 0 ((-(β₂ / h)) • 1)) := by rfl

/-- `acomRmsBlockQTrue`, `acomRmsBlockQPaper`, and `acomRmsBlockR` vanish at any stationary point
`(x̄, ȳ)` when `Δx = 0, Δy = 0`. -/
theorem acomRmsBlockQ_eq_zero_at_stationary {f g} {xbar : EuclideanSpace ℝ (Fin m)}
    {ybar : EuclideanSpace ℝ (Fin n)} (hv0 : twoPlayerVectorField f g (xbar, ybar) = 0)
    (h β₁ β₂ ε : ℝ) (vx : Fin m → ℝ) (vy : Fin n → ℝ) :
    acomRmsBlockQTrue f g h ε xbar ybar vx vy 0 0 = 0 ∧
      acomRmsBlockQPaper f g h ε xbar ybar vx vy 0 0 = 0 ∧
      acomRmsBlockR f g β₁ β₂ xbar ybar 0 0 = 0 := by
  have hgx : ∀ i, (∇ (fun x' ↦ f (x', ybar)) xbar).ofLp i = 0 := fun _ ↦ by
    rw [← twoPlayerVectorField_fst f g (xbar, ybar), hv0]; rfl
  have hgy : ∀ j, (∇ (fun y' ↦ g (xbar, y')) ybar).ofLp j = 0 := fun _ ↦ by
    rw [← twoPlayerVectorField_snd f g (xbar, ybar), hv0]; rfl
  exact ⟨by rw [acomRmsBlockQTrue_def]; ext (_ | _) (_ | _) <;> simp [diagonal, hgx, hgy],
    by rw [acomRmsBlockQPaper_def]; ext (_ | _) (_ | _) <;> simp [diagonal, hgx, hgy],
    by rw [acomRmsBlockR_def]; ext (_ | _) (_ | _) <;> simp [hgx, hgy]⟩

/-- Stationary block decomposition `I + h A = [[P, Q], [R, S]]` at `(x̄, ȳ, 0, 0)` with
`Δx = 0, Δy = 0`. -/
theorem one_add_smul_acomRmsLimitingA_eq_blocks {f g} {xbar : EuclideanSpace ℝ (Fin m)}
    {ybar : EuclideanSpace ℝ (Fin n)} (hv0 : twoPlayerVectorField f g (xbar, ybar) = 0)
    {h : ℝ} (hh : h ≠ 0) (β₁ β₂ ε : ℝ) : 1 + h • acomRmsLimitingA f g h β₁ β₂ ε xbar ybar =
      fromBlocks (acomRmsBlockP f g h ε xbar ybar 0 0 0 0)
        (acomRmsBlockQTrue f g h ε xbar ybar 0 0 0 0)
        (acomRmsBlockR f g β₁ β₂ xbar ybar 0 0) (acomRmsBlockS m n β₁ β₂) := by
  rcases acomRmsBlockQ_eq_zero_at_stationary hv0 h β₁ β₂ ε 0 0 with ⟨hQ, _, hR⟩
  rw [hQ, hR, acomRmsLimitingA_def, twoPlayerJacobian_def, acomRmsBlockP_def, acomRmsBlockS_def]
  ext ((i | j) | (i | j)) ((k | l) | (k | l)) <;> simp only [fromBlocks_apply₁₁,
    fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, of_apply, mulVec_zero, Pi.zero_apply,
    fderiv_const_apply, _root_.zero_apply, add_zero, zero_add, smul_eq_mul, div_eq_mul_inv,
    Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte]
  all_goals first | (split_ifs <;> first | (field_simp [hh]; ring) | ring) | ring

private lemma dampedBilinear_props : ContDiff ℝ 2 dampedBilinearPayoff ∧ gradXVec
    dampedBilinearPayoff (EuclideanSpace.single 0 1) 0 0 = -1 ∧ hessianXX dampedBilinearPayoff 0 0
    = -1 ∧ hessianYY dampedBilinearPayoff 0 0 = 1 ∧ hessianXY dampedBilinearPayoff 0 0 = 1 := by
  let e₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let L₁ := e₀.comp (ContinuousLinearMap.fst ℝ _ (EuclideanSpace ℝ (Fin 1)))
  let L₂ := e₀.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) _)
  let H := (-L₁ + L₂).smulRight L₁ + (L₁ + L₂).smulRight L₂
  have hf_eq : dampedBilinearPayoff = fun p ↦ -(1 / 2 : ℝ) * (L₁ p) ^ 2 + L₁ p * L₂ p +
      (1 / 2 : ℝ) * (L₂ p) ^ 2 := by ext p; simp [L₁, L₂, e₀, dampedBilinearPayoff_def]
  have hC2 : ContDiff ℝ 2 dampedBilinearPayoff := by rw [hf_eq]; fun_prop
  have hfd2 : fderiv ℝ (fderiv ℝ dampedBilinearPayoff) (0, 0) = H := by
    rw [show fderiv ℝ dampedBilinearPayoff = H from funext fun p ↦ (by
      rw [hf_eq]
      exact (((((L₁.hasFDerivAt (x := p)).pow 2).const_mul (-(1 / 2 : ℝ))).add
        ((L₁.hasFDerivAt (x := p)).mul (L₂.hasFDerivAt (x := p)))).add (((L₂.hasFDerivAt (x :=
        p)).pow 2).const_mul (1 / 2 : ℝ))).congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by
        simp [H, L₁, L₂, e₀]; ring) |>.fderiv)]
    exact H.hasFDerivAt.fderiv
  have hfx1 : HasFDerivAt (fun x' ↦ dampedBilinearPayoff (x', 0)) (-e₀)
      (EuclideanSpace.single 0 1) := (((e₀.hasFDerivAt (x := _)).pow 2).const_mul (-(1 / 2 : ℝ)))
    |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by simp [e₀, dampedBilinearPayoff_def])
    |>.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [e₀])
  refine ⟨hC2, ?_,
    by ext i k; fin_cases i; fin_cases k
       simpa [hfd2, H, L₁, L₂, e₀] using
         (gradXVec_fderiv_apply (hC2.contDiffAt (x := (0, 0))) 0
           (EuclideanSpace.single 0 1, 0)).symm,
    by ext j l; fin_cases j; fin_cases l
       simpa [hfd2, H, L₁, L₂, e₀] using
         (gradYVec_fderiv_apply (hC2.contDiffAt (x := (0, 0))) 0
           (0, EuclideanSpace.single 0 1)).symm,
    by ext i j; fin_cases i; fin_cases j; simp [hessianXY_apply, hfd2, H, L₁, L₂, e₀]⟩
  have hin : (∇ (fun x' ↦ dampedBilinearPayoff (x', 0)) (EuclideanSpace.single 0 1)).ofLp 0 =
      ⟪∇ (fun x' ↦ dampedBilinearPayoff (x', 0)) (EuclideanSpace.single 0 1),
        EuclideanSpace.single 0 (1 : ℝ)⟫_ℝ := by
    simpa using (EuclideanSpace.inner_single_right (0 : Fin 1) (1 : ℝ)
      (∇ (fun x' ↦ dampedBilinearPayoff (x', 0)) (EuclideanSpace.single 0 1))).symm
  rw [gradXVec_apply, hin, gradient, InnerProductSpace.toDual_symm_apply, hfx1.fderiv]; simp [e₀]

/-- Off-stationary `v_{x,0}`-derivative discrepancy on `dampedBilinearPayoff`: the true
derivative equals `acomRmsBlockQTrue ... = 1/2`, whereas `acomRmsBlockQPaper ... = 3/2`. -/
theorem acomRmsBlockQ_discrepancy_counterexample : let f := dampedBilinearPayoff
    let g : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ -f p
    let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let y : EuclideanSpace ℝ (Fin 1) := 0
    let vx : Fin 1 → ℝ := 0
    let vy : Fin 1 → ℝ := 0
    ((x, y, vx, vy) : RmsIterate 1 1) ∈ rmsDomain 1 1 1 ∧
      HasDerivAt (fun t : ℝ ↦ ((acomRmsMap f g 1 (1 / 2) (1 / 2) 1 0 0
        (x, y, fun _ ↦ t, vy)).1).ofLp 0)
        (acomRmsBlockQTrue f g 1 1 x y vx vy 0 0 (Sum.inl 0) (Sum.inl 0)) 0 ∧
      acomRmsBlockQTrue f g 1 1 x y vx vy 0 0 (Sum.inl 0) (Sum.inl 0) ≠
        acomRmsBlockQPaper f g 1 1 x y vx vy 0 0 (Sum.inl 0) (Sum.inl 0) := by
  intro f g x y vx vy
  have hgx : gradXVec f x y 0 = -1 := dampedBilinear_props.2.1
  have hQt : acomRmsBlockQTrue f g 1 1 x y vx vy 0 0 (Sum.inl 0) (Sum.inl 0) = 1 / 2 := by
    rw [acomRmsBlockQTrue_def, fromBlocks_apply₁₁, diagonal_apply_eq, acomGradUpdateX_zero, hgx]
    simp [vx]
  have hQp : acomRmsBlockQPaper f g 1 1 x y vx vy 0 0 (Sum.inl 0) (Sum.inl 0) = 3 / 2 := by
    rw [acomRmsBlockQPaper_def, fromBlocks_apply₁₁, diagonal_apply_eq, acomGradUpdateX_zero, hgx]
    simp [vx]
  refine ⟨zero_moments_mem_rmsDomain x y zero_lt_one, ?_, by rw [hQt, hQp]; norm_num⟩
  rw [hQt]
  exact ((HasDerivAt.const_add 1 ((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).div (((hasDerivAt_id
    (0 : ℝ)).add_const (1 : ℝ)).sqrt (by norm_num)) (by norm_num))).congr_deriv (by
    norm_num)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ (by
      dsimp only; rw [acomRmsMap_fst_ofLp, acomGradUpdateX_zero, hgx]; simp [x]))

/-- Canonical linear equivalence `RmsIterate m n ≃ₗ[ℝ] ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n) → ℝ)`.
-/
def rmsLinearEquiv (m n : ℕ) : RmsIterate m n ≃ₗ[ℝ] ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n) → ℝ) where
  toFun q := Sum.elim (Sum.elim q.1.ofLp q.2.1.ofLp) (Sum.elim q.2.2.1 q.2.2.2)
  invFun w := (WithLp.toLp 2 (w ∘ Sum.inl ∘ Sum.inl), WithLp.toLp 2 (w ∘ Sum.inl ∘ Sum.inr), w ∘
    Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr)
  map_add' _ _ := by ext ((_ | _) | (_ | _)) <;> rfl
  map_smul' _ _ := by ext ((_ | _) | (_ | _)) <;> rfl
  left_inv _ := by rfl
  right_inv _ := by ext ((_ | _) | (_ | _)) <;> rfl

theorem rmsLinearEquiv_def (m n : ℕ) (q : RmsIterate m n) : rmsLinearEquiv m n q =
    Sum.elim (Sum.elim q.1.ofLp q.2.1.ofLp) (Sum.elim q.2.2.1 q.2.2.2) := by rfl

@[simp] theorem rmsLinearEquiv_apply (m n : ℕ) (q : RmsIterate m n) : (rmsLinearEquiv m n :
    RmsIterate m n → ((Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n) → ℝ)) q = Sum.elim (Sum.elim q.1.ofLp
    q.2.1.ofLp) (Sum.elim q.2.2.1 q.2.2.2) := by rfl

@[simp] theorem rmsLinearEquiv_symm_apply (m n : ℕ) (w : (Fin m ⊕ Fin n) ⊕ (Fin m ⊕ Fin n) → ℝ) :
    (rmsLinearEquiv m n).symm w = (WithLp.toLp 2 (w ∘ Sum.inl ∘ Sum.inl),
      WithLp.toLp 2 (w ∘ Sum.inl ∘ Sum.inr), w ∘ Sum.inr ∘ Sum.inl, w ∘ Sum.inr ∘ Sum.inr) := by rfl

/-- Full `C^3` Fréchet derivative of `acomRmsMap f g h β₁ β₂ ε Δx Δy` at any point
`q ∈ rmsDomain m n ε` and arbitrary `(Δx, Δy)`, matching `[[P, QTrue], [R, S]]`. -/
theorem hasFDerivAt_acomRmsMap {f g} {h β₁ β₂ ε : ℝ} (Δx : Fin m → ℝ) (Δy : Fin n → ℝ)
    {q : RmsIterate m n} (hq : q ∈ rmsDomain m n ε)
    (hf : ContDiffAt ℝ 3 f (q.1, q.2.1)) (hg : ContDiffAt ℝ 3 g (q.1, q.2.1)) :
    ∃ L : RmsIterate m n →L[ℝ] RmsIterate m n,
      HasFDerivAt (acomRmsMap f g h β₁ β₂ ε Δx Δy) L q ∧
        (rmsLinearEquiv m n).conj L.toLinearMap = toLin' (fromBlocks
          (acomRmsBlockP f g h ε q.1 q.2.1 q.2.2.1 q.2.2.2 Δx Δy)
          (acomRmsBlockQTrue f g h ε q.1 q.2.1 q.2.2.1 q.2.2.2 Δx Δy)
          (acomRmsBlockR f g β₁ β₂ q.1 q.2.1 Δx Δy)
          (acomRmsBlockS m n β₁ β₂)) := by
  rw [mem_rmsDomain_iff] at hq
  let e := (rmsLinearEquiv m n).toContinuousLinearEquiv
  let M := fromBlocks (acomRmsBlockP f g h ε q.1 q.2.1 q.2.2.1 q.2.2.2 Δx Δy)
    (acomRmsBlockQTrue f g h ε q.1 q.2.1 q.2.2.1 q.2.2.2 Δx Δy)
    (acomRmsBlockR f g β₁ β₂ q.1 q.2.1 Δx Δy) (acomRmsBlockS m n β₁ β₂)
  let Mclm := (toLin' M).toContinuousLinearMap
  let L := e.symm.toContinuousLinearMap.comp (Mclm.comp e.toContinuousLinearMap)
  let cCoord := fun idx ↦ (ContinuousLinearMap.proj idx).comp e.toContinuousLinearMap
  let pXY : RmsIterate m n →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hinv_sqrt : ∀ (idxV) (ha : 0 < cCoord idxV q + ε), HasFDerivAt
      (fun r ↦ (Real.sqrt (cCoord idxV r + ε))⁻¹)
      ((-(1 / 2 : ℝ) * ((cCoord idxV q + ε) ^ ((3 : ℝ) / 2))⁻¹) • cCoord idxV) q :=
    fun idxV ha ↦ by
      have ha_ne : cCoord idxV q + ε ≠ 0 := ha.ne'
      have hderiv := (Real.hasDerivAt_rpow_const (p := -(1 / 2 : ℝ))
        (Or.inl ha_ne)).comp_hasFDerivAt q ((cCoord idxV).hasFDerivAt.add_const ε)
      have hev : (fun r ↦ (Real.sqrt (cCoord idxV r + ε))⁻¹) =ᶠ[𝓝 q]
          fun r ↦ (cCoord idxV r + ε) ^ (-(1 / 2 : ℝ)) := by
        have hpos_ev : ∀ᶠ r in 𝓝 q, 0 < cCoord idxV r + ε :=
          ((cCoord idxV).continuous.add continuous_const).continuousAt.eventually
            (Ioi_mem_nhds ha)
        refine hpos_ev.mono fun r hr ↦ ?_
        dsimp only
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hr.le]
      have hexp : -(1 / 2 : ℝ) - 1 = -((3 : ℝ) / 2) := by norm_num
      refine (hderiv.congr_of_eventuallyEq hev).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [_root_.smul_apply, smul_eq_mul, hexp, Real.rpow_neg ha.le]
  have hstep : ∀ {u : RmsIterate m n → ℝ} {du : RmsIterate m n →L[ℝ] ℝ} (idxV),
      0 < cCoord idxV q + ε → HasFDerivAt u du q → HasFDerivAt
      (fun r ↦ h * u r / Real.sqrt (cCoord idxV r + ε))
      ((h / Real.sqrt (cCoord idxV q + ε)) • du +
        (-(h * u q) / (2 * (cCoord idxV q + ε) ^ ((3 : ℝ) / 2))) • cCoord idxV) q :=
    fun {u du} idxV ha hdu ↦ by
      have hmul := (hdu.const_mul h).mul (hinv_sqrt idxV ha)
      refine (hmul.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦
        (div_eq_mul_inv _ _).symm)).congr_fderiv (ContinuousLinearMap.ext fun w ↦ ?_)
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
      ring
  have he : ∀ r, e r = rmsLinearEquiv m n r := fun _ ↦ rfl
  have hc : ∀ idx r, cCoord idx r = rmsLinearEquiv m n r idx := fun _ _ ↦ rfl
  have hpXY : ∀ r, pXY r = (r.1, r.2.1) := fun _ ↦ rfl
  have hcoord : ∀ idx (u : RmsIterate m n → ℝ) {u' : RmsIterate m n →L[ℝ] ℝ}, HasFDerivAt u u' q →
      (∀ r, e (acomRmsMap f g h β₁ β₂ ε Δx Δy r) idx = u r) →
      (∀ w, u' w = (M *ᵥ rmsLinearEquiv m n w) idx) →
      HasFDerivAt (fun r ↦ e (acomRmsMap f g h β₁ β₂ ε Δx Δy r) idx)
        ((ContinuousLinearMap.proj idx).comp (Mclm.comp e.toContinuousLinearMap)) q :=
    fun _ _ _ hu heq hlin ↦ (hu.congr_of_eventuallyEq (Eventually.of_forall heq)).congr_fderiv
      (ContinuousLinearMap.ext hlin)
  have hpi : HasFDerivAt (fun r ↦ e (acomRmsMap f g h β₁ β₂ ε Δx Δy r))
      (Mclm.comp e.toContinuousLinearMap) q := by
    rw [show Mclm.comp e.toContinuousLinearMap = ContinuousLinearMap.pi fun idx ↦
        (ContinuousLinearMap.proj idx).comp (Mclm.comp e.toContinuousLinearMap) from
      ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ rfl]
    refine hasFDerivAt_pi.mpr fun idx ↦ ?_
    rcases idx with (i | j) | (i | j)
    · rcases hasFDerivAt_acomGradUpdateX hf Δx i with ⟨Lgx, hLgx, hLgx_eval⟩
      have hdu := hLgx.comp q pXY.hasFDerivAt
      refine hcoord _ _ ((cCoord (Sum.inl (Sum.inl i))).hasFDerivAt.add
        (hstep (Sum.inr (Sum.inl i)) (hq.1 i) hdu))
        (fun _ ↦ by simp [he, hpXY, hc, rmsLinearEquiv_apply]) fun w ↦ ?_
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        Function.comp_apply, hpXY, hc, M, fromBlocks_mulVec, acomRmsBlockP_def,
        acomRmsBlockQTrue_def, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, add_mulVec, one_mulVec,
        zero_mulVec, add_zero, mulVec_diagonal, Sum.elim_comp_inl, Sum.elim_comp_inr,
        rmsLinearEquiv_apply]
      rw [hLgx_eval (w.1, w.2.1)]
      simp only [mulVec, dotProduct, of_apply, mul_add, Finset.mul_sum]
      rw [← add_assoc, ← add_assoc]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
        (Finset.sum_congr rfl fun _ _ ↦ by ring)) (Finset.sum_congr rfl fun _ _ ↦ by ring)) rfl
    · rcases hasFDerivAt_acomGradUpdateY hg Δy j with ⟨Lgy, hLgy, hLgy_eval⟩
      have hdu := hLgy.comp q pXY.hasFDerivAt
      refine hcoord _ _ ((cCoord (Sum.inl (Sum.inr j))).hasFDerivAt.add
        (hstep (Sum.inr (Sum.inr j)) (hq.2 j) hdu))
        (fun _ ↦ by simp [he, hpXY, hc, rmsLinearEquiv_apply]) fun w ↦ ?_
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        Function.comp_apply, hpXY, hc, M, fromBlocks_mulVec, acomRmsBlockP_def,
        acomRmsBlockQTrue_def, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, add_mulVec, one_mulVec,
        zero_mulVec, zero_add, mulVec_diagonal, Sum.elim_comp_inl, Sum.elim_comp_inr,
        rmsLinearEquiv_apply]
      rw [hLgy_eval (w.1, w.2.1)]
      simp only [mulVec, dotProduct, of_apply, mul_add, Finset.mul_sum]
      rw [← add_assoc, add_left_comm (w.2.1.ofLp j)]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ by ring)
        (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun _ _ ↦ by ring))) rfl
    · rcases hasFDerivAt_acomGradUpdateX hf Δx i with ⟨Lgx, hLgx, hLgx_eval⟩
      have hdu := hLgx.comp q pXY.hasFDerivAt
      refine hcoord _ _ (((cCoord (Sum.inr (Sum.inl i))).hasFDerivAt.const_mul (1 - β₁)).add
        ((hdu.pow 2).const_mul β₁))
        (fun _ ↦ by simp [he, hpXY, hc, rmsLinearEquiv_apply]) fun w ↦ ?_
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        Function.comp_apply, hpXY, hc, M, fromBlocks_mulVec, acomRmsBlockR_def, acomRmsBlockS_def,
        Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, zero_mulVec, add_zero, smul_mulVec,
        one_mulVec, Sum.elim_comp_inl, Sum.elim_comp_inr, rmsLinearEquiv_apply]
      rw [hLgx_eval (w.1, w.2.1)]
      simp only [mulVec, dotProduct, of_apply, mul_add, add_mul, Finset.mul_sum, nsmul_eq_mul,
        show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]
      rw [add_comm ((1 - β₁) * w.2.2.1 i)]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)) rfl
    · rcases hasFDerivAt_acomGradUpdateY hg Δy j with ⟨Lgy, hLgy, hLgy_eval⟩
      have hdu := hLgy.comp q pXY.hasFDerivAt
      refine hcoord _ _ (((cCoord (Sum.inr (Sum.inr j))).hasFDerivAt.const_mul (1 - β₂)).add
        ((hdu.pow 2).const_mul β₂))
        (fun _ ↦ by simp [he, hpXY, hc, rmsLinearEquiv_apply]) fun w ↦ ?_
      simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        Function.comp_apply, hpXY, hc, M, fromBlocks_mulVec, acomRmsBlockR_def, acomRmsBlockS_def,
        Sum.elim_inr, Pi.add_apply, Pi.smul_apply, zero_mulVec, zero_add, smul_mulVec, one_mulVec,
        Sum.elim_comp_inl, Sum.elim_comp_inr, rmsLinearEquiv_apply]
      rw [hLgy_eval (w.1, w.2.1)]
      simp only [mulVec, dotProduct, of_apply, mul_add, add_mul, Finset.mul_sum, nsmul_eq_mul,
        show (2 : ℕ) - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]
      rw [add_comm ((1 - β₂) * w.2.2.2 j)]
      refine congrArg₂ (· + ·) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun _ _ ↦ by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)) rfl
  refine ⟨L, (e.symm.toContinuousLinearMap.hasFDerivAt.comp q hpi).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (e.symm_apply_apply _).symm), LinearMap.ext fun w ↦ ?_⟩
  rw [LinearEquiv.conj_apply]
  change rmsLinearEquiv m n ((rmsLinearEquiv m n).symm (Mclm
    (rmsLinearEquiv m n ((rmsLinearEquiv m n).symm w)))) = toLin' M w
  simp only [LinearEquiv.apply_symm_apply]; rfl

/-- Exact `C^2` Fréchet derivative of the frozen-increment map `acomRmsMap f g h β₁ β₂ ε 0 0`
at a stationary equilibrium `(x̄, ȳ, 0, 0)`, equal to `I + h acomRmsLimitingA`. -/
theorem hasFDerivAt_acomRmsMap_at_stationary {f g} {xbar : EuclideanSpace ℝ (Fin m)}
    {ybar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f (xbar, ybar))
    (hg : ContDiffAt ℝ 2 g (xbar, ybar)) (hv0 : twoPlayerVectorField f g (xbar, ybar) = 0)
    {h : ℝ} (hh : h ≠ 0) (β₁ β₂ : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ L : RmsIterate m n →L[ℝ]
      RmsIterate m n, HasFDerivAt (acomRmsMap f g h β₁ β₂ ε 0 0) L (xbar, ybar, 0, 0) ∧
        (rmsLinearEquiv m n).conj L.toLinearMap =
          toLin' (1 + h • acomRmsLimitingA f g h β₁ β₂ ε xbar ybar) := by
  let q₀ : RmsIterate m n := (xbar, ybar, 0, 0)
  have hgx0 : ∀ i, gradXVec f q₀.1 q₀.2.1 i = 0 := fun _ ↦ by
    rw [gradXVec_apply, ← twoPlayerVectorField_fst f g (xbar, ybar), hv0]; rfl
  have hgy0 : ∀ j, gradYVec g q₀.1 q₀.2.1 j = 0 := fun _ ↦ by
    rw [gradYVec_apply, ← twoPlayerVectorField_snd f g (xbar, ybar), hv0]; rfl
  let e := (rmsLinearEquiv m n).toContinuousLinearEquiv
  let M := 1 + h • acomRmsLimitingA f g h β₁ β₂ ε xbar ybar
  let Mclm := (toLin' M).toContinuousLinearMap
  let L := e.symm.toContinuousLinearMap.comp (Mclm.comp e.toContinuousLinearMap)
  let cCoord := fun idx ↦ (ContinuousLinearMap.proj idx).comp e.toContinuousLinearMap
  let pXY : RmsIterate m n →L[ℝ] EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  have hMv : ∀ w : RmsIterate m n, M *ᵥ rmsLinearEquiv m n w = Sum.elim (Sum.elim (fun i ↦
      w.1.ofLp i + (h / Real.sqrt ε) * ((hessianXX f xbar ybar *ᵥ w.1.ofLp) i + (hessianXY f
        xbar ybar *ᵥ w.2.1.ofLp) i)) (fun j ↦ w.2.1.ofLp j + (h / Real.sqrt ε) * ((hessianYX g
        xbar ybar *ᵥ w.1.ofLp) j + (hessianYY g xbar ybar *ᵥ w.2.1.ofLp) j))) (Sum.elim (fun i ↦
      (1 - β₁) * w.2.2.1 i) (fun j ↦ (1 - β₂) * w.2.2.2 j)) := fun w ↦ by
    rw [add_mulVec, one_mulVec, smul_mulVec, acomRmsLimitingA_def, twoPlayerJacobian_def,
      rmsLinearEquiv_apply]
    simp only [fromBlocks_mulVec, smul_mulVec, zero_mulVec, add_zero, zero_add, one_mulVec,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    ext ((i | j) | (i | j)) <;> simp [div_eq_mul_inv] <;> field_simp [hh] <;> ring
  have hquot : ∀ {u : RmsIterate m n → ℝ} {du : RmsIterate m n →L[ℝ] ℝ} (idxV), u q₀ = 0 →
      cCoord idxV q₀ = 0 → HasFDerivAt u du q₀ → HasFDerivAt (fun r ↦ h * u r /
        Real.sqrt (cCoord idxV r + ε)) ((h / Real.sqrt ε) • du) q₀ := fun idxV hu0 hv0' hdu ↦
    ((((hdu.const_mul h).mul (((((cCoord idxV).differentiableAt.add_const ε).sqrt (by simp [hv0',
      hε.ne'])).inv (by simp [hv0', (Real.sqrt_pos.mpr hε).ne'])).hasFDerivAt))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))
      |>.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ by simp [hu0, hv0']; ring))
  have hmom : ∀ (β : ℝ) {u : RmsIterate m n → ℝ} {du : RmsIterate m n →L[ℝ] ℝ} (idxV), u q₀ = 0 →
      HasFDerivAt u du q₀ → HasFDerivAt (fun r ↦ (1 - β) * cCoord idxV r + β * (u r) ^ 2)
        ((1 - β) • cCoord idxV) q₀ := fun β u du idxV u0 hdu ↦
    ((((cCoord idxV).hasFDerivAt.const_mul (1 - β)).add ((hdu.pow 2).const_mul β)).congr_fderiv
      (ContinuousLinearMap.ext fun _ ↦ by simp [u0]))
  have hcoord : ∀ idx (u : RmsIterate m n → ℝ) {u' : RmsIterate m n →L[ℝ] ℝ}, HasFDerivAt u u' q₀ →
      (∀ r, e (acomRmsMap f g h β₁ β₂ ε 0 0 r) idx = u r) → (∀ w, u' w = (M *ᵥ rmsLinearEquiv m n w)
      idx) → HasFDerivAt (fun r ↦ e (acomRmsMap f g h β₁ β₂ ε 0 0 r) idx)
        ((ContinuousLinearMap.proj idx).comp (Mclm.comp e.toContinuousLinearMap)) q₀ := fun _ _ _
    hu heq hlin ↦ (hu.congr_of_eventuallyEq (Eventually.of_forall heq)).congr_fderiv
      (ContinuousLinearMap.ext hlin)
  have hpi : HasFDerivAt (fun r ↦ e (acomRmsMap f g h β₁ β₂ ε 0 0 r))
      (Mclm.comp e.toContinuousLinearMap) q₀ := by
    rw [show Mclm.comp e.toContinuousLinearMap = ContinuousLinearMap.pi fun idx ↦
      (ContinuousLinearMap.proj idx).comp (Mclm.comp e.toContinuousLinearMap) from
        ContinuousLinearMap.ext fun _ ↦ funext fun _ ↦ rfl]
    refine hasFDerivAt_pi.mpr fun idx ↦ ?_; rcases idx with (i | j) | (i | j)
    · refine hcoord _ _ ((cCoord (Sum.inl (Sum.inl i))).hasFDerivAt.add (hquot (Sum.inr (Sum.inl
        i)) (hgx0 i) rfl ((hasFDerivAt_gradXVec hf i).comp q₀ pXY.hasFDerivAt))) (fun _ ↦ by
        simp [e, cCoord, rmsLinearEquiv_apply, pXY]) (fun w ↦ ?_)
      rw [hMv]; simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, pXY, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Sum.elim_inl]
      erw [gradXVec_fderiv_apply hf i (w.1, w.2.1)]
      simp [cCoord, e, rmsLinearEquiv_apply, mulVec, dotProduct, mul_comm]
    · refine hcoord _ _ ((cCoord (Sum.inl (Sum.inr j))).hasFDerivAt.add (hquot (Sum.inr (Sum.inr
        j)) (hgy0 j) rfl ((hasFDerivAt_gradYVec hg j).comp q₀ pXY.hasFDerivAt))) (fun _ ↦ by
        simp [e, cCoord, rmsLinearEquiv_apply, pXY]) (fun w ↦ ?_)
      rw [hMv]; simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
        ContinuousLinearMap.comp_apply, pXY, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Sum.elim_inl, Sum.elim_inr]
      erw [gradYVec_fderiv_apply hg j (w.1, w.2.1)]
      simp [cCoord, e, rmsLinearEquiv_apply, mulVec, dotProduct, mul_comm]
    · refine hcoord _ _ (hmom β₁ (Sum.inr (Sum.inl i)) (hgx0 i)
        ((hasFDerivAt_gradXVec hf i).comp q₀ pXY.hasFDerivAt)) (fun _ ↦ by
        simp [e, cCoord, rmsLinearEquiv_apply, pXY]) (fun w ↦ by rw [hMv]; simp [cCoord, e])
    · refine hcoord _ _ (hmom β₂ (Sum.inr (Sum.inr j)) (hgy0 j)
        ((hasFDerivAt_gradYVec hg j).comp q₀ pXY.hasFDerivAt)) (fun _ ↦ by
        simp [e, cCoord, rmsLinearEquiv_apply, pXY]) (fun w ↦ by rw [hMv]; simp [cCoord, e])
  refine ⟨L, (e.symm.toContinuousLinearMap.hasFDerivAt.comp q₀ hpi).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ (e.symm_apply_apply _).symm), LinearMap.ext fun w ↦ ?_⟩
  rw [LinearEquiv.conj_apply]
  change rmsLinearEquiv m n ((rmsLinearEquiv m n).symm (Mclm
    (rmsLinearEquiv m n ((rmsLinearEquiv m n).symm w)))) = toLin' M w
  simp only [LinearEquiv.apply_symm_apply]; rfl

/-! ### Part 4: Spectrum of `A`, Hurwitz Stability, Frozen-`0` Convergence, & Counterexamples -/

/-- Complexified eigenvalue decomposition of `acomRmsLimitingA` for a `C^2` zero-sum game `g = -f`.
-/
theorem mem_complexifiedSpectrum_acomRmsLimitingA_zeroSum {f} {xbar : EuclideanSpace ℝ (Fin m)}
    {ybar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f (xbar, ybar)) {h : ℝ} (hh : h ≠ 0)
    (β₁ β₂ : ℝ) {ε : ℝ} (hε : 0 < ε) (μ : ℂ) : μ ∈ complexifiedSpectrum (toLin'
      (acomRmsLimitingA f (fun p ↦ -f p) h β₁ β₂ ε xbar ybar)) ↔ (∃ ν ∈ complexifiedSpectrum
        (toLin' (zeroSumJacobian f xbar ybar)), μ = ((1 / Real.sqrt ε : ℝ) : ℂ) * ν) ∨
      (Nonempty (Fin m) ∧ μ = ((-(β₁ / h) : ℝ) : ℂ)) ∨ (Nonempty (Fin n) ∧ μ = ((-(β₂ / h) : ℝ) :
        ℂ)) := by
  have hblk : fromBlocks ((-(β₁ / h)) • (1 : Matrix (Fin m) (Fin m) ℝ)) 0 0 ((-(β₂ / h)) •
      (1 : Matrix (Fin n) (Fin n) ℝ)) = (1 / h) • fromBlocks ((-β₁) • 1) 0 0 ((-β₂) • 1) := by
    ext (_ | _) (_ | _) <;> simp [div_eq_mul_inv] <;> ring
  rw [acomRmsLimitingA_def, twoPlayerJacobian_zeroSum hf, hblk,
    mem_complexifiedSpectrum_fromBlocks_zero, mem_complexifiedSpectrum_smul_iff _
    (one_div_ne_zero (Real.sqrt_ne_zero'.mpr hε)), mem_complexifiedSpectrum_smul_iff _
    (one_div_ne_zero hh)]
  refine or_congr Iff.rfl ⟨fun ⟨ν, hν, hμ⟩ ↦ ?_, fun hμ ↦ ?_⟩
  · rw [mem_complexifiedSpectrum_fromBlocks_zero, mem_complexifiedSpectrum_smul_one_iff,
      mem_complexifiedSpectrum_smul_one_iff] at hν
    rcases hν with ⟨hm, rfl⟩ | ⟨hn, rfl⟩ <;> [left; right] <;>
      exact ⟨‹_›, by rw [hμ]; push_cast; ring⟩
  · have hc : (h : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh
    rcases hμ with ⟨hm, rfl⟩ | ⟨hn, rfl⟩
    · exact ⟨(-β₁ : ℝ), (mem_complexifiedSpectrum_fromBlocks_zero _ _ _).mpr (Or.inl
        ((mem_complexifiedSpectrum_smul_one_iff _ _).mpr ⟨hm, rfl⟩)), by push_cast; field_simp [hc]⟩
    · exact ⟨(-β₂ : ℝ), (mem_complexifiedSpectrum_fromBlocks_zero _ _ _).mpr (Or.inr
        ((mem_complexifiedSpectrum_smul_one_iff _ _).mpr ⟨hn, rfl⟩)), by push_cast; field_simp [hc]⟩

private lemma re_neg_of_isQuadNegDef_zeroSumJacobian {f} {xbar : EuclideanSpace ℝ (Fin m)}
    {ybar : EuclideanSpace ℝ (Fin n)} (hneg : IsQuadNegDef (zeroSumJacobian f xbar ybar)) {ν : ℂ}
    (hν : ν ∈ complexifiedSpectrum (toLin' (zeroSumJacobian f xbar ybar))) : ν.re < 0 := by
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  let M := (zeroSumJacobian f xbar ybar).submatrix e.symm e.symm
  have hM : IsQuadNegDef M := by
    rw [isQuadNegDef_iff] at hneg ⊢
    intro v hv
    have hdot : (v ∘ e) ⬝ᵥ (zeroSumJacobian f xbar ybar *ᵥ (v ∘ e)) = v ⬝ᵥ (M *ᵥ v) := by
      simp only [dotProduct, mulVec, M, submatrix_apply, Function.comp_apply]
      rw [← e.symm.sum_comp]
      refine Finset.sum_congr rfl fun _ _ ↦ congr_arg₂ (· * ·) (by simp) ?_
      rw [← e.symm.sum_comp]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp
    exact hdot ▸ hneg (v ∘ e) fun h0 ↦ hv (funext fun k ↦ by simpa [e] using congrFun h0 (e.symm k))
  exact re_mem_complexifiedSpectrum_neg_of_isQuadNegDef hM (by
    rwa [complexifiedSpectrum_toLin'_submatrix_equiv])

/-- When `V'(x̄, ȳ)` is quadratic negative definite and `h, β₁, β₂, ε > 0`, every complexified
eigenvalue of `acomRmsLimitingA` satisfies `Re(μ) < 0`. -/
theorem acomRmsLimitingA_hurwitz_zeroSum {f} {xbar : EuclideanSpace ℝ (Fin m)}
    {ybar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f (xbar, ybar))
    (hneg : IsQuadNegDef (zeroSumJacobian f xbar ybar)) {h β₁ β₂ ε : ℝ} (hh : 0 < h) (hβ₁ : 0 < β₁)
    (hβ₂ : 0 < β₂) (hε : 0 < ε) : ∀ μ ∈ complexifiedSpectrum (toLin' (acomRmsLimitingA f (fun p ↦
      -f p) h β₁ β₂ ε xbar ybar)), μ.re < 0 := by
  intro μ hμ
  rw [mem_complexifiedSpectrum_acomRmsLimitingA_zeroSum hf hh.ne' β₁ β₂ hε] at hμ
  rcases hμ with ⟨ν, hν, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · simpa using mul_neg_of_pos_of_neg (one_div_pos.mpr (Real.sqrt_pos.mpr hε))
      (re_neg_of_isQuadNegDef_zeroSumJacobian hneg hν)
  · simpa using div_pos hβ₁ hh
  · simpa using div_pos hβ₂ hh

/-- Local R-linear convergence of the frozen-increment (`Δx = 0, Δy = 0`) ACOM-RMSProp map
`acomRmsMap f (-f) h β₁ β₂ ε 0 0` around a `C^2` stationary point with `IsQuadNegDef V'`,
`0 < β₁, β₂ < 2`, `0 < ε`, and step size `h > 0` satisfying the Hurwitz-to-Schur bound on
`V' / √ε`. -/
theorem acomRmsMap_frozenZero_local_linear_convergence {f} {xbar : EuclideanSpace ℝ (Fin m)}
    {ybar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f (xbar, ybar)) (hv0 :
      zeroSumVectorField f (xbar, ybar) = 0) (hneg : IsQuadNegDef (zeroSumJacobian f xbar ybar))
    {h β₁ β₂ ε : ℝ} (hh : 0 < h) (hβ₁_pos : 0 < β₁) (hβ₁_lt : β₁ < 2) (hβ₂_pos : 0 < β₂)
    (hβ₂_lt : β₂ < 2) (hε : 0 < ε) (hstep : ∀ ν ∈ complexifiedSpectrum (toLin' (zeroSumJacobian f
      xbar ybar)), h / Real.sqrt ε < (1 / |ν.re|) * (2 / (1 + (ν.im / ν.re) ^ 2))) :
    let F := acomRmsMap f (fun p ↦ -f p) h β₁ β₂ ε 0 0
    IsStrictLocalNashEq f xbar ybar ∧ ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ U ⊆ rmsDomain m n ε, IsOpen U ∧
      ((xbar, ybar, 0, 0) : RmsIterate m n) ∈ U ∧ Set.MapsTo F U U ∧ (∀ p₀ ∈ U, (fun k ↦ F^[k]
        p₀ - (xbar, ybar, 0, 0)) =O[atTop] (fun k ↦ r ^ k)) ∧ (∀ p₀ ∈ U, Tendsto (fun k ↦ F^[k] p₀)
        atTop (𝓝 (xbar, ybar, 0, 0))) := by
  intro F
  have hv0' : twoPlayerVectorField f (fun p ↦ -f p) (xbar, ybar) = 0 := by
    rwa [twoPlayerVectorField_zeroSum]
  let qbar : RmsIterate m n := (xbar, ybar, 0, 0)
  have hq_dom : qbar ∈ rmsDomain m n ε := zero_moments_mem_rmsDomain xbar ybar hε
  rcases hasFDerivAt_acomRmsMap_at_stationary hf hf.neg hv0' hh.ne' β₁ β₂ hε with ⟨L, hFL, hconj⟩
  let A := acomRmsLimitingA f (fun p ↦ -f p) h β₁ β₂ ε xbar ybar
  have hlinA : toLin' (1 + h • A) = LinearMap.id + h • toLin' A := by ext _ _; simp
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hβ_lt : ∀ {β : ℝ}, 0 < β → β < 2 → h < |-(β / h)|⁻¹ * (2 / (1 + (0 / -(β / h)) ^ 2)) :=
    fun {β} hβ0 _ ↦ by
      simp only [abs_neg, abs_of_pos (div_pos hβ0 hh), zero_div, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, div_one, inv_div]
      rw [show (h / β) * 2 = (2 * h) / β by ring, lt_div_iff₀ hβ0]; nlinarith
  have hattr_L : IsDiscreteAttracting L.toLinearMap := by
    rw [isDiscreteAttracting_iff, complexifiedSpectrum_conj_toLin' (rmsLinearEquiv m n)
      L.toLinearMap (1 + h • A) hconj, ← isDiscreteAttracting_iff, hlinA,
      isDiscreteAttracting_id_add_smul_iff (toLin' A) (acomRmsLimitingA_hurwitz_zeroSum hf hneg hh
        hβ₁_pos hβ₂_pos hε) hh]
    intro μ hμ
    rw [mem_complexifiedSpectrum_acomRmsLimitingA_zeroSum hf hh.ne' β₁ β₂ hε] at hμ
    rcases hμ with ⟨ν, hν, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · have hc_pos : 0 < 1 / Real.sqrt ε := one_div_pos.mpr hsq_pos
      rw [Complex.re_ofReal_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos hc_pos,
        mul_div_mul_left _ _ hc_pos.ne', mul_inv, one_div, inv_inv]
      linarith [(div_lt_iff₀ hsq_pos).mp (by simpa only [one_div] using hstep ν hν)]
    · rw [Complex.ofReal_re, Complex.ofReal_im]; exact hβ_lt hβ₁_pos hβ₁_lt
    · rw [Complex.ofReal_re, Complex.ofReal_im]; exact hβ_lt hβ₂_pos hβ₂_lt
  rcases exists_isOpen_tendsto_iterate_of_isDiscreteAttractingPt (isOpen_rmsDomain m n ε) hq_dom
      ⟨(acomRmsMap_isFixedPt_iff f (fun p ↦ -f p) hh.ne' hβ₁_pos hβ₂_pos hq_dom).mpr ⟨hv0', rfl,
        rfl⟩, hFL.differentiableAt, by rwa [hFL.fderiv]⟩ with
    ⟨r, hr, U, hU_sub, hU_open, hqU, hmaps, _, hO, htend⟩
  exact ⟨isStrictLocalNashEq_of_zeroSumVectorField_eq_zero_of_isQuadNegDef hf hv0 hneg, r, hr, U,
    hU_sub, hU_open, hqU, hmaps, hO, htend⟩

private lemma acomRmsLimitingA_isQuadNegSemidef_zeroSum {f} {xbar : EuclideanSpace ℝ (Fin m)}
    {ybar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f (xbar, ybar)) (hnsd : IsQuadNegSemidef
      (zeroSumJacobian f xbar ybar)) {h β₁ β₂ : ℝ} (hh : 0 < h) (hβ₁ : 0 ≤ β₁) (hβ₂ : 0 ≤ β₂)
    (ε : ℝ) : IsQuadNegSemidef (acomRmsLimitingA f (fun p ↦ -f p) h β₁ β₂ ε xbar ybar) := by
  rw [isQuadNegSemidef_iff] at hnsd ⊢
  intro v
  let u := v ∘ Sum.inl
  let w₁ := v ∘ Sum.inr ∘ Sum.inl
  let w₂ := v ∘ Sum.inr ∘ Sum.inr
  rw [show v = Sum.elim u (Sum.elim w₁ w₂) by ext (_ | (_ | _)) <;> rfl, acomRmsLimitingA_def,
    twoPlayerJacobian_zeroSum hf]
  simp only [fromBlocks_mulVec, smul_mulVec, zero_mulVec, add_zero, zero_add, one_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
    Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  have h1 : (1 / Real.sqrt ε) * (u ⬝ᵥ (zeroSumJacobian f xbar ybar *ᵥ u)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (one_div_nonneg.mpr (Real.sqrt_nonneg ε)) (hnsd u)
  rw [show ∑ a, u (Sum.inl a) * (1 / Real.sqrt ε * (zeroSumJacobian f xbar ybar *ᵥ u) (Sum.inl a))
      + ∑ b, u (Sum.inr b) * (1 / Real.sqrt ε * (zeroSumJacobian f xbar ybar *ᵥ u) (Sum.inr b)) =
      (1 / Real.sqrt ε) * (u ⬝ᵥ (zeroSumJacobian f xbar ybar *ᵥ u)) by
    simp only [dotProduct, Fintype.sum_sum_type, mul_add, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring]
  have h2 := Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ show w₁ i * (-(β₁ / h) * w₁ i) ≤ 0 by
    nlinarith [div_nonneg hβ₁ hh.le, sq_nonneg (w₁ i)]
  linarith [Finset.sum_nonpos fun j (_ : j ∈ Finset.univ) ↦ show w₂ j * (-(β₂ / h) * w₂ j) ≤ 0 by
    nlinarith [div_nonneg hβ₂ hh.le, sq_nonneg (w₂ j)]]

private lemma mem_fderiv_spectrum_of_limitingA_zeroSum {f} {xbar : EuclideanSpace ℝ (Fin m)}
    {ybar : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f (xbar, ybar)) (hv0 :
      zeroSumVectorField f (xbar, ybar) = 0) {h : ℝ} (hh : h ≠ 0) (β₁ β₂ : ℝ) {ε : ℝ} (hε : 0 < ε)
    {μ : ℂ} (hμ : μ ∈ complexifiedSpectrum (toLin' (acomRmsLimitingA f (fun p ↦ -f p) h β₁ β₂ ε
      xbar ybar))) : 1 + (h : ℂ) * μ ∈ complexifiedSpectrum (fderiv ℝ (acomRmsMap f (fun p ↦ -f p)
      h β₁ β₂ ε 0 0) (xbar, ybar, 0, 0)).toLinearMap := by
  rcases hasFDerivAt_acomRmsMap_at_stationary hf hf.neg (by rwa [twoPlayerVectorField_zeroSum]) hh
    β₁ β₂ hε with ⟨L, hFL, hconj⟩
  let A := acomRmsLimitingA f (fun p ↦ -f p) h β₁ β₂ ε xbar ybar
  have hlinA : toLin' (1 + h • A) = LinearMap.id + h • toLin' A := by ext _ _; simp
  rw [hFL.fderiv, complexifiedSpectrum_conj_toLin' (rmsLinearEquiv m n) L.toLinearMap (1 + h • A)
    hconj, hlinA, mem_complexifiedSpectrum_id_add_smul_iff _ hh]
  exact ⟨μ, hμ, rfl⟩

end

/-- Bilinear counterexample to negative-semidefinite stability: on `pureBilinearPayoff`
(`f(x, y) = x₀ y₀`, `g = -f`), `(0, 0)` has negative semi-definite `V'` and `acomRmsLimitingA`, yet
`1 + i (h / √ε) ∈ σ_ℂ(F'(0))` has modulus `> 1` for every `h > 0`. -/
theorem remark_3_1_counterexample_bilinear {h β₁ β₂ ε : ℝ} (hh : 0 < h) (hβ₁ : 0 ≤ β₁)
    (hβ₂ : 0 ≤ β₂) (hε : 0 < ε) : let f := pureBilinearPayoff
    let g : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ -f p
    let F := acomRmsMap f g h β₁ β₂ ε 0 0
    IsLocalNashEq f 0 0 ∧ IsQuadNegSemidef (zeroSumJacobian f 0 0) ∧ IsQuadNegSemidef
      (acomRmsLimitingA f g h β₁ β₂ ε 0 0) ∧ 1 + Complex.I * ((h / Real.sqrt ε : ℝ) : ℂ) ∈
      complexifiedSpectrum (fderiv ℝ F (0, 0, 0, 0)).toLinearMap ∧ 1 < ‖1 + Complex.I *
      ((h / Real.sqrt ε : ℝ) : ℂ)‖ ∧ ¬ IsDiscreteAttractingPt F (0, 0, 0, 0) := by
  intro f g F
  rcases isLocalNashEq_pureBilinearPayoff with ⟨hnash, hnsd, hI, _⟩
  have hf : ContDiffAt ℝ 2 f (0, 0) := (show ContDiff ℝ 2 fun p : EuclideanSpace ℝ (Fin 1) ×
    EuclideanSpace ℝ (Fin 1) ↦ EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) p.1 * EuclideanSpace.proj
    (𝕜 := ℝ) (0 : Fin 1) p.2 by fun_prop).contDiffAt
  have hmem : 1 + Complex.I * ((h / Real.sqrt ε : ℝ) : ℂ) ∈ complexifiedSpectrum (fderiv ℝ F (0, 0,
      0, 0)).toLinearMap := by
    have h1 := mem_fderiv_spectrum_of_limitingA_zeroSum hf (hnash.isQuadNegSemidef_zeroSumJacobian
      hf).1 hh.ne' β₁ β₂ hε ((mem_complexifiedSpectrum_acomRmsLimitingA_zeroSum hf hh.ne' β₁ β₂ hε
      _).mpr (Or.inl ⟨Complex.I, hI, rfl⟩))
    rwa [show 1 + (h : ℂ) * (((1 / Real.sqrt ε : ℝ) : ℂ) * Complex.I) =
      1 + Complex.I * ((h / Real.sqrt ε : ℝ) : ℂ) by push_cast; ring] at h1
  have hnorm : 1 < ‖1 + Complex.I * ((h / Real.sqrt ε : ℝ) : ℂ)‖ := by
    rw [Complex.norm_def, Real.lt_sqrt zero_le_one, one_pow, show Complex.normSq (1 + Complex.I *
      ((h / Real.sqrt ε : ℝ) : ℂ)) = 1 + (h / Real.sqrt ε) ^ 2 by simp [Complex.normSq_apply]; ring]
    linarith [sq_pos_of_pos (div_pos hh (Real.sqrt_pos.mpr hε))]
  exact ⟨hnash, hnsd, acomRmsLimitingA_isQuadNegSemidef_zeroSum hf hnsd hh hβ₁ hβ₂ ε, hmem, hnorm,
    fun ha ↦ not_isDiscreteAttracting_of_mem_complexifiedSpectrum hmem hnorm.le
      ha.isDiscreteAttracting⟩

/-- Boundary `β₁ = 0` counterexample: on `dampedBilinearPayoff` with `β₁ = 0` and `h, β₂, ε > 0`,
`V'` is negative definite, yet `1 ∈ σ_ℂ(F'(0))` for `acomRmsMap f g h 0 β₂ ε 0 0`. -/
theorem remark_3_1_counterexample_beta_zero {h β₂ ε : ℝ} (hh : 0 < h) (hβ₂ : 0 < β₂) (hε : 0 < ε) :
    let f := dampedBilinearPayoff
    let g : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ -f p
    let F := acomRmsMap f g h 0 β₂ ε 0 0
    IsQuadNegDef (zeroSumJacobian f 0 0) ∧ ((1 - β₂ : ℝ) : ℂ) ∈ complexifiedSpectrum (fderiv ℝ F
      (0, 0, 0, 0)).toLinearMap ∧ (1 - β₂ : ℝ) < 1 ∧ (1 : ℂ) ∈ complexifiedSpectrum (fderiv ℝ F
      (0, 0, 0, 0)).toLinearMap ∧ ¬ IsDiscreteAttractingPt F (0, 0, 0, 0) := by
  intro f g F
  rcases isStrictLocalNashEq_dampedBilinearPayoff with ⟨hnash, hneg, _⟩
  have hf : ContDiffAt ℝ 2 f (0, 0) := dampedBilinear_props.1.contDiffAt
  have hv0 := (hnash.isLocalNashEq.isQuadNegSemidef_zeroSumJacobian hf).1
  have h1_mem : (1 : ℂ) ∈ complexifiedSpectrum (fderiv ℝ F (0, 0, 0, 0)).toLinearMap := by
    simpa using mem_fderiv_spectrum_of_limitingA_zeroSum hf hv0 hh.ne' 0 β₂ hε
      ((mem_complexifiedSpectrum_acomRmsLimitingA_zeroSum hf hh.ne' 0 β₂ hε 0).mpr (Or.inr (Or.inl
      ⟨⟨0⟩, by simp⟩)))
  have hb2_spec : ((1 - β₂ : ℝ) : ℂ) ∈ complexifiedSpectrum (fderiv ℝ F (0, 0, 0, 0)).toLinearMap
      := by
    have h1 := mem_fderiv_spectrum_of_limitingA_zeroSum hf hv0 hh.ne' 0 β₂ hε
      ((mem_complexifiedSpectrum_acomRmsLimitingA_zeroSum hf hh.ne' 0 β₂ hε _).mpr (Or.inr
      (Or.inr ⟨⟨0⟩, rfl⟩)))
    rwa [show 1 + (h : ℂ) * ((-(β₂ / h) : ℝ) : ℂ) = ((1 - β₂ : ℝ) : ℂ) by
      push_cast; field_simp [hh.ne']; ring] at h1
  exact ⟨hneg, hb2_spec, by linarith, h1_mem, fun ha ↦
    not_isDiscreteAttracting_of_mem_complexifiedSpectrum h1_mem (by simp) ha.isDiscreteAttracting⟩

/-- Counterexample refuting necessity of `D_{xx}^2 f ≤ 0` for convergence of `I + h A`: on
`f(x, y) = (1/2) x₀² + 2 x₀ y₀ + (3/2) y₀²` (`g = -f`), `D_{xx}^2 f(0, 0) = 1` has eigenvalue `+1`
and `(0, 0)` is not a local Nash equilibrium, yet `V'(0, 0) = [[1, 2], [-2, -3]]` has repeated
eigenvalue `-1 < 0`, so `acomRmsLimitingA` is Hurwitz and `acomRmsMap f (-f) h β₁ β₂ ε 0 0` is
locally R-linearly convergent whenever `0 < h, 0 < β₁ < 2, 0 < β₂ < 2, 0 < ε`, and
`h / √ε < 2`. -/
theorem acomRms_convergence_without_hessianXX_negSemidef :
    let f : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun p ↦ (1 / 2 : ℝ) * (p.1.ofLp 0) ^ 2 + 2 * (p.1.ofLp 0) * (p.2.ofLp 0) +
        (3 / 2 : ℝ) * (p.2.ofLp 0) ^ 2
    let g : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ -f p
    ContDiff ℝ ⊤ f ∧ zeroSumVectorField f (0, 0) = 0 ∧
      (1 : ℂ) ∈ complexifiedSpectrum (toLin' (hessianXX f 0 0)) ∧
      ¬ IsQuadNegSemidef (hessianXX f 0 0) ∧ ¬ IsLocalNashEq f 0 0 ∧
      (∀ ν ∈ complexifiedSpectrum (toLin' (zeroSumJacobian f 0 0)), ν = -1) ∧
      (∀ {h β₁ β₂ ε : ℝ}, 0 < h → 0 < β₁ → β₁ < 2 → 0 < β₂ → β₂ < 2 → 0 < ε →
        h / Real.sqrt ε < 2 →
        let F := acomRmsMap f g h β₁ β₂ ε 0 0
        (∀ μ ∈ complexifiedSpectrum (toLin' (acomRmsLimitingA f g h β₁ β₂ ε 0 0)), μ.re < 0) ∧
          IsDiscreteAttractingPt F (0, 0, 0, 0) ∧
          ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ U ⊆ rmsDomain 1 1 ε, IsOpen U ∧
            ((0, 0, 0, 0) : RmsIterate 1 1) ∈ U ∧ Set.MapsTo F U U ∧
            (∀ p₀ ∈ U, (fun k ↦ F^[k] p₀ - (0, 0, 0, 0)) =O[atTop] (fun k ↦ r ^ k)) ∧
            (∀ p₀ ∈ U, Tendsto (fun k ↦ F^[k] p₀) atTop (𝓝 (0, 0, 0, 0)))) := by
  intro f g
  let e₀ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  let L₁ :=
    e₀.comp (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let L₂ :=
    e₀.comp (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 1)))
  let H := (L₁ + (2 : ℝ) • L₂).smulRight L₁ + ((2 : ℝ) • L₁ + (3 : ℝ) • L₂).smulRight L₂
  have hf_eq : f = fun p ↦ (1 / 2 : ℝ) * (L₁ p) ^ 2 + 2 * L₁ p * L₂ p +
      (3 / 2 : ℝ) * (L₂ p) ^ 2 := by ext p; simp [f, L₁, L₂, e₀]
  have hCinf : ContDiff ℝ ⊤ f := by rw [hf_eq]; fun_prop
  have hC2 : ContDiffAt ℝ 2 f (0, 0) := (hCinf.of_le le_top).contDiffAt
  have hfd2 : fderiv ℝ (fderiv ℝ f) (0, 0) = H := by
    rw [show fderiv ℝ f = H from funext fun p ↦ (by
      rw [hf_eq]
      exact (((((L₁.hasFDerivAt (x := p)).pow 2).const_mul (1 / 2 : ℝ)).add
        (((L₁.hasFDerivAt (x := p)).const_mul 2).mul (L₂.hasFDerivAt (x := p)))).add
        (((L₂.hasFDerivAt (x := p)).pow 2).const_mul (3 / 2 : ℝ))).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [H, L₁, L₂, e₀]; ring) |>.fderiv)]
    exact H.hasFDerivAt.fderiv
  have hxx : hessianXX f 0 0 = 1 := by
    ext i k; fin_cases i; fin_cases k
    simpa [hfd2, H, L₁, L₂, e₀] using
      (gradXVec_fderiv_apply hC2 0 (EuclideanSpace.single 0 1, 0)).symm
  have hyy : hessianYY f 0 0 = (3 : ℝ) • 1 := by
    ext j l; fin_cases j; fin_cases l
    simpa [hfd2, H, L₁, L₂, e₀] using
      (gradYVec_fderiv_apply hC2 0 (0, EuclideanSpace.single 0 1)).symm
  have hxy : hessianXY f 0 0 = (2 : ℝ) • 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [hessianXY_apply, hfd2, H, L₁, L₂, e₀]
  have hv0 : zeroSumVectorField f (0, 0) = 0 := by
    have hfx0 : fderiv ℝ (fun x' ↦ f (x', (0 : EuclideanSpace ℝ (Fin 1)))) 0 = 0 :=
      ((((e₀.hasFDerivAt (x := 0)).pow 2).const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [f, e₀])).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [e₀]) |>.fderiv
    have hfy0 : fderiv ℝ (fun y' ↦ f ((0 : EuclideanSpace ℝ (Fin 1)), y')) 0 = 0 :=
      ((((e₀.hasFDerivAt (x := 0)).pow 2).const_mul (3 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ by simp [f, e₀])).congr_fderiv
        (ContinuousLinearMap.ext fun _ ↦ by simp [e₀]) |>.fderiv
    exact Prod.ext (by simp [zeroSumVectorField_fst, gradient, hfx0])
      (by simp [zeroSumVectorField_snd, gradient, hfy0])
  have h1_mem : (1 : ℂ) ∈ complexifiedSpectrum (toLin' (hessianXX f 0 0)) := by
    rw [hxx, show (1 : Matrix (Fin 1) (Fin 1) ℝ) = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) by
      simp, mem_complexifiedSpectrum_smul_one_iff]
    exact ⟨⟨0⟩, by simp⟩
  have hnot_nsd : ¬ IsQuadNegSemidef (hessianXX f 0 0) := fun hnsd ↦ by
    have hval := hnsd (fun _ ↦ 1)
    rw [hxx] at hval
    simp only [dotProduct, Matrix.one_mulVec, Fin.sum_univ_one] at hval
    norm_num at hval
  have hnot_nash : ¬ IsLocalNashEq f 0 0 := fun hnash ↦ hnot_nsd <|
    (isQuadNegSemidef_zeroSumJacobian_iff f 0 0).mp
      (hnash.isQuadNegSemidef_zeroSumJacobian hC2).2 |>.1
  have hspecV : ∀ ν ∈ complexifiedSpectrum (toLin' (zeroSumJacobian f 0 0)), ν = -1 := by
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := (zeroSumJacobian f 0 0).submatrix e.symm e.symm
    have hJ : zeroSumJacobian f 0 0 = zeroSumGameBlockMatrix 1 ((2 : ℝ) • 1) ((3 : ℝ) • 1) := by
      rw [zeroSumJacobian_def, hxx, hxy, hyy]
    have hM2 : M₂ = Matrix.of fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then -2 else -3) := by
      have e0 : e.symm 0 = Sum.inl 0 := rfl; have e1 : e.symm 1 = Sum.inr 0 := rfl
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₂, hJ, e0, e1, zeroSumGameBlockMatrix_def]
    intro ν hν
    rw [← complexifiedSpectrum_toLin'_submatrix_equiv (zeroSumJacobian f 0 0) e.symm,
      mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, charpoly_fin_two,
      show M₂.trace = -2 by rw [hM2, trace_fin_two]; norm_num,
      show M₂.det = 1 by rw [hM2, det_fin_two]; norm_num] at hν
    have hsum : ν ^ 2 + 2 * ν + 1 = 0 := by simpa [sub_neg_eq_add] using hν
    have hpoly : (ν + 1) * (ν + 1) = 0 := by linear_combination hsum
    exact add_eq_zero_iff_eq_neg.mp (mul_self_eq_zero.mp hpoly)
  refine ⟨hCinf, hv0, h1_mem, hnot_nsd, hnot_nash, hspecV, fun {h β₁ β₂ ε} hh hβ₁_pos hβ₁_lt
      hβ₂_pos hβ₂_lt hε hratio ↦ ?_⟩
  intro F
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hA_neg : ∀ μ ∈ complexifiedSpectrum (toLin' (acomRmsLimitingA f g h β₁ β₂ ε 0 0)),
      μ.re < 0 := fun μ hμ ↦ by
    rw [mem_complexifiedSpectrum_acomRmsLimitingA_zeroSum hC2 hh.ne' β₁ β₂ hε] at hμ
    rcases hμ with ⟨ν, hν, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [hspecV ν hν]; simpa using one_div_pos.mpr hsq_pos
    · simpa using div_pos hβ₁_pos hh
    · simpa using div_pos hβ₂_pos hh
  have hv0' : twoPlayerVectorField f g (0, 0) = 0 := by rwa [twoPlayerVectorField_zeroSum]
  rcases hasFDerivAt_acomRmsMap_at_stationary hC2 hC2.neg hv0' hh.ne' β₁ β₂ hε with ⟨L, hFL, hconj⟩
  let A := acomRmsLimitingA f g h β₁ β₂ ε 0 0
  have hlinA : toLin' (1 + h • A) = LinearMap.id + h • toLin' A := by ext _ _; simp
  have hattr_L : IsDiscreteAttracting L.toLinearMap := by
    rw [isDiscreteAttracting_iff, complexifiedSpectrum_conj_toLin' (rmsLinearEquiv 1 1)
      L.toLinearMap (1 + h • A) hconj, ← isDiscreteAttracting_iff, hlinA,
      isDiscreteAttracting_id_add_smul_iff (toLin' A) hA_neg hh]
    intro μ hμ
    rw [mem_complexifiedSpectrum_acomRmsLimitingA_zeroSum hC2 hh.ne' β₁ β₂ hε] at hμ
    rcases hμ with ⟨ν, hν, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rw [hspecV ν hν]
      have hre : ((((1 / Real.sqrt ε : ℝ) : ℂ) * -1)).re = -(1 / Real.sqrt ε) := by simp
      have him : ((((1 / Real.sqrt ε : ℝ) : ℂ) * -1)).im = 0 := by simp
      rw [hre, him, abs_neg, abs_of_pos (one_div_pos.mpr hsq_pos), zero_div, zero_pow two_ne_zero,
        add_zero, div_one, one_div, inv_inv]
      linarith [(div_lt_iff₀ hsq_pos).mp hratio]
    · simp only [Complex.ofReal_re, Complex.ofReal_im, abs_neg, abs_of_pos (div_pos hβ₁_pos hh),
        zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one,
        inv_div]
      rw [show (h / β₁) * 2 = (2 * h) / β₁ by ring, lt_div_iff₀ hβ₁_pos]; nlinarith
    · simp only [Complex.ofReal_re, Complex.ofReal_im, abs_neg, abs_of_pos (div_pos hβ₂_pos hh),
        zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, div_one,
        inv_div]
      rw [show (h / β₂) * 2 = (2 * h) / β₂ by ring, lt_div_iff₀ hβ₂_pos]; nlinarith
  have hq0 : ((0, 0, 0, 0) : RmsIterate 1 1) ∈ rmsDomain 1 1 ε := zero_mem_rmsDomain 1 1 hε
  have hattr_pt : IsDiscreteAttractingPt F (0, 0, 0, 0) :=
    ⟨(acomRmsMap_isFixedPt_iff f g hh.ne' hβ₁_pos hβ₂_pos hq0).mpr ⟨hv0', rfl, rfl⟩,
      hFL.differentiableAt, by rwa [hFL.fderiv]⟩
  rcases exists_isOpen_tendsto_iterate_of_isDiscreteAttractingPt (isOpen_rmsDomain 1 1 ε) hq0
      hattr_pt with ⟨r, hr, U, hU_sub, hU_open, hqU, hmaps, _, hO, htend⟩
  exact ⟨hA_neg, hattr_pt, r, hr, U, hU_sub, hU_open, hqU, hmaps, hO, htend⟩

/-- Coupled non-degenerate zero-sum convergence witness instantiating the frozen-increment
(`Δx = 0, Δy = 0`) theorem `acomRmsMap_frozenZero_local_linear_convergence` on
`dampedBilinearPayoff` (`D_{xy}^2 f(0, 0) ≠ 0`). -/
theorem acomRmsMap_frozenZero_dampedBilinear_witness : let f := dampedBilinearPayoff
    let F := acomRmsMap f (fun p ↦ -f p) (1 / 2) (1 / 2) (1 / 2) 1 0 0
    hessianXY f 0 0 ≠ 0 ∧ IsStrictLocalNashEq f 0 0 ∧ ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ U ⊆ rmsDomain 1
      1 1, IsOpen U ∧ ((0, 0, 0, 0) : RmsIterate 1 1) ∈ U ∧ Set.MapsTo F U U ∧ (∀ p₀ ∈ U, (fun k
      ↦ F^[k] p₀ - (0, 0, 0, 0)) =O[atTop] (fun k ↦ r ^ k)) ∧ (∀ p₀ ∈ U, Tendsto (fun k ↦ F^[k] p₀)
      atTop (𝓝 (0, 0, 0, 0))) := by
  intro f F
  rcases isStrictLocalNashEq_dampedBilinearPayoff with ⟨hnash, hneg, _⟩
  rcases dampedBilinear_props with ⟨hC2, _, hxx, hyy, hxy⟩
  have hxy_ne : hessianXY f 0 0 ≠ 0 := fun h0 ↦
    one_ne_zero (by have h1 := congrFun (congrFun hxy 0) 0; rw [h0] at h1; exact h1.symm)
  have hstep : ∀ ν ∈ complexifiedSpectrum (toLin' (zeroSumJacobian f 0 0)), (1 / 2 : ℝ) /
      Real.sqrt 1 < (1 / |ν.re|) * (2 / (1 + (ν.im / ν.re) ^ 2)) := by
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv
    let M₂ : Matrix (Fin 2) (Fin 2) ℝ := (zeroSumJacobian f 0 0).submatrix e.symm e.symm
    have hJ : zeroSumJacobian f 0 0 = zeroSumGameBlockMatrix (-1) 1 1 := by
      rw [zeroSumJacobian_def, hxx, hxy, hyy]
    have hM2 : M₂ = Matrix.of fun i j : Fin 2 ↦
        if i = j then (-1 : ℝ) else if i = 0 then 1 else -1 := by
      have e0 : e.symm 0 = Sum.inl 0 := rfl; have e1 : e.symm 1 = Sum.inr 0 := rfl
      ext i j; fin_cases i <;> fin_cases j <;> simp [M₂, hJ, e0, e1, zeroSumGameBlockMatrix_def]
    intro ν hν
    rw [← complexifiedSpectrum_toLin'_submatrix_equiv (zeroSumJacobian f 0 0) e.symm] at hν
    rw [mem_complexifiedSpectrum_toLin'_iff_aeval_charpoly, charpoly_fin_two,
      show M₂.trace = -2 by rw [hM2, trace_fin_two]; norm_num,
      show M₂.det = 2 by rw [hM2, det_fin_two]; norm_num] at hν
    have hpoly : ν ^ 2 + 2 * ν + 2 = 0 := by simpa [sub_neg_eq_add] using hν
    have him0 : ν.re * ν.im + ν.im * ν.re + 2 * ν.im = 0 := by
      simpa [sq, Complex.mul_im] using congrArg Complex.im hpoly
    have hre0 : ν.re * ν.re - ν.im * ν.im + 2 * ν.re + 2 = 0 := by
      simpa [sq, Complex.mul_re] using congrArg Complex.re hpoly
    have hre_val : ν.re = -1 := by
      by_contra hne
      have : ν.im = 0 :=
        (mul_eq_zero.mp (by linarith : (ν.re + 1) * ν.im = 0)).resolve_left fun h ↦
          hne (by linarith)
      nlinarith [sq_nonneg (ν.re + 1)]
    rw [hre_val, div_pow, show ν.im ^ 2 = 1 by nlinarith]; norm_num
  exact ⟨hxy_ne, hnash, (acomRmsMap_frozenZero_local_linear_convergence (β₁ := 1 / 2) (β₂ := 1 / 2)
    hC2.contDiffAt (hnash.isLocalNashEq.isQuadNegSemidef_zeroSumJacobian hC2.contDiffAt).1 hneg
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) zero_lt_one hstep).2⟩

end Papers.arxiv_2304_10317
