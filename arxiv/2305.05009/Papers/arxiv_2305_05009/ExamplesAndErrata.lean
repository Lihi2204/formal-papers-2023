module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jong Gwang Kim, "A New Lagrangian-Based
   First-Order Method for Nonconvex Constrained Optimization", arXiv:2305.05009,
   https://arxiv.org/abs/2305.05009. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2305_05009.Convergence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Section 5 Numerical Examples and Errata Counterexamples

Formalization of the three test instances from Section 5 of Jong Gwang Kim, *A New
Lagrangian-Based First-Order Method for Nonconvex Constrained Optimization* (`arXiv:2305.05009`),
together with explicit compiling counterexamples on genuine Euclidean carriers demonstrating the
scope boundaries documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.«arxiv-2305.05009».ex1Set`, `Papers.«arxiv-2305.05009».ex1Obj`,
  `Papers.«arxiv-2305.05009».ex1Constr`, `Papers.«arxiv-2305.05009».ex1_unique_feasible`,
  `Papers.«arxiv-2305.05009».ex1_isKKTPoint_unbounded_multipliers`,
  `Papers.«arxiv-2305.05009».ex1_satisfies_thm1`: Example 1 (`\label{example1}`), uniqueness of
  the feasible solution, LICQ failure with unbounded KKT multipliers, and joint satisfaction of
  Theorem 1 (`pLagrangian_tendsto_and_bounded_of_isBounded`).
- `Papers.«arxiv-2305.05009».ex2Set`, `Papers.«arxiv-2305.05009».ex2Obj`,
  `Papers.«arxiv-2305.05009».ex2Constr`, `Papers.«arxiv-2305.05009».ex2_unique_feasible`,
  `Papers.«arxiv-2305.05009».ex2_licq_fails_and_kkt`,
  `Papers.«arxiv-2305.05009».ex2_neg_grad_not_mem_ex2Set`:
  Example 2 (`\label{example2}`), nonconvex QCQP with unique feasible solution `(0, 0, 8)`,
  vanishing constraint Jacobian, KKT optimality at `(0, 0, 8)`, and ambient normal-cone
  membership witness.
- `Papers.«arxiv-2305.05009».ex3Set`, `Papers.«arxiv-2305.05009».ex3Obj`,
  `Papers.«arxiv-2305.05009».ex3Constr`, `Papers.«arxiv-2305.05009».ex3_unique_feasible`,
  `Papers.«arxiv-2305.05009».ex3_isKKTPoint`: Example 3 (`\label{example3}`), MPCC with unique
  feasible solution `(2, 0)` and KKT optimality.
- `Papers.«arxiv-2305.05009».counterexample_thm2_not_kkt`,
  `Papers.«arxiv-2305.05009».counterexample_remark1_z_bound`: compiling counterexample on
  `X = [-1, 1] ⊂ ℝ` showing that Theorem 2's unconditional feasibility claim `c(x̄) = 0` and
  Remark 1's bound `‖z_{k+1}‖ ≤ C * ‖z_{k+1} - z_k‖` fail under all standing assumptions.
- `Papers.«arxiv-2305.05009».counterexample_lem3_lem4_init_k0`,
  `Papers.«arxiv-2305.05009».counterexample_lem4_unbounded_nonuniform_Lp`: compiling
  counterexamples for Lemma 3(2)/Lemma 4 at `k = 0` without consistent initialization and for
  Lemma 4 on unbounded `X = ℝ` with any fixed step parameter `η > 90`.

## Source correspondence

- `\label{example1}`: `ex1Set`, `ex1Obj`, `ex1Constr`, `ex1_unique_feasible`,
  `ex1_isKKTPoint_unbounded_multipliers`, `ex1_satisfies_thm1`.
- `\label{example2}`: `ex2Set`, `ex2Obj`, `ex2Constr`, `ex2_unique_feasible`,
  `ex2_licq_fails_and_kkt`, `ex2_neg_grad_not_mem_ex2Set`.
- `\label{example3}`: `ex3Set`, `ex3Obj`, `ex3Constr`, `ex3_unique_feasible`, `ex3_isKKTPoint`.
- `\label{thm_sub_convergence}` and `\label{remark1}`: `counterexample_thm2_not_kkt`,
  `counterexample_remark1_z_bound`.
- `\label{lem_iter_rel}` and `\label{thm_sufficient_decrease}`:
  `counterexample_lem3_lem4_init_k0`, `counterexample_lem4_unbounded_nonuniform_Lp`.
-/

@[expose] public section

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology NNReal

namespace Papers.arxiv_2305_05009

/-! ### 1. Section 5 Numerical Examples (Non-Vacuity & LICQ Failure) -/

section Examples

private lemma hasGradientAt_of_euclidean_fin2 {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} {g0 g1 : ℝ}
    (hf : HasFDerivAt f
      (g0 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
       g1 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x) :
    HasGradientAt f (WithLp.toLp 2 ![g0, g1]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

private lemma hasGradientAt_of_euclidean_fin3 {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {g0 g1 g2 : ℝ}
    (hf : HasFDerivAt f
      (g0 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 +
       g1 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1 +
       g2 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) x) :
    HasGradientAt f (WithLp.toLp 2 ![g0, g1, g2]) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hf.congr_fderiv ?_
  ext v
  simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

private lemma hasFDerivAt_euclidean_fin2 {c : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 2)}
    {L0 L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (h0 : HasFDerivAt (fun y ↦ c y 0) L0 x)
    (h1 : HasFDerivAt (fun y ↦ c y 1) L1 x) :
    HasFDerivAt c
      ((ContinuousLinearMap.smulRight L0 (WithLp.toLp 2 ![1, (0 : ℝ)])) +
       (ContinuousLinearMap.smulRight L1 (WithLp.toLp 2 ![0, (1 : ℝ)]))) x := by
  have heq : c = fun y ↦ (c y 0) • (WithLp.toLp 2 ![1, (0 : ℝ)]) +
      (c y 1) • (WithLp.toLp 2 ![0, (1 : ℝ)]) := by
    ext y i
    fin_cases i <;> simp
  rw [heq]
  exact (h0.smul_const _).add (h1.smul_const _)

private lemma hasFDerivAt_euclidean_fin3_to_fin2
    {c : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2)}
    {x : EuclideanSpace ℝ (Fin 3)}
    {L0 L1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    (h0 : HasFDerivAt (fun y ↦ c y 0) L0 x)
    (h1 : HasFDerivAt (fun y ↦ c y 1) L1 x) :
    HasFDerivAt c
      ((ContinuousLinearMap.smulRight L0 (WithLp.toLp 2 ![1, (0 : ℝ)])) +
       (ContinuousLinearMap.smulRight L1 (WithLp.toLp 2 ![0, (1 : ℝ)]))) x := by
  have heq : c = fun y ↦ (c y 0) • (WithLp.toLp 2 ![1, (0 : ℝ)]) +
      (c y 1) • (WithLp.toLp 2 ![0, (1 : ℝ)]) := by
    ext y i
    fin_cases i <;> simp
  rw [heq]
  exact (h0.smul_const _).add (h1.smul_const _)

/-- Box constraint `X = [-3, 3] × [-3, 3] ⊂ ℝ²`. -/
def ex1Set : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | -3 ≤ x 0 ∧ x 0 ≤ 3 ∧ -3 ≤ x 1 ∧ x 1 ≤ 3}

/-- Nonconvex quadratic objective `f(x) = -(x₁ - 1)² + x₂²` on `ℝ²`. -/
def ex1Obj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(x 0 - 1) ^ 2 + (x 1) ^ 2

/-- Quadratic equality constraints `c(x) = (x₁² + x₂² - 1, (x₁ - 2)² + x₂² - 1)` on `ℝ²`. -/
noncomputable def ex1Constr (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(x 0) ^ 2 + (x 1) ^ 2 - 1, (x 0 - 2) ^ 2 + (x 1) ^ 2 - 1]

/-- Unique feasible point `x⋆ = (1, 0)` for `(ex1Set, ex1Constr)`. -/
noncomputable def ex1Star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]

/-- `ex1Set` is nonempty, closed, convex, and bounded. -/
theorem ex1Set_props :
    ex1Set.Nonempty ∧ IsClosed ex1Set ∧ Convex ℝ ex1Set ∧ Bornology.IsBounded ex1Set := by
  have hne : ex1Set.Nonempty := ⟨0, by simp [ex1Set]⟩
  have heq : ex1Set =
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) ⁻¹' Icc (-3) 3) ∩
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) ⁻¹' Icc (-3) 3) := by
    ext x
    simp [ex1Set, mem_Icc, and_assoc]
  have hc0 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1 := PiLp.continuous_apply 2 _ 1
  have hclosed : IsClosed ex1Set := by
    rw [heq]
    exact (isClosed_Icc.preimage hc0).inter (isClosed_Icc.preimage hc1)
  have hconv : Convex ℝ ex1Set := by
    intro x hx y hy a b ha hb hab
    simp only [ex1Set, mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hx hy ⊢
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  have hbdd : Bornology.IsBounded ex1Set := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
    refine ⟨√18, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖x‖ ^ 2 ≤ 18 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      simp only [ex1Set, mem_ofPred_eq] at hx
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    exact Real.le_sqrt_of_sq_le hsq
  exact ⟨hne, hclosed, hconv, hbdd⟩

/-- `(1, 0)` is the unique feasible point (hence global minimizer) for `(ex1Set, ex1Constr)`. -/
theorem ex1_unique_feasible (x : EuclideanSpace ℝ (Fin 2)) :
    (x ∈ ex1Set ∧ ex1Constr x = 0) ↔ x = ex1Star := by
  constructor
  · rintro ⟨_, hcx⟩
    have h0 : (x 0) ^ 2 + (x 1) ^ 2 - 1 = 0 := by
      have := congrFun (congrArg WithLp.ofLp hcx) 0
      simpa [ex1Constr] using this
    have h1 : (x 0 - 2) ^ 2 + (x 1) ^ 2 - 1 = 0 := by
      have := congrFun (congrArg WithLp.ofLp hcx) 1
      simpa [ex1Constr] using this
    have hx0 : x 0 = 1 := by linarith
    have hx1 : x 1 = 0 := by
      have hsq : (x 1) ^ 2 = 0 := by rw [hx0] at h0; linarith
      exact sq_eq_zero_iff.mp hsq
    ext i
    fin_cases i <;> simp [ex1Star, hx0, hx1]
  · rintro rfl
    refine ⟨?_, ?_⟩
    · simp [ex1Set, ex1Star]; norm_num
    · ext i; fin_cases i <;> simp [ex1Constr, ex1Star]; norm_num

private lemma ex1Obj_hasGrad (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt ex1Obj (WithLp.toLp 2 ![-2 * (x 0 - 1), 2 * x 1]) x := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := x)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := x)
  have hsq0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -((y 0 - 1) ^ 2))
      ((-2 * (x 0 - 1)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x := by
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 - 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) x := hp0.sub_const 1
    have hmul := (hlin.mul hlin).neg
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ -((y 0 - 1) ^ 2)) =
        fun y ↦ -((y 0 - 1) * (y 0 - 1)) := by ext y; ring
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext v; simp; ring
  have hsq1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2)
      ((2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x := by
    have hmul := hp1.mul hp1
    have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ (y 1) ^ 2) = fun y ↦ y 1 * y 1 := by
      ext y; ring
    rw [hfun]
    refine hmul.congr_fderiv ?_
    ext v; simp; ring
  exact hasGradientAt_of_euclidean_fin2 (hsq0.add hsq1)

private lemma ex1Constr_hasFDeriv (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt ex1Constr
      ((ContinuousLinearMap.smulRight
          ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
           (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
          (WithLp.toLp 2 ![1, (0 : ℝ)])) +
       (ContinuousLinearMap.smulRight
          ((2 * (x 0 - 2)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
           (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
          (WithLp.toLp 2 ![0, (1 : ℝ)]))) x := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := x)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := x)
  have hc0 : HasFDerivAt (fun y ↦ ex1Constr y 0)
      ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
       (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x := by
    have h := ((hp0.mul hp0).add (hp1.mul hp1)).sub_const 1
    have hfun : (fun y ↦ ex1Constr y 0) = fun y ↦ y 0 * y 0 + y 1 * y 1 - 1 := by
      ext y; simp [ex1Constr]; ring
    rw [hfun]
    refine h.congr_fderiv ?_
    ext v; simp; ring
  have hc1 : HasFDerivAt (fun y ↦ ex1Constr y 1)
      ((2 * (x 0 - 2)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
       (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) x := by
    have h0 := hp0.sub_const 2
    have h := ((h0.mul h0).add (hp1.mul hp1)).sub_const 1
    have hfun : (fun y ↦ ex1Constr y 1) = fun y ↦ (y 0 - 2) * (y 0 - 2) + y 1 * y 1 - 1 := by
      ext y; simp [ex1Constr]; ring
    rw [hfun]
    refine h.congr_fderiv ?_
    ext v; simp; ring
  exact hasFDerivAt_euclidean_fin2 hc0 hc1

/-- At `x⋆ = (1, 0)`, LICQ fails (`Dc(x⋆)^* (1, 1) = 0`) and every `(t, t)` is a KKT multiplier
(so the multiplier set is unbounded). -/
theorem ex1_isKKTPoint_unbounded_multipliers :
    (fderiv ℝ ex1Constr ex1Star).adjoint (WithLp.toLp 2 ![1, 1]) = 0 ∧
    ∀ t : ℝ, IsKKTPoint ex1Set ex1Obj ex1Constr ex1Star (WithLp.toLp 2 ![t, t]) := by
  have hg : gradient ex1Obj ex1Star = 0 := by
    rw [(ex1Obj_hasGrad ex1Star).gradient]
    ext i; fin_cases i <;> simp [ex1Star]
  have hadj : ∀ a b : ℝ,
      (fderiv ℝ ex1Constr ex1Star).adjoint (WithLp.toLp 2 ![a, b]) =
        WithLp.toLp 2 ![2 * a - 2 * b, 0] := by
    intro a b
    have hfd := (ex1Constr_hasFDeriv ex1Star).fderiv
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, hfd]
    simp [PiLp.inner_apply, Fin.sum_univ_two, ex1Star]
    ring
  refine ⟨by rw [hadj]; ext i; fin_cases i <;> simp, fun t ↦ ?_⟩
  rw [isKKTPoint_iff]
  refine ⟨((ex1_unique_feasible ex1Star).mpr rfl).2, ?_⟩
  have hsum : gradient ex1Obj ex1Star +
      (fderiv ℝ ex1Constr ex1Star).adjoint (WithLp.toLp 2 ![t, t]) = 0 := by
    rw [hg, hadj]
    ext i; fin_cases i <;> simp
  rw [hsum, neg_zero]
  exact Optimization.zero_mem_normalCone ((ex1_unique_feasible ex1Star).mpr rfl).1

private lemma ex1Obj_lipschitzOnWith : LipschitzOnWith 2 (gradient ex1Obj) ex1Set := by
  have hgrad_f : ∀ x, gradient ex1Obj x = WithLp.toLp 2 ![-2 * (x 0 - 1), 2 * x 1] :=
    fun x ↦ (ex1Obj_hasGrad x).gradient
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x _ y _ ↦ ?_
  rw [hgrad_f x, hgrad_f y, dist_eq_norm, NNReal.coe_ofNat]
  have hsq : ‖WithLp.toLp 2 ![-2 * (x 0 - 1), 2 * x 1] -
      WithLp.toLp 2 ![-2 * (y 0 - 1), 2 * y 1]‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h0 : (-2 * (x 0 - 1) - -2 * (y 0 - 1)) ^ 2 = 4 * (x 0 - y 0) ^ 2 := by ring
    have h1 : (2 * x 1 - 2 * y 1) ^ 2 = 4 * (x 1 - y 1) ^ 2 := by ring
    linarith only [h0, h1]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma ex1Constr_fderiv_lipschitzOnWith : LipschitzOnWith 4 (fderiv ℝ ex1Constr) ex1Set := by
  refine lipschitzOnWith_iff_dist_le_mul.mpr fun x _ y _ ↦ ?_
  rw [dist_eq_norm, NNReal.coe_ofNat]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [sub_apply, (ex1Constr_hasFDeriv x).fderiv, (ex1Constr_hasFDeriv y).fderiv]
  have hsq : ‖((ContinuousLinearMap.smulRight
        ((2 * x 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
         (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
        (WithLp.toLp 2 ![1, (0 : ℝ)])) +
      (ContinuousLinearMap.smulRight
        ((2 * (x 0 - 2)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
         (2 * x 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
        (WithLp.toLp 2 ![0, (1 : ℝ)]))) v -
      ((ContinuousLinearMap.smulRight
        ((2 * y 0) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
         (2 * y 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
        (WithLp.toLp 2 ![1, (0 : ℝ)])) +
      (ContinuousLinearMap.smulRight
        ((2 * (y 0 - 2)) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0 +
         (2 * y 1) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1)
        (WithLp.toLp 2 ![0, (1 : ℝ)]))) v‖ ^ 2 ≤ (4 * ‖x - y‖ * ‖v‖) ^ 2 := by
    rw [mul_pow, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, add_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, PiLp.proj_apply, smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, Real.norm_eq_abs,
      sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h1 : (2 * x 0 * v 0 + 2 * x 1 * v 1 - (2 * y 0 * v 0 + 2 * y 1 * v 1)) ^ 2 =
        (2 * (x 0 - y 0) * v 0 + 2 * (x 1 - y 1) * v 1) ^ 2 := by ring
    have h2 : (2 * (x 0 - 2) * v 0 + 2 * x 1 * v 1 - (2 * (y 0 - 2) * v 0 + 2 * y 1 * v 1)) ^ 2 =
        (2 * (x 0 - y 0) * v 0 + 2 * (x 1 - y 1) * v 1) ^ 2 := by ring
    have hcoord : (2 * (x 0 - y 0) * v 0 + 2 * (x 1 - y 1) * v 1) ^ 2 ≤
        4 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * ((v 0) ^ 2 + (v 1) ^ 2) := by
      have hcs : ((x 0 - y 0) * v 0 + (x 1 - y 1) * v 1) ^ 2 ≤
          ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * ((v 0) ^ 2 + (v 1) ^ 2) := by
        nlinarith only [sq_nonneg ((x 0 - y 0) * v 1 - (x 1 - y 1) * v 0)]
      linarith only [hcs]
    have hmul : 8 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * ((v 0) ^ 2 + (v 1) ^ 2) ≤
        16 * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * ((v 0) ^ 2 + (v 1) ^ 2) := by
      have hn1 : 0 ≤ (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hn2 : 0 ≤ (v 0) ^ 2 + (v 1) ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
      nlinarith only [hn1, hn2]
    linarith only [h1, h2, hcoord, hmul]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma ex1Constr_lipschitz :
    ∀ x ∈ ex1Set, ∀ y ∈ ex1Set, ‖ex1Constr x - ex1Constr y‖ ≤ 20 * ‖x - y‖ := by
  intro x hx y hy
  simp only [ex1Set, mem_ofPred_eq] at hx hy
  have hsq : ‖ex1Constr x - ex1Constr y‖ ^ 2 ≤ (20 * ‖x - y‖) ^ 2 := by
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, PiLp.sub_apply, ex1Constr, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have h0 : ((x 0 ^ 2 + x 1 ^ 2 - 1) - (y 0 ^ 2 + y 1 ^ 2 - 1)) ^ 2 =
        ((x 0 + y 0) * (x 0 - y 0) + (x 1 + y 1) * (x 1 - y 1)) ^ 2 := by ring
    have h1 : (((x 0 - 2) ^ 2 + x 1 ^ 2 - 1) - ((y 0 - 2) ^ 2 + y 1 ^ 2 - 1)) ^ 2 =
        ((x 0 + y 0 - 4) * (x 0 - y 0) + (x 1 + y 1) * (x 1 - y 1)) ^ 2 := by ring
    have hb0 : ((x 0 + y 0) * (x 0 - y 0) + (x 1 + y 1) * (x 1 - y 1)) ^ 2 ≤
        2 * ((x 0 + y 0) ^ 2 * (x 0 - y 0) ^ 2 + (x 1 + y 1) ^ 2 * (x 1 - y 1) ^ 2) := by
      nlinarith only [sq_nonneg ((x 0 + y 0) * (x 0 - y 0) - (x 1 + y 1) * (x 1 - y 1))]
    have hb1 : ((x 0 + y 0 - 4) * (x 0 - y 0) + (x 1 + y 1) * (x 1 - y 1)) ^ 2 ≤
        2 * ((x 0 + y 0 - 4) ^ 2 * (x 0 - y 0) ^ 2 + (x 1 + y 1) ^ 2 * (x 1 - y 1) ^ 2) := by
      nlinarith only [sq_nonneg ((x 0 + y 0 - 4) * (x 0 - y 0) - (x 1 + y 1) * (x 1 - y 1))]
    have ha0 : (x 0 + y 0) ^ 2 ≤ 36 := by
      have hlo : -6 ≤ x 0 + y 0 := by linarith only [hx.1, hy.1]
      have hhi : x 0 + y 0 ≤ 6 := by linarith only [hx.2.1, hy.2.1]
      nlinarith only [hlo, hhi]
    have ha1 : (x 1 + y 1) ^ 2 ≤ 36 := by
      have hlo : -6 ≤ x 1 + y 1 := by linarith only [hx.2.2.1, hy.2.2.1]
      have hhi : x 1 + y 1 ≤ 6 := by linarith only [hx.2.2.2, hy.2.2.2]
      nlinarith only [hlo, hhi]
    have ha2 : (x 0 + y 0 - 4) ^ 2 ≤ 100 := by
      have hlo : -10 ≤ x 0 + y 0 - 4 := by linarith only [hx.1, hy.1]
      have hhi : x 0 + y 0 - 4 ≤ 10 := by linarith only [hx.2.1, hy.2.1]
      nlinarith only [hlo, hhi]
    have hd0 : 0 ≤ (x 0 - y 0) ^ 2 := sq_nonneg _
    have hd1 : 0 ≤ (x 1 - y 1) ^ 2 := sq_nonneg _
    have hc0 : (x 0 + y 0) ^ 2 * (x 0 - y 0) ^ 2 ≤ 36 * (x 0 - y 0) ^ 2 :=
      mul_le_mul_of_nonneg_right ha0 hd0
    have hc1 : (x 1 + y 1) ^ 2 * (x 1 - y 1) ^ 2 ≤ 36 * (x 1 - y 1) ^ 2 :=
      mul_le_mul_of_nonneg_right ha1 hd1
    have hc2 : (x 0 + y 0 - 4) ^ 2 * (x 0 - y 0) ^ 2 ≤ 100 * (x 0 - y 0) ^ 2 :=
      mul_le_mul_of_nonneg_right ha2 hd0
    linarith only [h0, h1, hb0, hb1, hc0, hc1, hc2, hd0, hd1]
  exact le_of_sq_le_sq hsq (by positivity)

private lemma ex1Constr_bound : ∀ x ∈ ex1Set, ‖ex1Constr x‖ ≤ 50 := by
  intro x hx
  simp only [ex1Set, mem_ofPred_eq] at hx
  have hsq : ‖ex1Constr x‖ ^ 2 ≤ 50 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_two, ex1Constr, Real.norm_eq_abs, sq_abs,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hx0sq : x 0 ^ 2 ≤ 9 := by nlinarith only [hx.1, hx.2.1]
    have hx1sq : x 1 ^ 2 ≤ 9 := by nlinarith only [hx.2.2.1, hx.2.2.2]
    have hx0m2 : (x 0 - 2) ^ 2 ≤ 25 := by nlinarith only [hx.1, hx.2.1]
    have h0 : (x 0 ^ 2 + x 1 ^ 2 - 1) ^ 2 ≤ 17 ^ 2 := by
      have hlo : -1 ≤ x 0 ^ 2 + x 1 ^ 2 - 1 := by linarith only [sq_nonneg (x 0), sq_nonneg (x 1)]
      have hhi : x 0 ^ 2 + x 1 ^ 2 - 1 ≤ 17 := by linarith only [hx0sq, hx1sq]
      nlinarith only [hlo, hhi]
    have h1 : ((x 0 - 2) ^ 2 + x 1 ^ 2 - 1) ^ 2 ≤ 33 ^ 2 := by
      have hlo : -1 ≤ (x 0 - 2) ^ 2 + x 1 ^ 2 - 1 := by
        linarith only [sq_nonneg (x 0 - 2), sq_nonneg (x 1)]
      have hhi : (x 0 - 2) ^ 2 + x 1 ^ 2 - 1 ≤ 33 := by linarith only [hx0m2, hx1sq]
      nlinarith only [hlo, hhi]
    linarith only [h0, h1]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Joint intended-domain non-vacuity of `pLagrangian_tendsto_and_bounded_of_isBounded` on the
box-constrained quadratic problem `(ex1Set, ex1Obj, ex1Constr)` with explicit step parameters. -/
theorem ex1_satisfies_thm1 :
    let s₀ : PLagState (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) :=
      ⟨WithLp.toLp 2 ![3, 3], 0, 0, 0, 1⟩
    (∃ L_lim : ℝ, Tendsto (fun k ↦
      let s := pLagIter ex1Set ex1Obj ex1Constr 2000 (1 / 2) 5000 (1 / 2) s₀ k
      pLagrangian ex1Obj ex1Constr 2000 (1 / 2) s.x s.z s.lam s.mu) atTop (𝓝 L_lim)) ∧
      Bornology.IsBounded (Set.range fun k ↦
        (pLagIter ex1Set ex1Obj ex1Constr 2000 (1 / 2) 5000 (1 / 2) s₀ k).x) ∧
      Bornology.IsBounded (Set.range fun k ↦
        (pLagIter ex1Set ex1Obj ex1Constr 2000 (1 / 2) 5000 (1 / 2) s₀ k).z) ∧
      Bornology.IsBounded (Set.range fun k ↦
        (pLagIter ex1Set ex1Obj ex1Constr 2000 (1 / 2) 5000 (1 / 2) s₀ k).lam) ∧
      Bornology.IsBounded (Set.range fun k ↦
        (pLagIter ex1Set ex1Obj ex1Constr 2000 (1 / 2) 5000 (1 / 2) s₀ k).mu) := by
  obtain ⟨hne, hclosed, hconv, hbdd⟩ := ex1Set_props
  have hMc : ∃ Mc : ℝ, (∀ x ∈ ex1Set, ‖ex1Constr x‖ ≤ Mc) ∧
      ((2 : ℝ) + (‖(0 : EuclideanSpace ℝ (Fin 2))‖ + (1 : ℝ) / (2 * (1 - (1 / 2 : ℝ))) +
        rhoParam 2000 (1 / 2) * Mc) * (4 : ℝ)) +
        2 * rhoParam 2000 (1 / 2) * (20 : ℝ) ^ 2 < 5000 := by
    refine ⟨50, ex1Constr_bound, ?_⟩
    rw [rhoParam_def]
    norm_num
  exact pLagrangian_tendsto_and_bounded_of_isBounded hne hclosed hconv hbdd
    (by norm_num : (0 : ℝ) < 2000) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (s₀ := ⟨WithLp.toLp 2 ![3, 3], 0, 0, 0, 1⟩) (by norm_num) (by norm_num)
    (fun x _ ↦ (ex1Obj_hasGrad x).differentiableAt)
    (fun x _ ↦ (ex1Constr_hasFDeriv x).differentiableAt)
    ex1Obj_lipschitzOnWith ex1Constr_fderiv_lipschitzOnWith ex1Constr_lipschitz hMc

/-- Orthant-constrained feasible box `X = {x ∈ ℝ³ | x₁ ≥ 0 ∧ x₂ ≥ 0}`. -/
def ex2Set : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

/-- Nonconvex quadratic objective `f : ℝ³ → ℝ` for the QCQP test problem. -/
noncomputable def ex2Obj (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -(x 0) ^ 2 + 2 * (x 1) ^ 2 - (7 / 2) * (x 2) ^ 2 +
    10 * (x 0 * x 1) + 2 * (x 0 * x 2) + x 1 * x 2 - 12 * x 0 - 6 * x 1 + 56 * x 2

/-- Nonconvex quadratic equality constraints `c : ℝ³ → ℝ²` for the QCQP test problem. -/
noncomputable def ex2Constr (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![(1 / 2) * (x 0) ^ 2 - (1 / 2) * (x 1) ^ 2 + 2 * (x 2) ^ 2 - 32 * x 2 + 128,
      (1 / 2) * (x 0) ^ 2 + (1 / 2) * (x 1) ^ 2 + (1 / 2) * (x 2) ^ 2 - 8 * x 2 + 32]

/-- Optimal solution `x⋆ = (0, 0, 8)` for `(ex2Set, ex2Constr)`. -/
noncomputable def ex2Star : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 8]

/-- `(0, 0, 8)` is the unique feasible point (hence global minimizer) for `(ex2Set, ex2Constr)`. -/
theorem ex2_unique_feasible (x : EuclideanSpace ℝ (Fin 3)) :
    (x ∈ ex2Set ∧ ex2Constr x = 0) ↔ x = ex2Star := by
  constructor
  · rintro ⟨_, hcx⟩
    have h1 : (1 / 2) * (x 0) ^ 2 + (1 / 2) * (x 1) ^ 2 +
        (1 / 2) * (x 2) ^ 2 - 8 * x 2 + 32 = 0 := by
      have := congrFun (congrArg WithLp.ofLp hcx) 1
      simpa [ex2Constr] using this
    have hsum : (x 0) ^ 2 + (x 1) ^ 2 + (x 2 - 8) ^ 2 = 0 := by linarith only [h1]
    have hx0 : x 0 = 0 := by nlinarith only [hsum, sq_nonneg (x 1), sq_nonneg (x 2 - 8)]
    have hx1 : x 1 = 0 := by nlinarith only [hsum, sq_nonneg (x 0), sq_nonneg (x 2 - 8)]
    have hx2 : x 2 = 8 := by nlinarith only [hsum, sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i
    fin_cases i <;> simp [ex2Star, hx0, hx1, hx2]
  · rintro rfl
    refine ⟨by simp [ex2Set, ex2Star], ?_⟩
    ext i
    fin_cases i <;> (simp [ex2Constr, ex2Star]; norm_num)

private lemma ex2Obj_hasGrad_at_star :
    HasGradientAt ex2Obj (WithLp.toLp 2 ![4, 2, (0 : ℝ)]) ex2Star := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt (x := ex2Star)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt (x := ex2Star)
  have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt (x := ex2Star)
  have h01 := (hp0.mul hp1).const_mul 10
  have h02 := (hp0.mul hp2).const_mul 2
  have h12 := hp1.mul hp2
  have hsq0 := (hp0.mul hp0).neg
  have hsq1 := (hp1.mul hp1).const_mul 2
  have hsq2 := (hp2.mul hp2).const_mul (-(7 / 2 : ℝ))
  have hl0 := hp0.const_mul (-12)
  have hl1 := hp1.const_mul (-6)
  have hl2 := hp2.const_mul 56
  have htot :=
    (((((((hsq0.add hsq1).add hsq2).add h01).add h02).add h12).add hl0).add hl1).add hl2
  have hfun : ex2Obj = fun y : EuclideanSpace ℝ (Fin 3) ↦
      (-(y 0 * y 0) + 2 * (y 1 * y 1) + -(7 / 2) * (y 2 * y 2) + 10 * (y 0 * y 1) +
        2 * (y 0 * y 2) + y 1 * y 2 + -12 * y 0 + -6 * y 1) + 56 * y 2 := by
    ext y; simp only [ex2Obj]; ring
  rw [hfun]
  refine hasGradientAt_of_euclidean_fin3 (htot.congr_fderiv ?_)
  ext v
  simp [ex2Star]
  ring

/-- At `x⋆ = (0, 0, 8)` for `(ex2Set, ex2Obj, ex2Constr)`, `f(x⋆) = 224`, `Dc(x⋆) = 0` (so LICQ
fails), and `IsKKTPoint ex2Set ex2Obj ex2Constr ex2Star 0` holds. -/
theorem ex2_licq_fails_and_kkt :
    ex2Star ∈ ex2Set ∧ ex2Constr ex2Star = 0 ∧ ex2Obj ex2Star = 224 ∧
      fderiv ℝ ex2Constr ex2Star = 0 ∧
      IsKKTPoint ex2Set ex2Obj ex2Constr ex2Star 0 := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt (x := ex2Star)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt (x := ex2Star)
  have hp2 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt (x := ex2Star)
  have hgrad_obj := ex2Obj_hasGrad_at_star
  have hderiv_c :
      HasFDerivAt ex2Constr (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2))
        ex2Star := by
    have hc0 : HasFDerivAt (fun y ↦ ex2Constr y 0) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        ex2Star := by
      have h := (((((hp0.mul hp0).const_mul (1 / 2)).sub ((hp1.mul hp1).const_mul (1 / 2))).add
        ((hp2.mul hp2).const_mul 2)).sub (hp2.const_mul 32)).add_const 128
      have hfun : (fun y ↦ ex2Constr y 0) = fun y ↦
          1 / 2 * (y 0 * y 0) - 1 / 2 * (y 1 * y 1) + 2 * (y 2 * y 2) - 32 * y 2 + 128 := by
        ext y; simp [ex2Constr]; ring
      rw [hfun]
      refine h.congr_fderiv ?_
      ext v; simp [ex2Star]; ring
    have hc1 : HasFDerivAt (fun y ↦ ex2Constr y 1) (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
        ex2Star := by
      have h := (((((hp0.mul hp0).const_mul (1 / 2)).add ((hp1.mul hp1).const_mul (1 / 2))).add
        ((hp2.mul hp2).const_mul (1 / 2))).sub (hp2.const_mul 8)).add_const 32
      have hfun : (fun y ↦ ex2Constr y 1) = fun y ↦
          1 / 2 * (y 0 * y 0) + 1 / 2 * (y 1 * y 1) + 1 / 2 * (y 2 * y 2) - 8 * y 2 + 32 := by
        ext y; simp [ex2Constr]; ring
      rw [hfun]
      refine h.congr_fderiv ?_
      ext v; simp [ex2Star]; ring
    have hfd := hasFDerivAt_euclidean_fin3_to_fin2 hc0 hc1
    simpa using hfd
  have hx_mem : ex2Star ∈ ex2Set := by simp [ex2Set, ex2Star]
  have hc_zero : ex2Constr ex2Star = 0 := by
    ext i; fin_cases i <;> (simp [ex2Constr, ex2Star]; norm_num)
  have hobj_val : ex2Obj ex2Star = 224 := by
    simp [ex2Obj, ex2Star]; norm_num
  refine ⟨hx_mem, hc_zero, hobj_val, hderiv_c.fderiv, ?_⟩
  rw [isKKTPoint_iff]
  refine ⟨hc_zero, ?_⟩
  rw [hgrad_obj.gradient, hderiv_c.fderiv, map_zero, add_zero]
  rw [Optimization.mem_normalCone_iff]
  refine ⟨hx_mem, fun y hy ↦ ?_⟩
  simp only [ex2Set, mem_ofPred_eq] at hy
  simp only [PiLp.inner_apply, PiLp.neg_apply, PiLp.sub_apply, Fin.sum_univ_three, ex2Star,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  dsimp only [Function.comp_apply, Fin.succ_zero_eq_one]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_zero, sub_zero, mul_zero, add_zero]
  nlinarith only [hy.1, hy.2]

/-- On `(ex2Set, ex2Obj, ex2Constr)`, `-(∇f(x⋆)) = (-4, -2, 0) ∉ ex2Set` even though
`-(∇f(x⋆)) ∈ N_X(x⋆)` and `IsKKTPoint ex2Set ex2Obj ex2Constr ex2Star 0`, confirming that
normal-cone vectors lie in the ambient Euclidean space `ℝ^n` rather than `X`. -/
theorem ex2_neg_grad_not_mem_ex2Set :
    -(gradient ex2Obj ex2Star) ∉ ex2Set ∧
      IsKKTPoint ex2Set ex2Obj ex2Constr ex2Star 0 := by
  refine ⟨fun hmem ↦ ?_, ex2_licq_fails_and_kkt.2.2.2.2⟩
  rw [ex2Obj_hasGrad_at_star.gradient] at hmem
  have h0 : 0 ≤ (-(WithLp.toLp 2 ![4, 2, (0 : ℝ)])) 0 := hmem.1
  simp only [PiLp.neg_apply, Matrix.cons_val_zero] at h0
  linarith only [h0]

/-- Nonnegative orthant constraint `X = ℝ₊²`. -/
def ex3Set : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ 0 ≤ x 1}

/-- Nonconvex quadratic objective `f(x) = x₁² + x₂² - 4 x₁ x₂` on `ℝ²`. -/
def ex3Obj (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 + (x 1) ^ 2 - 4 * (x 0 * x 1)

/-- Complementarity-type equality constraints `c(x) = (x₁² - x₂² - 4, x₁ x₂)` on `ℝ²`. -/
noncomputable def ex3Constr (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(x 0) ^ 2 - (x 1) ^ 2 - 4, x 0 * x 1]

/-- Optimal solution `x⋆ = (2, 0)` for `(ex3Set, ex3Constr)`. -/
noncomputable def ex3Star : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]

/-- `(2, 0)` is the unique feasible point for `(ex3Set, ex3Constr)`. -/
theorem ex3_unique_feasible (x : EuclideanSpace ℝ (Fin 2)) :
    (x ∈ ex3Set ∧ ex3Constr x = 0) ↔ x = ex3Star := by
  constructor
  · rintro ⟨hx, hcx⟩
    simp only [ex3Set, mem_ofPred_eq] at hx
    have h0 : (x 0) ^ 2 - (x 1) ^ 2 - 4 = 0 := by
      have := congrFun (congrArg WithLp.ofLp hcx) 0
      simpa [ex3Constr] using this
    have h1 : x 0 * x 1 = 0 := by
      have := congrFun (congrArg WithLp.ofLp hcx) 1
      simpa [ex3Constr] using this
    rcases mul_eq_zero.mp h1 with hx0 | hx1
    · exfalso; rw [hx0] at h0; nlinarith only [h0, sq_nonneg (x 1)]
    · have hsq : (x 0) ^ 2 = 4 := by rw [hx1] at h0; linarith only [h0]
      have hx0_pos : x 0 = 2 := by nlinarith only [hx.1, hsq]
      ext i; fin_cases i <;> simp [ex3Star, hx0_pos, hx1]
  · rintro rfl
    refine ⟨by simp [ex3Set, ex3Star], ?_⟩
    ext i
    fin_cases i
    · simp [ex3Constr, ex3Star]; norm_num
    · simp [ex3Constr, ex3Star]

/-- At `x⋆ = (2, 0)` for `(ex3Set, ex3Obj, ex3Constr)`, `f(x⋆) = 4` and
`IsKKTPoint ex3Set ex3Obj ex3Constr ex3Star (-1, 4)` holds. -/
theorem ex3_isKKTPoint :
    ex3Obj ex3Star = 4 ∧
      IsKKTPoint ex3Set ex3Obj ex3Constr ex3Star (WithLp.toLp 2 ![-1, 4]) := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).hasFDerivAt (x := ex3Star)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).hasFDerivAt (x := ex3Star)
  have hgrad : HasGradientAt ex3Obj (WithLp.toLp 2 ![4, -8]) ex3Star := by
    have h := ((hp0.mul hp0).add (hp1.mul hp1)).sub ((hp0.mul hp1).const_mul 4)
    have hfun : ex3Obj = fun y : EuclideanSpace ℝ (Fin 2) ↦
        y 0 * y 0 + y 1 * y 1 - 4 * (y 0 * y 1) := by ext y; simp [ex3Obj]; ring
    rw [hfun]
    refine hasGradientAt_of_euclidean_fin2 (h.congr_fderiv ?_)
    ext v; simp [ex3Star]; ring
  have hc0 : HasFDerivAt (fun y ↦ ex3Constr y 0)
      (4 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0) ex3Star := by
    have h := ((hp0.mul hp0).sub (hp1.mul hp1)).sub_const 4
    have hfun : (fun y ↦ ex3Constr y 0) = fun y ↦ y 0 * y 0 - y 1 * y 1 - 4 := by
      ext y; simp [ex3Constr]; ring
    rw [hfun]
    refine h.congr_fderiv ?_
    ext v; simp [ex3Star]; ring
  have hc1 : HasFDerivAt (fun y ↦ ex3Constr y 1)
      (2 • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1) ex3Star := by
    have h := hp0.mul hp1
    have hfun : (fun y ↦ ex3Constr y 1) = fun y ↦ y 0 * y 1 := by
      ext y; simp [ex3Constr]
    rw [hfun]
    refine h.congr_fderiv ?_
    ext v; simp [ex3Star]
  have hfc := hasFDerivAt_euclidean_fin2 hc0 hc1
  have hadj : (fderiv ℝ ex3Constr ex3Star).adjoint (WithLp.toLp 2 ![-1, 4]) =
      WithLp.toLp 2 ![-4, 8] := by
    apply ext_inner_right ℝ
    intro v
    rw [ContinuousLinearMap.adjoint_inner_left, hfc.fderiv]
    simp [PiLp.inner_apply, Fin.sum_univ_two]
    ring
  refine ⟨by simp [ex3Obj, ex3Star]; norm_num, ?_⟩
  rw [isKKTPoint_iff]
  refine ⟨((ex3_unique_feasible ex3Star).mpr rfl).2, ?_⟩
  have hsum : gradient ex3Obj ex3Star +
      (fderiv ℝ ex3Constr ex3Star).adjoint (WithLp.toLp 2 ![-1, 4]) = 0 := by
    rw [hgrad.gradient, hadj]
    ext i; fin_cases i <;> simp
  rw [hsum, neg_zero]
  exact Optimization.zero_mem_normalCone ((ex3_unique_feasible ex3Star).mpr rfl).1

end Examples

/-! ### 2. Compiling Counterexamples for Mathematical Errata -/

section ErrataCounterexamples

private lemma metricProj_Icc_of_ge {a b u : ℝ} (hab : a ≤ b) (hu : b ≤ u) :
    Optimization.metricProj (Icc a b) u = b := by
  refine ((Optimization.eq_metricProj_iff ⟨b, right_mem_Icc.mpr hab⟩
    isClosed_Icc (convex_Icc a b)).mpr ⟨right_mem_Icc.mpr hab, fun y hy ↦ ?_⟩).symm
  simp only [RCLike.inner_apply, conj_trivial]
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (sub_nonneg.mpr hu)

/-- Counterexample to unconditional feasibility of limit points: on `X = [-1, 1] ⊂ ℝ` with
`f(x) = -10 x`, `c(x) = x`, `(x_0, z_0, λ_0, μ_0, δ_0) = (0, 0, 0, 0, 1)`, `β = 1/2`, `r = 1/2`,
`η = 10`, and any `α > 0`, `X` is compact and convex, `(0, 10)` is a KKT point, and
`η > L_p + 2 ρ L_c ^ 2` holds, yet `x_k = 1` for every `k ≥ 1`. Consequently every limit point
`(x̄, z̄, λ̄, μ̄)` has `x̄ = 1`, `c(x̄) = 1 ≠ 0`, and fails KKT. -/
theorem counterexample_thm2_not_kkt {α : ℝ} (hα : 0 < α) :
    let X : Set ℝ := Icc (-1) 1
    let f : ℝ → ℝ := fun x ↦ -10 * x
    let c : ℝ → ℝ := fun x ↦ x
    let s₀ : PLagState ℝ ℝ := ⟨0, 0, 0, 0, 1⟩
    let s := pLagIter X f c α (1 / 2) 10 (1 / 2) s₀
    (X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ Bornology.IsBounded X) ∧
      IsKKTPoint X f c 0 10 ∧
      ((0 : ℝ) + 2 * rhoParam α (1 / 2) * (1 : ℝ) ^ 2 < 10) ∧
      (∀ k ≥ 1, (s k).x = 1) ∧
      (∀ (xBar zBar lamBar muBar : ℝ) (φ : ℕ → ℕ), StrictMono φ →
        Tendsto (fun j ↦ (s (φ j)).x) atTop (𝓝 xBar) →
        Tendsto (fun j ↦ (s (φ j)).z) atTop (𝓝 zBar) →
        Tendsto (fun j ↦ (s (φ j)).lam) atTop (𝓝 lamBar) →
        Tendsto (fun j ↦ (s (φ j)).mu) atTop (𝓝 muBar) →
        xBar = 1 ∧ c xBar ≠ 0 ∧ ¬ IsKKTPoint X f c xBar lamBar) := by
  intro X f c s₀ s
  have hX_ne : X.Nonempty := ⟨0, by simp [X]⟩
  have hX_closed : IsClosed X := isClosed_Icc
  have hX_conv : Convex ℝ X := convex_Icc (-1) 1
  have hX_bdd : Bornology.IsBounded X := Metric.isBounded_Icc (-1) 1
  have hf_grad : ∀ x : ℝ, gradient f x = -10 := fun x ↦ by
    have hd : HasDerivAt f (-10) x := by
      simpa [f] using (hasDerivAt_id x).const_mul (-10 : ℝ)
    exact hd.hasGradientAt'.gradient
  have hc_fderiv : ∀ x : ℝ, fderiv ℝ c x = ContinuousLinearMap.id ℝ ℝ := fun x ↦
    (hasFDerivAt_id x).fderiv
  have hkkt0 : IsKKTPoint X f c 0 10 := by
    rw [isKKTPoint_iff]
    refine ⟨rfl, ?_⟩
    rw [hf_grad 0, hc_fderiv 0]
    simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
    have h0 : -((-10 : ℝ) + 10) = 0 := by norm_num
    rw [h0]
    exact Optimization.zero_mem_normalCone (by simp [X])
  have hrho_lt : rhoParam α (1 / 2) < 2 := by
    have hlt := rhoParam_lt_inv hα (by norm_num : (0 : ℝ) < 1 / 2)
    simpa using hlt
  have hrho_pos := rhoParam_pos hα (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hη_gt : (0 : ℝ) + 2 * rhoParam α (1 / 2) * (1 : ℝ) ^ 2 < 10 := by linarith
  have hgrad_L : ∀ (z lam mu x : ℝ),
      gradient (fun y ↦ pLagrangian f c α (1 / 2) y z lam mu) x = -10 + lam := by
    intro z lam mu x
    rw [gradient_pLagrangian_x f c α (1 / 2) z lam mu
      (differentiableAt_id.const_mul (-10)) differentiableAt_id,
      hf_grad x, hc_fderiv x, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]
  have hmu_bound : ∀ k : ℕ, ‖(s k).mu‖ ≤ 1 := fun k ↦ by
    have h := norm_muIter_le X f c hα (by norm_num : (0 : ℝ) ≤ 1 / 2) 10
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      (s₀ := s₀) (by norm_num) k
    norm_num [s₀] at h
    exact h
  have hx_eq_one : ∀ k ≥ 1, (s k).x = 1 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    induction m with
    | zero =>
      change (pLagIter X f c α (1 / 2) 10 (1 / 2) s₀ (0 + 1)).x = 1
      rw [xIter_succ_eq]
      change Optimization.metricProj X
        (s₀.x - (10 : ℝ)⁻¹ • gradient (fun y ↦ pLagrangian f c α (1 / 2) y s₀.z s₀.lam s₀.mu)
          s₀.x) = 1
      rw [hgrad_L 0 0 0 0]
      simp only [s₀, add_zero]
      have hu : (0 : ℝ) - (10 : ℝ)⁻¹ • (-10 : ℝ) = 1 := by norm_num
      rw [hu]
      exact metricProj_Icc_of_ge (by norm_num) le_rfl
    | succ m ih =>
      have hxm : (s (m + 1)).x = 1 := ih (by omega)
      have hlam_m : (s (m + 1)).lam = (s (m + 1)).mu + rhoParam α (1 / 2) := by
        have h := lamIter_succ_eq_lambdaHat X f c α (1 / 2) 10 (1 / 2) s₀ m
        change (s (m + 1)).lam = (s (m + 1)).mu + rhoParam α (1 / 2) • c (s (m + 1)).x at h
        rw [h, hxm]
        simp [c]
      have hmu_le : (s (m + 1)).mu ≤ 1 := (le_abs_self _).trans (hmu_bound (m + 1))
      have hlam_lt : (s (m + 1)).lam < 3 := by linarith
      change (pLagIter X f c α (1 / 2) 10 (1 / 2) s₀ ((m + 1) + 1)).x = 1
      rw [xIter_succ_eq]
      change Optimization.metricProj X
        ((s (m + 1)).x - (10 : ℝ)⁻¹ •
          gradient (fun y ↦ pLagrangian f c α (1 / 2) y (s (m + 1)).z (s (m + 1)).lam
            (s (m + 1)).mu) (s (m + 1)).x) = 1
      rw [hgrad_L _ _ _ (s (m + 1)).x, hxm]
      have hu : (1 : ℝ) - (10 : ℝ)⁻¹ • (-10 + (s (m + 1)).lam) ≥ 1 := by
        rw [smul_eq_mul]
        linarith
      exact metricProj_Icc_of_ge (by norm_num) hu
  refine ⟨⟨hX_ne, hX_closed, hX_conv, hX_bdd⟩, hkkt0, hη_gt, hx_eq_one,
    fun xBar zBar lamBar muBar φ hφ hx_lim _ _ _ ↦ ?_⟩
  have hx_const : ∀ᶠ j in atTop, (s (φ j)).x = 1 := by
    refine eventually_atTop.mpr ⟨1, fun j hj ↦ ?_⟩
    exact hx_eq_one (φ j) (hj.trans (hφ.id_le j))
  have hxBar : xBar = 1 :=
    tendsto_nhds_unique hx_lim (tendsto_const_nhds.congr' (hx_const.mono fun _ h ↦ h.symm))
  have hc_ne : c xBar ≠ 0 := by rw [hxBar]; norm_num [c]
  exact ⟨hxBar, hc_ne, fun hkkt ↦ hc_ne hkkt.feasible⟩

/-- Counterexample to the asymptotic bound `∃ C, ∀ k, ‖z_{k+1}‖ ≤ C * ‖z_{k+1} - z_k‖`: in the
setting of `counterexample_thm2_not_kkt`, for every `α > 0` and every `C : ℝ`, `z_k = ρ / α` is
nonzero and constant for all `k ≥ 1`, so `‖z_2‖ = ρ / α > 0 = C * ‖z_2 - z_1‖`. -/
theorem counterexample_remark1_z_bound {α : ℝ} (hα : 0 < α) :
    let X : Set ℝ := Icc (-1) 1
    let f : ℝ → ℝ := fun x ↦ -10 * x
    let c : ℝ → ℝ := fun x ↦ x
    let s₀ : PLagState ℝ ℝ := ⟨0, 0, 0, 0, 1⟩
    let s := pLagIter X f c α (1 / 2) 10 (1 / 2) s₀
    (∀ k ≥ 1, (s k).z = rhoParam α (1 / 2) / α) ∧
      ¬ ∃ C : ℝ, ∀ k : ℕ, ‖(s (k + 1)).z‖ ≤ C * ‖(s (k + 1)).z - (s k).z‖ := by
  intro X f c s₀ s
  have hx_one := (counterexample_thm2_not_kkt hα).2.2.2.1
  have hz_const : ∀ k ≥ 1, (s k).z = rhoParam α (1 / 2) / α := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hz_m : (s (m + 1)).z = zHat α (s (m + 1)).lam (s (m + 1)).mu :=
      zIter_succ_eq_zHat X f c α (1 / 2) 10 (1 / 2) s₀ m
    have hlam_m : (s (m + 1)).lam = lambdaHat c α (1 / 2) (s (m + 1)).x (s (m + 1)).mu :=
      lamIter_succ_eq_lambdaHat X f c α (1 / 2) 10 (1 / 2) s₀ m
    have hx_m : (s (m + 1)).x = 1 := hx_one (m + 1) (by omega)
    rw [hz_m, hlam_m, zHat_def, lambdaHat_def, hx_m]
    simp only [c, add_sub_cancel_left, smul_eq_mul, mul_one]
    ring
  refine ⟨hz_const, ?_⟩
  rintro ⟨C, hC⟩
  have h1 := hC 1
  rw [hz_const 2 (by omega), hz_const 1 (by omega), sub_self, norm_zero, mul_zero] at h1
  have hrho_pos := rhoParam_pos hα (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hpos : 0 < ‖rhoParam α (1 / 2) / α‖ := by
    rw [Real.norm_of_nonneg (div_nonneg hrho_pos.le hα.le)]
    exact div_pos hrho_pos hα
  linarith

/-- Counterexample showing why consistency hypotheses at `k = 0` are needed for the one-step
multiplier bound and Lagrangian decrease: on the compact convex interval `X = [-1, 1] ⊂ ℝ` with
`f = 0`, `c = 0` (`L_p = 1 > 0`, `L_c = 0`), `α = 20`, `β = 1/2`, `η = 10`, `r = 1/2`, and
inconsistent initialization `s₀ = (0, 0, 10, 0, 1)`, one obtains
`‖λ₁ - λ₀‖² = 1000000 / 10201 > 2 = 2 ρ² L_c² ‖x₁ - x₀‖² + 2 δ₀` and
`L_β(s₁) - L_β(s₀) > 2 δ₀ / ρ` at `k = 0`. -/
theorem counterexample_lem3_lem4_init_k0 :
    let X : Set ℝ := Icc (-1) 1
    let f : ℝ → ℝ := fun _ ↦ 0
    let c : ℝ → ℝ := fun _ ↦ 0
    let α : ℝ := 20
    let β : ℝ := 1 / 2
    let η : ℝ := 10
    let r : ℝ := 1 / 2
    let s₀ : PLagState ℝ ℝ := ⟨0, 0, 10, 0, 1⟩
    let s₁ := pLagIter X f c α β η r s₀ 1
    (X.Nonempty ∧ IsClosed X ∧ Convex ℝ X ∧ Bornology.IsBounded X ∧ IsKKTPoint X f c 0 0) ∧
      ((0 : ℝ) < 1 ∧ 1 + 2 * rhoParam α β * (0 : ℝ) ^ 2 < η) ∧
      (2 * (rhoParam α β) ^ 2 * (0 : ℝ) ^ 2 * ‖s₁.x - s₀.x‖ ^ 2 + 2 * s₀.delta <
        ‖s₁.lam - s₀.lam‖ ^ 2) ∧
      (pLagrangian f c α β s₀.x s₀.z s₀.lam s₀.mu -
          (1 / 2) * (η - 1 - 2 * rhoParam α β * (0 : ℝ) ^ 2) * ‖s₁.x - s₀.x‖ ^ 2 +
          2 * s₀.delta / rhoParam α β <
        pLagrangian f c α β s₁.x s₁.z s₁.lam s₁.mu) := by
  intro X f c α β η r s₀ s₁
  have h0_mem : (0 : ℝ) ∈ X := by norm_num [X]
  have hkkt : IsKKTPoint X f c 0 0 := by
    rw [isKKTPoint_iff]
    refine ⟨rfl, ?_⟩
    have hf0 : gradient f 0 = 0 := by simp [f]
    have hc0 : fderiv ℝ c 0 = 0 := fderiv_const_apply (0 : ℝ)
    rw [hf0, hc0, map_zero, add_zero, neg_zero]
    exact Optimization.zero_mem_normalCone h0_mem
  have hrho : rhoParam α β = 20 / 11 := by
    rw [rhoParam_def]; dsimp [α, β]; norm_num
  have hgam_div : gammaStep α β s₀.lam s₀.mu s₀.delta / rhoParam α β = 1 / 101 := by
    rw [gammaStep_def, hrho]
    dsimp [s₀]
    norm_num
  have hx₁ : s₁.x = 0 := by
    change (pLagIter X f c α β η r s₀ (0 + 1)).x = 0
    rw [xIter_succ_eq, pLagIter_zero]
    have hg0 : gradient (fun y ↦ pLagrangian f c α β y s₀.z s₀.lam s₀.mu) s₀.x = 0 := by
      rw [gradient_pLagrangian_x f c α β s₀.z s₀.lam s₀.mu
        (differentiableAt_const 0) (differentiableAt_const 0)]
      have hf0 : gradient f s₀.x = 0 := by simp [f]
      have hc0 : fderiv ℝ c s₀.x = 0 := fderiv_const_apply (0 : ℝ)
      rw [hf0, hc0]
      simp
    rw [hg0, smul_zero, sub_zero]
    exact Optimization.metricProj_eq_self h0_mem
  have hmu₁ : s₁.mu = 10 / 101 := by
    change (pLagIter X f c α β η r s₀ (0 + 1)).mu = 10 / 101
    rw [muIter_succ_eq, pLagIter_zero, hgam_div]
    dsimp [s₀]
    norm_num
  have hlam₁ : s₁.lam = 10 / 101 := by
    change (pLagIter X f c α β η r s₀ (0 + 1)).lam = 10 / 101
    rw [lamIter_succ_eq_lambdaHat, lambdaHat_def, hmu₁]
    simp [c]
  have hz₁ : s₁.z = 0 := by
    change (pLagIter X f c α β η r s₀ (0 + 1)).z = 0
    rw [zIter_succ_eq_zHat, zHat_def, hlam₁, hmu₁, sub_self, smul_zero]
  refine ⟨⟨⟨0, h0_mem⟩, isClosed_Icc, convex_Icc (-1) 1, Metric.isBounded_Icc (-1) 1, hkkt⟩,
    ⟨by norm_num, by dsimp [η]; linarith⟩, ?_, ?_⟩
  · rw [hlam₁, hx₁]
    dsimp [s₀]
    norm_num [Real.norm_eq_abs]
  · rw [hx₁, hz₁, hlam₁, hmu₁]
    dsimp [s₀, α, β, η]
    rw [pLagrangian_def, pLagrangian_def, hrho]
    simp only [f, c, sub_zero, add_zero, norm_zero, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, RCLike.inner_apply,
      conj_trivial, Real.norm_eq_abs, sq_abs]
    norm_num

private lemma abs_sub_div_sqrt_le (x y : ℝ) :
    |x / √(1 + x ^ 2) - y / √(1 + y ^ 2)| ≤ |x - y| := by
  let g : ℝ → ℝ := fun t ↦ t / √(1 + t ^ 2)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g ((1 + t ^ 2)⁻¹ / √(1 + t ^ 2)) t := by
    intro t
    have hpos : 0 < 1 + t ^ 2 := by positivity
    have hsq : HasDerivAt (fun u : ℝ ↦ √(1 + u ^ 2)) ((2 * t) / (2 * √(1 + t ^ 2))) t := by
      have hinner : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * t) t := by
        simpa using ((hasDerivAt_pow 2 t).const_add 1)
      exact hinner.sqrt hpos.ne'
    have hdiv := (hasDerivAt_id t).div hsq (Real.sqrt_ne_zero'.mpr hpos)
    refine hdiv.congr_deriv ?_
    have hsqrt_sq : √(1 + t ^ 2) ^ 2 = 1 + t ^ 2 := Real.sq_sqrt hpos.le
    change (1 * √(1 + t ^ 2) - t * (2 * t / (2 * √(1 + t ^ 2)))) / √(1 + t ^ 2) ^ 2 =
      (1 + t ^ 2)⁻¹ / √(1 + t ^ 2)
    have hsqrt_ne : √(1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hpos.ne', hsqrt_ne]
    nlinarith [hsqrt_sq]
  have hg_bound : ∀ t : ℝ, ‖(1 + t ^ 2)⁻¹ / √(1 + t ^ 2)‖ ≤ 1 := fun t ↦ by
    have h1 : 1 ≤ 1 + t ^ 2 := le_add_of_nonneg_right (sq_nonneg t)
    have h2 : 1 ≤ √(1 + t ^ 2) := Real.one_le_sqrt.mpr h1
    rw [Real.norm_of_nonneg (by positivity), div_le_one (by positivity)]
    have hinv : (1 + t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith only [hinv, h2]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun t _ ↦ (hg_deriv t).differentiableAt)
    (fun t _ ↦ by simpa [(hg_deriv t).deriv] using hg_bound t) convex_univ
    (mem_univ y) (mem_univ x)
  simpa [g, Real.norm_eq_abs, one_mul] using hmv

private lemma abs_sin_sub_sin_le (x y : ℝ) : |Real.sin x - Real.sin y| ≤ |x - y| := by
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (Real.hasDerivAt_sin t).differentiableAt)
    (fun t _ ↦ by
      rw [(Real.hasDerivAt_sin t).deriv, Real.norm_eq_abs]
      exact Real.abs_cos_le_one t)
    convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs, one_mul] using hmv

private lemma abs_cos_sub_cos_le (x y : ℝ) : |Real.cos x - Real.cos y| ≤ |x - y| := by
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ ↦ (Real.hasDerivAt_cos t).differentiableAt)
    (fun t _ ↦ by
      rw [(Real.hasDerivAt_cos t).deriv, Real.norm_eq_abs, abs_neg]
      exact Real.abs_sin_le_one t)
    convex_univ (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs, one_mul] using hmv

private lemma lem4_ce_hasDeriv_f (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ √(1 + t ^ 2)) (x / √(1 + x ^ 2)) x := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hinner : HasDerivAt (fun u : ℝ ↦ 1 + u ^ 2) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).const_add 1)
  refine (hinner.sqrt hpos.ne').congr_deriv ?_
  field_simp

private lemma lem4_ce_hasDeriv_c (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t / 2 + Real.sin t) (1 / 2 + Real.cos x) x := by
  have h := ((hasDerivAt_id x).div_const 2).add (Real.hasDerivAt_sin x)
  exact h.congr_deriv (by norm_num)

private lemma lem4_ce_assumptions :
    let X : Set ℝ := Set.univ
    let f : ℝ → ℝ := fun x ↦ √(1 + x ^ 2)
    let c : ℝ → ℝ := fun x ↦ x / 2 + Real.sin x
    (X.Nonempty ∧ IsClosed X ∧ Convex ℝ X) ∧
      LipschitzOnWith 1 (gradient f) X ∧
      LipschitzOnWith 1 (fderiv ℝ c) X ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖c x - c y‖ ≤ (3 / 2 : ℝ) * ‖x - y‖) ∧
      BddBelow (f '' X) ∧
      Tendsto f (cocompact ℝ ⊓ 𝓟 X) atTop ∧
      IsKKTPoint X f c 0 0 := by
  intro X f c
  have hf_hasDeriv : ∀ x : ℝ, HasDerivAt f (x / √(1 + x ^ 2)) x := lem4_ce_hasDeriv_f
  have hf_grad : ∀ x : ℝ, gradient f x = x / √(1 + x ^ 2) := fun x ↦
    (hf_hasDeriv x).hasGradientAt'.gradient
  have hc_hasDeriv : ∀ x : ℝ, HasDerivAt c (1 / 2 + Real.cos x) x := lem4_ce_hasDeriv_c
  have hf_lip : LipschitzOnWith 1 (gradient f) X := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun x _ y _ ↦ ?_
    rw [hf_grad x, hf_grad y, dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact abs_sub_div_sqrt_le x y
  have hc_grad_lip : LipschitzOnWith 1 (fderiv ℝ c) X := by
    refine lipschitzOnWith_iff_dist_le_mul.mpr fun x _ y _ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, Real.norm_eq_abs]
    refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _) fun v ↦ ?_
    rw [sub_apply, (hc_hasDeriv x).hasFDerivAt.fderiv, (hc_hasDeriv y).hasFDerivAt.fderiv]
    simp only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, Real.norm_eq_abs]
    have hmul : |(v * (1 / 2 + Real.cos x) - v * (1 / 2 + Real.cos y))| =
        |Real.cos x - Real.cos y| * |v| := by
      rw [show v * (1 / 2 + Real.cos x) - v * (1 / 2 + Real.cos y) =
          (Real.cos x - Real.cos y) * v by ring, abs_mul]
    rw [hmul]
    exact mul_le_mul_of_nonneg_right (abs_cos_sub_cos_le x y) (abs_nonneg v)
  have hc_lip : ∀ x ∈ X, ∀ y ∈ X, ‖c x - c y‖ ≤ (3 / 2 : ℝ) * ‖x - y‖ := by
    intro x _ y _
    simp only [c, Real.norm_eq_abs]
    have hsplit : x / 2 + Real.sin x - (y / 2 + Real.sin y) =
        (x - y) / 2 + (Real.sin x - Real.sin y) := by ring
    have hdiv : |(x - y) / 2| = |x - y| / 2 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hle : |x - y| / 2 + |Real.sin x - Real.sin y| ≤ |x - y| / 2 + |x - y| :=
      by linarith [abs_sin_sub_sin_le x y]
    rw [hsplit]
    calc
      |(x - y) / 2 + (Real.sin x - Real.sin y)|
          ≤ |(x - y) / 2| + |Real.sin x - Real.sin y| := abs_add_le _ _
      _ = |x - y| / 2 + |Real.sin x - Real.sin y| := by rw [hdiv]
      _ ≤ |x - y| / 2 + |x - y| := hle
      _ = (3 / 2 : ℝ) * |x - y| := by ring
  have hf_bdd : BddBelow (f '' X) := ⟨1, by
    rintro _ ⟨x, _, rfl⟩
    exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg x))⟩
  have hf_coerc : Tendsto f (cocompact ℝ ⊓ 𝓟 X) atTop := by
    have hinf : (cocompact ℝ ⊓ 𝓟 (Set.univ : Set ℝ)) = cocompact ℝ := by simp
    change Tendsto f (cocompact ℝ ⊓ 𝓟 Set.univ) atTop
    rw [hinf]
    refine tendsto_atTop.mpr fun M ↦ ?_
    have hevt : {x : ℝ | |x| ≤ M}ᶜ ⊆ {x : ℝ | M ≤ f x} := fun x hx ↦ by
      simp only [mem_compl_iff, mem_ofPred_eq, not_le] at hx
      rcases le_or_gt M 0 with hM | hM
      · exact hM.trans (Real.sqrt_nonneg _)
      · exact Real.le_sqrt_of_sq_le (by nlinarith [sq_abs x])
    exact Filter.mem_of_superset (isCompact_closedBall (0 : ℝ) M).compl_mem_cocompact <| by
      intro x hx
      apply hevt
      simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hkkt : IsKKTPoint X f c 0 0 := by
    rw [isKKTPoint_iff]
    refine ⟨by simp [c], ?_⟩
    rw [hf_grad 0, zero_div, (hc_hasDeriv 0).hasFDerivAt.fderiv, map_zero, add_zero, neg_zero]
    exact Optimization.zero_mem_normalCone (mem_univ 0)
  exact ⟨⟨⟨0, mem_univ 0⟩, isClosed_univ, convex_univ⟩, hf_lip, hc_grad_lip, hc_lip, hf_bdd,
    hf_coerc, hkkt⟩

private lemma lem4_ce_exists_root {η : ℝ} (hη : 90 < η) :
    ∃ (N : ℕ) (x₀ : ℝ), (10 * η + 100 : ℝ) < N ∧
      x₀ ∈ Icc (2 * Real.pi * N + 4 * Real.pi / 3) (2 * Real.pi * N + 3 * Real.pi / 2) ∧
      x₀ / √(1 + x₀ ^ 2) + 20 * (x₀ / 2 + Real.sin x₀) * (1 / 2 + Real.cos x₀) =
        (Real.pi / 2) * η ∧
      Real.sin x₀ ≤ -√3 / 2 ∧
      0 ≤ Real.sin (x₀ - Real.pi / 2) := by
  let c : ℝ → ℝ := fun x ↦ x / 2 + Real.sin x
  obtain ⟨N, hN⟩ := exists_nat_gt (10 * η + 100)
  have hN_real : (10 * η + 100 : ℝ) < N := hN
  let a : ℝ := 2 * Real.pi * N + 4 * Real.pi / 3
  let b : ℝ := 2 * Real.pi * N + 3 * Real.pi / 2
  have hab : a ≤ b := by dsimp [a, b]; linarith [Real.pi_pos]
  let g : ℝ → ℝ := fun x ↦ x / √(1 + x ^ 2) + 20 * c x * (1 / 2 + Real.cos x)
  have hg_cont : Continuous g := by
    have hsqrt_cont : Continuous fun x : ℝ ↦ √(1 + x ^ 2) :=
      (continuous_const.add (continuous_pow 2)).sqrt
    exact (continuous_id.div hsqrt_cont fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne').add
      ((continuous_const.mul ((continuous_id.div_const 2).add Real.continuous_sin)).mul
        (continuous_const.add Real.continuous_cos))
  have hcos_a : Real.cos a = -1 / 2 := by
    have hper : Real.cos a = Real.cos (4 * Real.pi / 3) := by
      rw [show a = 4 * Real.pi / 3 + (N : ℕ) * (2 * Real.pi) by dsimp [a]; ring]
      exact Real.cos_add_nat_mul_two_pi (4 * Real.pi / 3) N
    rw [hper, show 4 * Real.pi / 3 = Real.pi + Real.pi / 3 by ring, Real.cos_add,
      Real.cos_pi, Real.sin_pi, zero_mul, sub_zero, neg_one_mul, Real.cos_pi_div_three]
    ring
  have hga : g a < (Real.pi / 2) * η := by
    dsimp [g]
    rw [hcos_a]
    have h1 : a / √(1 + a ^ 2) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
      exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg a])
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hca : Real.pi * N ≤ c a := by
      dsimp [c, a]
      linarith only [Real.neg_one_le_sin a, hpi]
    nlinarith only [h1, hca, hpi, hN_real, hη]
  have hcos_b : Real.cos b = 0 := by
    have hper : Real.cos b = Real.cos (3 * Real.pi / 2) := by
      rw [show b = 3 * Real.pi / 2 + (N : ℕ) * (2 * Real.pi) by dsimp [b]; ring]
      exact Real.cos_add_nat_mul_two_pi (3 * Real.pi / 2) N
    rw [hper, show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.cos_add,
      Real.cos_pi, Real.sin_pi, Real.cos_pi_div_two]
    ring
  have hsin_b : Real.sin b = -1 := by
    have hper : Real.sin b = Real.sin (3 * Real.pi / 2) := by
      rw [show b = 3 * Real.pi / 2 + (N : ℕ) * (2 * Real.pi) by dsimp [b]; ring]
      exact Real.sin_add_nat_mul_two_pi (3 * Real.pi / 2) N
    rw [hper, show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add,
      Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]
    ring
  have hgb : (Real.pi / 2) * η < g b := by
    dsimp [g, c]
    rw [hcos_b, hsin_b]
    have hb_ge : -1 ≤ b / √(1 + b ^ 2) := by
      have hpos : 0 < √(1 + b ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [le_div_iff₀ hpos]
      have hle : -b ≤ √(1 + b ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg (-b)])
      linarith only [hle]
    have hpi_ub : Real.pi < 3.15 := Real.pi_lt_d2
    have hpi_lb : (3 : ℝ) < Real.pi := Real.pi_gt_three
    have hcb : Real.pi * N ≤ b / 2 + (-1) := by dsimp [b]; linarith only [hpi_lb]
    nlinarith only [hb_ge, hcb, hpi_ub, hpi_lb, hN_real, hη]
  obtain ⟨x₀, hx₀_mem, hx₀_eq⟩ := intermediate_value_Icc hab hg_cont.continuousOn
    ⟨hga.le, hgb.le⟩
  have hsin_x₀ : Real.sin x₀ ≤ -√3 / 2 := by
    have hθ : 4 * Real.pi / 3 ≤ x₀ - 2 * Real.pi * N ∧ x₀ - 2 * Real.pi * N ≤ 3 * Real.pi / 2 := by
      dsimp [a, b] at hx₀_mem
      constructor <;> linarith only [hx₀_mem.1, hx₀_mem.2]
    have hper : Real.sin x₀ = Real.sin (x₀ - 2 * Real.pi * N) := by
      have harg : x₀ = (x₀ - 2 * Real.pi * N) + (N : ℕ) * (2 * Real.pi) := by ring
      conv_lhs => rw [harg]
      exact Real.sin_add_nat_mul_two_pi (x₀ - 2 * Real.pi * N) N
    let φ := x₀ - 2 * Real.pi * N - Real.pi
    have hφ : Real.pi / 3 ≤ φ ∧ φ ≤ Real.pi / 2 := by
      constructor <;> linarith only [hθ.1, hθ.2]
    have hsin_eq : Real.sin (x₀ - 2 * Real.pi * N) = -Real.sin φ := by
      rw [show x₀ - 2 * Real.pi * N = Real.pi + φ by dsimp [φ]; ring, Real.sin_add,
        Real.sin_pi, Real.cos_pi]
      ring
    have hsin_mono : Real.sin (Real.pi / 3) ≤ Real.sin φ :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [Real.pi_pos, hφ.1]) hφ.2 hφ.1
    rw [hper, hsin_eq, Real.sin_pi_div_three] at *
    linarith only [hsin_mono]
  have hsin_x₁ : 0 ≤ Real.sin (x₀ - Real.pi / 2) := by
    have hper : Real.sin (x₀ - Real.pi / 2) = Real.sin (x₀ - Real.pi / 2 - 2 * Real.pi * N) := by
      have harg : x₀ - Real.pi / 2 =
          (x₀ - Real.pi / 2 - 2 * Real.pi * N) + (N : ℕ) * (2 * Real.pi) := by ring
      conv_lhs => rw [harg]
      exact Real.sin_add_nat_mul_two_pi (x₀ - Real.pi / 2 - 2 * Real.pi * N) N
    have hmem : 0 ≤ x₀ - Real.pi / 2 - 2 * Real.pi * N ∧
        x₀ - Real.pi / 2 - 2 * Real.pi * N ≤ Real.pi := by
      dsimp [a, b] at hx₀_mem
      constructor <;> linarith only [hx₀_mem.1, hx₀_mem.2, Real.pi_pos]
    rw [hper]
    exact Real.sin_nonneg_of_nonneg_of_le_pi hmem.1 hmem.2
  exact ⟨N, x₀, hN_real, hx₀_mem, hx₀_eq, hsin_x₀, hsin_x₁⟩

private lemma lem4_ce_f_sub_le (x₀ x₁ : ℝ) (hsub : x₀ - x₁ = Real.pi / 2) :
    √(1 + x₀ ^ 2) - √(1 + x₁ ^ 2) ≤ Real.pi / 2 := by
  let f : ℝ → ℝ := fun x ↦ √(1 + x ^ 2)
  have hf_hasDeriv : ∀ x : ℝ, HasDerivAt f (x / √(1 + x ^ 2)) x := lem4_ce_hasDeriv_f
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (C := 1)
    (fun t _ ↦ (hf_hasDeriv t).differentiableAt)
    (fun t _ ↦ by
      rw [(hf_hasDeriv t).deriv, Real.norm_eq_abs, abs_div,
        abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
        div_le_one (Real.sqrt_pos.mpr (by positivity))]
      exact Real.le_sqrt_of_sq_le (by nlinarith only [sq_abs t]))
    convex_univ (mem_univ x₁) (mem_univ x₀)
  simp only [Real.norm_eq_abs, one_mul] at hmv
  rw [hsub, abs_of_pos (half_pos Real.pi_pos)] at hmv
  exact (le_abs_self _).trans hmv

/-- Counterexample showing that on unbounded `X = ℝ` no uniform step parameter `η` independent of
initialization suffices for one-step Lagrangian decrease: with `f(x) = √(1 + x²)`,
`c(x) = x / 2 + sin x`, `α = 40`, `β = 1/40 ∈ (0, 1)` (`ρ = 20`), `δ_0 = 1`, `r = 1 / 2`,
`∇f` and `Dc` are `1`-Lipschitz, `c` is `3/2`-Lipschitz, `f ≥ 1` is coercive, and `(0, 0)` is a
KKT point, yet for any `η > 2 * ρ * L_c^2 = 90` there exists a consistent initialization
`(x_0, z_0, λ_0, μ_0, δ_0)` satisfying `x_0 ∈ X`, `λ_0 = λ̂(x_0, μ_0)`, `z_0 = ẑ(λ_0, μ_0)`
for which `L_β(s_1) > L_β(s_0) + 2 δ_0 / ρ`. -/
theorem counterexample_lem4_unbounded_nonuniform_Lp {η : ℝ} (hη : 90 < η) :
    let X : Set ℝ := Set.univ
    let f : ℝ → ℝ := fun x ↦ √(1 + x ^ 2)
    let c : ℝ → ℝ := fun x ↦ x / 2 + Real.sin x
    let α : ℝ := 40
    let β : ℝ := 1 / 40
    ((X.Nonempty ∧ IsClosed X ∧ Convex ℝ X) ∧
      LipschitzOnWith 1 (gradient f) X ∧
      LipschitzOnWith 1 (fderiv ℝ c) X ∧
      (∀ x ∈ X, ∀ y ∈ X, ‖c x - c y‖ ≤ (3 / 2 : ℝ) * ‖x - y‖) ∧
      BddBelow (f '' X) ∧
      Tendsto f (cocompact ℝ ⊓ 𝓟 X) atTop ∧
      IsKKTPoint X f c 0 0) ∧
    (0 < α ∧ 0 < β ∧ β < 1 ∧ 2 * rhoParam α β * (3 / 2 : ℝ) ^ 2 < η) ∧
    ∃ s₀ : PLagState ℝ ℝ,
      s₀.x ∈ X ∧
      s₀.lam = lambdaHat c α β s₀.x s₀.mu ∧
      s₀.z = zHat α s₀.lam s₀.mu ∧
      s₀.delta = 1 ∧
      let s₁ := pLagIter X f c α β η (1 / 2) s₀ 1
      pLagrangian f c α β s₀.x s₀.z s₀.lam s₀.mu + 2 * s₀.delta / rhoParam α β <
        pLagrangian f c α β s₁.x s₁.z s₁.lam s₁.mu := by
  intro X f c α β
  have hrho20 : rhoParam α β = 20 := by
    rw [rhoParam_def]; dsimp [α, β]; norm_num
  refine ⟨lem4_ce_assumptions,
    ⟨by norm_num [α], by norm_num [β], by norm_num [β], by rw [hrho20]; linarith only [hη]⟩,
    ?_⟩
  obtain ⟨N, x₀, hN_real, hx₀_mem, hx₀_eq, hsin_x₀, hsin_x₁⟩ := lem4_ce_exists_root hη
  have hf_hasDeriv : ∀ x : ℝ, HasDerivAt f (x / √(1 + x ^ 2)) x := lem4_ce_hasDeriv_f
  have hc_hasDeriv : ∀ x : ℝ, HasDerivAt c (1 / 2 + Real.cos x) x := lem4_ce_hasDeriv_c
  let s₀ : PLagState ℝ ℝ :=
    ⟨x₀, zHat α (lambdaHat c α β x₀ 0) 0, lambdaHat c α β x₀ 0, 0, 1⟩
  refine ⟨s₀, mem_univ x₀, rfl, rfl, rfl, ?_⟩
  intro s₁
  have hg_s₀ : gradient (fun y ↦ pLagrangian f c α β y s₀.z s₀.lam s₀.mu) x₀ =
      (Real.pi / 2) * η := by
    rw [gradient_pLagrangian_x f c α β s₀.z s₀.lam s₀.mu
      (hf_hasDeriv x₀).differentiableAt (hc_hasDeriv x₀).differentiableAt,
      (hf_hasDeriv x₀).hasGradientAt'.gradient, (hc_hasDeriv x₀).hasFDerivAt.fderiv]
    simpa only [s₀, lambdaHat_def, hrho20, zero_add, smul_eq_mul,
      ContinuousLinearMap.adjoint_toSpanSingleton, innerSL_apply_apply, RCLike.inner_apply,
      conj_trivial] using hx₀_eq
  have hx₁_eq : s₁.x = x₀ - Real.pi / 2 := by
    change (pLagIter X f c α β η (1 / 2) s₀ (0 + 1)).x = x₀ - Real.pi / 2
    rw [xIter_succ_eq]
    change Optimization.metricProj Set.univ
      (x₀ - η⁻¹ • gradient (fun y ↦ pLagrangian f c α β y s₀.z s₀.lam s₀.mu) x₀) =
      x₀ - Real.pi / 2
    rw [hg_s₀, smul_eq_mul, Optimization.metricProj_eq_self (mem_univ _)]
    have hη_ne : η ≠ 0 := by linarith only [hη]
    field_simp [hη_ne]
  have hmu₁_abs : |s₁.mu| ≤ 1 / 2 := by
    have h := norm_muIter_succ_sub_le X f c (by norm_num [α] : (0 : ℝ) < α)
      (by norm_num [β] : (0 : ℝ) ≤ β) η (by norm_num : (0 : ℝ) ≤ 1 / 2) (s₀ := s₀)
      (by norm_num) 0
    have h0 : (pLagIter X f c α β η (1 / 2) s₀ 0).mu = 0 := by rw [pLagIter_zero]
    have hδ0 : (pLagIter X f c α β η (1 / 2) s₀ 0).delta = 1 := by rw [pLagIter_zero]
    rw [h0, hδ0, sub_zero, Real.norm_eq_abs] at h
    exact h
  have hc_diff_lb : 1 / 20 ≤ c s₁.x - c s₀.x := by
    dsimp [c, s₀]
    rw [hx₁_eq]
    have hsqrt3 : (1.7 : ℝ) ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
    have hpi_ub : Real.pi < 3.15 := Real.pi_lt_d2
    linarith only [hsin_x₀, hsin_x₁, hsqrt3, hpi_ub]
  have hc_x₀_lb : Real.pi * N ≤ c s₀.x := by
    dsimp [c, s₀]
    linarith only [hx₀_mem.1, Real.neg_one_le_sin x₀, Real.pi_gt_three]
  have hc_x₁_lb : Real.pi * N ≤ c s₁.x := by linarith only [hc_x₀_lb, hc_diff_lb]
  have hc_x₁_ub : c s₁.x ≤ Real.pi * N + Real.pi / 2 + 1 := by
    dsimp [c]
    rw [hx₁_eq]
    linarith only [hx₀_mem.2, Real.sin_le_one (x₀ - Real.pi / 2)]
  have hL₀ : pLagrangian f c α β s₀.x s₀.z s₀.lam s₀.mu = f s₀.x + 10 * (c s₀.x) ^ 2 := by
    dsimp [s₀]
    rw [pLagrangian_zHat_eq_reducedPLagrangian f c (by norm_num [α]) (by norm_num [β]),
      reducedPLagrangian_lambdaHat_eq f c α β (by norm_num [α]) (by norm_num [β]), hrho20]
    simp only [RCLike.inner_apply, conj_trivial, mul_zero, add_zero, Real.norm_eq_abs, sq_abs]
    ring
  have hL₁ : pLagrangian f c α β s₁.x s₁.z s₁.lam s₁.mu =
      f s₁.x + s₁.mu * c s₁.x + 10 * (c s₁.x) ^ 2 := by
    have hz₁ : s₁.z = zHat α s₁.lam s₁.mu := zIter_succ_eq_zHat X f c α β η (1 / 2) s₀ 0
    have hlam₁ : s₁.lam = lambdaHat c α β s₁.x s₁.mu :=
      lamIter_succ_eq_lambdaHat X f c α β η (1 / 2) s₀ 0
    rw [hz₁, hlam₁, pLagrangian_zHat_eq_reducedPLagrangian f c (by norm_num [α]) (by norm_num [β]),
      reducedPLagrangian_lambdaHat_eq f c α β (by norm_num [α]) (by norm_num [β]), hrho20]
    simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
    ring
  have hf_diff_ub : f s₀.x - f s₁.x ≤ Real.pi / 2 :=
    lem4_ce_f_sub_le s₀.x s₁.x (by dsimp [s₀]; rw [hx₁_eq]; ring)
  have hmu_term : -(1 / 2 * (Real.pi * N + Real.pi / 2 + 1)) ≤ s₁.mu * c s₁.x := by
    have hc_pos : 0 ≤ c s₁.x :=
      (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg N)).trans hc_x₁_lb
    have hmul_le : -(1 / 2) * c s₁.x ≤ s₁.mu * c s₁.x :=
      mul_le_mul_of_nonneg_right (neg_le_of_abs_le hmu₁_abs) hc_pos
    linarith only [hc_x₁_ub, hmul_le]
  have hquad : Real.pi * N ≤ 10 * (c s₁.x) ^ 2 - 10 * (c s₀.x) ^ 2 := by
    have hsum : 2 * (Real.pi * N) ≤ c s₁.x + c s₀.x := by linarith only [hc_x₀_lb, hc_x₁_lb]
    have hfac : 10 * (c s₁.x) ^ 2 - 10 * (c s₀.x) ^ 2 =
        10 * (c s₁.x + c s₀.x) * (c s₁.x - c s₀.x) := by ring
    rw [hfac]
    have hsum_nn : 0 ≤ 10 * (2 * (Real.pi * (N : ℝ))) := by positivity
    have h1 : 10 * (2 * (Real.pi * (N : ℝ))) ≤ 10 * (c s₁.x + c s₀.x) := by linarith only [hsum]
    have hmul : 10 * (2 * (Real.pi * (N : ℝ))) * (1 / 20 : ℝ) ≤
        10 * (c s₁.x + c s₀.x) * (c s₁.x - c s₀.x) :=
      mul_le_mul h1 hc_diff_lb (by norm_num) (hsum_nn.trans h1)
    linarith only [hmul]
  have hdelta_term : 2 * s₀.delta / rhoParam α β = 1 / 10 := by
    rw [hrho20]; norm_num [s₀]
  rw [hL₀, hL₁, hdelta_term]
  have hpi_lb : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_ub : Real.pi < 3.15 := Real.pi_lt_d2
  have hN_lb : (120 : ℝ) < Real.pi * N := by nlinarith only [hN_real, hη, hpi_lb]
  linarith only [hf_diff_ub, hmu_term, hquad, hpi_ub, hN_lb]

end ErrataCounterexamples

end Papers.arxiv_2305_05009
