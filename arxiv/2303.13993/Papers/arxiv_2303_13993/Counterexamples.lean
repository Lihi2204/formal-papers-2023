module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emilien Flayac, Girish Nair, Iman Shames,
   "Nonlinear Dual control based on Fast Moving Horizon estimation and Model Predictive Control
   with an observability constraint", arXiv:2303.13993 (v1), https://arxiv.org/abs/2303.13993,
   DOI: https://doi.org/10.1109/CDC45484.2021.9683222. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13993.ClosedLoopStability

import Mathlib.Analysis.Real.Sqrt

/-!
# Counterexamples for Source Discrepancies (`arXiv:2303.13993v1`)

Concrete counterexamples proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) demonstrating three discrepancies in Flayac, Nair, and Shames
(`arXiv:2303.13993v1`):

1. **Boundary minimizers in Proposition 4.3 (`prop:existence_uniqueness`)**:
   The 1D linear system `ceDyn` ($f \equiv 0$, $h(x, p) = \frac{1}{\sqrt{2}} p$,
   $\mathcal{U} = \{0\}$, $\mathcal{P} = \mathbb{R}$, $\bar{p} = 0$, $\theta \equiv 0$) satisfies
   $1$-step observability (`ce_initObsAssump`) with $\mathcal{O} = [1]$. For every noise radius
   $\nu > 0$ and disturbance $v_0 = \nu$, the unique constrained minimizer $p^* = \nu$ of the noisy
   MHPE cost on $\widebar{B}(0, \nu)$ lies on the boundary and fails to be an unconstrained local
   minimizer (`counterexample_prop_existence_uniqueness`, and universally over every nonnegative
   monotone $K(M, \nu)$ in `counterexample_prop_existence_uniqueness_forall_K`).
2. **Causal vs. future minimizer index in Equation (20) (`eq:th_bound_dyn_error`, Theorem 6.1 /
   `th:ISS_aug_sys`)**:
   A fixed concrete 1D system ($L = 2$), zero initial window, and MPC-feasible control law
   `uObs = 0` satisfying every standing and local hypothesis uniformly over all $\nu > 0$ yields,
   for every $\nu > 0$ with bounded noise $v_0 = v_1 = \nu$, $v_2 = -\nu$, $v^0 \equiv 0$,
   $\hat{p}_0 = 0$, unique MHPE minimizers $p^*_0 = \nu$, $p^*_1 = 0$ and $e_1 = \frac{3}{4} \nu$,
   refuting the future-index inequality
   $\Vert e_1 \Vert \le \gamma \Vert e_0 \Vert + (1 + \gamma)\Vert p^*_1 - \bar{p}\Vert$
   (`counterexample_th_bound_dyn_error_future_index`).
3. **Factor of `2` in `eq:lya_bound_aug`**:
   For $V(x) = \Vert x \Vert$, $\bar{\alpha}(r) = \sigma(r) = r$, $\lambda = 1$, and
   $\chi = ((1, 0), (1, 0))$, the literal factor-$1$ upper bound
   $W(\chi) \le \bar{\alpha}_1(\Vert \chi \Vert)$ fails under both the product sup-norm and the
   Euclidean product norm (`counterexample_augLyapunov_le_augAlphaHigh`).

## Main declarations

* `Papers.arxiv_2303_13993.ceDyn`, `Papers.arxiv_2303_13993.cePenalty`,
  `Papers.arxiv_2303_13993.ce_initObsAssump`: 1D counterexample dynamics, zero penalty, and
  initial observability proof.
* `Papers.arxiv_2303_13993.counterexample_prop_existence_uniqueness`,
  `Papers.arxiv_2303_13993.counterexample_prop_existence_uniqueness_forall_K`: refutations of
  the literal unconstrained local-minimizer claim in Proposition 4.3 (`prop:existence_uniqueness`).
* `Papers.arxiv_2303_13993.counterexample_th_bound_dyn_error_future_index`: refutation of the
  future-index bound in Equation (20) (`eq:th_bound_dyn_error`).
* `Papers.arxiv_2303_13993.counterexample_augLyapunov_le_augAlphaHigh`: refutation of the
  factor-$1$ upper bound in `eq:lya_bound_aug`.

## Source correspondence

* `sample.tex` (`arXiv:2303.13993v1`):
  - Section 4.1 (`\label{prop:existence_uniqueness}`, lines 192–198):
    `ceDyn`, `cePenalty`, `ce_initObsAssump`, `counterexample_prop_existence_uniqueness`,
    `counterexample_prop_existence_uniqueness_forall_K`.
  - Section 6 (`\label{eq:lya_bound_aug}`, line 422, lines 420–424):
    `counterexample_augLyapunov_le_augAlphaHigh`.
  - Section 6 (`\label{eq:th_bound_dyn_error}`, line 442):
    `counterexample_th_bound_dyn_error_future_index`.
-/

@[expose] public section

namespace Papers.arxiv_2303_13993

open Filter Metric Set Topology
open scoped InnerProductSpace RealInnerProductSpace Matrix

/-! ### 1. Boundary-Minimizer Counterexample (Proposition 4.3 / `prop:existence_uniqueness`) -/

section BoundaryMinimizerCounterexample

/-- Concrete 1D linear observation system $f(x, u, p) = 0$, $h(x, p) = \frac{1}{\sqrt{2}} p$
with $\mathcal{U} = \{0\}$, $\mathcal{P} = \mathbb{R}$, and $\bar{p} = 0$. -/
noncomputable def ceDyn : ParamDynamics 1 1 1 1 where
  f _ _ _ := 0
  h _ p := (1 / Real.sqrt 2) • p
  ctrlSet := {0}
  paramSet := Set.univ
  trueParam := 0
  trueParam_mem := trivial
  f_zero := rfl
  f_contDiff := contDiff_const
  h_contDiff := contDiff_snd.const_smul (1 / Real.sqrt 2)
  ctrlSet_compact := isCompact_singleton
  paramSet_closed := isClosed_univ
  paramSet_convex := convex_univ

/-- Zero penalty function on `ceDyn.paramSet`. -/
def cePenalty : PenaltyFunction 1 ceDyn.paramSet where
  toFun _ := 0
  nonneg _ := le_rfl
  contDiff := contDiff_const
  convexOn := convexOn_const 0 convex_univ
  eq_zero_on_paramSet _ _ := rfl

private lemma ceDyn_gramian_eq (xInit : EuclideanSpace ℝ (Fin 1))
    (uSeq : Fin 1 → EuclideanSpace ℝ (Fin 1)) (p : EuclideanSpace ℝ (Fin 1)) :
    observabilityGramian ceDyn xInit uSeq p = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hjac : predOutputJacobian ceDyn xInit uSeq p 0 =
      (1 / Real.sqrt 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hfun_eq : (fun q : EuclideanSpace ℝ (Fin 1) ↦
        horizonPredOutput ceDyn xInit uSeq q 0) = fun q ↦ (1 / Real.sqrt 2) • q := rfl
    have hfd : fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 1) ↦ (1 / Real.sqrt 2) • q) p =
        (1 / Real.sqrt 2) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
      ((hasFDerivAt_id p).const_smul (1 / Real.sqrt 2)).fderiv
    ext i j
    simp only [predOutputJacobian_def, hfun_eq, hfd, LinearMap.toMatrix_apply,
      ContinuousLinearMap.coe_coe, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
      smul_apply, ContinuousLinearMap.id_apply, EuclideanSpace.basisFun_apply,
      PiLp.smul_apply, smul_eq_mul, Matrix.smul_apply]
    fin_cases i; fin_cases j; simp
  rw [observabilityGramian_eq_two_smul_sum, Fin.sum_univ_one, hjac]
  ext i j
  fin_cases i; fin_cases j
  simp only [Matrix.smul_apply, Matrix.transpose_smul, Matrix.transpose_one,
    Matrix.mul_smul, mul_one, Matrix.one_apply_eq, smul_eq_mul]
  have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
  have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  field_simp [hne]
  linarith [hsq]

/-- Initial $1$-step observability of `ceDyn` with $M = 1$ and $\bar{\delta} = 1$. -/
theorem ce_initObsAssump : InitialObservabilityAssump ceDyn 1 1 1 := by
  refine ⟨zero_lt_one, zero_lt_one, fun xInit _ ↦ ⟨fun _ ↦ 0, fun _ ↦ rfl, ?_⟩⟩
  rw [ceDyn_gramian_eq, one_smul, sub_self]
  exact Matrix.PosSemidef.zero

private lemma ceDyn_norm_fin1 (q : EuclideanSpace ℝ (Fin 1)) : ‖q‖ = |q 0| := by
  have hsq : ‖q‖ ^ 2 = (q 0) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  calc ‖q‖ = √(‖q‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = √((q 0) ^ 2) := by rw [hsq]
    _ = |q 0| := Real.sqrt_sq_eq_abs (q 0)

private lemma ceDyn_cumulativeError_eq (xInit : EuclideanSpace ℝ (Fin 1))
    (uSeq : Fin 1 → EuclideanSpace ℝ (Fin 1)) (ν : ℝ) (p : EuclideanSpace ℝ (Fin 1)) :
    cumulativeError ceDyn cePenalty xInit uSeq (fun _ ↦ WithLp.toLp 2 ![ν]) p =
      (ν - (1 / Real.sqrt 2) * p 0) ^ 2 := by
  simp only [cumulativeError_def, horizonPredOutput_def, Fin.sum_univ_one]
  dsimp only [ceDyn, cePenalty]
  simp only [smul_zero, zero_add, add_zero, EuclideanSpace.norm_sq_eq, Fin.sum_univ_one,
    Real.norm_eq_abs, sq_abs, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero]

private lemma ceDyn_boundary_minimizer_not_localMin {ν : ℝ} (hν : 0 < ν) :
    let xInit : EuclideanSpace ℝ (Fin 1) := 0
    let uSeq : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let vSeq : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![ν]
    let pstar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![ν]
    ‖xInit‖ ≤ 1 ∧
    (∀ k, uSeq k ∈ ceDyn.ctrlSet) ∧
    (observabilityGramian ceDyn xInit uSeq ceDyn.trueParam -
      (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef ∧
    ‖vSeq‖ ≤ ν ∧
    pstar ∈ Metric.closedBall ceDyn.trueParam ν ∧
    IsMinOn (cumulativeError ceDyn cePenalty xInit uSeq vSeq)
      (Metric.closedBall ceDyn.trueParam ν) pstar ∧
    (∀ q ∈ Metric.closedBall ceDyn.trueParam ν,
      IsMinOn (cumulativeError ceDyn cePenalty xInit uSeq vSeq)
        (Metric.closedBall ceDyn.trueParam ν) q → q = pstar) ∧
    ¬ IsLocalMin (cumulativeError ceDyn cePenalty xInit uSeq vSeq) pstar := by
  intro xInit uSeq vSeq pstar
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hsqrt2_gt_one : 1 < Real.sqrt 2 := by
    have h1 : (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    rw [h1]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hinv_pos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one hsqrt2_pos
  have hinv_lt_one : 1 / Real.sqrt 2 < 1 := (div_lt_one hsqrt2_pos).mpr hsqrt2_gt_one
  have hpstar0 : pstar 0 = ν := rfl
  have hpstar_norm : ‖pstar‖ = ν := by
    rw [ceDyn_norm_fin1, hpstar0, abs_of_pos hν]
  have hvSeq_norm : ‖vSeq‖ ≤ ν := by
    rw [pi_norm_le_iff_of_nonneg hν.le]
    intro _
    exact hpstar_norm.le
  have hpstar_mem : pstar ∈ Metric.closedBall ceDyn.trueParam ν := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa [ceDyn] using hpstar_norm.le
  have hmin : IsMinOn (cumulativeError ceDyn cePenalty xInit uSeq vSeq)
      (Metric.closedBall ceDyn.trueParam ν) pstar := by
    intro q hq
    rw [Metric.mem_closedBall, dist_eq_norm] at hq
    have hq_norm : ‖q‖ ≤ ν := by simpa [ceDyn] using hq
    have hq0_le : q 0 ≤ ν := (le_abs_self (q 0)).trans (by rwa [← ceDyn_norm_fin1])
    change cumulativeError ceDyn cePenalty xInit uSeq vSeq pstar ≤
      cumulativeError ceDyn cePenalty xInit uSeq vSeq q
    rw [ceDyn_cumulativeError_eq, ceDyn_cumulativeError_eq, hpstar0]
    have hpos : 0 ≤ ν - (1 / Real.sqrt 2) * ν := by nlinarith
    have hle : ν - (1 / Real.sqrt 2) * ν ≤ ν - (1 / Real.sqrt 2) * q 0 := by nlinarith
    nlinarith
  have huniq : ∀ q ∈ Metric.closedBall ceDyn.trueParam ν,
      IsMinOn (cumulativeError ceDyn cePenalty xInit uSeq vSeq)
        (Metric.closedBall ceDyn.trueParam ν) q → q = pstar := by
    intro q hq hqmin
    have heq : cumulativeError ceDyn cePenalty xInit uSeq vSeq q =
        cumulativeError ceDyn cePenalty xInit uSeq vSeq pstar :=
      le_antisymm (hqmin hpstar_mem) (hmin hq)
    rw [Metric.mem_closedBall, dist_eq_norm] at hq
    have hq_norm : ‖q‖ ≤ ν := by simpa [ceDyn] using hq
    have hq0_le : q 0 ≤ ν := (le_abs_self (q 0)).trans (by rwa [← ceDyn_norm_fin1])
    rw [ceDyn_cumulativeError_eq, ceDyn_cumulativeError_eq, hpstar0] at heq
    have hpos : 0 < ν - (1 / Real.sqrt 2) * ν := by nlinarith
    have hq_pos : 0 < ν - (1 / Real.sqrt 2) * q 0 := by nlinarith
    have hfact : (1 / Real.sqrt 2) * (ν - q 0) *
        ((ν - (1 / Real.sqrt 2) * q 0) + (ν - (1 / Real.sqrt 2) * ν)) = 0 := by
      nlinarith
    have hsub0 : ν - q 0 = 0 := by
      rcases mul_eq_zero.mp hfact with h | h
      · exact (mul_eq_zero.mp h).resolve_left hinv_pos.ne'
      · linarith
    have hq0_eq : q 0 = ν := by linarith
    ext i
    fin_cases i
    simpa [hpstar0] using hq0_eq
  have hnot_loc : ¬ IsLocalMin (cumulativeError ceDyn cePenalty xInit uSeq vSeq) pstar := by
    intro hloc
    rw [IsLocalMin, IsMinFilter, Metric.eventually_nhds_iff] at hloc
    obtain ⟨ε, hε, hball⟩ := hloc
    let δ : ℝ := min (ε / 2) ((Real.sqrt 2 - 1) * ν / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by nlinarith)
    have hδ_lt_ε : δ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hδ_le_gap : δ ≤ (Real.sqrt 2 - 1) * ν / 2 := min_le_right _ _
    let q : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![ν + δ]
    have hq_dist : dist q pstar < ε := by
      rw [dist_eq_norm, ceDyn_norm_fin1]
      have hsub : (q - pstar) 0 = δ := by simp [q, pstar]
      rw [hsub, abs_of_pos hδ_pos]
      exact hδ_lt_ε
    have hle_val := hball hq_dist
    rw [ceDyn_cumulativeError_eq, ceDyn_cumulativeError_eq, hpstar0] at hle_val
    have hq0 : q 0 = ν + δ := rfl
    rw [hq0] at hle_val
    have h1 : 0 < ν - (1 / Real.sqrt 2) * (ν + δ) := by
      have hmul : (1 / Real.sqrt 2) * (ν + δ) < ν := by
        rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hsqrt2_pos]
        nlinarith
      linarith
    have h2 : ν - (1 / Real.sqrt 2) * (ν + δ) < ν - (1 / Real.sqrt 2) * ν := by nlinarith
    nlinarith
  refine ⟨by simp [xInit], fun _ ↦ rfl, ?_, hvSeq_norm, hpstar_mem, hmin, huniq, hnot_loc⟩
  rw [ceDyn_gramian_eq, one_smul, sub_self]
  exact Matrix.PosSemidef.zero

/-- Refutation of the literal unconstrained local-minimizer claim in Proposition 4.3
(`prop:existence_uniqueness`) at $\nu = 1$, $M = 1$, $\bar{\delta} = 1$: `ceDyn` is $1$-step
observable after feedback, yet the unique constrained minimizer $p^* = 1$ on $\widebar{B}(0, 1)$
is not an unconstrained local minimizer on $\mathbb{R}$. -/
theorem counterexample_prop_existence_uniqueness :
    IsLStepObservableAfterFeedback ceDyn 1 1 1 ∧
    let xInit : EuclideanSpace ℝ (Fin 1) := 0
    let uSeq : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let vSeq : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 ![1]
    let pstar : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
    ‖xInit‖ ≤ 1 ∧
    (∀ k, uSeq k ∈ ceDyn.ctrlSet) ∧
    (observabilityGramian ceDyn xInit uSeq ceDyn.trueParam -
      (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef ∧
    ‖vSeq‖ ≤ 1 ∧
    pstar ∈ Metric.closedBall ceDyn.trueParam 1 ∧
    IsMinOn (cumulativeError ceDyn cePenalty xInit uSeq vSeq)
      (Metric.closedBall ceDyn.trueParam 1) pstar ∧
    (∀ q ∈ Metric.closedBall ceDyn.trueParam 1,
      IsMinOn (cumulativeError ceDyn cePenalty xInit uSeq vSeq)
        (Metric.closedBall ceDyn.trueParam 1) q → q = pstar) ∧
    ¬ IsLocalMin (cumulativeError ceDyn cePenalty xInit uSeq vSeq) pstar :=
  ⟨ce_initObsAssump.2.2, ceDyn_boundary_minimizer_not_localMin zero_lt_one⟩

/-- Universal refutation of the unconstrained `IsLocalMin` claim in Proposition 4.3
(`prop:existence_uniqueness`) over every candidate nonnegative function
$K : \mathbb{R} \to \mathbb{R} \to \mathbb{R}$ monotone in its second argument: there always
exists $\nu > 0$ with $K(1, \nu)\nu < 1$ whose unique constrained MHPE minimizer on
$\widebar{B}(0, \nu)$ lies on the boundary and fails `IsLocalMin`. -/
theorem counterexample_prop_existence_uniqueness_forall_K
    (K : ℝ → ℝ → ℝ)
    (hK_nonneg : ∀ M ν, 0 ≤ K M ν)
    (hK_mono : ∀ M ν₁ ν₂, ν₁ ≤ ν₂ → K M ν₁ ≤ K M ν₂) :
    ∃ ν > 0, K 1 ν * ν < 1 ∧
      ∃ (xInit : EuclideanSpace ℝ (Fin 1))
        (uSeq : Fin 1 → EuclideanSpace ℝ (Fin 1))
        (vSeq : Fin 1 → EuclideanSpace ℝ (Fin 1))
        (pstar : EuclideanSpace ℝ (Fin 1)),
        ‖xInit‖ ≤ 1 ∧
        (∀ k, uSeq k ∈ ceDyn.ctrlSet) ∧
        (observabilityGramian ceDyn xInit uSeq ceDyn.trueParam -
          (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef ∧
        ‖vSeq‖ ≤ ν ∧
        pstar ∈ Metric.closedBall ceDyn.trueParam ν ∧
        IsMinOn (cumulativeError ceDyn cePenalty xInit uSeq vSeq)
          (Metric.closedBall ceDyn.trueParam ν) pstar ∧
        (∀ q ∈ Metric.closedBall ceDyn.trueParam ν,
          IsMinOn (cumulativeError ceDyn cePenalty xInit uSeq vSeq)
            (Metric.closedBall ceDyn.trueParam ν) q → q = pstar) ∧
        ¬ IsLocalMin (cumulativeError ceDyn cePenalty xInit uSeq vSeq) pstar := by
  have hK1_pos : 0 < K 1 1 + 1 := by linarith [hK_nonneg 1 1]
  let ν : ℝ := min (1 / 2) (1 / (2 * (K 1 1 + 1)))
  have hν_pos : 0 < ν := lt_min (by norm_num) (div_pos zero_lt_one (by linarith))
  have hν_le_one : ν ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hK_lt : K 1 ν * ν < 1 := by
    have hK_le : K 1 ν ≤ K 1 1 + 1 := (hK_mono 1 ν 1 hν_le_one).trans (by linarith)
    have hν_le_frac : ν ≤ 1 / (2 * (K 1 1 + 1)) := min_le_right _ _
    have hmul : K 1 ν * ν ≤ (K 1 1 + 1) * (1 / (2 * (K 1 1 + 1))) :=
      mul_le_mul hK_le hν_le_frac hν_pos.le (by linarith)
    have hsimp : (K 1 1 + 1) * (1 / (2 * (K 1 1 + 1))) = 1 / 2 := by
      field_simp [hK1_pos.ne']
    linarith
  exact ⟨ν, hν_pos, hK_lt, 0, fun _ ↦ 0, fun _ ↦ WithLp.toLp 2 ![ν], WithLp.toLp 2 ![ν],
    ceDyn_boundary_minimizer_not_localMin hν_pos⟩

end BoundaryMinimizerCounterexample

/-! ### 2. Future-Index Counterexample (Equation (20) / `eq:th_bound_dyn_error`) -/

section FutureIndexCounterexample

private noncomputable def ce1DDyn : ParamDynamics 1 1 1 1 where
  f x u _p := (1 / 2 : ℝ) • x + u
  h x p := x + p
  ctrlSet := Metric.closedBall 0 1
  paramSet := Set.univ
  trueParam := 0
  trueParam_mem := trivial
  f_zero := by simp
  f_contDiff := ((contDiff_id.const_smul (1 / 2 : ℝ)).comp contDiff_fst).add
    (contDiff_fst.comp contDiff_snd)
  h_contDiff := contDiff_fst.add contDiff_snd
  ctrlSet_compact := isCompact_closedBall _ _
  paramSet_closed := isClosed_univ
  paramSet_convex := convex_univ

private def ce1DPenalty : PenaltyFunction 1 ce1DDyn.paramSet where
  toFun _ := 0
  nonneg _ := le_rfl
  contDiff := contDiff_const
  convexOn := convexOn_const 0 convex_univ
  eq_zero_on_paramSet _ _ := rfl

private lemma ce1D_horizonState_indep {L : ℕ} (xInit : EuclideanSpace ℝ (Fin 1))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin 1)) (q : EuclideanSpace ℝ (Fin 1)) (k : Fin L) :
    horizonState ce1DDyn xInit uSeq q k = horizonState ce1DDyn xInit uSeq 0 k := by
  rcases k with ⟨k, hk⟩
  have hnat : ∀ m : ℕ, (hm : m < L) →
      horizonState ce1DDyn xInit uSeq q ⟨m, hm⟩ =
        horizonState ce1DDyn xInit uSeq 0 ⟨m, hm⟩ := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [horizonState_succ ce1DDyn xInit uSeq q hm,
        horizonState_succ ce1DDyn xInit uSeq 0 hm, ih (Nat.lt_of_succ_lt hm)]
      rfl
  exact hnat k hk

private lemma ce1D_gramian_eq {L : ℕ} (xInit : EuclideanSpace ℝ (Fin 1))
    (uSeq : Fin L → EuclideanSpace ℝ (Fin 1)) (p : EuclideanSpace ℝ (Fin 1)) :
    observabilityGramian ce1DDyn xInit uSeq p =
      ((2 * L : ℝ)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  have hjac : ∀ k : Fin L,
      predOutputJacobian ce1DDyn xInit uSeq p k = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    intro k
    have hfun_eq : (fun q : EuclideanSpace ℝ (Fin 1) ↦
        horizonPredOutput ce1DDyn xInit uSeq q k) =
        fun q ↦ q + horizonState ce1DDyn xInit uSeq 0 k := by
      funext q
      rw [horizonPredOutput_def, ce1D_horizonState_indep xInit uSeq q k]
      exact add_comm _ _
    ext i j
    simp only [predOutputJacobian_def, hfun_eq, fderiv_add_const, fderiv_fun_id,
      LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.coe_toBasis_repr_apply,
      EuclideanSpace.basisFun_repr, ContinuousLinearMap.id_apply,
      EuclideanSpace.basisFun_apply]
    fin_cases i; fin_cases j; simp
  rw [observabilityGramian_eq_two_smul_sum]
  ext i j
  simp only [Matrix.smul_apply, hjac, Matrix.transpose_one, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
  fin_cases i; fin_cases j; simp [Matrix.natCast_apply]

private lemma ce1D_isClassKInf_sq : ODE.IsClassKInf (fun r : ℝ ↦ r ^ 2) :=
  ODE.isClassKInf_pow two_ne_zero

private lemma ce1D_nomAssump :
    NominalISSFeedbackAssump ce1DDyn (fun _ _ ↦ 0) 0 (fun x ↦ ‖x‖ ^ 2)
      (fun r ↦ r ^ 2) (fun r ↦ r ^ 2) (fun r ↦ (1 / 2 : ℝ) * r ^ 2) (fun r ↦ 2 * r ^ 2) := by
  refine ⟨fun _ _ ↦ (Metric.mem_closedBall_self zero_le_one :
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.closedBall 0 1),
    LipschitzWith.const 0, rfl, ce1D_isClassKInf_sq, ce1D_isClassKInf_sq,
    ce1D_isClassKInf_sq.const_mul (by norm_num),
    (ce1D_isClassKInf_sq.const_mul two_pos).isClassK,
    fun _ ↦ ⟨le_rfl, le_rfl⟩, fun x d ↦ ?_⟩
  dsimp only [ce1DDyn]
  rw [zero_add]
  have htri : ‖(1 / 2 : ℝ) • x + d‖ ≤ (1 / 2 : ℝ) * ‖x‖ + ‖d‖ := by
    simpa [norm_smul] using norm_add_le ((1 / 2 : ℝ) • x) d
  have hsq_le : ‖(1 / 2 : ℝ) • x + d‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖x‖ + ‖d‖) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]
      exact htri)
  nlinarith [sq_nonneg ((1 / 2 : ℝ) * ‖x‖ - ‖d‖)]

private lemma ce1D_homAssump : IsHomogeneousClassKInf (fun r : ℝ ↦ 2 * r ^ 2) 2 := by
  refine ⟨two_pos, ce1D_isClassKInf_sq.const_mul two_pos, fun {lam r} _ _ ↦ ?_⟩
  simp only [Real.rpow_two]
  ring

private lemma ce1D_cumulativeError_eq (xInit : EuclideanSpace ℝ (Fin 1))
    (uSeq : Fin 2 → EuclideanSpace ℝ (Fin 1)) (vSeq : Fin 2 → EuclideanSpace ℝ (Fin 1))
    (p : EuclideanSpace ℝ (Fin 1)) :
    cumulativeError ce1DDyn ce1DPenalty xInit uSeq vSeq p =
      (vSeq 0 0 - p 0) ^ 2 + (vSeq 1 0 - p 0) ^ 2 := by
  have h0 := ce1D_horizonState_indep xInit uSeq p 0
  have h1 := ce1D_horizonState_indep xInit uSeq p 1
  have ht0 := ce1D_horizonState_indep xInit uSeq ce1DDyn.trueParam 0
  have ht1 := ce1D_horizonState_indep xInit uSeq ce1DDyn.trueParam 1
  simp only [cumulativeError_def, horizonPredOutput_def, Fin.sum_univ_two]
  rw [h0, h1, ht0, ht1]
  dsimp only [ce1DDyn, ce1DPenalty]
  simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
    PiLp.add_apply, PiLp.sub_apply, add_zero]
  ring

private lemma ce1D_min_eq_avg {xInit : EuclideanSpace ℝ (Fin 1)}
    {uSeq : Fin 2 → EuclideanSpace ℝ (Fin 1)} {vSeq : Fin 2 → EuclideanSpace ℝ (Fin 1)}
    {ν : ℝ} (hv : ‖vSeq‖ ≤ ν) {pstar : EuclideanSpace ℝ (Fin 1)}
    (hmin : IsMinOn (cumulativeError ce1DDyn ce1DPenalty xInit uSeq vSeq)
      (Metric.closedBall ce1DDyn.trueParam ν) pstar) :
    pstar = (1 / 2 : ℝ) • (vSeq 0 + vSeq 1) := by
  have hv0 : ‖vSeq 0‖ ≤ ν := (norm_le_pi_norm vSeq 0).trans hv
  have hv1 : ‖vSeq 1‖ ≤ ν := (norm_le_pi_norm vSeq 1).trans hv
  let qStar : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • (vSeq 0 + vSeq 1)
  have hqStar_norm : ‖qStar‖ ≤ ν := by
    have h1 : ‖qStar‖ = (1 / 2 : ℝ) * ‖vSeq 0 + vSeq 1‖ := by
      dsimp only [qStar]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have h2 : ‖vSeq 0 + vSeq 1‖ ≤ ‖vSeq 0‖ + ‖vSeq 1‖ := norm_add_le _ _
    linarith
  have hqStar_mem : qStar ∈ Metric.closedBall ce1DDyn.trueParam ν := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa [ce1DDyn] using hqStar_norm
  have hmin_le : cumulativeError ce1DDyn ce1DPenalty xInit uSeq vSeq pstar ≤
      cumulativeError ce1DDyn ce1DPenalty xInit uSeq vSeq qStar := hmin hqStar_mem
  rw [ce1D_cumulativeError_eq, ce1D_cumulativeError_eq] at hmin_le
  have hq0 : qStar 0 = (vSeq 0 0 + vSeq 1 0) / 2 := by
    simp only [qStar, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  have hdiff :
      (vSeq 0 0 - pstar 0) ^ 2 + (vSeq 1 0 - pstar 0) ^ 2 -
      ((vSeq 0 0 - qStar 0) ^ 2 + (vSeq 1 0 - qStar 0) ^ 2) =
      2 * (pstar 0 - qStar 0) ^ 2 := by
    rw [hq0]; ring
  have hp0 : pstar 0 = qStar 0 := by nlinarith [sq_nonneg (pstar 0 - qStar 0)]
  ext i
  fin_cases i
  exact hp0

private lemma ce1D_isMinOn_avg {xInit : EuclideanSpace ℝ (Fin 1)}
    {uSeq : Fin 2 → EuclideanSpace ℝ (Fin 1)} {vSeq : Fin 2 → EuclideanSpace ℝ (Fin 1)}
    {ν : ℝ} :
    IsMinOn (cumulativeError ce1DDyn ce1DPenalty xInit uSeq vSeq)
      (Metric.closedBall ce1DDyn.trueParam ν) ((1 / 2 : ℝ) • (vSeq 0 + vSeq 1)) := by
  intro q _
  let pstar : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • (vSeq 0 + vSeq 1)
  change cumulativeError ce1DDyn ce1DPenalty xInit uSeq vSeq pstar ≤
    cumulativeError ce1DDyn ce1DPenalty xInit uSeq vSeq q
  rw [ce1D_cumulativeError_eq, ce1D_cumulativeError_eq]
  have hp0 : pstar 0 = (vSeq 0 0 + vSeq 1 0) / 2 := by
    simp only [pstar, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  rw [hp0]
  nlinarith [sq_nonneg (q 0 - (vSeq 0 0 + vSeq 1 0) / 2)]

private noncomputable def ce1DPsi :
    ℕ → EuclideanSpace ℝ (Fin 1) → (Fin 2 → EuclideanSpace ℝ (Fin 1)) →
      (Fin 2 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) →
      EuclideanSpace ℝ (Fin 1) :=
  fun _ _ _ vSeq p ↦
    let pstar : EuclideanSpace ℝ (Fin 1) := (1 / 2 : ℝ) • (vSeq 0 + vSeq 1)
    pstar + (1 / 4 : ℝ) • (p - pstar)

private lemma ce1D_fastOptimizerAssump (ν : ℝ) :
    FastOptimizerAssump ce1DDyn ce1DPenalty 2 ce1DPsi 1 (1 / 4) ν := by
  refine ⟨zero_lt_one, by norm_num, fun _ _ xInit uSeq vSeq pstar hv _ hmin p _ ↦ ?_⟩
  have hp_eq : pstar = (1 / 2 : ℝ) • (vSeq 0 + vSeq 1) := ce1D_min_eq_avg hv hmin
  dsimp only [ce1DPsi]
  rw [← hp_eq]
  have hsub : pstar + (1 / 4 : ℝ) • (p - pstar) - pstar = (1 / 4 : ℝ) • (p - pstar) := by abel
  rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num)]

private lemma ce1D_mpcFeasible (xPastInit : EuclideanSpace ℝ (Fin 1))
    (uPast : Fin 0 → EuclideanSpace ℝ (Fin 1))
    (xCurr pHat : EuclideanSpace ℝ (Fin 1)) :
    IsMPCFeasiblePoint ce1DDyn (fun _ _ ↦ 0) (fun r ↦ (1 / 2 : ℝ) * r ^ 2)
      (fun r ↦ 2 * r ^ 2) (ce1D_isClassKInf_sq.const_mul two_pos) (1 / 2) 2
      xPastInit uPast xCurr pHat 2 0 := by
  refine ⟨?_, ?_, ?_, le_rfl⟩
  · simp [ce1DDyn]
  · simp only [norm_zero]
    exact (Dynamics.isClassKInf_invClassKInf
      (ce1D_isClassKInf_sq.const_mul two_pos)).isClassK.nonneg
      (mul_nonneg (by norm_num) ((ce1D_isClassKInf_sq.const_mul (by norm_num)).isClassK.nonneg
        (mul_nonneg (by norm_num) (norm_nonneg xCurr))))
  · simp only [add_zero]
    rw [← observabilityGramian_eq_past_add_step ce1DDyn xPastInit uPast 0 0 pHat,
      ce1D_gramian_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w ↦ ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp
    · simp only [dotProduct, Fin.sum_univ_one, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.mulVec, star_trivial, smul_eq_mul]
      norm_num
      nlinarith [sq_nonneg (w 0)]

private lemma ce1D_mpcAssump :
    MPCAdmissibilityAssump ce1DDyn (fun _ _ ↦ 0) (fun r ↦ (1 / 2 : ℝ) * r ^ 2)
      (fun r ↦ 2 * r ^ 2) (ce1D_isClassKInf_sq.const_mul two_pos) 0 := by
  intro M _
  exact ⟨2, 1 / 2, two_pos, by norm_num, by norm_num,
    fun xPastInit _ uPast _ xCurr _ pHat _ ↦ ⟨2, 0, ce1D_mpcFeasible xPastInit uPast xCurr pHat⟩⟩

private lemma ce1D_initObsAssump : InitialObservabilityAssump ce1DDyn 2 1 2 := by
  refine ⟨zero_lt_one, two_pos, fun xInit _ ↦ ?_⟩
  refine ⟨fun _ ↦ 0, fun _ ↦ (Metric.mem_closedBall_self zero_le_one :
    (0 : EuclideanSpace ℝ (Fin 1)) ∈ Metric.closedBall 0 1), ?_⟩
  rw [ce1D_gramian_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w ↦ ?_⟩
  · ext i j; fin_cases i; fin_cases j; simp
  · simp only [dotProduct, Fin.sum_univ_one, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.mulVec, star_trivial, smul_eq_mul, Nat.cast_ofNat]
    norm_num
    nlinarith [sq_nonneg (w 0)]

/-- Refutation of the future-index error inequality in Equation (20) (`eq:th_bound_dyn_error`,
Theorem 6.1 / `th:ISS_aug_sys`):
$\Vert e_{t+1} \Vert \le \gamma \Vert e_t \Vert + (1 + \gamma)\Vert p^*_{t+1} - \bar{p}\Vert$.
Exhibits a fixed concrete 1D system ($L = 2$), zero initial window, and MPC-feasible control law
`uObs = 0` satisfying every standing and local hypothesis uniformly over all $\nu > 0$, such that
for every $\nu > 0$ the bounded noise $v_0 = v_1 = \nu$, $v_2 = -\nu$, $v^0 \equiv 0$,
$\hat{p}_0 = 0$ yields unique MHPE minimizers $p^*_0 = \nu$, $p^*_1 = 0$ and $e_1 = \frac{3}{4}
\nu$,
violating the future-index bound while satisfying the causal bound with $p^*_0$. -/
theorem counterexample_th_bound_dyn_error_future_index :
    ∃ (dyn : ParamDynamics 1 1 1 1) (θ : PenaltyFunction 1 dyn.paramSet)
      (κ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (Lκ : NNReal) (V : EuclideanSpace ℝ (Fin 1) → ℝ) (αLow αHigh α σ : ℝ → ℝ)
      (s : ℝ)
      (ψ : ℕ → EuclideanSpace ℝ (Fin 1) → (Fin 2 → EuclideanSpace ℝ (Fin 1)) →
        (Fin 2 → EuclideanSpace ℝ (Fin 1)) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1))
      (rbar γ M0 δbar0 : ℝ) (hσ : ODE.IsClassKInf σ)
      (xInitSeq uInitSeq : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (pHatInit : EuclideanSpace ℝ (Fin 1))
      (uObs : EuclideanSpace ℝ (Fin 1) → (Fin 0 → EuclideanSpace ℝ (Fin 1)) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
      NominalISSFeedbackAssump dyn κ Lκ V αLow αHigh α σ ∧
      IsHomogeneousClassKInf σ s ∧
      (∀ {ν' : ℝ}, 0 < ν' → FastOptimizerAssump dyn θ 2 ψ rbar γ ν') ∧
      0 < γ ∧ γ < 1 / 2 ∧
      MPCAdmissibilityAssump dyn κ α σ hσ 0 ∧
      InitialObservabilityAssump dyn 2 M0 δbar0 ∧
      (∃ δ' μ : ℝ, 0 < δ' ∧ 0 < μ ∧ μ < 1 ∧
        ∀ xPastInit uPast xCurr pHat,
          IsMPCFeasiblePoint dyn κ α σ hσ μ δ' xPastInit uPast xCurr pHat δ'
            (uObs xPastInit uPast xCurr pHat)) ∧
      xInitSeq = 0 ∧ uInitSeq = 0 ∧ pHatInit = 0 ∧
      (∀ j, ‖xInitSeq j‖ ≤ M0) ∧
      (∀ j, uInitSeq j ∈ dyn.ctrlSet) ∧
      (observabilityGramian dyn (xInitSeq 0) uInitSeq dyn.trueParam -
        δbar0 • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef ∧
      (∀ {ν : ℝ}, 0 < ν →
        ∃ (v v0 : ℕ → EuclideanSpace ℝ (Fin 1)) (pStar : ℕ → EuclideanSpace ℝ (Fin 1)),
          IsBoundedNoise ν v v0 ∧
          v 0 = WithLp.toLp 2 ![ν] ∧ v 1 = WithLp.toLp 2 ![ν] ∧
          v 2 = WithLp.toLp 2 ![-ν] ∧ v0 = 0 ∧
          (∀ k : ℕ,
            let Wk := augClosedLoopWindow dyn κ uObs ψ xInitSeq (Fin.init uInitSeq)
              pHatInit v v0 k
            pStar k ∈ Metric.closedBall dyn.trueParam ν ∧
            IsMinOn (cumulativeError dyn θ (Wk.winX 0)
              (Fin.snoc Wk.winU (windowAppliedControl κ uObs v0 k Wk))
              (fun j ↦ v (k + j.1)))
              (Metric.closedBall dyn.trueParam ν) (pStar k) ∧
            (∀ q ∈ Metric.closedBall dyn.trueParam ν,
              IsMinOn (cumulativeError dyn θ (Wk.winX 0)
                (Fin.snoc Wk.winU (windowAppliedControl κ uObs v0 k Wk))
                (fun j ↦ v (k + j.1)))
                (Metric.closedBall dyn.trueParam ν) q → q = pStar k)) ∧
          pStar 0 = WithLp.toLp 2 ![ν] ∧
          pStar 1 = 0 ∧
          let χ := augClosedLoopState dyn κ uObs ψ xInitSeq (Fin.init uInitSeq) pHatInit v v0
          (χ 0).2 = 0 ∧
          (χ 1).2 = (3 / 4 : ℝ) • WithLp.toLp 2 ![ν] ∧
          ¬ (‖(χ 1).2‖ ≤ γ * ‖(χ 0).2‖ + (1 + γ) * ‖pStar 1 - dyn.trueParam‖)) := by
  let κ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ 0
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2
  let σ : ℝ → ℝ := fun r ↦ 2 * r ^ 2
  let xInitSeq : Fin 2 → EuclideanSpace ℝ (Fin 1) := 0
  let uInitSeq : Fin 2 → EuclideanSpace ℝ (Fin 1) := 0
  let pHatInit : EuclideanSpace ℝ (Fin 1) := 0
  let uObs : EuclideanSpace ℝ (Fin 1) → (Fin 0 → EuclideanSpace ℝ (Fin 1)) →
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ _ _ ↦ 0
  have hxInit : ∀ j : Fin 2, ‖xInitSeq j‖ ≤ 1 := fun _ ↦ by simp [xInitSeq]
  have huInit : ∀ j : Fin 2, uInitSeq j ∈ ce1DDyn.ctrlSet := fun _ ↦ by
    simp [uInitSeq, ce1DDyn]
  have hInitGram :
      (observabilityGramian ce1DDyn (xInitSeq 0) uInitSeq ce1DDyn.trueParam -
        (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
    rw [ce1D_gramian_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w ↦ ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp
    · simp only [dotProduct, Fin.sum_univ_one, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.mulVec, star_trivial, smul_eq_mul, Nat.cast_ofNat]
      norm_num
      nlinarith [sq_nonneg (w 0)]
  have hUObsFeas :
      ∃ δ' μ : ℝ, 0 < δ' ∧ 0 < μ ∧ μ < 1 ∧
        ∀ xPastInit uPast xCurr pHat,
          IsMPCFeasiblePoint ce1DDyn κ (fun r ↦ (1 / 2 : ℝ) * r ^ 2) σ
            (ce1D_isClassKInf_sq.const_mul two_pos) μ δ' xPastInit uPast xCurr pHat δ'
            (uObs xPastInit uPast xCurr pHat) :=
    ⟨2, 1 / 2, two_pos, by norm_num, by norm_num,
      fun xPastInit uPast xCurr pHat ↦ ce1D_mpcFeasible xPastInit uPast xCurr pHat⟩
  refine ⟨ce1DDyn, ce1DPenalty, κ, 0, V, fun r ↦ r ^ 2, fun r ↦ r ^ 2,
    fun r ↦ (1 / 2 : ℝ) * r ^ 2, σ, 2, ce1DPsi, 1, 1 / 4, 1, 2,
    ce1D_isClassKInf_sq.const_mul two_pos, xInitSeq, uInitSeq, pHatInit, uObs,
    ce1D_nomAssump, ce1D_homAssump, fun {_} _ ↦ ce1D_fastOptimizerAssump _,
    by norm_num, by norm_num, ce1D_mpcAssump, ce1D_initObsAssump, hUObsFeas,
    rfl, rfl, rfl, hxInit, huInit, hInitGram, ?_⟩
  intro ν hν_pos
  let v : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦
    if t ≤ 1 then WithLp.toLp 2 ![ν] else WithLp.toLp 2 ![-ν]
  let v0 : ℕ → EuclideanSpace ℝ (Fin 1) := 0
  let pStar : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ (1 / 2 : ℝ) • (v k + v (k + 1))
  have hv_norm : ∀ t : ℕ, ‖v t‖ = ν := fun t ↦ by
    dsimp only [v]
    split_ifs
    · rw [ceDyn_norm_fin1]; simp [abs_of_pos hν_pos]
    · rw [ceDyn_norm_fin1]; simp [abs_of_pos hν_pos]
  have hNoise : IsBoundedNoise ν v v0 :=
    ⟨hν_pos, fun t ↦ ⟨(hv_norm t).le, by simp [v0, hν_pos.le]⟩⟩
  have hv_win_le : ∀ k : ℕ, ‖(fun j : Fin 2 ↦ v (k + j.1))‖ ≤ ν := fun k ↦
    (pi_norm_le_iff_of_nonneg hν_pos.le).mpr fun j ↦ (hv_norm (k + j.1)).le
  have hpStar_min : ∀ k : ℕ,
      let Wk := augClosedLoopWindow ce1DDyn κ uObs ce1DPsi xInitSeq (Fin.init uInitSeq)
        pHatInit v v0 k
      pStar k ∈ Metric.closedBall ce1DDyn.trueParam ν ∧
      IsMinOn (cumulativeError ce1DDyn ce1DPenalty (Wk.winX 0)
        (Fin.snoc Wk.winU (windowAppliedControl κ uObs v0 k Wk))
        (fun j ↦ v (k + j.1)))
        (Metric.closedBall ce1DDyn.trueParam ν) (pStar k) ∧
      (∀ q ∈ Metric.closedBall ce1DDyn.trueParam ν,
        IsMinOn (cumulativeError ce1DDyn ce1DPenalty (Wk.winX 0)
          (Fin.snoc Wk.winU (windowAppliedControl κ uObs v0 k Wk))
          (fun j ↦ v (k + j.1)))
          (Metric.closedBall ce1DDyn.trueParam ν) q → q = pStar k) := by
    intro k Wk
    refine ⟨?_, ce1D_isMinOn_avg, fun q _ hqmin ↦ ce1D_min_eq_avg (hv_win_le k) hqmin⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    simp only [ce1DDyn, sub_zero]
    have hnorm_pStar : ‖pStar k‖ = (1 / 2 : ℝ) * ‖v k + v (k + 1)‖ := by
      dsimp only [pStar]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have htri : ‖v k + v (k + 1)‖ ≤ ‖v k‖ + ‖v (k + 1)‖ := norm_add_le _ _
    linarith [hv_norm k, hv_norm (k + 1)]
  have hpStar0 : pStar 0 = WithLp.toLp 2 ![ν] := by
    ext i
    fin_cases i
    simp only [pStar, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, v, Nat.zero_add,
      zero_le_one, le_refl, ↓reduceIte]
    change (1 / 2 : ℝ) * (ν + ν) = ν
    ring
  have hpStar1 : pStar 1 = 0 := by
    ext i
    fin_cases i
    simp only [pStar, PiLp.smul_apply, PiLp.add_apply, PiLp.zero_apply, smul_eq_mul, v,
      le_refl, show ¬ (1 + 1 ≤ 1) by omega, ↓reduceIte]
    change (1 / 2 : ℝ) * (ν + -ν) = 0
    ring
  let χ := augClosedLoopState ce1DDyn κ uObs ce1DPsi xInitSeq (Fin.init uInitSeq) pHatInit v v0
  have hχ0_snd : (χ 0).2 = 0 := by
    simp [χ, augClosedLoopState_def, augClosedLoopWindow_zero, pHatInit, ce1DDyn]
  have hχ1_snd : (χ 1).2 = (3 / 4 : ℝ) • WithLp.toLp 2 ![ν] := by
    simp only [χ, augClosedLoopState_def, augClosedLoopWindow_succ, augClosedLoopWindow_zero,
      stepClosedLoopWindow_def, ce1DPsi, pHatInit, ce1DDyn, sub_zero]
    ext i
    fin_cases i
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, smul_eq_mul, v,
      Fin.val_zero, Fin.val_one, Nat.add_zero, Nat.zero_add, zero_le_one, le_refl, ↓reduceIte]
    change (1 / 2 : ℝ) * (ν + ν) + (1 / 4 : ℝ) * (0 - (1 / 2 : ℝ) * (ν + ν)) = (3 / 4 : ℝ) * ν
    ring
  have hnot_future :
      ¬ (‖(χ 1).2‖ ≤
        (1 / 4 : ℝ) * ‖(χ 0).2‖ + (1 + (1 / 4 : ℝ)) * ‖pStar 1 - ce1DDyn.trueParam‖) := by
    rw [hχ1_snd, hχ0_snd, hpStar1]
    have hnorm_lhs : ‖(3 / 4 : ℝ) • WithLp.toLp 2 (![ν] : Fin 1 → ℝ)‖ = (3 / 4 : ℝ) * ν := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), ceDyn_norm_fin1]
      simp [abs_of_pos hν_pos]
    rw [hnorm_lhs]
    simp only [ce1DDyn, sub_zero, norm_zero, mul_zero, add_zero]
    linarith
  refine ⟨v, v0, pStar, hNoise, by simp [v], by simp [v], by simp [v], rfl, hpStar_min,
    hpStar0, hpStar1, hχ0_snd, hχ1_snd, hnot_future⟩

end FutureIndexCounterexample

/-! ### 3. Factor-of-Two Upper Bound Counterexample (`eq:lya_bound_aug`) -/

section AugAlphaHighCounterexample

/-- Concrete counterexample demonstrating why `augLyapunov_le_add_augAlphaHigh` (`eq:lya_bound_aug`)
requires the factor of `2`: for $V(x) = \Vert x \Vert$, $\bar{\alpha}(r) = r$, $\sigma(r) = r$,
$\lambda = 1$, and $\chi = ((1, 0), (1, 0))$, we have $W(\chi) = 2$ whereas
$\bar{\alpha}_1(\Vert \chi \Vert) = 1 < 2$ and
$\bar{\alpha}_1(\sqrt{\Vert x \Vert^2 + \Vert e \Vert^2}) = \sqrt{2} < 2$. -/
theorem counterexample_augLyapunov_le_augAlphaHigh :
    let V : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖
    let αHigh : ℝ → ℝ := fun r ↦ r
    let σ : ℝ → ℝ := fun r ↦ r
    let χ : AugState 2 2 := (WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0])
    ODE.IsClassKInf αHigh ∧
    ODE.IsClassKInf σ ∧
    (∀ x, V x ≤ αHigh ‖x‖) ∧
    augAlphaHigh αHigh σ 1 ‖χ‖ < augLyapunov V σ 1 χ ∧
    augAlphaHigh αHigh σ 1 (Real.sqrt (‖χ.1‖ ^ 2 + ‖χ.2‖ ^ 2)) < augLyapunov V σ 1 χ := by
  intro V αHigh σ χ
  have hv_norm : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ = 1 := by
    have hsq : ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Fin.sum_univ_two]
    calc ‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖
        = √(‖WithLp.toLp 2 (![1, 0] : Fin 2 → ℝ)‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ = √1 := by rw [hsq]
      _ = 1 := Real.sqrt_one
  have hχ_norm : ‖χ‖ = 1 := by
    rw [Prod.norm_def]
    simp [χ, hv_norm]
  have hW : augLyapunov V σ 1 χ = 2 := by
    rw [augLyapunov_def]
    simp only [V, σ, χ, hv_norm]
    norm_num
  have hsqrt2_lt_2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' two_pos]
    norm_num
  refine ⟨ODE.isClassKInf_id, ODE.isClassKInf_id, fun _ ↦ le_rfl, ?_, ?_⟩
  · rw [hχ_norm, hW]
    change max (1 : ℝ) (1 * 1) < 2
    norm_num
  · rw [hW]
    change max (Real.sqrt (‖χ.1‖ ^ 2 + ‖χ.2‖ ^ 2)) (1 * Real.sqrt (‖χ.1‖ ^ 2 + ‖χ.2‖ ^ 2)) < 2
    simp only [χ, hv_norm, one_pow, one_mul, max_self]
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    exact hsqrt2_lt_2

end AugAlphaHighCounterexample

end Papers.arxiv_2303_13993

end
