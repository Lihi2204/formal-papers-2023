module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Scieur, "Adaptive Quasi-Newton and
   Anderson Acceleration Framework with Explicit Global (Accelerated) Convergence Rates",
   arXiv:2305.19179 (v1), https://arxiv.org/abs/2305.19179. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19179.AcceleratedRates
public import Papers.arxiv_2305_19179.StochasticConvergence
public import Papers.arxiv_2305_19179.SubproblemsAndLinks

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples for Statement Discrepancies in `arXiv:2305.19179v1` (Part I)

Concrete compiling counterexamples on canonical Euclidean spaces (`EuclideanSpace ℝ (Fin d)`) and
matrices satisfying all standing hypotheses of Damien Scieur, *Adaptive Quasi-Newton and Anderson
Acceleration Framework with Explicit Global (Accelerated) Convergence Rates* (`arXiv:2305.19179v1`),
for statement discrepancies documented in `README.md#formalization-notes` (see also
`Papers/arxiv-2305.19179/ErrataRates.lean` for the Theorem 5 factor-`2` and Theorem 8 `(t + 1) ^ 3`
rate-constant counterexamples).

## Main declarations

* `erratum_minimal_decrease_eval_count`: refutes the cumulative evaluation bound
  `2 t + log_2 (M₀ / L)` (`ms.tex:406`, `\label{thm:minimal_decrease}`) for `M₀ = L / 8` and
  `t = 1` on the globally strongly convex objective `cosQuad1D` (tight `L = 1`, unique global
  minimizer `0`).
* `erratum_rate_nonconvex_and_starconvex_without_M0_bound` and
  `erratum_rate_randomconvex_without_M0_bound`: refute `\label{thm:rate_nonconvex}`,
  `\label{thm:rate_starconvex}`, and `\label{thm:rate_randomconvex}` (`ms.tex:411-437`) when
  `M₀ ≤ 2 L` is omitted, using `cosQuad1D` (tight `L = 1`) and `M₀ = 400000`.
* `erratum_prop_bound_lambdas`: refutes the quadratic bound `λ_t^(2) ≤ (L / 2) δ + ...` in
  `missingproofs.tex:676` (`\label{prop:bound_lambdas}`) using `accel_nonvacuity_witness` at
  `L = 0`, `P_i = 1`, `t = 2`, where the claimed upper bound is `0` while `0 < λ_2^(2)`.
* `erratum_alg_subroutine_acc_threshold`: refutes the small-step acceptance threshold
  `‖D α‖ ≤ (√3 - 1) γ_M` in `accelerated_algorithm_full.tex:35` (`\label{alg:subroutine_acc}`)
  on the strictly convex positive-definite quadratic `Q = !![1, 10; 10, 101]` (`L = 0`, `M = 2`,
  `γ_M = 11`, `‖D α‖ = 9`), where neither `IsAccelLargeStep` nor the printed condition holds
  while the repaired `4 γ_M / (√3 - 1)` threshold holds.
* `erratum_type1_subproblem_radius_bound`: refutes the un-preconditioned eigenvalue lower bound
  `r ≥ -λ_min(H)` in `solvingsubproblem.tex:19, 25, 47` (`\label{eq:subproblem_type_1_plain}`,
  `\label{eq:subproblem_type_1_preco}`) in both directions on a strongly convex 1D quadratic.
* `erratum_alg_accelerated_lambda_weights`: refutes `prop:bound_lambdas` (`missingproofs.tex:693`),
  its `12 √3 max(M₀, 4 L)` bound, and the `ms.tex:445` cubic rate term under the literal
  `(b_{t+1}, B_t)` weights at `accelerated_algorithm_full.tex:74, 76` (`alg:accelerated_algo`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_19179

open Matrix InnerProductSpace MeasureTheory
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

section OneDimHelpers

private def eZero : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 (1 : ℝ)

private def coordZeroLM : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def coordZeroCLM : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  ⟨coordZeroLM, LinearMap.continuous_of_finiteDimensional coordZeroLM⟩

private lemma eZero_apply : eZero 0 = 1 := by simp [eZero]

private lemma norm_eZero : ‖eZero‖ = 1 := by simp [eZero]

private lemma vec_eq_apply_smul_eZero (v : EuclideanSpace ℝ (Fin 1)) : v = (v 0) • eZero := by
  ext i; fin_cases i; simp [eZero_apply]

private lemma norm_fin1_eq_abs (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |x 0| := by
  have hsq : ‖x‖ ^ 2 = |x 0| ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs]
  exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq

private lemma inner_smul_eZero_left (c : ℝ) (v : EuclideanSpace ℝ (Fin 1)) :
    ⟪c • eZero, v⟫_ℝ = c * v 0 := by
  nth_rw 1 [vec_eq_apply_smul_eZero v]
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_eZero]
  ring

private lemma gradient_comp_coordZero {φ φ' : ℝ → ℝ}
    (hφ : ∀ u, HasDerivAt φ (φ' u) u) (x : EuclideanSpace ℝ (Fin 1)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x = (φ' (x 0)) • eZero := by
  have hfderiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0))
      (innerSL ℝ ((φ' (x 0)) • eZero)) x := by
    refine ((hφ (x 0)).comp_hasFDerivAt x coordZeroCLM.hasFDerivAt).congr_fderiv ?_
    ext v
    change φ' (x 0) * v 0 = ⟪(φ' (x 0)) • eZero, v⟫_ℝ
    exact (inner_smul_eZero_left _ v).symm
  exact (hasGradientAt_iff_hasFDerivAt.mpr hfderiv).gradient

private lemma hessianOperator_comp_coordZero {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ u, HasDerivAt φ (φ' u) u) (hφ' : ∀ u, HasDerivAt φ' (φ'' u) u)
    (x : EuclideanSpace ℝ (Fin 1)) :
    TauCeti.hessianOperator (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) x =
      (φ'' (x 0)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) := by
  have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) =
      fun y ↦ (φ' (y 0)) • eZero := funext (gradient_comp_coordZero hφ)
  have hfderiv : HasFDerivAt (gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)))
      ((φ'' (x 0)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))) x := by
    rw [hgrad]
    refine (((hφ' (x 0)).comp_hasFDerivAt x coordZeroCLM.hasFDerivAt).smul_const eZero).congr_fderiv
      ?_
    ext v i
    change (φ'' (x 0) * v 0) * eZero i = φ'' (x 0) * v i
    fin_cases i
    simp [eZero_apply]
  rw [← TauCeti.fderiv_gradient]
  exact hfderiv.fderiv

private lemma hasLipschitzHessian_of_hasDerivAt2 {L : ℝ} (hL : 0 ≤ L) {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ u, HasDerivAt φ (φ' u) u) (hφ' : ∀ u, HasDerivAt φ' (φ'' u) u)
    (hLip : ∀ u v, |φ'' u - φ'' v| ≤ L * |u - v|) :
    TauCeti.HasLipschitzHessian L (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) := ⟨⟨eZero, 0, fun h ↦ by
    have := congrArg norm h; rw [norm_eZero, norm_zero] at this; exact one_ne_zero this⟩⟩
  refine ⟨hL, fun x ↦ ((hφ (x 0)).comp_hasFDerivAt x coordZeroCLM.hasFDerivAt).differentiableAt,
    ?_, fun x y ↦ ?_⟩
  · have hgrad : gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) =
        fun y ↦ (φ' (y 0)) • eZero := funext (gradient_comp_coordZero hφ)
    rw [hgrad]
    exact fun x ↦
      (((hφ' (x 0)).comp_hasFDerivAt x coordZeroCLM.hasFDerivAt).smul_const eZero).differentiableAt
  · rw [hessianOperator_comp_coordZero hφ hφ' x, hessianOperator_comp_coordZero hφ hφ' y,
      ← sub_smul, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one,
      norm_fin1_eq_abs]
    exact hLip (x 0) (y 0)

private lemma not_hasLipschitzHessian_of_hasDerivAt2 {ρ : ℝ} {φ φ' φ'' : ℝ → ℝ}
    (hφ : ∀ u, HasDerivAt φ (φ' u) u) (hφ' : ∀ u, HasDerivAt φ' (φ'' u) u)
    {u v : ℝ} (hlt : ρ * |u - v| < |φ'' u - φ'' v|) :
    ¬ TauCeti.HasLipschitzHessian ρ (fun y : EuclideanSpace ℝ (Fin 1) ↦ φ (y 0)) := by
  intro h
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) := ⟨⟨eZero, 0, fun h0 ↦ by
    have := congrArg norm h0; rw [norm_eZero, norm_zero] at this; exact one_ne_zero this⟩⟩
  have hbound := h.lipschitz_hessian (u • eZero) (v • eZero)
  rw [hessianOperator_comp_coordZero hφ hφ', hessianOperator_comp_coordZero hφ hφ',
    ← sub_smul, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one,
    norm_fin1_eq_abs] at hbound
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, eZero_apply, mul_one] at hbound
  linarith only [hbound, hlt]

private lemma l2_opNorm_mat11_one : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
  refine le_antisymm ?_ ?_
  · rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    change ‖(1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin v‖ ≤ 1 * ‖v‖
    rw [toEuclideanLin_one_apply, one_mul]
  · have h1 := norm_toEuclideanLin_le (1 : Matrix (Fin 1) (Fin 1) ℝ) eZero
    rw [toEuclideanLin_one_apply, norm_eZero, mul_one] at h1
    exact h1

private lemma gramSqrt_fin1_smul {c : ℝ} (hc : 0 ≤ c) :
    gramSqrt (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = c • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  set D : Matrix (Fin 1) (Fin 1) ℝ := c • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  have hev : 0 ≤ gramSqrt D 0 0 := (posSemidef_gramSqrt D).diag_nonneg
  have hsq : (gramSqrt D 0 0) ^ 2 = c ^ 2 := by
    have := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) (gramSqrt_mul_self D)
    simpa [D, Matrix.mul_apply, sq] using this
  have h00 : gramSqrt D 0 0 = c := by nlinarith only [hc, hev, hsq]
  ext i j; fin_cases i; fin_cases j; simp [D, h00]

end OneDimHelpers

section Erratum1And2CosQuad1D

/-- 1D strongly convex objective `x ↦ 50 (x 0)^2 + (1 - cos (x 0))` with tight Hessian Lipschitz
constant `L = 1` and unique global minimizer `0` (`f 0 = 0`). -/
def cosQuad1D (x : EuclideanSpace ℝ (Fin 1)) : ℝ := 50 * (x 0) ^ 2 + (1 - Real.cos (x 0))

theorem cosQuad1D_def (x : EuclideanSpace ℝ (Fin 1)) :
    cosQuad1D x = 50 * (x 0) ^ 2 + (1 - Real.cos (x 0)) := rfl

private lemma cosQuad1D_deriv1 (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 50 * t ^ 2 + (1 - Real.cos t)) (100 * u + Real.sin u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 50 * t ^ 2) (100 * u) u := by
    convert (hasDerivAt_pow 2 u).const_mul 50 using 1; ring
  have h2 : HasDerivAt (fun t : ℝ ↦ 1 - Real.cos t) (Real.sin u) u := by
    convert (hasDerivAt_const u 1).sub (Real.hasDerivAt_cos u) using 1; ring
  exact h1.add h2

private lemma cosQuad1D_deriv2 (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 100 * t + Real.sin t) (100 + Real.cos u) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 100 * t) 100 u := by
    simpa using (hasDerivAt_id u).const_mul 100
  exact h1.add (Real.hasDerivAt_sin u)

/-- `cosQuad1D` has `1`-Lipschitz Hessian. -/
theorem cosQuad1D_hasLipschitzHessian : TauCeti.HasLipschitzHessian 1 cosQuad1D := by
  refine hasLipschitzHessian_of_hasDerivAt2 zero_le_one cosQuad1D_deriv1 cosQuad1D_deriv2
    fun u v ↦ ?_
  rw [show (100 + Real.cos u) - (100 + Real.cos v) = Real.cos u - Real.cos v by ring, one_mul,
    ← Real.sin_pi_div_two_sub u, ← Real.sin_pi_div_two_sub v]
  simpa [abs_sub_comm] using Real.abs_sin_sub_sin_le (Real.pi / 2 - u) (Real.pi / 2 - v)

/-- Tightness: `cosQuad1D` does not have `ρ`-Lipschitz Hessian for any `ρ < 1`. -/
theorem cosQuad1D_not_hasLipschitzHessian_of_lt {ρ : ℝ} (hρ : ρ < 1) :
    ¬ TauCeti.HasLipschitzHessian ρ cosQuad1D := by
  have htend : Filter.Tendsto (fun h : ℝ ↦ Real.sin h / h) (nhdsWithin 0 (Set.Ioi 0))
      (nhds 1) := by
    simpa [div_eq_mul_inv, mul_comm] using (Real.hasDerivAt_sin 0).tendsto_slope_zero_right
  have hev : ∀ᶠ h in nhdsWithin 0 (Set.Ioi 0), max ρ 0 < Real.sin h / h ∧ 0 < h :=
    (htend.eventually (Ioi_mem_nhds (max_lt hρ zero_lt_one))).and self_mem_nhdsWithin
  obtain ⟨h, hlt, hh_pos⟩ := hev.exists
  have hρ_lt : ρ < Real.sin h / h := (le_max_left ρ 0).trans_lt hlt
  have hsin_pos : 0 < Real.sin h :=
    (div_pos_iff_of_pos_right hh_pos).mp ((le_max_right ρ 0).trans_lt hlt)
  refine not_hasLipschitzHessian_of_hasDerivAt2 cosQuad1D_deriv1 cosQuad1D_deriv2
    (u := Real.pi / 2 + h) (v := Real.pi / 2) ?_
  have hdiff : |(100 + Real.cos (Real.pi / 2 + h)) - (100 + Real.cos (Real.pi / 2))| =
      Real.sin h := by
    rw [show (100 + Real.cos (Real.pi / 2 + h)) - (100 + Real.cos (Real.pi / 2)) =
        Real.cos (Real.pi / 2 + h) - Real.cos (Real.pi / 2) by ring,
      Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp [abs_of_pos hsin_pos]
  have habs : |Real.pi / 2 + h - Real.pi / 2| = h := by
    rw [add_sub_cancel_left, abs_of_pos hh_pos]
  rw [hdiff, habs]
  exact (lt_div_iff₀ hh_pos).mp hρ_lt

/-- `cosQuad1D` is globally convex on `EuclideanSpace ℝ (Fin 1)`. -/
theorem cosQuad1D_convexOn : ConvexOn ℝ Set.univ cosQuad1D := by
  let φ : ℝ → ℝ := fun t ↦ 50 * t ^ 2 + (1 - Real.cos t)
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine convexOn_of_hasDerivWithinAt2_nonneg convex_univ (fun t _ ↦
      (cosQuad1D_deriv1 t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (cosQuad1D_deriv1 t).hasDerivWithinAt)
      (fun t _ ↦ (cosQuad1D_deriv2 t).hasDerivWithinAt) fun t _ ↦ ?_
    linarith only [Real.neg_one_le_cos t]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa only [cosQuad1D, φ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
    hφ_conv.2 (Set.mem_univ (x 0)) (Set.mem_univ (y 0)) ha hb hab

private lemma cosQuad1D_ge_sq (x : EuclideanSpace ℝ (Fin 1)) : 50 * (x 0) ^ 2 ≤ cosQuad1D x := by
  rw [cosQuad1D_def]; linarith only [Real.cos_le_one (x 0)]

/-- `0` is the global minimizer of `cosQuad1D` on `Set.univ` (`cosQuad1D 0 = 0`). -/
theorem cosQuad1D_isMinOn_zero : IsMinOn cosQuad1D Set.univ 0 := by
  intro x _
  change cosQuad1D 0 ≤ cosQuad1D x
  have h0 : cosQuad1D 0 = 0 := by simp [cosQuad1D]
  linarith only [h0, cosQuad1D_ge_sq x, sq_nonneg (x 0)]

private lemma cosQuad1D_sublevel : HasBoundedSublevel cosQuad1D eZero 0 (11 / 10) := by
  refine ⟨by norm_num, fun x hx ↦ ?_⟩
  have hinit : cosQuad1D eZero ≤ 52 := by
    rw [cosQuad1D_def, eZero_apply]; linarith only [Real.neg_one_le_cos (1 : ℝ)]
  have hsq : (x 0) ^ 2 ≤ (11 / 10 : ℝ) ^ 2 := by linarith only [cosQuad1D_ge_sq x, hx, hinit]
  rw [sub_zero, norm_fin1_eq_abs]
  exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by simpa [sq_abs] using hsq)

/-- **Erratum (`ms.tex:406`, `\label{thm:minimal_decrease}`):** the claimed cumulative backtracking
evaluation bound `2 * t + log_2 (M₀ / L)` fails whenever `M₀ < L` on the globally strongly convex
function `cosQuad1D` (tight `L = 1`, unique global minimizer `0`, `M₀ = 1 / 8`, `t = 1`:
`2 * 1 + log_2 ((1 / 8) / 1) = -1 < 1 ≤ k 0`). -/
theorem erratum_minimal_decrease_eval_count :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 1)) (y z : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (M : ℕ → ℝ) (k : ℕ → ℕ) (α : ℕ → EuclideanSpace ℝ (Fin 1)),
      TauCeti.HasLipschitzHessian 1 cosQuad1D ∧
      (∀ ρ < 1, ¬ TauCeti.HasLipschitzHessian ρ cosQuad1D) ∧
      ConvexOn ℝ Set.univ cosQuad1D ∧
      IsMinOn cosQuad1D Set.univ 0 ∧
      0 < M 0 ∧
      (∀ i < 1, IsUnit ((dirMatrix (y i) (z i))ᵀ * dirMatrix (y i) (z i))) ∧
      IsType1BacktrackTrajectory cosQuad1D x y z M k α 1 ∧
      2 * (1 : ℝ) + Real.logb 2 (M 0 / 1) < ∑ i ∈ Finset.range 1, (k i : ℝ) := by
  let dir : ℕ → EuclideanSpace ℝ (Fin 1) →
      (Fin 1 → EuclideanSpace ℝ (Fin 1)) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
    fun _ _ ↦ (fun _ ↦ eZero, fun _ ↦ 0)
  have hD : ∀ i (u : EuclideanSpace ℝ (Fin 1)),
      IsUnit ((dirMatrix (dir i u).1 (dir i u).2)ᵀ * dirMatrix (dir i u).1 (dir i u).2) :=
    fun _ _ ↦ by
      have h1 : dirMatrix (fun _ : Fin 1 ↦ eZero)
          (fun _ : Fin 1 ↦ (0 : EuclideanSpace ℝ (Fin 1))) = 1 := by
        ext a b; fin_cases a; fin_cases b
        simp [dirMatrix_apply, norm_eZero, eZero_apply]
      change IsUnit ((dirMatrix (fun _ ↦ eZero) (fun _ ↦ 0))ᵀ *
        dirMatrix (fun _ ↦ eZero) (fun _ ↦ 0))
      rw [h1, Matrix.transpose_one, Matrix.mul_one]
      exact isUnit_one
  obtain ⟨x, y, z, M, k, α, _, hM0, hdir, htraj⟩ :=
    exists_isType1BacktrackTrajectory cosQuad1D_hasLipschitzHessian dir hD eZero (M₀ := 1 / 8)
      (by norm_num)
  refine ⟨x, y, z, M, k, α, cosQuad1D_hasLipschitzHessian,
    fun _ hρ ↦ cosQuad1D_not_hasLipschitzHessian_of_lt hρ, cosQuad1D_convexOn,
    cosQuad1D_isMinOn_zero, by rw [hM0]; norm_num, fun i _ ↦ ?_, htraj 1, ?_⟩
  · rw [(hdir i).1, (hdir i).2]; exact hD i (x i)
  · have hk_cast : (1 : ℝ) ≤ (k 0 : ℝ) := by exact_mod_cast (htraj 1 0 zero_lt_one).1
    have hlog : Real.logb 2 (M 0 / 1) = -3 := by
      rw [hM0, div_one, show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) by norm_num,
        Real.logb_rpow (by norm_num) (by norm_num)]
    rw [Finset.sum_range_one, hlog]
    linarith only [hk_cast]

private lemma cosQuad1D_large_M0_trajectory :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 1)) (y z : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (M : ℕ → ℝ) (k : ℕ → ℕ) (α : ℕ → EuclideanSpace ℝ (Fin 1)),
      x 0 = eZero ∧ 0 < M 0 ∧ (∀ i < 2, (100000 : ℝ) ≤ M (i + 1)) ∧
      (∀ i, dirMatrix (y i) (z i) = 1) ∧
      IsType1BacktrackTrajectory cosQuad1D x y z M k α 2 ∧
      (∀ i < 2, ReqProjectorGrad cosQuad1D (dirMatrix (y i) (z i)) (x i)) ∧
      (∀ i < 2, ReqBoundedEpsilon (dirMatrix (y i) (z i))
        (errorVector (y i) (z i) (x i)) (1 / 100)) ∧
      (∀ i < 2, ReqBoundedCond (dirMatrix (y i) (z i)) 1) ∧
      (∀ i ∈ Finset.Icc 1 2, 90 ≤ ‖gradient cosQuad1D (x i)‖) ∧
      41 ≤ cosQuad1D (x 2) := by
  let dir : ℕ → EuclideanSpace ℝ (Fin 1) →
      (Fin 1 → EuclideanSpace ℝ (Fin 1)) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
    fun _ u ↦ (fun _ ↦ u + (1 / 100 : ℝ) • eZero, fun _ ↦ u)
  have hD_one : ∀ i (u : EuclideanSpace ℝ (Fin 1)),
      dirMatrix (dir i u).1 (dir i u).2 = 1 := fun _ u ↦ by
    have hdiff : (u + (1 / 100 : ℝ) • eZero) - u = (1 / 100 : ℝ) • eZero := by abel
    have hnorm : ‖(u + (1 / 100 : ℝ) • eZero) - u‖ = 1 / 100 := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), norm_eZero, mul_one]
    ext a b
    have ha : a = 0 := Subsingleton.elim a 0
    have hb : b = 0 := Subsingleton.elim b 0
    subst ha hb; dsimp only [dir]
    rw [Matrix.one_apply_eq, dirMatrix_apply, hnorm, hdiff, PiLp.smul_apply, smul_eq_mul,
      show eZero 0 = 1 from eZero_apply]; norm_num
  have hD : ∀ i (u : EuclideanSpace ℝ (Fin 1)),
      IsUnit ((dirMatrix (dir i u).1 (dir i u).2)ᵀ * dirMatrix (dir i u).1 (dir i u).2) :=
    fun i u ↦ by rw [hD_one i u, Matrix.transpose_one, Matrix.mul_one]; exact isUnit_one
  obtain ⟨x, y, z, M, k, α, hx0, hM0, hdir, htraj⟩ :=
    exists_isType1BacktrackTrajectory cosQuad1D_hasLipschitzHessian dir hD eZero (M₀ := 400000)
      (by norm_num)
  have hD_i : ∀ i, dirMatrix (y i) (z i) = 1 := fun i ↦ by
    rw [(hdir i).1, (hdir i).2]; exact hD_one i (x i)
  have hgrad_cos : ∀ z : EuclideanSpace ℝ (Fin 1),
      gradient cosQuad1D z = (100 * z 0 + Real.sin (z 0)) • eZero :=
    gradient_comp_coordZero cosQuad1D_deriv1
  have hP_all : ∀ i < 2, ReqProjectorGrad cosQuad1D (dirMatrix (y i) (z i)) (x i) :=
    fun i _ ↦ by rw [hD_i i]; exact reqProjectorGrad_of_isUnit cosQuad1D isUnit_one (x i)
  have hε_all : ∀ i < 2, ReqBoundedEpsilon (dirMatrix (y i) (z i))
      (errorVector (y i) (z i) (x i)) (1 / 100) := fun i _ ↦ by
    have hε0 : errorVector (y i) (z i) (x i) 0 = 1 / 100 := by
      rw [(hdir i).1, (hdir i).2, errorVector_apply]; dsimp only [dir]
      rw [sub_self, norm_zero, mul_zero, add_zero, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by norm_num), norm_eZero, mul_one]
    rw [reqBoundedEpsilon_iff, hD_i i, l2_opNorm_mat11_one, mul_one, norm_fin1_eq_abs, hε0,
      abs_of_pos (by norm_num)]
    exact ⟨by norm_num, le_rfl⟩
  have hκ_all : ∀ i < 2, ReqBoundedCond (dirMatrix (y i) (z i)) 1 := fun i _ ↦ by
    rw [reqBoundedCond_iff, hD_i i]
    refine ⟨by simp, ?_⟩
    rw [condNumber_def, pseudoInvLeft_def, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one,
      inv_one, l2_opNorm_mat11_one, mul_one]
  have hk_one : ∀ i < 2, 2 ≤ M i → k i = 1 ∧ M (i + 1) = M i / 2 := fun i hi hMi ↦ by
    have hstep := htraj 2 i hi
    have hD_u : IsUnit ((dirMatrix (y i) (z i))ᵀ * dirMatrix (y i) (z i)) := by
      rw [hD_i i, Matrix.transpose_one, Matrix.mul_one]; exact isUnit_one
    have hk_eq : k i = 1 := by
      by_contra hne
      have hfail0 := hstep.2.2.2 0 (by have := hstep.1; omega)
      rw [pow_zero, one_mul] at hfail0
      obtain ⟨β, hmin_β⟩ := exists_isMinOn_type1Model hD_u (errorVector (y i) (z i) (x i))
        (by linarith only [hMi] : 0 < M i / 2) (x i)
      have hup := (type1_upper_bound cosQuad1D_hasLipschitzHessian (y i) (z i) (x i) β).trans
        (type1Model_mono_M cosQuad1D (dirMatrix (y i) (z i))
          (gradDiffMatrix cosQuad1D (y i) (z i)) (errorVector (y i) (z i) (x i))
          (by linarith only [hMi] : 1 ≤ M i / 2) (x i) β)
      exact hfail0 ⟨β, x i + (dirMatrix (y i) (z i)).toEuclideanLin β, rfl, hmin_β, hup⟩
    exact ⟨hk_eq, by rw [hstep.2.1, hk_eq, Nat.sub_self, pow_zero, one_mul]⟩
  obtain ⟨-, hM1⟩ := hk_one 0 (by norm_num) (by rw [hM0]; norm_num)
  have hM1_eq : M 1 = 200000 := by rw [hM1, hM0]; norm_num
  obtain ⟨-, hM2⟩ := hk_one 1 (by norm_num) (by rw [hM1_eq]; norm_num)
  have hM2_eq : M 2 = 100000 := by rw [hM2, hM1_eq]; norm_num
  have hM_low : ∀ i < 2, (100000 : ℝ) ≤ M (i + 1) := fun i hi ↦ by
    interval_cases i
    · rw [hM1_eq]; norm_num
    · rw [hM2_eq]
  have hsteps := (htraj 2).isType1Steps
  have hdec : ∀ i < 2, 0 ≤ M (i + 1) := fun i hi ↦ by linarith only [hM_low i hi]
  have hx_bound : ∀ i ≤ 2, |x i 0| ≤ 11 / 10 := fun i hi ↦ by
    have hsub := cosQuad1D_sublevel.2 (x i) (hx0 ▸ apply_le_init_of_isType1Steps hdec hsteps i hi)
    rwa [sub_zero, norm_fin1_eq_abs] at hsub
  have hgrad_le : ∀ i ≤ 2, ‖gradient cosQuad1D (x i)‖ ≤ 111 := fun i hi ↦ by
    rw [hgrad_cos, norm_smul, Real.norm_eq_abs, norm_eZero, mul_one]
    have hsin : |Real.sin (x i 0)| ≤ 1 := Real.abs_sin_le_one _
    have hab := hx_bound i hi
    calc |100 * x i 0 + Real.sin (x i 0)| ≤ |100 * x i 0| + |Real.sin (x i 0)| := abs_add_le _ _
      _ = 100 * |x i 0| + |Real.sin (x i 0)| := by rw [abs_mul, abs_of_pos (by norm_num)]
      _ ≤ 100 * (11 / 10) + 1 := by linarith only [hab, hsin]
      _ = 111 := by norm_num
  have hα_bound : ∀ i < 2, ‖α i‖ ^ 2 ≤ 111 / (M (i + 1) / 2) := fun i hi ↦ by
    have hacc := hsteps i hi
    have hfo := congrArg (fun v ↦ ⟪α i, v⟫_ℝ) (type1Model_first_order hacc.2.1)
    rw [inner_zero_right, inner_add_right, inner_add_right, real_inner_smul_right, hD_i i,
      Matrix.transpose_one, Matrix.mul_one] at hfo
    simp only [toEuclideanLin_one_apply] at hfo
    have hG_ge : 0 ≤ gradDiffMatrix cosQuad1D (y i) (z i) 0 0 := by
      rw [gradDiffMatrix_apply, (hdir i).1, (hdir i).2]; dsimp only [dir]
      have hdiff : (x i + (1 / 100 : ℝ) • eZero) - x i = (1 / 100 : ℝ) • eZero := by abel
      have hnorm : ‖(x i + (1 / 100 : ℝ) • eZero) - x i‖ = 1 / 100 := by
        rw [hdiff, norm_smul, Real.norm_of_nonneg (by norm_num), norm_eZero, mul_one]
      rw [hgrad_cos, hgrad_cos, PiLp.sub_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul,
        smul_eq_mul, eZero_apply, mul_one, mul_one, hnorm, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, eZero_apply, mul_one]
      have h1 : |Real.sin (x i 0 + 1 / 100) - Real.sin (x i 0)| ≤ 1 / 100 := by
        simpa [add_sub_cancel_left, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 100)] using
          Real.abs_sin_sub_sin_le (x i 0 + 1 / 100) (x i 0)
      exact div_nonneg (by linarith only [(abs_le.mp h1).1]) (by norm_num)
    have hG_inn : 0 ≤ ⟪α i, (gradDiffMatrix cosQuad1D (y i) (z i)).toEuclideanLin (α i)⟫_ℝ := by
      have hid : ⟪α i, (gradDiffMatrix cosQuad1D (y i) (z i)).toEuclideanLin (α i)⟫_ℝ =
          (α i 0) ^ 2 * gradDiffMatrix cosQuad1D (y i) (z i) 0 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_one]
        simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
          RCLike.inner_apply, conj_trivial]; ring
      rw [hid]; exact mul_nonneg (sq_nonneg _) hG_ge
    have hT1_inn : 0 ≤ ⟪α i, (type1Matrix 1
        (gradDiffMatrix cosQuad1D (y i) (z i)) (errorVector (y i) (z i) (x i))
        (M (i + 1))).toEuclideanLin (α i)⟫_ℝ := by
      rw [← hD_i i, inner_type1Matrix_self, hD_i i, toEuclideanLin_one_apply]
      have hMi : 0 ≤ M (i + 1) := hdec i hi
      have hreg : 0 ≤ (1 / 2 : ℝ) * (M (i + 1) * ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ *
          ‖errorVector (y i) (z i) (x i)‖) * ‖α i‖ ^ 2 := by positivity
      linarith only [hG_inn, hreg]
    have hgrad_inn : -⟪α i, gradient cosQuad1D (x i)⟫_ℝ ≤
        ‖α i‖ * ‖gradient cosQuad1D (x i)‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have h3 : (M (i + 1) / 2) * ‖α i‖ ^ 3 ≤ ‖gradient cosQuad1D (x i)‖ * ‖α i‖ := by
      have hsq_eq : ‖α i‖ * ⟪α i, α i⟫_ℝ = ‖α i‖ ^ 3 := by
        rw [real_inner_self_eq_norm_sq]; ring
      rw [mul_assoc (M (i + 1) / 2), hsq_eq] at hfo
      linarith only [hfo, hT1_inn, hgrad_inn, hgrad_le i (by omega)]
    have hMi_pos : 0 < M (i + 1) := by linarith only [hM_low i hi]
    rcases (norm_nonneg (α i)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_pow (by norm_num)]
      exact div_nonneg (by norm_num) (by linarith only [hMi_pos])
    · have hmul : (M (i + 1) / 2) * ‖α i‖ ^ 2 ≤ ‖gradient cosQuad1D (x i)‖ := by
        nlinarith only [h3, hpos]
      exact (le_div_iff₀' (by linarith only [hMi_pos])).mpr (hmul.trans (hgrad_le i (by omega)))
  have hα0_le : ‖α 0‖ ≤ 1 / 25 := by
    have h1 : (111 : ℝ) / (M (0 + 1) / 2) ≤ (1 / 25) ^ 2 := by
      rw [show (0 + 1 : ℕ) = 1 from rfl, hM1_eq]; norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ((hα_bound 0 (by norm_num)).trans h1)
  have hα1_le : ‖α 1‖ ≤ 1 / 20 := by
    have h1 : (111 : ℝ) / (M (1 + 1) / 2) ≤ (1 / 20) ^ 2 := by
      rw [show (1 + 1 : ℕ) = 2 from rfl, hM2_eq]; norm_num
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ((hα_bound 1 (by norm_num)).trans h1)
  have hx1_ge : 24 / 25 ≤ x 1 0 := by
    have hx1_eq : x 1 = x 0 + α 0 := by
      have h := (hsteps 0 (by norm_num)).1; rwa [hD_i 0, toEuclideanLin_one_apply] at h
    have h0 : |α 0 0| ≤ 1 / 25 := by rwa [← norm_fin1_eq_abs]
    have hx10 : x 1 0 = 1 + α 0 0 := by rw [hx1_eq, PiLp.add_apply, hx0, eZero_apply]
    linarith only [hx10, (abs_le.mp h0).1]
  have hx2_ge : 91 / 100 ≤ x 2 0 := by
    have hx2_eq : x 2 = x 1 + α 1 := by
      have h := (hsteps 1 (by norm_num)).1; rwa [hD_i 1, toEuclideanLin_one_apply] at h
    have h1 : |α 1 0| ≤ 1 / 20 := by rwa [← norm_fin1_eq_abs]
    have hx20 : x 2 0 = x 1 0 + α 1 0 := by rw [hx2_eq, PiLp.add_apply]
    linarith only [hx20, hx1_ge, (abs_le.mp h1).1]
  have hgrad_12 : ∀ i ∈ Finset.Icc 1 2, 90 ≤ ‖gradient cosQuad1D (x i)‖ := fun i hi ↦ by
    obtain ⟨hi1, hi2⟩ := Finset.mem_Icc.mp hi
    have hxi_ge : 91 / 100 ≤ x i 0 := by
      interval_cases i
      · linarith only [hx1_ge]
      · exact hx2_ge
    rw [hgrad_cos, norm_smul, Real.norm_eq_abs, norm_eZero, mul_one]
    have hsin : -1 ≤ Real.sin (x i 0) := Real.neg_one_le_sin _
    exact (by linarith only [hxi_ge, hsin] : (90 : ℝ) ≤ 100 * x i 0 + Real.sin (x i 0)).trans
      (le_abs_self _)
  have hx2_val : 41 ≤ cosQuad1D (x 2) := by
    have hsq : (91 / 100 : ℝ) ^ 2 ≤ (x 2 0) ^ 2 := by nlinarith only [hx2_ge]
    linarith only [cosQuad1D_ge_sq (x 2), hsq]
  exact ⟨x, y, z, M, k, α, hx0, by rw [hM0]; norm_num, hM_low, hD_i, htraj 2, hP_all, hε_all,
    hκ_all, hgrad_12, hx2_val⟩

/-- **Erratum (`ms.tex:411-426`, `\label{thm:rate_nonconvex}` and `\label{thm:rate_starconvex}`):**
both global rate bounds fail when the implicit `M₀ ≤ 2 L` condition (`ms.tex:412, 420`) is omitted.
On the strongly convex `1`-Hessian-Lipschitz function `cosQuad1D` starting at
`x₀ = EuclideanSpace.single 0 1` with `M₀ = 400000` (`t = 2`, `M_min = 100000`, `δ = 1 / 100`,
`κ = 1`, `R = 11 / 10`, `f_star = 0`), every hypothesis in `thm:rate_nonconvex` and
`thm:rate_starconvex` holds jointly while both conclusions fail. -/
theorem erratum_rate_nonconvex_and_starconvex_without_M0_bound :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 1)) (y z : ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (M : ℕ → ℝ) (k : ℕ → ℕ) (α : ℕ → EuclideanSpace ℝ (Fin 1)),
      TauCeti.HasLipschitzHessian 1 cosQuad1D ∧
      (∀ ρ < 1, ¬ TauCeti.HasLipschitzHessian ρ cosQuad1D) ∧
      ConvexOn ℝ Set.univ cosQuad1D ∧
      IsStarConvexAt cosQuad1D 0 ∧
      HasBoundedSublevel cosQuad1D (x 0) 0 (11 / 10) ∧
      (∀ w, 0 ≤ cosQuad1D w) ∧
      x 0 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) ∧ 0 < M 0 ∧
      (∀ i < 2, (100000 : ℝ) ≤ M (i + 1)) ∧
      IsType1BacktrackTrajectory cosQuad1D x y z M k α 2 ∧
      (∀ i < 2, ReqProjectorGrad cosQuad1D (dirMatrix (y i) (z i)) (x i)) ∧
      (∀ i < 2, ReqBoundedEpsilon (dirMatrix (y i) (z i))
        (errorVector (y i) (z i) (x i)) (1 / 100)) ∧
      (∀ i < 2, ReqBoundedCond (dirMatrix (y i) (z i)) 1) ∧
      (let C₁ := nonconvexRateConst cosQuad1D y z x 1 (1 / 100) 1 2
       max ((3 * (1 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3)) *
           (12 * (cosQuad1D (x 0) - 0) / 100000) ^ ((2 : ℝ) / 3))
         (((2 * C₁) / (2 : ℝ) ^ ((1 : ℝ) / 3)) *
           (12 * (cosQuad1D (x 0) - 0) / 100000) ^ ((1 : ℝ) / 3)) <
         Finset.inf' (Finset.Icc 1 2) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩⟩
           (fun i ↦ ‖gradient cosQuad1D (x i)‖)) ∧
      (let C₂ := starConvexRateConst cosQuad1D y z x 1 (1 / 100) 1 2
       6 * (cosQuad1D (x 0) - 0) / ((2 : ℝ) * ((2 : ℝ) + 1) * ((2 : ℝ) + 2)) +
         (1 / (((2 : ℝ) + 1) * ((2 : ℝ) + 2))) * (1 * (3 * (11 / 10 : ℝ)) ^ 3 / 2) +
         (1 / ((2 : ℝ) + 2)) * (C₂ * (3 * (11 / 10 : ℝ)) ^ 2 / 4) <
         cosQuad1D (x 2) - 0) := by
  obtain ⟨x, y, z, M, k, α, hx0, hM0, hM_low, hD_i, htraj, hP_all, hε_all, hκ_all, hgrad_12,
    hx2_val⟩ := cosQuad1D_large_M0_trajectory
  have hinit : cosQuad1D (x 0) ≤ 52 := by
    rw [hx0, cosQuad1D_def, eZero_apply]; linarith only [Real.neg_one_le_cos (1 : ℝ)]
  refine ⟨x, y, z, M, k, α, cosQuad1D_hasLipschitzHessian,
    fun _ hρ ↦ cosQuad1D_not_hasLipschitzHessian_of_lt hρ, cosQuad1D_convexOn,
    IsStarConvexAt.of_convexOn cosQuad1D_convexOn 0, hx0 ▸ cosQuad1D_sublevel,
    fun w ↦ by linarith only [cosQuad1D_ge_sq w, sq_nonneg (w 0)], hx0, hM0,
    hM_low, htraj, hP_all, hε_all, hκ_all, ?_, ?_⟩
  · intro C₁
    have hC₁ : C₁ = 3 / 200 := by
      dsimp only [C₁]; rw [nonconvexRateConst_def]
      have hsup : Finset.sup' (Finset.range (2 + 1)) ⟨0, Finset.mem_range.mpr (by norm_num)⟩
          (fun i ↦ ‖(1 - gramProj (dirMatrix (y i) (z i))) * hessianMatrix cosQuad1D (x i) *
            gramProj (dirMatrix (y i) (z i))‖) = 0 := by
        refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
        · rw [hD_i i, (one_sub_gramProj_mul_eq_zero_of_isUnit (isUnit_one :
            IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ)) _).1, Matrix.zero_mul, norm_zero]
        · exact Finset.le_sup'_of_le _ (Finset.mem_range.mpr (by norm_num : (0 : ℕ) < 2 + 1))
            (norm_nonneg _)
      rw [hsup]; norm_num
    have hinit_nn : 0 ≤ cosQuad1D (x 0) := by
      linarith only [cosQuad1D_ge_sq (x 0), sq_nonneg (x 0 0)]
    have hrat_nn : 0 ≤ 12 * (cosQuad1D (x 0) - 0) / 100000 := by positivity
    have hr1 : (12 * (cosQuad1D (x 0) - 0) / 100000) ^ ((2 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one hrat_nn (by linarith only [hinit]) (by norm_num)
    have hr2 : (12 * (cosQuad1D (x 0) - 0) / 100000) ^ ((1 : ℝ) / 3) ≤ 1 :=
      Real.rpow_le_one hrat_nn (by linarith only [hinit]) (by norm_num)
    have ht1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow (by norm_num) (by norm_num)
    have ht2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow (by norm_num) (by norm_num)
    have hb1 : (3 * (1 : ℝ) / (2 : ℝ) ^ ((2 : ℝ) / 3)) *
        (12 * (cosQuad1D (x 0) - 0) / 100000) ^ ((2 : ℝ) / 3) ≤ 3 :=
      (mul_le_mul (div_le_div_of_nonneg_left (by norm_num) zero_lt_one ht1) hr1
        (by positivity) (by positivity)).trans_eq (by norm_num)
    have hb2 : ((2 * C₁) / (2 : ℝ) ^ ((1 : ℝ) / 3)) *
        (12 * (cosQuad1D (x 0) - 0) / 100000) ^ ((1 : ℝ) / 3) ≤ 3 := by
      rw [hC₁]
      exact (mul_le_mul (div_le_div_of_nonneg_left (by norm_num) zero_lt_one ht2) hr2
        (by positivity) (by positivity)).trans (by norm_num)
    have hinf : 90 ≤ Finset.inf' (Finset.Icc 1 2) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by norm_num⟩⟩
        (fun i ↦ ‖gradient cosQuad1D (x i)‖) := Finset.le_inf' _ _ hgrad_12
    linarith only [max_le hb1 hb2, hinf]
  · intro C₂
    have hC₂ : C₂ = 3 / 200 := by
      dsimp only [C₂]; rw [starConvexRateConst_def]
      have hsup : Finset.sup' (Finset.range (2 + 1)) ⟨0, Finset.mem_range.mpr (by norm_num)⟩
          (fun i ↦ ‖hessianMatrix cosQuad1D (x i) - gramProj (dirMatrix (y i) (z i)) *
            hessianMatrix cosQuad1D (x i) * gramProj (dirMatrix (y i) (z i))‖) = 0 := by
        refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
        · rw [hD_i i, (one_sub_gramProj_mul_eq_zero_of_isUnit (isUnit_one :
            IsUnit (1 : Matrix (Fin 1) (Fin 1) ℝ)) _).2, norm_zero]
        · exact Finset.le_sup'_of_le _ (Finset.mem_range.mpr (by norm_num : (0 : ℕ) < 2 + 1))
            (norm_nonneg _)
      rw [hsup]; norm_num
    rw [hC₂]; linarith only [hinit, hx2_val]

section Erratum2RandomConvex

/-- Local uniform probability measure space on `Fin 1` for the Theorem 7 erratum counterexample. -/
local instance instErratumFin1MeasureSpace : MeasureSpace (Fin 1) :=
  uniformFinMeasureSpace 1

/-- **Erratum (`ms.tex:430-437`, `\label{thm:rate_randomconvex}`):** the random-subspace convex
convergence rate also fails when `M₀ ≤ 2 L` is omitted (`d = N = 1`, `Ω = Fin 1`, `t = 2`,
`M₀ = 400000`, `cosQuad1D`, where `C₃ = 3 / 200` under both `randomConvexTrajectoryConst` and
`randomConvexRateConst`). -/
theorem erratum_rate_randomconvex_without_M0_bound :
    IsProbabilityMeasure (volume : Measure (Fin 1)) ∧
    ∃ (x₀ : EuclideanSpace ℝ (Fin 1))
      (X : ℕ → (Fin 2 → Fin 1) → EuclideanSpace ℝ (Fin 1))
      (y z : ℕ → (Fin 2 → Fin 1) → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (M : ℕ → (Fin 2 → Fin 1) → ℝ) (k : ℕ → (Fin 2 → Fin 1) → ℕ)
      (α : ℕ → (Fin 2 → Fin 1) → EuclideanSpace ℝ (Fin 1)),
      TauCeti.HasLipschitzHessian 1 cosQuad1D ∧
      ConvexOn ℝ Set.univ cosQuad1D ∧
      IsMinOn cosQuad1D Set.univ 0 ∧
      HasBoundedSublevel cosQuad1D x₀ 0 (11 / 10) ∧
      0 < M 0 (fun _ ↦ 0) ∧
      (∀ ω, X 0 ω = x₀) ∧
      (∀ i (hi : i < 2) (ω : Fin 2 → Fin 1) (u : Fin 1),
        X i (Function.update ω ⟨i, hi⟩ u) = X i ω) ∧
      (∀ i (hi : i < 2) (ω : Fin 2 → Fin 1),
        HasRandomProjectorMean (Fin 1) 1 1
          (fun u ↦ gramProj (dirMatrix (y i (Function.update ω ⟨i, hi⟩ u))
            (z i (Function.update ω ⟨i, hi⟩ u))))) ∧
      (∀ i < 2, ∀ ω, ReqBoundedEpsilon (dirMatrix (y i ω) (z i ω))
        (errorVector (y i ω) (z i ω) (X i ω)) (1 / 100)) ∧
      (∀ i < 2, ∀ ω, ReqBoundedCond (dirMatrix (y i ω) (z i ω)) 1) ∧
      (∀ ω, IsType1BacktrackTrajectory cosQuad1D (fun i ↦ X i ω) (fun i ↦ y i ω) (fun i ↦ z i ω)
        (fun i ↦ M i ω) (fun i ↦ k i ω) (fun i ↦ α i ω) 2) ∧
      (∀ i ≤ 2, Integrable (fun ω ↦ cosQuad1D (X i ω))) ∧
      (let C₃ := randomConvexRateConst cosQuad1D 0 1 (11 / 10) (1 / 100) 1 1 1
       randomConvexTrajectoryConst cosQuad1D X 1 (1 / 100) 1 1 1 = C₃ ∧
       (1 / (1 + (1 / 4) * (((1 : ℝ) / 1) * 2) ^ 3)) * (cosQuad1D x₀ - cosQuad1D 0) +
         (1 / (((1 : ℝ) / 1) * 2) ^ 2) * (1 * (3 * (11 / 10 : ℝ)) ^ 3 / 2) +
         (1 / (((1 : ℝ) / 1) * 2)) * (C₃ * (3 * (11 / 10 : ℝ)) ^ 2 / 2) <
         ∫ ω : Fin 2 → Fin 1, (cosQuad1D (X 2 ω) - cosQuad1D 0)) := by
  have : IsProbabilityMeasure (volume : Measure (Fin 1)) :=
    isProbabilityMeasure_uniformFinMeasure zero_lt_one
  obtain ⟨x, y, z, M, k, α, hx0, hM0, _, hD_i, htraj, _, hε, hκ, _, hx2_val⟩ :=
    cosQuad1D_large_M0_trajectory
  refine ⟨this, x 0, fun i _ ↦ x i, fun i _ ↦ y i, fun i _ ↦ z i, fun i _ ↦ M i,
    fun i _ ↦ k i, fun i _ ↦ α i, cosQuad1D_hasLipschitzHessian, cosQuad1D_convexOn,
    cosQuad1D_isMinOn_zero, hx0 ▸ cosQuad1D_sublevel, hM0,
    fun _ ↦ rfl, fun _ _ _ _ ↦ rfl, fun i _ _ ↦ ?_, fun i hi _ ↦ hε i hi,
    fun i hi _ ↦ hκ i hi, fun _ ↦ htraj, fun _ _ ↦ Integrable.of_finite, ?_⟩
  · have heq : (fun _ : Fin 1 ↦ gramProj (dirMatrix (y i) (z i))) =
        fun u : Fin 1 ↦ gramProj (coordDirMatrix u) := funext fun u ↦ by
      have hcu : IsUnit (coordDirMatrix u) := by
        have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
          (isUnit_transpose_mul_self (isOrthonormalCols_coordDirMatrix u))
        rw [Matrix.det_mul, Matrix.det_transpose] at hdet
        exact (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_of_mul_isUnit_left hdet)
      rw [hD_i i, gramProj_eq_one_of_isUnit isUnit_one, gramProj_eq_one_of_isUnit hcu]
    rw [heq]; exact hasRandomProjectorMean_coordDirMatrix zero_lt_one
  · intro C₃
    have hC₃_eq : C₃ = 3 / 200 := by
      dsimp only [C₃]; rw [randomConvexRateConst_def]; norm_num
    have htraj_eq : randomConvexTrajectoryConst cosQuad1D (fun i (_ : Fin 2 → Fin 1) ↦ x i)
        1 (1 / 100) 1 1 1 = C₃ := by
      rw [randomConvexTrajectoryConst_def, hC₃_eq]; norm_num
    refine ⟨htraj_eq, ?_⟩
    have hf0 : cosQuad1D 0 = 0 := by simp [cosQuad1D]
    have hinit : cosQuad1D (x 0) ≤ 52 := by
      rw [hx0, cosQuad1D_def, eZero_apply]; linarith only [Real.neg_one_le_cos (1 : ℝ)]
    have hint_eq : (∫ _ : Fin 2 → Fin 1, (cosQuad1D (x 2) - cosQuad1D 0)) = cosQuad1D (x 2) := by
      rw [hf0, sub_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [hint_eq, hf0, sub_zero, hC₃_eq]
    linarith only [hinit, hx2_val]

end Erratum2RandomConvex

end Erratum1And2CosQuad1D

section Erratum3BoundLambdas

private lemma isUnit_of_isUnit_transpose_mul_self_sq {n : ℕ} {D : Matrix (Fin n) (Fin n) ℝ}
    (hD : IsUnit (Dᵀ * D)) : IsUnit D := by
  have hdet : IsUnit (Dᵀ * D).det := (Matrix.isUnit_iff_isUnit_det _).mp hD
  rw [Matrix.det_mul, Matrix.det_transpose] at hdet
  exact (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_of_mul_isUnit_left hdet)

/-- **Erratum (`missingproofs.tex:676`, `\label{prop:bound_lambdas}`):** the claimed quadratic
bound `λ_t^(2) ≤ (L / 2) * δ + max_{i=0..t} ‖(I - P_i) ∇f(x_i) P_i‖` (and even with `∇²f(x_i)`
in place of `∇f(x_i)`) fails on `accel_nonvacuity_witness` at `L = 0`, `t = 2`, and `P_i = 1`,
where the upper bound vanishes while `0 < lam₂ 2`. -/
theorem erratum_prop_bound_lambdas :
    ∃ (x : ℕ → EuclideanSpace ℝ (Fin 2))
      (y₀ z₀ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (α₀ : EuclideanSpace ℝ (Fin 2)) (k₀ : ℕ)
      (m : ℕ → ℕ) (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin 2))
      (Y_tr Z_tr : ℕ → ℕ → Fin 2 → EuclideanSpace ℝ (Fin 2))
      (M lam₁ lam₂ : ℕ → ℝ),
      TauCeti.HasLipschitzHessian 0 witnessObj ∧
      ConvexOn ℝ Set.univ witnessObj ∧
      0 < M 0 ∧
      ReqProjectorGrad witnessObj (dirMatrix y₀ z₀) (x 0) ∧
      ReqBoundedEpsilon (dirMatrix y₀ z₀) (errorVector y₀ z₀ (x 0)) (1 / 2) ∧
      ReqBoundedCond (dirMatrix y₀ z₀) 1 ∧
      (∀ i, 1 ≤ i → i < 2 → ∀ r ≤ m i,
        ReqProjectorGrad witnessObj (dirMatrix (Y_tr i r) (Z_tr i r)) (y_tr i r) ∧
        ReqBoundedEpsilon (dirMatrix (Y_tr i r) (Z_tr i r))
          (errorVector (Y_tr i r) (Z_tr i r) (y_tr i r)) (1 / 2) ∧
        ReqBoundedCond (dirMatrix (Y_tr i r) (Z_tr i r)) 1) ∧
      IsAccelTrajectory witnessObj x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ 2 ∧
      ((0 : ℝ) / 2) * (1 / 2) +
        Finset.sup' (Finset.range (2 + 1)) ⟨0, Finset.mem_range.mpr (by norm_num)⟩
          (fun i ↦ ‖(1 - gramProj (if i = 0 then dirMatrix y₀ z₀
              else dirMatrix (Y_tr 1 (m 1)) (Z_tr 1 (m 1)))) * hessianMatrix witnessObj (x i) *
            gramProj (if i = 0 then dirMatrix y₀ z₀
              else dirMatrix (Y_tr 1 (m 1)) (Z_tr 1 (m 1)))‖) <
        lam₂ 2 := by
  obtain ⟨x, y₀, z₀, α₀, k₀, m, y_tr, Y_tr, Z_tr, M, lam₁, lam₂,
    hf, hconv, _, _, hM0, hP0, hε0, hκ0, hreq, htraj, _, _, _, _, _, hlam2, _⟩ :=
    accel_nonvacuity_witness
  have hD0_unit : IsUnit (dirMatrix y₀ z₀) := isUnit_of_isUnit_transpose_mul_self_sq hκ0.1
  have hD1_unit : IsUnit (dirMatrix (Y_tr 1 (m 1)) (Z_tr 1 (m 1))) :=
    isUnit_of_isUnit_transpose_mul_self_sq (hreq 1 le_rfl (by norm_num) (m 1) le_rfl).2.2.1
  have hsup : Finset.sup' (Finset.range (2 + 1)) ⟨0, Finset.mem_range.mpr (by norm_num)⟩
      (fun i ↦ ‖(1 - gramProj (if i = 0 then dirMatrix y₀ z₀
          else dirMatrix (Y_tr 1 (m 1)) (Z_tr 1 (m 1)))) * hessianMatrix witnessObj (x i) *
        gramProj (if i = 0 then dirMatrix y₀ z₀
          else dirMatrix (Y_tr 1 (m 1)) (Z_tr 1 (m 1)))‖) = 0 := by
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · split_ifs
      · rw [(one_sub_gramProj_mul_eq_zero_of_isUnit hD0_unit _).1, Matrix.zero_mul, norm_zero]
      · rw [(one_sub_gramProj_mul_eq_zero_of_isUnit hD1_unit _).1, Matrix.zero_mul, norm_zero]
    · exact Finset.le_sup'_of_le _ (Finset.mem_range.mpr (by norm_num : (0 : ℕ) < 2 + 1))
        (norm_nonneg _)
  refine ⟨x, y₀, z₀, α₀, k₀, m, y_tr, Y_tr, Z_tr, M, lam₁, lam₂, hf, hconv,
    by rw [hM0]; norm_num, hP0, hε0, hκ0, hreq, htraj, ?_⟩
  rw [hsup]
  linarith only [hlam2]

end Erratum3BoundLambdas

section Erratum4SubroutineThreshold

/-- **Erratum (`accelerated_algorithm_full.tex:35`, `\label{alg:subroutine_acc}`):** the printed
small-step threshold `‖D α‖ ≤ (√3 - 1) γ_M` fails even on a strictly convex positive-definite
quadratic `f(u₁, u₂) = ((u₁ + 10 u₂)^2 + u₂^2) / 2` (`Q = !![1, 10; 10, 101]`, `L = 0`, unique
global minimizer `0`) at `M = 2 ≥ 2 L` when `IsAccelLargeStep` fails (`γ_M = 11`, `‖D α‖ = 9`),
whereas the repaired `4 γ_M / (√3 - 1)` condition (`IsAccelSmallStep`) holds. -/
theorem erratum_alg_subroutine_acc_threshold :
    ∃ (f : EuclideanSpace ℝ (Fin 2) → ℝ) (y z : Fin 1 → EuclideanSpace ℝ (Fin 2))
      (x : EuclideanSpace ℝ (Fin 2)) (α : EuclideanSpace ℝ (Fin 1)),
      TauCeti.HasLipschitzHessian 0 f ∧
      ConvexOn ℝ Set.univ f ∧
      IsMinOn f Set.univ 0 ∧
      0 < (2 : ℝ) ∧ 2 * (0 : ℝ) ≤ 2 ∧
      IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z) ∧
      ReqProjectorGrad f (dirMatrix y z) x ∧
      IsMinOn (accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z)
        (errorVector y z x) 2 x) Set.univ α ∧
      ¬ IsAccelLargeStep f (dirMatrix y z) 2 x α ∧
      (Real.sqrt 3 - 1) * accelGamma (dirMatrix y z) (gradDiffMatrix f y z)
        (errorVector y z x) 2 < ‖(dirMatrix y z).toEuclideanLin α‖ ∧
      IsAccelSmallStep f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) 2 x α := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 10; 10, 101]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := quadObj 0 0 Q
  let x : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![19089, -1890]
  let y : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![WithLp.toLp 2 ![19089 + 2 / 3, -1890]]
  let z : Fin 1 → EuclideanSpace ℝ (Fin 2) := ![x]
  let α : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![-9]
  let D : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]
  let G : Matrix (Fin 2) (Fin 1) ℝ := !![1; 10]
  have hQ_symm : Q.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hf_lip : TauCeti.HasLipschitzHessian 0 f := hasLipschitzHessian_zero_quadObj 0 0 hQ_symm
  have hf_eq : ∀ u : EuclideanSpace ℝ (Fin 2),
      f u = ((u 0 + 10 * u 1) ^ 2 + (u 1) ^ 2) / 2 := fun u ↦ by
    dsimp only [f]
    rw [quadObj_def, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Q, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]; ring
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    rw [hf_eq, hf_eq, hf_eq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : a * (((u 0 + 10 * u 1) ^ 2 + (u 1) ^ 2) / 2) +
          b * (((v 0 + 10 * v 1) ^ 2 + (v 1) ^ 2) / 2) -
          (((a * u 0 + b * v 0 + 10 * (a * u 1 + b * v 1)) ^ 2 +
            (a * u 1 + b * v 1) ^ 2) / 2) =
        a * b * (((u 0 + 10 * u 1) - (v 0 + 10 * v 1)) ^ 2 + (u 1 - v 1) ^ 2) / 2 := by
      calc a * (((u 0 + 10 * u 1) ^ 2 + (u 1) ^ 2) / 2) +
            b * (((v 0 + 10 * v 1) ^ 2 + (v 1) ^ 2) / 2) -
            (((a * u 0 + b * v 0 + 10 * (a * u 1 + b * v 1)) ^ 2 +
              (a * u 1 + b * v 1) ^ 2) / 2)
          = a * (a + b) * (((u 0 + 10 * u 1) ^ 2 + (u 1) ^ 2) / 2) +
            b * (a + b) * (((v 0 + 10 * v 1) ^ 2 + (v 1) ^ 2) / 2) -
            (((a * u 0 + b * v 0 + 10 * (a * u 1 + b * v 1)) ^ 2 +
              (a * u 1 + b * v 1) ^ 2) / 2) := by rw [hab, mul_one, mul_one]
        _ = a * b * (((u 0 + 10 * u 1) - (v 0 + 10 * v 1)) ^ 2 + (u 1 - v 1) ^ 2) / 2 := by ring
    have hpos : 0 ≤ a * b * (((u 0 + 10 * u 1) - (v 0 + 10 * v 1)) ^ 2 + (u 1 - v 1) ^ 2) / 2 :=
      by positivity
    linarith only [hdiff, hpos]
  have hf_min0 : IsMinOn f Set.univ 0 := by
    intro u _; change f 0 ≤ f u
    have hf0 : f 0 = 0 := by rw [hf_eq]; simp
    rw [hf0, hf_eq]; positivity
  have hgrad : ∀ u : EuclideanSpace ℝ (Fin 2),
      gradient f u = WithLp.toLp 2 ![u 0 + 10 * u 1, 10 * u 0 + 101 * u 1] := fun u ↦ by
    rw [gradient_quadObj 0 0 hQ_symm u, zero_add]
    ext i; fin_cases i <;> simp [Q, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have hdiff_yz : y 0 - z 0 = WithLp.toLp 2 ![2 / 3, 0] := by
    ext i; fin_cases i <;> simp [y, z, x]
  have hnorm_yz : ‖y 0 - z 0‖ = 2 / 3 := by
    have hsq : ‖y 0 - z 0‖ ^ 2 = (2 / 3 : ℝ) ^ 2 := by
      rw [hdiff_yz, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hD_eq : dirMatrix y z = D := by
    ext i j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rw [dirMatrix_apply, hnorm_yz, hdiff_yz]
    fin_cases i <;> simp [D]
  have hG_eq : gradDiffMatrix f y z = G := by
    ext i j
    have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    rw [gradDiffMatrix_apply, hnorm_yz]
    fin_cases i <;> simp [G, hgrad, y, z, x]; ring
  have hDD : Dᵀ * D = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [D, Matrix.mul_apply, Fin.sum_univ_two]
  have hD_unit : IsUnit ((dirMatrix y z)ᵀ * dirMatrix y z) := by
    rw [hD_eq, hDD]; exact isUnit_one
  have hP_eq : gramProj D = !![1, 0; 0, 0] := by
    rw [gramProj_def, hDD, inv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [D, Matrix.mul_apply]
  have hReqP : ReqProjectorGrad f (dirMatrix y z) x := by
    rw [reqProjectorGrad_iff, hD_eq, hP_eq, hgrad]
    ext i; fin_cases i <;> simp [x]; norm_num
  have hε_eq : errorVector y z x = WithLp.toLp 2 ![2 / 3] := by
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    rw [errorVector_apply, hnorm_yz, show z 0 = x from rfl, sub_self, norm_zero, mul_zero,
      add_zero]
    rfl
  have hε_norm : ‖errorVector y z x‖ = 2 / 3 := by rw [hε_eq, norm_fin1_eq_abs]; norm_num
  have hD_norm : ‖D‖ = 1 := by
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      have hsq : ‖D.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_one]
        simp [D, Matrix.vecHead]
      change ‖D.toEuclideanLin v‖ ≤ 1 * ‖v‖
      simpa only [one_mul] using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    · have h1 := norm_toEuclideanLin_le D (WithLp.toLp 2 ![1])
      have hv : ‖(WithLp.toLp 2 (![1] : Fin 1 → ℝ) : EuclideanSpace ℝ (Fin 1))‖ = 1 := by
        rw [norm_fin1_eq_abs]; norm_num
      have hDv : ‖D.toEuclideanLin (WithLp.toLp 2 ![1])‖ = 1 := by
        have hsq : ‖D.toEuclideanLin (WithLp.toLp 2 ![1])‖ ^ 2 = 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [D]
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
      rw [hv, hDv, mul_one] at h1; exact h1
  have hDdag_norm : ‖pseudoInvLeft D‖ = 1 := by
    have hsq : ‖pseudoInvLeft D‖ ^ 2 = 1 ^ 2 := by
      rw [l2_opNorm_pseudoInvLeft_sq (by rw [hDD]; exact isUnit_one), hDD, inv_one,
        l2_opNorm_mat11_one]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hκ_eq : condNumber D = 1 := by rw [condNumber_def, hDdag_norm, hD_norm, mul_one]
  have hIsubPG : ‖(1 - gramProj D) * G‖ = 10 := by
    let G₀ : Matrix (Fin 2) (Fin 1) ℝ := !![0; 10]
    have hmat : (1 - gramProj D) * G = G₀ := by
      rw [hP_eq]; ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, G₀, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmat]
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
      have hsq : ‖G₀.toEuclideanLin v‖ ^ 2 ≤ (10 * ‖v‖) ^ 2 := by
        rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
          Fin.sum_univ_one]
        simp only [G₀, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        ring_nf; exact le_rfl
      change ‖G₀.toEuclideanLin v‖ ≤ 10 * ‖v‖
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
    · have h1 := norm_toEuclideanLin_le G₀ eZero
      have hGe : ‖G₀.toEuclideanLin eZero‖ = 10 := by
        have hsq : ‖G₀.toEuclideanLin eZero‖ ^ 2 = 10 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [G₀, Matrix.vecHead, eZero_apply]
        exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
      rw [hGe, norm_eZero, mul_one] at h1; exact h1
  have hγ_eq : accelGamma (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) 2 = 11 := by
    rw [hD_eq, hG_eq, accelGamma_def, hκ_eq, hD_norm, hε_norm, hIsubPG]; norm_num
  have hH_eq : accelSubroutineMatrix (dirMatrix y z) (gradDiffMatrix f y z)
      (errorVector y z x) 2 = !![12] := by
    rw [accelSubroutineMatrix_def, hγ_eq, hD_eq, hG_eq, subproblemMatrix_def, hDD]
    ext i j; fin_cases i; fin_cases j
    simp [D, G, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hmin : IsMinOn (accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z)
      (errorVector y z x) 2 x) Set.univ α := by
    intro β _
    have eval_fn : ∀ w : EuclideanSpace ℝ (Fin 1),
        accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) 2 x w =
          f x + 189 * (w 0) + 6 * (w 0) ^ 2 + (1 / 3) * |w 0| ^ 3 := fun w ↦ by
      have hDw : D.toEuclideanLin w = WithLp.toLp 2 ![w 0, 0] := by
        ext i; fin_cases i <;> simp [D, Matrix.vecHead]
      have hnDw : ‖D.toEuclideanLin w‖ = |w 0| := by
        have hsq : ‖D.toEuclideanLin w‖ ^ 2 = |w 0| ^ 2 := by
          rw [hDw, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
        exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
      have hgin : ⟪gradient f x, D.toEuclideanLin w⟫_ℝ = 189 * w 0 := by
        rw [hgrad, hDw, PiLp.inner_apply, Fin.sum_univ_two]; simp [x]; ring
      have hHin : ⟪w, (!![(12 : ℝ)] : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin w⟫_ℝ =
          12 * (w 0) ^ 2 := by
        rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [Matrix.vecHead]; ring
      rw [accelSubroutineModel_def, cubicSubspaceModel_def, hH_eq, hD_eq, hgin, hHin, hnDw]
      ring
    change accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) 2 x α ≤
      accelSubroutineModel f (dirMatrix y z) (gradDiffMatrix f y z) (errorVector y z x) 2 x β
    rw [eval_fn α, eval_fn β]
    set b : ℝ := β 0
    have hα0 : α 0 = -9 := rfl
    rw [hα0]
    have habs2 : |b| ^ 2 = b ^ 2 := sq_abs b
    have hcb : |b| ^ 3 = |b| * b ^ 2 := by rw [pow_succ', habs2]
    have hsos : (6 : ℝ) * (b + 9) ^ 2 +
        (1 / 3 : ℝ) * ((|b| - 9) ^ 2 * (|b| + 18) + 243 * (|b| + b)) =
        (f x + 189 * b + 6 * b ^ 2 + (1 / 3) * |b| ^ 3) -
          (f x + 189 * (-9) + 6 * (-9) ^ 2 + (1 / 3) * |(-9 : ℝ)| ^ 3) := by
      norm_num only; nlinarith only [habs2, hcb]
    have hnn1 : 0 ≤ (6 : ℝ) * (b + 9) ^ 2 := by positivity
    have hnn2 : 0 ≤ (|b| - 9) ^ 2 * (|b| + 18) := mul_nonneg (sq_nonneg _) (by positivity)
    have hnn3 : 0 ≤ 243 * (|b| + b) := mul_nonneg (by norm_num) (by linarith only [neg_le_abs b])
    linarith only [hsos, hnn1, hnn2, hnn3]
  have hDα : (dirMatrix y z).toEuclideanLin α = WithLp.toLp 2 ![-9, 0] := by
    rw [hD_eq]; ext i; fin_cases i <;> simp [D, α]
  have hnDα : ‖(dirMatrix y z).toEuclideanLin α‖ = 9 := by
    have hsq : ‖(dirMatrix y z).toEuclideanLin α‖ ^ 2 = 9 ^ 2 := by
      rw [hDα, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  have hxg : x + (dirMatrix y z).toEuclideanLin α = WithLp.toLp 2 ![19080, -1890] := by
    rw [hDα]; ext i; fin_cases i <;> simp [x]; norm_num
  have hgplus : gradient f (x + (dirMatrix y z).toEuclideanLin α) =
      WithLp.toLp 2 ![180, -90] := by rw [hxg, hgrad]; ext i; fin_cases i <;> norm_num
  have hgn_sq : ‖gradient f (x + (dirMatrix y z).toEuclideanLin α)‖ ^ 2 = 40500 := by
    rw [hgplus, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
  have hinn : -⟪gradient f (x + (dirMatrix y z).toEuclideanLin α),
      (dirMatrix y z).toEuclideanLin α⟫_ℝ = 1620 := by
    rw [hgplus, hDα, PiLp.inner_apply, Fin.sum_univ_two]; norm_num
  have hnot_large : ¬ IsAccelLargeStep f (dirMatrix y z) 2 x α := by
    intro hL
    have hle := hL.2
    change (2 / (3 : ℝ) ^ ((3 : ℝ) / 4)) *
        (‖gradient f (x + (dirMatrix y z).toEuclideanLin α)‖ ^ ((3 : ℝ) / 2) / Real.sqrt 2) ≤
      -⟪gradient f (x + (dirMatrix y z).toEuclideanLin α), (dirMatrix y z).toEuclideanLin α⟫_ℝ
      at hle
    rw [hinn] at hle
    have hpow4 : ((2 / (3 : ℝ) ^ ((3 : ℝ) / 4)) *
        (‖gradient f (x + (dirMatrix y z).toEuclideanLin α)‖ ^ ((3 : ℝ) / 2) / Real.sqrt 2)) ^ 4 ≤
        (1620 : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) hle 4
    have h34 : ((3 : ℝ) ^ ((3 : ℝ) / 4)) ^ (4 : ℕ) = 27 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hs4 : (Real.sqrt 2) ^ (4 : ℕ) = 4 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (by norm_num)]; norm_num
    have hg4 : (‖gradient f (x + (dirMatrix y z).toEuclideanLin α)‖ ^ ((3 : ℝ) / 2)) ^ (4 : ℕ) =
        40500 ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        show ((3 : ℝ) / 2) * (4 : ℕ) = (6 : ℕ) by norm_num, Real.rpow_natCast,
        show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hgn_sq]
    rw [mul_pow, div_pow, div_pow, h34, hg4, hs4] at hpow4
    norm_num at hpow4
  have hsqrt3_lt : (Real.sqrt 3 - 1) * 11 < 9 := by
    have h1 : Real.sqrt 3 < 20 / 11 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith only [h1]
  have hsqrt3_pos : 0 < Real.sqrt 3 - 1 := by
    have h1 : 1 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith only [h1]
  have hsmall_bd : 9 ≤ 4 * (11 : ℝ) / (Real.sqrt 3 - 1) := by
    have h1 : Real.sqrt 3 ≤ 2 := (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
    rw [le_div_iff₀ hsqrt3_pos]; linarith only [h1]
  refine ⟨f, y, z, x, α, hf_lip, hf_conv, hf_min0, by norm_num, by norm_num, hD_unit, hReqP,
    hmin, hnot_large, ?_, ?_⟩
  · rw [hγ_eq, hnDα]; exact hsqrt3_lt
  · rw [isAccelSmallStep_iff, hγ_eq, hnDα, hgn_sq, hinn]
    exact ⟨by norm_num, by norm_num, hsmall_bd⟩

end Erratum4SubroutineThreshold

section Erratum5Type1RadiusBound

/-- **Erratum (`solvingsubproblem.tex:19, 25, 47`, `\label{eq:subproblem_type_1_plain}` and
`\label{eq:subproblem_type_1_preco}`):** the un-preconditioned bound `r ≥ -λ_min(H)` fails in both
directions on a globally strongly convex objective `f u = (3 / 2) * u 0 + (u 0) ^ 2` when
`Dᵀ * D ≠ 1`:
1. When `D = 2 • 1`, `H = -4 • 1` (`λ_min(H) = -4`), `M = 1`, `∇f(0) = (3 / 2) • eZero`, the true
   global minimizer `α = -(3 / 2) • eZero` has BOTH `‖D α‖ = 3 < 4` and `‖α‖ = 3 / 2 < 4` while
   solving `(H + (M * r / 2) • (Dᵀ D)) α = -Dᵀ ∇f(0)` and making
   `precondHessian D H + (M r / 2) • 1` positive definite.
2. Conversely, taking `D₂ = 1`, `H = -4 • 1`, `M = 1`, `r₂ = 4 ≥ -λ_min(H)` does not even make
   `precondHessian D₂ H + (M * r₂ / 2) • 1` positive semidefinite. -/
theorem erratum_type1_subproblem_radius_bound :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (xStar : EuclideanSpace ℝ (Fin 1))
      (D D₂ H : Matrix (Fin 1) (Fin 1) ℝ) (α : EuclideanSpace ℝ (Fin 1)) (r r₂ : ℝ),
      let M : ℝ := 1
      let lamMinH : ℝ := -4
      TauCeti.HasLipschitzHessian 0 f ∧
      ConvexOn ℝ Set.univ f ∧
      IsMinOn f Set.univ xStar ∧
      H = lamMinH • (1 : Matrix (Fin 1) (Fin 1) ℝ) ∧
      IsUnit (Dᵀ * D) ∧
      IsMinOn (cubicSubspaceModel f D H M 0) Set.univ α ∧
      ‖D.toEuclideanLin α‖ = r ∧
      (H + (M * r / 2) • (Dᵀ * D)).toEuclideanLin α = -(Dᵀ.toEuclideanLin (gradient f 0)) ∧
      (precondHessian D H + (M * r / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef ∧
      r < -lamMinH ∧ ‖α‖ < -lamMinH ∧
      (-lamMinH ≤ r₂ ∧
        ¬ (precondHessian D₂ H + (M * r₂ / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef) := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ (3 / 2 : ℝ) * u 0 + (u 0) ^ 2
  let xStar : EuclideanSpace ℝ (Fin 1) := (-(3 / 4 : ℝ)) • eZero
  let D : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let D₂ : Matrix (Fin 1) (Fin 1) ℝ := (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let H : Matrix (Fin 1) (Fin 1) ℝ := (-4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  let α : EuclideanSpace ℝ (Fin 1) := (-(3 / 2 : ℝ)) • eZero
  have hd1 : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * t + t ^ 2) (3 / 2 + 2 * u) u :=
    fun u ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * t) (3 / 2) u := by
        simpa using (hasDerivAt_id u).const_mul (3 / 2 : ℝ)
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      exact h1.add h2
  have hd2 : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) + 2 * t) 2 u := fun u ↦ by
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) (2 * 1) u := (hasDerivAt_id u).const_mul (2 : ℝ)
    have hsum : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) + 2 * t) (0 + 2 * 1) u :=
      (hasDerivAt_const u (3 / 2 : ℝ)).add h2
    simpa using hsum
  have hf_lip : TauCeti.HasLipschitzHessian 0 f :=
    hasLipschitzHessian_of_hasDerivAt2 le_rfl hd1 hd2 (fun _ _ ↦ by simp)
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    dsimp only [f]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : a * ((3 / 2) * u 0 + (u 0) ^ 2) + b * ((3 / 2) * v 0 + (v 0) ^ 2) -
        ((3 / 2) * (a * u 0 + b * v 0) + (a * u 0 + b * v 0) ^ 2) =
        a * b * (u 0 - v 0) ^ 2 := by
      calc a * ((3 / 2) * u 0 + (u 0) ^ 2) + b * ((3 / 2) * v 0 + (v 0) ^ 2) -
            ((3 / 2) * (a * u 0 + b * v 0) + (a * u 0 + b * v 0) ^ 2)
          = a * (3 / 2) * u 0 + b * (3 / 2) * v 0 - (3 / 2) * (a * u 0 + b * v 0) +
            (a * (a + b) * (u 0) ^ 2 + b * (a + b) * (v 0) ^ 2 - (a * u 0 + b * v 0) ^ 2) := by
            rw [hab]; ring
        _ = a * b * (u 0 - v 0) ^ 2 := by ring
    have hpos : 0 ≤ a * b * (u 0 - v 0) ^ 2 := by positivity
    linarith only [hdiff, hpos]
  have hf_min : IsMinOn f Set.univ xStar := by
    intro u _; change f xStar ≤ f u
    dsimp only [f, xStar]; simp only [PiLp.smul_apply, smul_eq_mul, eZero_apply, mul_one]
    nlinarith only [sq_nonneg (u 0 + 3 / 4)]
  have hgrad0 : gradient f 0 = (3 / 2 : ℝ) • eZero := by
    simpa using gradient_comp_coordZero hd1 0
  have hDD : Dᵀ * D = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [D]; norm_num
  have hDD_unit : IsUnit (Dᵀ * D) := by
    rw [hDD]; refine (Matrix.isUnit_iff_isUnit_det _).mpr ?_; simp
  have hpre : precondHessian D H = (-1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [precondHessian_def, show D = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) from rfl,
      gramSqrt_fin1_smul (by norm_num)]
    have hinv : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ = (1 / 2 : ℝ) • 1 := by
      refine Matrix.inv_eq_left_inv ?_; ext i j; fin_cases i; fin_cases j; norm_num
    rw [hinv]; ext i j; fin_cases i; fin_cases j; simp [H]; norm_num
  have hpre2 : precondHessian D₂ H = (-4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hD2_id : D₂ = (1 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp [D₂]
    rw [precondHessian_def, hD2_id, gramSqrt_fin1_smul zero_le_one, one_smul, inv_one,
      Matrix.one_mul, Matrix.mul_one]
  have hmin : IsMinOn (cubicSubspaceModel f D H 1 0) Set.univ α := by
    intro β _
    have eval_fn : ∀ w : EuclideanSpace ℝ (Fin 1),
        cubicSubspaceModel f D H 1 0 w = 3 * w 0 - 2 * (w 0) ^ 2 + (4 / 3) * |w 0| ^ 3 :=
      fun w ↦ by
        have hDw : D.toEuclideanLin w = (2 * w 0) • eZero := by
          ext i; fin_cases i; simp [D, eZero_apply]
        have hnDw : ‖D.toEuclideanLin w‖ = 2 * |w 0| := by
          rw [hDw, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num), norm_eZero,
            mul_one]
        have hf0 : f 0 = 0 := by simp [f]
        have hgin : ⟪gradient f 0, D.toEuclideanLin w⟫_ℝ = 3 * w 0 := by
          rw [hgrad0, hDw, real_inner_smul_left, real_inner_smul_right,
            real_inner_self_eq_norm_sq, norm_eZero]; ring
        have hHin : ⟪w, H.toEuclideanLin w⟫_ℝ = -4 * (w 0) ^ 2 := by
          rw [PiLp.inner_apply, Fin.sum_univ_one]; simp [H]; ring
        rw [cubicSubspaceModel_def, hf0, hgin, hHin, hnDw]; ring
    change cubicSubspaceModel f D H 1 0 α ≤ cubicSubspaceModel f D H 1 0 β
    rw [eval_fn α, eval_fn β]
    have hα0 : α 0 = -(3 / 2) := by simp [α, eZero_apply]
    rw [hα0]
    set b : ℝ := β 0
    have hval : 3 * (-(3 / 2 : ℝ)) - 2 * (-(3 / 2 : ℝ)) ^ 2 + (4 / 3) * |-(3 / 2 : ℝ)| ^ 3 =
        -(9 / 2) := by norm_num
    rw [hval]
    rcases le_total b 0 with hb | hb
    · have habs : |b| = -b := abs_of_nonpos hb
      have hsos : (3 * b - 2 * b ^ 2 + (4 / 3) * |b| ^ 3) - (-(9 / 2)) =
          (2 * b + 3) ^ 2 * (-b / 3 + 1 / 2) := by rw [habs]; ring
      have hnn : 0 ≤ (2 * b + 3) ^ 2 * (-b / 3 + 1 / 2) :=
        mul_nonneg (sq_nonneg _) (by linarith only [hb])
      linarith only [hsos, hnn]
    · have habs : |b| = b := abs_of_nonneg hb
      have hsos : (3 * b - 2 * b ^ 2 + (4 / 3) * |b| ^ 3) - (-(9 / 2)) =
          (4 / 3) * b * (b - 3 / 4) ^ 2 + (9 / 4) * b + 9 / 2 := by rw [habs]; ring
      have hnn : 0 ≤ (4 / 3 : ℝ) * b * (b - 3 / 4) ^ 2 + (9 / 4) * b + 9 / 2 := by positivity
      linarith only [hsos, hnn]
  have hnDα : ‖D.toEuclideanLin α‖ = 3 := by
    have hDw : D.toEuclideanLin α = (-3 : ℝ) • eZero := by
      ext i; fin_cases i; simp [D, α, eZero_apply]; norm_num
    rw [hDw, norm_smul, norm_eZero, mul_one]; norm_num
  have hfo : (H + (1 * (3 : ℝ) / 2) • (Dᵀ * D)).toEuclideanLin α =
      -(Dᵀ.toEuclideanLin (gradient f 0)) := by
    rw [hDD, hgrad0]
    ext i; fin_cases i; simp [H, α, D, eZero_apply]; norm_num
  have hpd : (precondHessian D H + (1 * (3 : ℝ) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := by
    rw [hpre, ← add_smul]
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; simp
    · have hv0 : v 0 ≠ 0 := fun h ↦ hv (by ext i; fin_cases i; exact h)
      have hsq : 0 < (v 0) ^ 2 := sq_pos_of_ne_zero hv0
      have hid : dotProduct (star v)
          (((-1 + 1 * (3 : ℝ) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ v) =
          (1 / 2 : ℝ) * (v 0) ^ 2 := by simp [dotProduct, Matrix.mulVec]; ring
      rw [hid]; positivity
  have hnot_psd : ¬ (precondHessian D₂ H +
      (1 * (4 : ℝ) / 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
    intro hpsd
    have h0 := hpsd.diag_nonneg (i := 0)
    rw [hpre2, ← add_smul] at h0
    norm_num at h0
  have hnα : ‖α‖ = 3 / 2 := by rw [norm_fin1_eq_abs]; simp [α, eZero_apply]; norm_num
  exact ⟨f, xStar, D, D₂, H, α, 3, 4, hf_lip, hf_conv, hf_min, rfl, hDD_unit, hmin, hnDα, hfo,
    hpd, by norm_num, by rw [hnα]; norm_num, by norm_num, hnot_psd⟩

end Erratum5Type1RadiusBound

section Erratum7AccelLambdaWeights

private lemma erratum7_subproblemMatrix_one_smul (c : ℝ) :
    subproblemMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 (c • 1) = (1 + c / 2) • 1 := by
  rw [subproblemMatrix_def, Matrix.transpose_one, Matrix.mul_one,
    ← two_smul ℝ (1 : Matrix (Fin 1) (Fin 1) ℝ), ← add_smul, smul_smul]
  congr 1; ring

private lemma erratum7_norm_of_fo {z s : EuclideanSpace ℝ (Fin 1)} {c M : ℝ}
    (hz : z ≠ 0) (hc : 0 < c) (hM : 0 < M)
    (hfo : z + (1 + c + (M / 2) * ‖s‖) • s = 0) :
    (1 + c) * ‖s‖ + (M / 2) * ‖s‖ ^ 2 = ‖z‖ ∧
      ‖z + s‖ = ‖z‖ - ‖s‖ ∧ 0 < ‖z + s‖ ∧
      ∃ r : ℝ, 0 < r ∧ z + s = r • z := by
  have hc_pos : 0 < 1 + c + (M / 2) * ‖s‖ := by positivity
  have hz_eq : z = -((1 + c + (M / 2) * ‖s‖) • s) := eq_neg_of_add_eq_zero_left hfo
  have hs_ne : s ≠ 0 := by
    intro hs0; rw [hs0, smul_zero, neg_zero] at hz_eq; exact hz hz_eq
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
  have hnorm_eq : ‖z‖ = (1 + c + (M / 2) * ‖s‖) * ‖s‖ := by
    rw [hz_eq, norm_neg, norm_smul, Real.norm_of_nonneg hc_pos.le]
  have hquad : (1 + c) * ‖s‖ + (M / 2) * ‖s‖ ^ 2 = ‖z‖ := by
    calc (1 + c) * ‖s‖ + (M / 2) * ‖s‖ ^ 2
        = (1 + c + (M / 2) * ‖s‖) * ‖s‖ := by ring
      _ = ‖z‖ := hnorm_eq.symm
  have hzs_eq : z + s = (-(c + (M / 2) * ‖s‖)) • s := by rw [hz_eq]; module
  have hzs_nonpos : -(c + (M / 2) * ‖s‖) ≤ 0 := by
    have : 0 ≤ (M / 2) * ‖s‖ := by positivity
    linarith only [hc, this]
  have hzs_norm : ‖z + s‖ = (c + (M / 2) * ‖s‖) * ‖s‖ := by
    rw [hzs_eq, norm_smul, Real.norm_of_nonpos hzs_nonpos]; ring
  have hdiff_eq : ‖z + s‖ = ‖z‖ - ‖s‖ := by linarith only [hquad, hzs_norm]
  have hzs_pos : 0 < ‖z + s‖ := by rw [hzs_norm]; positivity
  have hsub_eq : z + s = (1 - 1 / (1 + c + (M / 2) * ‖s‖)) • z := by
    have hs_z : s = (-(1 / (1 + c + (M / 2) * ‖s‖))) • z := by
      rw [hz_eq, smul_neg, smul_smul, neg_mul, one_div, inv_mul_cancel₀ hc_pos.ne',
        neg_one_smul, neg_neg]
    conv_lhs => rw [hs_z]
    module
  have hr_pos : 0 < 1 - 1 / (1 + c + (M / 2) * ‖s‖) := by
    rw [sub_pos, div_lt_one hc_pos]
    have : 0 ≤ (M / 2) * ‖s‖ := by positivity
    linarith only [hc, this]
  exact ⟨hquad, hdiff_eq, hzs_pos, _, hr_pos, hsub_eq⟩

/-- **Erratum (`accelerated_algorithm_full.tex:74, 76`, `missingproofs.tex:693`, `ms.tex:445`):**
under the literal `(b_{t+1}, B_t)` lambda-initialization weights printed in
`\label{alg:accelerated_algo}` (even with the repaired `M 0` step-0 initialization at line `51`),
a large-step failure at `t = 1` sets `λ_2^(2) ≥ (4 / √3) · 216 · M_2 ≥ 432 / √3`, simultaneously
refuting `12 √3 max(M₀, 4 L)` (`bound_lambdas_paper` at `t = 2`),
`5 (b_{t+1}^3 / B_t^2) max(M₀, 4 L)` (`missingproofs.tex:693` at `t = 3`), and the
`9 max(M₀, 2 L) (3 R / (t + 3))^3` cubic term in `ms.tex:445` (`t = 2`) along an infinite
`IsAccelTrajectoryLiteral` on `EuclideanSpace ℝ (Fin 1)` with `f u = u₀^2 / 2`
(`L = 0`, `x₀ = 100 e₀`, `R = 100`, `M₀ = 1`, `δ = 1`, `κ = 1`). -/
theorem erratum_alg_accelerated_lambda_weights :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ) (xStar : EuclideanSpace ℝ (Fin 1))
      (R δ κ : ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 1))
      (y₀ z₀ : Fin 1 → EuclideanSpace ℝ (Fin 1)) (α₀ : EuclideanSpace ℝ (Fin 1)) (k₀ : ℕ)
      (m : ℕ → ℕ) (y_tr : ℕ → ℕ → EuclideanSpace ℝ (Fin 1))
      (Y_tr Z_tr : ℕ → ℕ → Fin 1 → EuclideanSpace ℝ (Fin 1))
      (M lam₁ lam₂ : ℕ → ℝ),
      TauCeti.HasLipschitzHessian 0 f ∧
      ConvexOn ℝ Set.univ f ∧
      IsMinOn f Set.univ xStar ∧
      HasBoundedSublevel f (x 0) xStar R ∧
      0 < M 0 ∧ 0 ≤ δ ∧ 0 ≤ κ ∧
      ReqProjectorGrad f (dirMatrix y₀ z₀) (x 0) ∧
      ReqBoundedEpsilon (dirMatrix y₀ z₀) (errorVector y₀ z₀ (x 0)) δ ∧
      ReqBoundedCond (dirMatrix y₀ z₀) κ ∧
      (∀ i, 1 ≤ i → ∀ r ≤ m i,
        ReqProjectorGrad f (dirMatrix (Y_tr i r) (Z_tr i r)) (y_tr i r) ∧
        ReqBoundedEpsilon (dirMatrix (Y_tr i r) (Z_tr i r))
          (errorVector (Y_tr i r) (Z_tr i r) (y_tr i r)) δ ∧
        ReqBoundedCond (dirMatrix (Y_tr i r) (Z_tr i r)) κ) ∧
      (∀ T : ℕ,
        IsAccelTrajectoryLiteral f x y₀ z₀ α₀ k₀ m y_tr Y_tr Z_tr M lam₁ lam₂ T) ∧
      12 * Real.sqrt 3 * max (M 0) (4 * (0 : ℝ)) < lam₂ 2 ∧
      5 * (accelStepWeight (3 + 1) ^ 3 / accelCumWeight 3 ^ 2) *
        max (M 0) (4 * (0 : ℝ)) < lam₂ 3 ∧
      9 * max (M 0) (2 * (0 : ℝ)) * ((3 * R) / ((2 : ℝ) + 3)) ^ 3 <
        (lam₂ 2 / (6 * accelCumWeight 2)) * R ^ 3 := by
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun u ↦ (u 0) ^ 2 / 2
  let x₀ : EuclideanSpace ℝ (Fin 1) := (100 : ℝ) • eZero
  let dirPair : EuclideanSpace ℝ (Fin 1) →
      (Fin 1 → EuclideanSpace ℝ (Fin 1)) × (Fin 1 → EuclideanSpace ℝ (Fin 1)) :=
    fun y ↦ (fun _ ↦ y + eZero, fun _ ↦ y)
  have hd1 : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := fun u ↦ by
    simpa using (hasDerivAt_pow 2 u).div_const 2
  have hd2 : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ t) 1 u := fun u ↦ hasDerivAt_id u
  have hf_lip : TauCeti.HasLipschitzHessian 0 f :=
    hasLipschitzHessian_of_hasDerivAt2 le_rfl hd1 hd2 (fun _ _ ↦ by simp)
  have hf_conv : ConvexOn ℝ Set.univ f := by
    refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
    dsimp only [f]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hdiff : a * ((u 0) ^ 2 / 2) + b * ((v 0) ^ 2 / 2) - (a * u 0 + b * v 0) ^ 2 / 2 =
        a * b * (u 0 - v 0) ^ 2 / 2 := by
      calc a * ((u 0) ^ 2 / 2) + b * ((v 0) ^ 2 / 2) - (a * u 0 + b * v 0) ^ 2 / 2
          = (a * (a + b) * (u 0) ^ 2 + b * (a + b) * (v 0) ^ 2 -
              (a * u 0 + b * v 0) ^ 2) / 2 := by rw [hab]; ring
        _ = a * b * (u 0 - v 0) ^ 2 / 2 := by ring
    have hnn : 0 ≤ a * b * (u 0 - v 0) ^ 2 / 2 := by positivity
    linarith only [hdiff, hnn]
  have hf_min0 : IsMinOn f Set.univ 0 := fun u _ ↦ by
    simpa [f] using div_nonneg (sq_nonneg (u 0)) zero_le_two
  have hgrad : ∀ u : EuclideanSpace ℝ (Fin 1), gradient f u = u := fun u ↦ by
    dsimp only [f]; rw [gradient_comp_coordZero hd1 u]; exact (vec_eq_apply_smul_eZero u).symm
  have hx0_norm : ‖x₀‖ = 100 := by
    dsimp only [x₀]; rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_eZero, mul_one]
  have hsub : HasBoundedSublevel f x₀ 0 100 := by
    refine ⟨by norm_num, fun u hu ↦ ?_⟩
    rw [sub_zero, norm_fin1_eq_abs]
    dsimp only [f, x₀] at hu
    simp only [PiLp.smul_apply, smul_eq_mul, eZero_apply, mul_one] at hu
    have hsq : |u 0| ^ 2 ≤ (100 : ℝ) ^ 2 := by rw [sq_abs]; linarith only [hu]
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp hsq
  have hD_eq : ∀ y, dirMatrix (dirPair y).1 (dirPair y).2 = 1 := fun y ↦ by
    ext k i; fin_cases k; fin_cases i
    simp [dirPair, dirMatrix_apply, add_sub_cancel_left, norm_eZero, eZero_apply]
  have hG_eq : ∀ y, gradDiffMatrix f (dirPair y).1 (dirPair y).2 = 1 := fun y ↦ by
    ext k i; fin_cases k; fin_cases i
    simp [dirPair, gradDiffMatrix_apply, hgrad, add_sub_cancel_left, norm_eZero, eZero_apply]
  have hε_eq : ∀ y, errorVector (dirPair y).1 (dirPair y).2 y = WithLp.toLp 2 fun _ ↦ 1 :=
    fun y ↦ by ext i; simp [dirPair, errorVector_apply, add_sub_cancel_left, norm_eZero]
  have hε_norm : ∀ y, ‖errorVector (dirPair y).1 (dirPair y).2 y‖ = 1 := fun y ↦ by
    have hsq : ‖errorVector (dirPair y).1 (dirPair y).2 y‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, hε_eq y]; norm_num
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
  have hP1 : gramProj (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by rw [gramProj_def]; simp
  have hκ1 : condNumber (1 : Matrix (Fin 1) (Fin 1) ℝ) = 1 := by
    rw [condNumber_def, pseudoInvLeft_def]; simp
  have hP_req : ∀ y, ReqProjectorGrad f (dirMatrix (dirPair y).1 (dirPair y).2) y := fun y ↦ by
    rw [reqProjectorGrad_iff, hD_eq y, hP1, toEuclideanLin_one_apply]
  have hε_req : ∀ y, ReqBoundedEpsilon (dirMatrix (dirPair y).1 (dirPair y).2)
      (errorVector (dirPair y).1 (dirPair y).2 y) 1 := fun y ↦ by
    rw [reqBoundedEpsilon_iff, hD_eq y, l2_opNorm_mat11_one, hε_norm y, mul_one]
    exact ⟨zero_le_one, le_rfl⟩
  have hκ_req : ∀ y, ReqBoundedCond (dirMatrix (dirPair y).1 (dirPair y).2) 1 := fun y ↦ by
    rw [reqBoundedCond_iff, hD_eq y, hκ1]; exact ⟨by simp, le_rfl⟩
  obtain ⟨x, α₀, k₀, m, y_tr, Y_tr, Z_tr, M, lam₁, lam₂, hx0, hM0, hdir, htraj⟩ :=
    exists_isAccelTrajectoryLiteral hf_lip hf_conv (by norm_num : 0 < 1) dirPair
      hP_req hε_req hκ_req x₀ (M₀ := 1) (by norm_num)
  have hM0_pos : 0 < M 0 := by rw [hM0]; norm_num
  have htraj3 := htraj 3
  have hk0 : k₀ = 1 := by
    by_contra hne
    have hk2 : 2 ≤ k₀ := by have := htraj3.1.1; omega
    have hlt := type1BacktrackStep_lt_two_mul_of_two_le hf_lip (hκ_req x₀).1 hM0_pos hk2 htraj3.1
    have hM1_pos : 0 < M 1 := htraj3.pos_M hM0_pos 1 (by omega)
    linarith only [hlt, hM1_pos]
  have hM1 : M 1 = 1 := by rw [htraj3.1.2.1, hk0, Nat.sub_self, pow_zero, one_mul, hM0]
  have hx1_step : 87 < ‖x 1‖ ∧ ‖x 1‖ < 88 ∧ ∃ s₁ : ℝ, 0 < s₁ ∧ x 1 = s₁ • x 0 := by
    have hfo := type1Model_first_order htraj3.1.2.2.1.2.1
    have hmat : type1Matrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
        (errorVector (dirPair (x 0)).1 (dirPair (x 0)).2 (x 0)) 1 = (1 + 1 / 2 : ℝ) • 1 := by
      change subproblemMatrix 1 1 _ = _
      rw [l2_opNorm_mat11_one, hε_norm (x 0), one_mul, mul_one]
      exact erratum7_subproblemMatrix_one_smul 1
    rw [hx0, hD_eq, hG_eq, hM1, ← hx0, hmat, Matrix.transpose_one, Matrix.mul_one, hgrad,
      toEuclideanLin_one_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
      add_assoc, ← add_smul] at hfo
    have hx0_ne : x 0 ≠ 0 := norm_ne_zero_iff.mp (by rw [hx0, hx0_norm]; norm_num)
    obtain ⟨hquad0, hdiff0, _, s₁, hs1_pos, hs1_eq⟩ :=
      erratum7_norm_of_fo hx0_ne (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one hfo
    have hx1_eq : x 1 = x 0 + α₀ := by
      have h1 := htraj3.1.2.2.1.1
      rwa [hx0, hD_eq, toEuclideanLin_one_apply, ← hx0] at h1
    rw [hx0, hx0_norm] at hquad0 hdiff0
    have hα_lo : 12 < ‖α₀‖ := by
      by_contra hle; have hle' := not_lt.mp hle
      have hpow2 : ‖α₀‖ ^ 2 ≤ 144 :=
        (pow_le_pow_left₀ (norm_nonneg _) hle' 2).trans_eq (by norm_num)
      linarith only [hquad0, hle', hpow2]
    have hα_hi : ‖α₀‖ < 13 := by
      by_contra hge; have hge' := not_lt.mp hge
      have hpow2 : 169 ≤ ‖α₀‖ ^ 2 :=
        (by norm_num : (169 : ℝ) = 13 ^ 2) ▸ pow_le_pow_left₀ (by norm_num) hge' 2
      linarith only [hquad0, hge', hpow2]
    rw [← hx0, ← hx1_eq] at hdiff0
    rw [← hx1_eq] at hs1_eq
    exact ⟨by linarith only [hdiff0, hα_hi], by linarith only [hdiff0, hα_lo], s₁, hs1_pos, hs1_eq⟩
  obtain ⟨hx1_lo, hx1_hi, s₁, hs1_pos, hx1_smul⟩ := hx1_step
  obtain ⟨v_tr, L1, L2, k_tr, flag_tr, M_tr, α_tr, x_tr, hL1_0, hL2_0, htr, hfail, hacc, _, _,
    hl2o, _⟩ := htraj3.2.2.2 1 le_rfl (by norm_num : 1 < 3)
  have hγ1 : ∀ y M_v, accelGamma (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
      (errorVector (dirPair y).1 (dirPair y).2 y) M_v = 3 / 2 := fun y M_v ↦ by
    rw [accelGamma_def, hP1, hκ1, l2_opNorm_mat11_one, hε_norm y, sub_self, zero_mul, norm_zero,
      mul_zero, zero_div, add_zero]
    ring
  have htr0_props : 1 / 2 ≤ M_tr 0 ∧ 0 < ‖x_tr 0‖ ∧ 12 < ‖α_tr 0‖ := by
    obtain ⟨hv_eq, _, hy_eq, hsub0⟩ := htr 0 (Nat.zero_le _)
    obtain ⟨hY0, hZ0⟩ := hdir 1 le_rfl 0 (Nat.zero_le _)
    rw [hY0, hZ0] at hsub0
    have hv_x0 : v_tr 0 = x 0 := by
      rw [hv_eq, accelLinVec_one, accelMinimizer_of_ell_eq_zero]
    have hβ1 : accelMixBeta 1 = 3 / 4 := by rw [accelMixBeta_def]; norm_num
    have hy_smul : y_tr 1 0 = (s₁ / 4 + 3 / 4) • x 0 := by
      rw [hy_eq, hβ1, hv_x0, hx1_smul]; module
    have hx1_norm : ‖x 1‖ = s₁ * 100 := by
      rw [hx1_smul, norm_smul, Real.norm_of_nonneg hs1_pos.le, hx0, hx0_norm]
    have hy_norm : ‖y_tr 1 0‖ = (1 / 4 : ℝ) * ‖x 1‖ + (3 / 4 : ℝ) * 100 := by
      rw [hy_smul, norm_smul, Real.norm_of_nonneg (by linarith only [hs1_pos]), hx0, hx0_norm,
        hx1_norm]
      ring
    have hy_lo : 96.75 < ‖y_tr 1 0‖ := by linarith only [hy_norm, hx1_lo]
    have hy_ne : y_tr 1 0 ≠ 0 := norm_ne_zero_iff.mp (by linarith only [hy_lo])
    have hMr_lo : 1 / 2 ≤ M_tr 0 := by
      rw [hsub0.1, hM1]
      have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k_tr 0 := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      linarith only [hpow]
    have hMr_lt : M_tr 0 < 1 := by
      have hsb := accelSubroutineStep_bound hf_lip (by norm_num : 0 < 1) (hκ_req _).1 (hP_req _)
        (by rw [hM1]; norm_num) hsub0
      have : max (2 * (M 1 / 2)) (4 * (0 : ℝ)) = 1 := by rw [hM1]; norm_num
      exact this ▸ hsb
    have hMr_pos : 0 < M_tr 0 := by linarith only [hMr_lo]
    have hsub_fo := accelSubroutineModel_first_order hsub0.2.2.1
    have hmat : accelSubroutineMatrix (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
        (errorVector (dirPair (y_tr 1 0)).1 (dirPair (y_tr 1 0)).2 (y_tr 1 0)) (M_tr 0) =
        (1 + M_tr 0 * (3 / 2) / 2) • 1 := by
      rw [accelSubroutineMatrix_def, hγ1, Matrix.transpose_one, Matrix.mul_one]
      exact erratum7_subproblemMatrix_one_smul _
    rw [hD_eq, hG_eq, hmat, Matrix.transpose_one, Matrix.mul_one, hgrad,
      toEuclideanLin_one_apply, map_smul, LinearMap.smul_apply, toEuclideanLin_one_apply,
      add_assoc, ← add_smul] at hsub_fo
    obtain ⟨hquad_r, _, hxr_pos, _⟩ := erratum7_norm_of_fo hy_ne
      (by positivity : 0 < M_tr 0 * (3 / 2) / 2) hMr_pos hsub_fo
    have hxr_eq : x_tr 0 = y_tr 1 0 + α_tr 0 := by
      have h1 := hsub0.2.1
      rwa [hD_eq, toEuclideanLin_one_apply] at h1
    have hα_lo : 12 < ‖α_tr 0‖ := by
      by_contra hle; have hle' := not_lt.mp hle
      have hpow2 : ‖α_tr 0‖ ^ 2 ≤ 144 :=
        (pow_le_pow_left₀ (norm_nonneg _) hle' 2).trans_eq (by norm_num)
      have h1 : (1 + M_tr 0 * (3 / 2) / 2) * ‖α_tr 0‖ ≤ (7 / 4 : ℝ) * 12 :=
        mul_le_mul (by linarith only [hMr_lt]) hle' (norm_nonneg _) (by norm_num)
      have h2 : (M_tr 0 / 2) * ‖α_tr 0‖ ^ 2 ≤ (1 / 2 : ℝ) * 144 :=
        mul_le_mul (by linarith only [hMr_lt]) hpow2 (sq_nonneg _) (by norm_num)
      linarith only [hquad_r, h1, h2, hy_lo]
    exact ⟨hMr_lo, hxr_eq ▸ hxr_pos, hα_lo⟩
  have hm1_pos : 1 ≤ m 1 := by
    by_contra hm0
    have hm_zero : m 1 = 0 := by omega
    have hacc0 : ∀ w, accelCumWeight 2 * f (x_tr 0) ≤
        accelPhiTrial f x 1 (x_tr 0) (L1 0) (L2 0) w := hm_zero ▸ hacc
    have hL10 : L1 0 = 0 := by rw [hL1_0, htraj3.2.1]
    have hL20 : L2 0 = 0 := by rw [hL2_0, htraj3.2.2.1]
    have hx_ne0 : x_tr 0 ≠ 0 := norm_ne_zero_iff.mp htr0_props.2.1.ne'
    have hgrad_ne0 : gradient f (x_tr 0) ≠ 0 := by rw [hgrad]; exact hx_ne0
    let g1 := accelStepWeight 1 • gradient f (x_tr 0)
    let w : EuclideanSpace ℝ (Fin 1) :=
      -(((accelLinConst f x 1 + accelStepWeight 1 *
          (f (x_tr 0) - ⟪gradient f (x_tr 0), x_tr 0⟫_ℝ) -
          accelCumWeight 2 * f (x_tr 0) + 1) / ‖g1‖ ^ 2) • g1)
    have hw := hacc0 w
    have hg1_ne : g1 ≠ 0 := smul_ne_zero (accelStepWeight_pos 1).ne' hgrad_ne0
    have hn2 : ‖g1‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hg1_ne)).ne'
    rw [accelPhiTrial_def, accelObj_apply, hL10, hL20, accelLinVec_one, zero_add] at hw
    simp only [zero_div, zero_mul, add_zero] at hw
    have hin : ⟪g1, w⟫_ℝ =
        -(accelLinConst f x 1 + accelStepWeight 1 *
          (f (x_tr 0) - ⟪gradient f (x_tr 0), x_tr 0⟫_ℝ) -
          accelCumWeight 2 * f (x_tr 0) + 1) := by
      dsimp only [w]
      rw [inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hn2]
    linarith only [hw, hin]
  have hflag0 : flag_tr 0 = .largeStep := by
    by_contra hne
    have hfl : flag_tr 0 = .smallStep := by
      cases h : flag_tr 0 with
      | smallStep => rfl
      | largeStep => exact absurd h hne
    obtain ⟨_, _, _, hsub0⟩ := htr 0 (Nat.zero_le _)
    have hsmall : IsAccelSmallStep f (dirMatrix (Y_tr 1 0) (Z_tr 1 0))
        (gradDiffMatrix f (Y_tr 1 0) (Z_tr 1 0))
        (errorVector (Y_tr 1 0) (Z_tr 1 0) (y_tr 1 0)) (M_tr 0) (y_tr 1 0) (α_tr 0) := by
      have ha := hsub0.2.2.2.1; change (flag_tr 0).Accepts _ _ _ _ _ _ _ at ha
      rwa [hfl, AccelExitFlag.accepts_smallStep] at ha
    obtain ⟨hY0, hZ0⟩ := hdir 1 le_rfl 0 (Nat.zero_le _)
    have hstep_bd := ((isAccelSmallStep_iff).mp hsmall).2.2
    rw [hY0, hZ0, hD_eq, hG_eq, toEuclideanLin_one_apply, hγ1] at hstep_bd
    have hsq3_ge : 17 / 10 ≤ Real.sqrt 3 := (sq_le_sq₀ (by norm_num) (by positivity)).mp (by
      rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hsqrt_gt : 0 < Real.sqrt 3 - 1 := by linarith only [hsq3_ge]
    have hup : 4 * (3 / 2 : ℝ) / (Real.sqrt 3 - 1) ≤ 9 := by
      rw [div_le_iff₀ hsqrt_gt]; linarith only [hsq3_ge]
    linarith only [hstep_bd, hup, htr0_props.2.2]
  have hsq3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h3sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hsq3_lt2 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hL2_1_lo : 432 / Real.sqrt 3 ≤ L2 1 := by
    have hm0 := (hfail 0 hm1_pos).2
    rw [hflag0] at hm0
    have hL20 : L2 0 = 0 := by rw [hL2_0, htraj3.2.2.1]
    rw [hm0.2, ite_eq_left hL20, accelLam2WeightLiteral_def]
    have hwt : (4 / Real.sqrt 3) * (accelStepWeight 2 ^ 3 / accelCumWeight 1 ^ 2) =
        864 / Real.sqrt 3 := by
      rw [accelStepWeight_def, accelCumWeight_def]; push_cast; ring
    rw [hwt]
    have hmul := mul_le_mul_of_nonneg_left htr0_props.1
      (by positivity : (0 : ℝ) ≤ 864 / Real.sqrt 3)
    have hhalf : (864 / Real.sqrt 3) * (1 / 2 : ℝ) = 432 / Real.sqrt 3 := by ring
    exact hhalf ▸ hmul
  have hL2_1_pos : 0 < L2 1 := lt_of_lt_of_le (by positivity) hL2_1_lo
  have hlam2_2_lo : 432 / Real.sqrt 3 ≤ lam₂ 2 := by
    have hmono_r : ∀ r ≤ m 1, 1 ≤ r → L2 1 ≤ L2 r := fun r hr hr1 ↦ by
      induction r, hr1 using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk1 ih =>
        have hk_lt : k < m 1 := hr
        have hlk := ih hk_lt.le
        have hmk := (hfail k hk_lt).2
        refine hlk.trans ?_
        cases hfl : flag_tr k <;> simp only [hfl] at hmk
        · rw [hmk.2]; split_ifs with h0
          · linarith only [hL2_1_pos, hlk, h0]
          · linarith only [hL2_1_pos, hlk]
        · rw [hmk.1]
    change 432 / Real.sqrt 3 ≤ lam₂ (1 + 1)
    rw [hl2o]
    exact hL2_1_lo.trans (hmono_r (m 1) le_rfl hm1_pos)
  have hlam2_3_lo : 432 / Real.sqrt 3 ≤ lam₂ 3 :=
    hlam2_2_lo.trans ((IsAccelTrajectoryLiteral.mono_lam hM0_pos htraj3) 2 (by norm_num)
      (by norm_num)).2
  have hreq_all : ∀ i, 1 ≤ i → ∀ r ≤ m i,
      ReqProjectorGrad f (dirMatrix (Y_tr i r) (Z_tr i r)) (y_tr i r) ∧
      ReqBoundedEpsilon (dirMatrix (Y_tr i r) (Z_tr i r))
        (errorVector (Y_tr i r) (Z_tr i r) (y_tr i r)) 1 ∧
      ReqBoundedCond (dirMatrix (Y_tr i r) (Z_tr i r)) 1 := fun i hi r hr ↦ by
    obtain ⟨hY, hZ⟩ := hdir i hi r hr
    rw [hY, hZ]
    exact ⟨hP_req _, hε_req _, hκ_req _⟩
  refine ⟨f, 0, 100, 1, 1, x, (dirPair x₀).1, (dirPair x₀).2, α₀, k₀, m, y_tr, Y_tr, Z_tr,
    M, lam₁, lam₂, hf_lip, hf_conv, hf_min0, hx0 ▸ hsub, hM0_pos, zero_le_one, zero_le_one,
    hx0 ▸ hP_req x₀, hx0 ▸ hε_req x₀, hκ_req x₀, hreq_all, htraj, ?_, ?_, ?_⟩
  · have hlt : 12 * Real.sqrt 3 < 432 / Real.sqrt 3 :=
      (lt_div_iff₀ hsq3_pos).mpr (by nlinarith only [h3sq])
    have hmax : max (M 0) (4 * (0 : ℝ)) = 1 := by rw [hM0]; norm_num
    rw [hmax, mul_one]; exact lt_of_lt_of_le hlt hlam2_2_lo
  · have hlt : (216 : ℝ) < 432 / Real.sqrt 3 :=
      (by norm_num : (216 : ℝ) = 432 / 2) ▸ div_lt_div_of_pos_left (by norm_num) hsq3_pos hsq3_lt2
    have hval : 5 * (accelStepWeight (3 + 1) ^ 3 / accelCumWeight 3 ^ 2) *
        max (M 0) (4 * (0 : ℝ)) = 168.75 := by
      rw [accelStepWeight_def, accelCumWeight_def, hM0]; norm_num
    rw [hval]; linarith only [hlt, hlam2_3_lo]
  · have hlt : (18 / 2 : ℝ) < 432 / Real.sqrt 3 / (6 * accelCumWeight 2) := by
      have hB2 : accelCumWeight 2 = 4 := by rw [accelCumWeight_def]; norm_num
      rw [hB2, div_div]
      calc (18 / 2 : ℝ) < 18 / Real.sqrt 3 := div_lt_div_of_pos_left (by norm_num) hsq3_pos hsq3_lt2
        _ = 432 / (Real.sqrt 3 * (6 * 4)) := by ring
    have hlhs : 9 * max (M 0) (2 * (0 : ℝ)) * ((3 * (100 : ℝ)) / ((2 : ℝ) + 3)) ^ 3 = 1944000 := by
      rw [hM0]; norm_num
    have hdiv : 432 / Real.sqrt 3 / (6 * accelCumWeight 2) ≤ lam₂ 2 / (6 * accelCumWeight 2) :=
      div_le_div_of_nonneg_right hlam2_2_lo (by have := accelCumWeight_nonneg 2; positivity)
    rw [hlhs]; nlinarith only [hlt, hdiv]

end Erratum7AccelLambdaWeights

end Papers.arxiv_2305_19179
