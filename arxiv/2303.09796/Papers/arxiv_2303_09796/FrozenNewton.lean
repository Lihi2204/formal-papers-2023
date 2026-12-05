module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher, William Rundell,
   "Nonlinearity parameter imaging in the frequency domain", arXiv:2303.09796,
   https://arxiv.org/abs/2303.09796. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09796.LinearizedUniqueness
public import Papers.arxiv_2303_09796.HarmonicPenalty
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Regularized Frozen Newton Convergence and Nullspace Triviality

This module formalizes Section 3 (Part 3) of Kaltenbacher & Rundell (`arXiv:2303.09796`,
`BB16.tex` lines 415–496, Eq. (20) `frozenNewtonHilbert`,
Eq. (28) `nstar`, and Theorem 3.2 `thm:convfrozenNewton`):

1. **Variational Characterization, Existence & Uniqueness of Frozen Newton Steps (Eq. (20))**:
   `frozenNewton_normalEq_iff_isMin`, `frozenNewton_minimizer_unique`, and
   `frozenNewton_minimizer_exists` on real Hilbert spaces for `α > 0`.
2. **Range-Invariance Residual Identity & Energy Bound**:
   `frozenNewton_rangeInvariance_residual` and `frozenNewton_step_energy_bound`.
3. **Trivial Nullspace Intersection (`ker(F'(x₀)) ∩ ker(P) = {0}`, line 422)**:
   `allAtOnceForwardDeriv_ker_inter_penalty_ker_eq_zero`, combining Theorem 3.1
   (`linearizedForward_injective_at_zero`) with `infHarmonicPenalty_eq_zero_iff`.
4. **Convergence of the Regularized Frozen Newton Method (Theorem 3.2 `thm:convfrozenNewton`)**:
   `frozenNewton_oneStep_error_bound`, `frozenNewton_convergence_noiseless`, and
   `frozenNewton_convergence_noisy`, proved under standard Lean axioms.
5. **Errata Counterexamples**:
   `counterexample_literal_nstar_zero` (for the typo `n_*(δ) → 0` in Eq. (28), line 490) and
   `counterexample_unamended_eqn16_index` (for the summation index typo `p̂_m - p̂_{0,m}` in
   Eq. (16), line 370).
-/

open Filter Topology Metric
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_2303_09796

public section

/-! ### 1. Hilbert-Space Existence, Uniqueness & Normal Equation (Eq. (20)) -/

section FrozenNewtonStep

variable {X Y Z : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

omit [CompleteSpace X] in
private lemma frozenNewtonObjective_expand
    (A : X →L[ℝ] Y) (Fx_n h_delta : Y) (x₀ x_n : X) (P : X →L[ℝ] Z) (α : ℝ) (x v : X) :
    frozenNewtonObjective A Fx_n h_delta x₀ x_n P α (x + v) -
      frozenNewtonObjective A Fx_n h_delta x₀ x_n P α x =
    2 * (⟪A (x - x_n) + Fx_n - h_delta, A v⟫_ℝ + α * ⟪x - x₀, v⟫_ℝ + ⟪P x, P v⟫_ℝ) +
      (‖A v‖ ^ 2 + α * ‖v‖ ^ 2 + ‖P v‖ ^ 2) := by
  simp only [frozenNewtonObjective_apply]
  have h1 : A ((x + v) - x_n) + Fx_n - h_delta = (A (x - x_n) + Fx_n - h_delta) + A v := by
    have hsub : (x + v) - x_n = (x - x_n) + v := by abel
    rw [hsub, map_add]; abel
  have h2 : (x + v) - x₀ = (x - x₀) + v := by abel
  have h3 : P (x + v) = P x + P v := map_add P x v
  rw [h1, h2, h3, norm_add_sq_real, norm_add_sq_real, norm_add_sq_real]
  ring

omit [CompleteSpace X] in
/-- **Euler–Lagrange Normal Equation for Eq. (20)**: for `α > 0`, `x^*` globally minimizes
`frozenNewtonObjective A Fx_n h_delta x₀ x_n P α` over `X` if and only if
`⟪A (x^* - x_n) + Fx_n - h_delta, A v⟫ + α ⟪x^* - x₀, v⟫ + ⟪P x^*, P v⟫ = 0` for all `v : X`. -/
theorem frozenNewton_normalEq_iff_isMin
    (A : X →L[ℝ] Y) (Fx_n h_delta : Y) (x₀ x_n : X) (P : X →L[ℝ] Z) {α : ℝ} (hα : 0 < α)
    (x_star : X) :
    (∀ x : X, frozenNewtonObjective A Fx_n h_delta x₀ x_n P α x_star ≤
      frozenNewtonObjective A Fx_n h_delta x₀ x_n P α x) ↔
    (∀ v : X,
      ⟪A (x_star - x_n) + Fx_n - h_delta, A v⟫_ℝ + α * ⟪x_star - x₀, v⟫_ℝ + ⟪P x_star, P v⟫_ℝ =
        0) := by
  constructor
  · intro hmin v
    set L : ℝ :=
      ⟪A (x_star - x_n) + Fx_n - h_delta, A v⟫_ℝ + α * ⟪x_star - x₀, v⟫_ℝ + ⟪P x_star, P v⟫_ℝ
    set Q_v : ℝ := ‖A v‖ ^ 2 + α * ‖v‖ ^ 2 + ‖P v‖ ^ 2
    have hquad : ∀ t : ℝ, 0 ≤ 2 * t * L + t ^ 2 * Q_v := by
      intro t
      have hle := hmin (x_star + t • v)
      have hexp := frozenNewtonObjective_expand A Fx_n h_delta x₀ x_n P α x_star (t • v)
      simp only [map_smul, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
        sq_abs] at hexp
      dsimp only [L, Q_v]
      linarith
    by_contra hL
    have hQ_pos : 0 < Q_v := by
      have hv0 : v ≠ 0 := by
        intro hv
        subst hv
        simp [L] at hL
      have hnv : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv0)
      have : 0 < α * ‖v‖ ^ 2 := mul_pos hα hnv
      dsimp only [Q_v]
      linarith [sq_nonneg ‖A v‖, sq_nonneg ‖P v‖]
    have hbad := hquad (-L / Q_v)
    have hcalc : 2 * (-L / Q_v) * L + (-L / Q_v) ^ 2 * Q_v = -(L ^ 2 / Q_v) := by
      field_simp [hQ_pos.ne']
      ring
    rw [hcalc] at hbad
    have hpos : 0 < L ^ 2 / Q_v := div_pos (sq_pos_of_ne_zero hL) hQ_pos
    linarith
  · intro heq x
    have hexp := frozenNewtonObjective_expand A Fx_n h_delta x₀ x_n P α x_star (x - x_star)
    have hadd : x_star + (x - x_star) = x := add_sub_cancel x_star x
    rw [hadd, heq (x - x_star), mul_zero, zero_add] at hexp
    have hQ : 0 ≤ ‖A (x - x_star)‖ ^ 2 + α * ‖x - x_star‖ ^ 2 + ‖P (x - x_star)‖ ^ 2 := by
      positivity
    linarith

omit [CompleteSpace X] in
/-- **Strong Convexity & Uniqueness of the Regularized Frozen Newton Minimizer (Eq. (20))**:
for `α > 0`, any global minimizer `x^*` satisfies
`α ‖x - x^*‖² ≤ J_n(x) - J_n(x^*)` and is therefore unique. -/
theorem frozenNewton_strong_convexity
    (A : X →L[ℝ] Y) (Fx_n h_delta : Y) (x₀ x_n : X) (P : X →L[ℝ] Z) {α : ℝ} (hα : 0 < α)
    {x_star : X}
    (hmin : ∀ x : X, frozenNewtonObjective A Fx_n h_delta x₀ x_n P α x_star ≤
      frozenNewtonObjective A Fx_n h_delta x₀ x_n P α x) (x : X) :
    α * ‖x - x_star‖ ^ 2 ≤
      frozenNewtonObjective A Fx_n h_delta x₀ x_n P α x -
        frozenNewtonObjective A Fx_n h_delta x₀ x_n P α x_star := by
  have heq := (frozenNewton_normalEq_iff_isMin A Fx_n h_delta x₀ x_n P hα x_star).mp hmin
  have hexp := frozenNewtonObjective_expand A Fx_n h_delta x₀ x_n P α x_star (x - x_star)
  rw [add_sub_cancel, heq (x - x_star), mul_zero, zero_add] at hexp
  linarith [sq_nonneg ‖A (x - x_star)‖, sq_nonneg ‖P (x - x_star)‖]

omit [CompleteSpace X] in
theorem frozenNewton_minimizer_unique
    (A : X →L[ℝ] Y) (Fx_n h_delta : Y) (x₀ x_n : X) (P : X →L[ℝ] Z) {α : ℝ} (hα : 0 < α)
    {x₁ x₂ : X}
    (h₁ : ∀ x : X, frozenNewtonObjective A Fx_n h_delta x₀ x_n P α x₁ ≤
      frozenNewtonObjective A Fx_n h_delta x₀ x_n P α x)
    (h₂ : ∀ x : X, frozenNewtonObjective A Fx_n h_delta x₀ x_n P α x₂ ≤
      frozenNewtonObjective A Fx_n h_delta x₀ x_n P α x) :
    x₁ = x₂ := by
  have hsc := frozenNewton_strong_convexity A Fx_n h_delta x₀ x_n P hα h₁ x₂
  have hle := h₂ x₁
  have hsq : α * ‖x₂ - x₁‖ ^ 2 ≤ 0 := by linarith
  have hnonpos : ‖x₂ - x₁‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right hsq hα
  have hnorm0 : ‖x₂ - x₁‖ = 0 := sq_eq_zero_iff.mp (le_antisymm hnonpos (sq_nonneg _))
  exact (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm

/-- **Existence of the Regularized Frozen Newton Minimizer (Eq. (20))**:
on real Hilbert spaces `X, Y, Z` with `α > 0`, `frozenNewtonObjective` attains its global minimum
at a unique `x_{n+1}^δ ∈ X`. -/
theorem frozenNewton_minimizer_exists [CompleteSpace Y] [CompleteSpace Z]
    (A : X →L[ℝ] Y) (Fx_n h_delta : Y) (x₀ x_n : X) (P : X →L[ℝ] Z) {α : ℝ} (hα : 0 < α) :
    ∃! x_star : X, ∀ x : X,
      frozenNewtonObjective A Fx_n h_delta x₀ x_n P α x_star ≤
        frozenNewtonObjective A Fx_n h_delta x₀ x_n P α x := by
  let H := WithLp 2 (Y × WithLp 2 (X × Z))
  let Φ : X →ₗ[ℝ] H :=
    { toFun := fun x ↦ WithLp.toLp 2 (A x, WithLp.toLp 2 (Real.sqrt α • x, P x))
      map_add' := fun x y ↦ by
        rw [← WithLp.toLp_add, Prod.mk_add_mk, ← WithLp.toLp_add, Prod.mk_add_mk,
          map_add, smul_add, map_add]
      map_smul' := fun r x ↦ by
        simp only [RingHom.id_apply]
        rw [← WithLp.toLp_smul, Prod.smul_mk, ← WithLp.toLp_smul, Prod.smul_mk,
          map_smul, smul_comm r, map_smul] }
  have hΦ_norm : ∀ x : X, ‖Φ x‖ ^ 2 = ‖A x‖ ^ 2 + α * ‖x‖ ^ 2 + ‖P x‖ ^ 2 := by
    intro x
    rw [← real_inner_self_eq_norm_sq, WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg α),
      mul_pow, Real.sq_sqrt hα.le]
    ring
  have hΦ_closed : IsClosed (Set.range Φ) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hy
    choose x hx using hu
    have hbound : ∀ n m : ℕ, ‖x n - x m‖ ≤ (Real.sqrt α)⁻¹ * ‖u n - u m‖ := by
      intro n m
      have hsq := hΦ_norm (x n - x m)
      rw [map_sub, hx n, hx m] at hsq
      have hle : (Real.sqrt α * ‖x n - x m‖) ^ 2 ≤ ‖u n - u m‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hα.le]
        linarith [sq_nonneg ‖A (x n - x m)‖, sq_nonneg ‖P (x n - x m)‖]
      have h1 : Real.sqrt α * ‖x n - x m‖ ≤ ‖u n - u m‖ := by
        nlinarith [norm_nonneg (x n - x m), norm_nonneg (u n - u m), Real.sqrt_nonneg α]
      rw [inv_mul_eq_div, le_div_iff₀' (Real.sqrt_pos.mpr hα)]
      exact h1
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (Real.sqrt α * ε)
        (mul_pos (Real.sqrt_pos.mpr hα) hε)
      refine ⟨N, fun n hn m hm ↦ ?_⟩
      have hdist := hN n hn m hm
      rw [dist_eq_norm] at hdist ⊢
      calc
        ‖x n - x m‖ ≤ (Real.sqrt α)⁻¹ * ‖u n - u m‖ := hbound n m
        _ < (Real.sqrt α)⁻¹ * (Real.sqrt α * ε) :=
          mul_lt_mul_of_pos_left hdist (inv_pos.mpr (Real.sqrt_pos.mpr hα))
        _ = ε := inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hα).ne' ε
    obtain ⟨x_lim, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hΦ_cont : Continuous Φ := by
      have h_inner : Continuous (fun x : X ↦ WithLp.toLp 2 (Real.sqrt α • x, P x)) :=
        ((WithLp.prodContinuousLinearEquiv (p := 2) (𝕜 := ℝ)
          (α := X) (β := Z)).symm.continuous).comp
          ((continuous_const.smul continuous_id).prodMk P.continuous)
      exact ((WithLp.prodContinuousLinearEquiv (p := 2) (𝕜 := ℝ)
        (α := Y) (β := WithLp 2 (X × Z))).symm.continuous).comp (A.continuous.prodMk h_inner)
    have htend : Tendsto u atTop (𝓝 (Φ x_lim)) := by
      have : u = fun n ↦ Φ (x n) := funext fun n ↦ (hx n).symm
      rw [this]
      exact hΦ_cont.continuousAt.tendsto.comp hx_lim
    exact ⟨x_lim, tendsto_nhds_unique htend hy⟩
  let K : Submodule ℝ H := LinearMap.range Φ
  have : CompleteSpace K := hΦ_closed.completeSpace_coe
  let b : H := WithLp.toLp 2 (A x_n - Fx_n + h_delta, WithLp.toLp 2 (Real.sqrt α • x₀, 0))
  obtain ⟨y_proj, hy_mem, hy_orth⟩ :=
    K.exists_norm_eq_iInf_of_complete_subspace hΦ_closed.isComplete b
  obtain ⟨x_star, hx_star⟩ := hy_mem
  have hmin_star : ∀ x : X,
      frozenNewtonObjective A Fx_n h_delta x₀ x_n P α x_star ≤
        frozenNewtonObjective A Fx_n h_delta x₀ x_n P α x := by
    rw [frozenNewton_normalEq_iff_isMin A Fx_n h_delta x₀ x_n P hα]
    intro v
    have horth :=
      (K.norm_eq_iInf_iff_inner_eq_zero ⟨x_star, hx_star⟩).mp hy_orth (Φ v) ⟨v, rfl⟩
    rw [← hx_star] at horth
    have hdiff : b - Φ x_star =
        WithLp.toLp 2
          (-(A (x_star - x_n) + Fx_n - h_delta),
            WithLp.toLp 2 (-(Real.sqrt α • (x_star - x₀)), -P x_star)) := by
      dsimp only [b, Φ, LinearMap.coe_mk, AddHom.coe_mk]
      rw [← WithLp.toLp_sub, Prod.mk_sub_mk, ← WithLp.toLp_sub, Prod.mk_sub_mk, zero_sub]
      congr 2
      · rw [map_sub]; abel
      · congr 1
        rw [smul_sub]; abel
    rw [hdiff, WithLp.prod_inner_apply, WithLp.prod_inner_apply] at horth
    simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, inner_neg_left,
      real_inner_smul_left, real_inner_smul_right] at horth
    have hsq : Real.sqrt α * (Real.sqrt α * ⟪x_star - x₀, v⟫_ℝ) = α * ⟪x_star - x₀, v⟫_ℝ := by
      rw [← mul_assoc, Real.mul_self_sqrt hα.le]
    linarith
  exact ⟨x_star, hmin_star, fun x' hx' ↦
    frozenNewton_minimizer_unique A Fx_n h_delta x₀ x_n P hα hx' hmin_star⟩

end FrozenNewtonStep

/-! ### 2. Range-Invariance Residual Identity and Energy Bound -/

section RangeInvarianceEstimates

variable {X Y Z : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- **Exact Range-Invariance Residual Identity**:
when `F(x†) = h` and `F(x) - F(x₀) = F'(x₀) r(x)`, the linearized residual at `x_n^δ` rewrites as
`F'(x₀)(x - x_n^δ) + F(x_n^δ) - h^δ = F'(x₀)((x - x†) + e(x_n^δ) - e(x†)) + (h - h^δ)`
where `e(x) = r(x) - (x - x₀)`. -/
theorem frozenNewton_rangeInvariance_residual
    (F : X → Y) (DF₀ : X →L[ℝ] Y) (r : X → X)
    (x₀ x_dag x_n x : X) (h_exact h_noisy : Y)
    (hsol : F x_dag = h_exact)
    (hri_n : F x_n - F x₀ = DF₀ (r x_n))
    (hri_dag : F x_dag - F x₀ = DF₀ (r x_dag)) :
    DF₀ (x - x_n) + F x_n - h_noisy =
      DF₀ ((x - x_dag) + (r x_n - (x_n - x₀)) - (r x_dag - (x_dag - x₀))) +
        (h_exact - h_noisy) := by
  have hF_diff : F x_n - h_exact = DF₀ (r x_n - r x_dag) := by
    rw [← hsol, map_sub, ← hri_n, ← hri_dag]
    abel
  have hvec :
      (x - x_n) + (r x_n - r x_dag) =
      (x - x_dag) + (r x_n - (x_n - x₀)) - (r x_dag - (x_dag - x₀)) := by
    abel
  calc
    DF₀ (x - x_n) + F x_n - h_noisy
        = DF₀ (x - x_n) + (F x_n - h_exact) + (h_exact - h_noisy) := by abel
    _ = DF₀ (x - x_n) + DF₀ (r x_n - r x_dag) + (h_exact - h_noisy) := by
        rw [hF_diff]
    _ = DF₀ ((x - x_n) + (r x_n - r x_dag)) + (h_exact - h_noisy) := by
        rw [← map_add]
    _ = DF₀ ((x - x_dag) + (r x_n - (x_n - x₀)) -
          (r x_dag - (x_dag - x₀))) + (h_exact - h_noisy) := by
        rw [hvec]

/-- **Variational Energy Inequality for Eq. (20)**:
if `x_{n+1}^δ` minimizes `frozenNewtonObjective` over `U` and `x† ∈ U` solves `F(x†) = h` and
`P x† = 0`, with `‖h - h^δ‖ ≤ δ` and incremental closeness-to-identity
`‖(r(x_n^δ) - (x_n^δ - x₀)) - (r(x†) - (x† - x₀))‖ ≤ c ‖x_n^δ - x†‖`, then
`‖DF₀(x_{n+1}^δ - x_n^δ) + F(x_n^δ) - h^δ‖² + α_n ‖x_{n+1}^δ - x₀‖² + ‖P x_{n+1}^δ‖² ≤`
`(‖DF₀‖ c ‖x_n^δ - x†‖ + δ)² + α_n ‖x† - x₀‖²`. -/
theorem frozenNewton_step_energy_bound
    (F : X → Y) (DF₀ : X →L[ℝ] Y) (r : X → X) (P : X →L[ℝ] Z)
    {U : Set X} {x₀ x_dag x_n x_next : X} {h h_delta : Y} {c α δ : ℝ}
    (hα : 0 ≤ α)
    (hsol_F : F x_dag = h) (hsol_P : P x_dag = 0)
    (hnoise : ‖h - h_delta‖ ≤ δ)
    (hri_n : F x_n - F x₀ = DF₀ (r x_n))
    (hri_dag : F x_dag - F x₀ = DF₀ (r x_dag))
    (hrid_lip : ‖(r x_n - (x_n - x₀)) - (r x_dag - (x_dag - x₀))‖ ≤ c * ‖x_n - x_dag‖)
    (hdag_U : x_dag ∈ U)
    (hmin : ∀ x ∈ U,
      frozenNewtonObjective DF₀ (F x_n) h_delta x₀ x_n P α x_next ≤
        frozenNewtonObjective DF₀ (F x_n) h_delta x₀ x_n P α x) :
    ‖DF₀ (x_next - x_n) + F x_n - h_delta‖ ^ 2 + α * ‖x_next - x₀‖ ^ 2 + ‖P x_next‖ ^ 2 ≤
      (‖DF₀‖ * c * ‖x_n - x_dag‖ + δ) ^ 2 + α * ‖x_dag - x₀‖ ^ 2 := by
  have hle := hmin x_dag hdag_U
  simp only [frozenNewtonObjective_apply, hsol_P, norm_zero, sq, mul_zero, add_zero] at hle
  have hres := frozenNewton_rangeInvariance_residual F DF₀ r x₀ x_dag x_n x_dag h h_delta
    hsol_F hri_n hri_dag
  rw [sub_self, zero_add] at hres
  have hnorm_res :
      ‖DF₀ (x_dag - x_n) + F x_n - h_delta‖ ≤ ‖DF₀‖ * c * ‖x_n - x_dag‖ + δ := by
    rw [hres]
    calc
      ‖DF₀ ((r x_n - (x_n - x₀)) - (r x_dag - (x_dag - x₀))) + (h - h_delta)‖ ≤
          ‖DF₀ ((r x_n - (x_n - x₀)) - (r x_dag - (x_dag - x₀)))‖ + ‖h - h_delta‖ :=
        norm_add_le _ _
      _ ≤ ‖DF₀‖ * ‖(r x_n - (x_n - x₀)) - (r x_dag - (x_dag - x₀))‖ + δ :=
        add_le_add (DF₀.le_opNorm _) hnoise
      _ ≤ ‖DF₀‖ * (c * ‖x_n - x_dag‖) + δ := by gcongr
      _ = ‖DF₀‖ * c * ‖x_n - x_dag‖ + δ := by ring
  have hsq :
      ‖DF₀ (x_dag - x_n) + F x_n - h_delta‖ * ‖DF₀ (x_dag - x_n) + F x_n - h_delta‖ ≤
        (‖DF₀‖ * c * ‖x_n - x_dag‖ + δ) ^ 2 := by
    rw [← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_res 2
  have hα_nn : 0 ≤ α * (‖x_next - x₀‖ * ‖x_next - x₀‖) :=
    mul_nonneg hα (mul_self_nonneg _)
  calc
    ‖DF₀ (x_next - x_n) + F x_n - h_delta‖ ^ 2 + α * ‖x_next - x₀‖ ^ 2 + ‖P x_next‖ ^ 2 =
        ‖DF₀ (x_next - x_n) + F x_n - h_delta‖ * ‖DF₀ (x_next - x_n) + F x_n - h_delta‖ +
          α * (‖x_next - x₀‖ * ‖x_next - x₀‖) + ‖P x_next‖ * ‖P x_next‖ := by
      simp only [sq]
    _ ≤ ‖DF₀ (x_dag - x_n) + F x_n - h_delta‖ * ‖DF₀ (x_dag - x_n) + F x_n - h_delta‖ +
          α * (‖x_dag - x₀‖ * ‖x_dag - x₀‖) := hle
    _ ≤ (‖DF₀‖ * c * ‖x_n - x_dag‖ + δ) ^ 2 + α * ‖x_dag - x₀‖ ^ 2 := by
      simp only [sq] at hsq ⊢
      linarith

end RangeInvarianceEstimates

/-! ### 3. Trivial Nullspace Intersection `ker(F'(x₀)) ∩ ker(P) = {0}` (Line 422) -/

section NullspaceTriviality

/-- **Trivial Intersection of Nullspaces (`BB16.tex`, line 422)**:
under the simultaneous-diagonalization, non-resonance, root-disjointness, and boundary-trace
linear independence hypotheses of Theorem 3.1 (`thm:linearizeduniqueness`), any direction
`(dη⃗, dp̂) ∈ ℓ²_w(ℕ; Q) × ℓ²(ℕ; V)` satisfying both `F'(0, p̂₀)(dη⃗, dp̂) = 0` and
`P dη⃗ = 0` must vanish identically: `(dη⃗, dp̂) = 0`. -/
theorem allAtOnceForwardDeriv_ker_inter_penalty_ker_eq_zero
    {Ω V Y : Type*} [MeasurableSpace Ω] {ν : MeasureTheory.Measure Ω}
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (ops : WeakHelmholtzOperators V (MeasureTheory.Lp ℂ 2 ν) Y)
    (params : WesterveltParams)
    (setup : MultiharmonicCouplingSetup (MeasureTheory.Lp ℂ 2 ν) V (MeasureTheory.Lp ℂ 2 ν))
    (φ : V) (ψ : ℕ → ℂ)
    (h_sep_trunc : ∀ l m : ℕ,
      setup.mulV (ψ l • φ) (ψ (m - 1 - l) • φ) = (ψ l * ψ (m - 1 - l)) • setup.mulV φ φ)
    (h_sep_full : ∀ r m : ℕ,
      setup.mulV (setup.conjV (ψ r • φ)) (ψ (r + m + 1) • φ) =
        (star (ψ r) * ψ (r + m + 1)) • setup.mulV φ φ)
    (h_summ_psi : ∀ m : ℕ, Summable (fun r : ℕ ↦ star (ψ r) * ψ (r + m + 1)))
    (h_fm_ne : ∀ m : ℕ, tildeBScalar .full ψ m ≠ 0)
    (h_mult_phi : ∃ φ_fn : Ω → ℂ, (∀ᵐ x ∂ν, φ_fn x ≠ 0) ∧
      ∀ u : MeasureTheory.Lp ℂ 2 ν,
        (setup.multOp (setup.mulV φ φ) u : Ω → ℂ) =ᵐ[ν] fun x ↦ φ_fn x * u x)
    {K : ℕ → Type*} [∀ j : ℕ, Fintype (K j)]
    (b : HilbertBasis (Σ j : ℕ, K j) ℂ (MeasureTheory.Lp ℂ 2 ν))
    (toH : V →L[ℂ] MeasureTheory.Lp ℂ 2 ν)
    (φ_eig : (Σ j : ℕ, K j) → V)
    (hb_eig : ∀ jk : Σ j : ℕ, K j, toH (φ_eig jk) = b jk)
    (μ lam ρ : ℕ → ℝ)
    (h_eigA : ∀ j : ℕ, ∀ k : K j, ops.opA (φ_eig ⟨j, k⟩) = (lam j : ℂ) • b ⟨j, k⟩)
    (h_eigD : ∀ j : ℕ, ∀ k : K j, ops.opD (φ_eig ⟨j, k⟩) = (ρ j : ℂ) • b ⟨j, k⟩)
    (h_eigM : ∀ j : ℕ, ∀ k : K j, ops.opM (φ_eig ⟨j, k⟩) = (μ j : ℂ) • b ⟨j, k⟩)
    (h_symmA : ∀ u v : V, inner ℂ (toH u) (ops.opA v) = inner ℂ (ops.opA u) (toH v))
    (h_symmD : ∀ u v : V, inner ℂ (toH u) (ops.opD v) = inner ℂ (ops.opD u) (toH v))
    (h_symmM : ∀ u v : V, inner ℂ (toH u) (ops.opM v) = inner ℂ (ops.opM u) (toH v))
    (hμ_ne : ∀ j : ℕ, μ j ≠ 0)
    (hnonres : ∀ j m : ℕ,
      charQuadPoly params.ω params.c (μ j) (lam j) (ρ j) (((m + 1 : ℂ))⁻¹) ≠ 0)
    (hsumm_spec : Summable (fun j : ℕ ↦ ‖(ρ j : ℂ) / (μ j : ℂ)‖ + ‖(lam j : ℂ) / (μ j : ℂ)‖))
    (hdisj : ∀ k : ℕ, ∃ t_k : ℂ,
      charQuadPoly params.ω params.c (μ k) (lam k) (ρ k) t_k = 0 ∧
        ∀ l : ℕ, l ≠ k → charQuadPoly params.ω params.c (μ l) (lam l) (ρ l) t_k ≠ 0)
    (h_obs_indep : ∀ m : ℕ, ops.obs m = ops.obs 0)
    (h_trace_indep : ∀ j : ℕ, ∀ coeff : K j → ℂ,
      (∑ k : K j, coeff k • ops.obs 0 (φ_eig ⟨j, k⟩)) = 0 → ∀ k : K j, coeff k = 0)
    (h_diag_inj : ∀ m : ℕ, Function.Injective (ops.diagOp params m))
    (dη : WeightedHarmonicSeq (MeasureTheory.Lp ℂ 2 ν))
    (dp : lp (fun _ : ℕ ↦ V) 2)
    (h_expand : ∀ m : ℕ,
      HasSum (fun jk : Σ j : ℕ, K j ↦ b.repr (toH (dp m)) jk • φ_eig jk) (dp m))
    (h_summ_hankel : ∀ dη₀ : MeasureTheory.Lp ℂ 2 ν, ∀ ℓ : StrongDual ℂ Y,
      Summable (fun j : ℕ ↦
        ‖ℓ (∑ k : K j,
          b.repr (setup.multOp (setup.mulV φ φ) dη₀) ⟨j, k⟩ • ops.obs 0 (φ_eig ⟨j, k⟩)) /
          (μ j : ℂ)‖))
    (hker_F : allAtOnceForwardDeriv ops params setup .full
      (fun _ ↦ 0) (fun m ↦ ψ m • φ) (fun m ↦ (dη m).val) (fun m ↦ dp m) = (0, 0))
    (hker_P : infHarmonicPenalty (fun m ↦ (dη m).val) = 0) :
    dη = 0 ∧ dp = 0 := by
  obtain ⟨dη₀, hdη_const⟩ := (infHarmonicPenalty_eq_zero_iff (fun m ↦ (dη m).val)).mp hker_P
  obtain ⟨hdη₀_zero, hdp_zero⟩ := linearizedForward_injective_at_zero ops params setup
    φ ψ h_sep_trunc h_sep_full h_summ_psi h_fm_ne h_mult_phi b toH φ_eig hb_eig
    μ lam ρ h_eigA h_eigD h_eigM h_symmA h_symmD h_symmM hμ_ne hnonres hsumm_spec hdisj
    h_obs_indep h_trace_indep h_diag_inj h_expand (h_summ_hankel dη₀) hdη_const hker_F
  refine ⟨?_, ?_⟩
  · apply lp.ext
    funext m
    exact WeightedHarmonicTerm.ext ((hdη_const m).trans hdη₀_zero)
  · apply lp.ext
    funext m
    exact hdp_zero m

end NullspaceTriviality

/-! ### 4. Convergence of Regularized Frozen Newton Method (Theorem 3.2) -/

section FrozenNewtonConvergence

variable {X Y Z : Type*}
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]

/-- **One-Step Error Contraction under Range Invariance and Stability**:
when `F(x†) = h`, `P x† = 0`, `‖h - h^δ‖ ≤ δ`, `F` satisfies differential range invariance
at `x₀` with incremental closeness constant `c ≥ 0`, and `(DF₀, P)` satisfies the stability
bound `‖z‖ ≤ C_stab (‖DF₀ z‖ + ‖P z‖)`, any minimizer `x_{n+1}^δ` over `U ∋ x†` satisfies
`‖x_{n+1}^δ - x†‖ ≤ (3 C_stab ‖DF₀‖ c) ‖x_n^δ - x†‖ + (2 C_stab √α) ‖x† - x₀‖ + 3 C_stab δ`. -/
theorem frozenNewton_oneStep_error_bound
    (F : X → Y) (DF₀ : X →L[ℝ] Y) (r : X → X) (P : X →L[ℝ] Z)
    {U : Set X} {x₀ x_dag x_n x_next : X} {h h_delta : Y} {c α δ C_stab : ℝ}
    (hα : 0 < α) (hC : 0 ≤ C_stab)
    (hsol_F : F x_dag = h) (hsol_P : P x_dag = 0)
    (hnoise : ‖h - h_delta‖ ≤ δ)
    (hri_n : F x_n - F x₀ = DF₀ (r x_n))
    (hri_dag : F x_dag - F x₀ = DF₀ (r x_dag))
    (hrid_lip : ‖(r x_n - (x_n - x₀)) - (r x_dag - (x_dag - x₀))‖ ≤ c * ‖x_n - x_dag‖)
    (hstab : ∀ z : X, ‖z‖ ≤ C_stab * (‖DF₀ z‖ + ‖P z‖))
    (hdag_U : x_dag ∈ U)
    (hmin : ∀ x ∈ U,
      frozenNewtonObjective DF₀ (F x_n) h_delta x₀ x_n P α x_next ≤
        frozenNewtonObjective DF₀ (F x_n) h_delta x₀ x_n P α x) :
    ‖x_next - x_dag‖ ≤
      (3 * C_stab * ‖DF₀‖ * c) * ‖x_n - x_dag‖ +
        (2 * C_stab * Real.sqrt α) * ‖x_dag - x₀‖ +
        (3 * C_stab) * δ := by
  have henergy := frozenNewton_step_energy_bound F DF₀ r P hα.le hsol_F hsol_P hnoise
    hri_n hri_dag hrid_lip hdag_U hmin
  set B : ℝ := ‖DF₀‖ * c * ‖x_n - x_dag‖ + δ
  have hB_nn : 0 ≤ B := by
    have h1 : 0 ≤ ‖DF₀‖ * c * ‖x_n - x_dag‖ := by
      have hlip_nn : 0 ≤ c * ‖x_n - x_dag‖ := (norm_nonneg _).trans hrid_lip
      rw [mul_assoc]
      exact mul_nonneg (norm_nonneg _) hlip_nn
    have h2 : 0 ≤ δ := (norm_nonneg _).trans hnoise
    dsimp only [B]
    linarith
  have hRHS_nn : 0 ≤ B + Real.sqrt α * ‖x_dag - x₀‖ := by positivity
  have hB_sq :
      B ^ 2 + α * ‖x_dag - x₀‖ ^ 2 ≤ (B + Real.sqrt α * ‖x_dag - x₀‖) ^ 2 := by
    have hsq : (Real.sqrt α * ‖x_dag - x₀‖) ^ 2 = α * ‖x_dag - x₀‖ ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hα.le]
    nlinarith [mul_nonneg hB_nn (mul_nonneg (Real.sqrt_nonneg α) (norm_nonneg (x_dag - x₀)))]
  have hα_x0_nn : 0 ≤ α * ‖x_next - x₀‖ ^ 2 := mul_nonneg hα.le (sq_nonneg _)
  have hlin_norm :
      ‖DF₀ (x_next - x_n) + F x_n - h_delta‖ ≤ B + Real.sqrt α * ‖x_dag - x₀‖ := by
    have h1 : ‖DF₀ (x_next - x_n) + F x_n - h_delta‖ ^ 2 ≤
        (B + Real.sqrt α * ‖x_dag - x₀‖) ^ 2 := by
      linarith [sq_nonneg ‖P x_next‖]
    nlinarith [norm_nonneg (DF₀ (x_next - x_n) + F x_n - h_delta)]
  have hP_norm : ‖P x_next‖ ≤ B + Real.sqrt α * ‖x_dag - x₀‖ := by
    have h1 : ‖P x_next‖ ^ 2 ≤ (B + Real.sqrt α * ‖x_dag - x₀‖) ^ 2 := by
      linarith [sq_nonneg ‖DF₀ (x_next - x_n) + F x_n - h_delta‖]
    nlinarith [norm_nonneg (P x_next)]
  have hres := frozenNewton_rangeInvariance_residual F DF₀ r x₀ x_dag x_n x_next h h_delta
    hsol_F hri_n hri_dag
  have hDF_diff :
      ‖DF₀ (x_next - x_dag)‖ ≤ ‖DF₀ (x_next - x_n) + F x_n - h_delta‖ + B := by
    have hrewrite :
        DF₀ (x_next - x_dag) =
          (DF₀ (x_next - x_n) + F x_n - h_delta) -
            (DF₀ ((r x_n - (x_n - x₀)) - (r x_dag - (x_dag - x₀))) + (h - h_delta)) := by
      rw [hres, add_sub_add_right_eq_sub, ← map_sub]
      congr 1
      abel
    rw [hrewrite]
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    calc
      ‖DF₀ ((r x_n - (x_n - x₀)) - (r x_dag - (x_dag - x₀))) + (h - h_delta)‖ ≤
          ‖DF₀ ((r x_n - (x_n - x₀)) - (r x_dag - (x_dag - x₀)))‖ + ‖h - h_delta‖ :=
        norm_add_le _ _
      _ ≤ ‖DF₀‖ * ‖(r x_n - (x_n - x₀)) - (r x_dag - (x_dag - x₀))‖ + δ :=
        add_le_add (DF₀.le_opNorm _) hnoise
      _ ≤ ‖DF₀‖ * (c * ‖x_n - x_dag‖) + δ := by gcongr
      _ = B := by dsimp [B]; ring
  have hP_diff : ‖P (x_next - x_dag)‖ = ‖P x_next‖ := by
    rw [map_sub, hsol_P, sub_zero]
  calc
    ‖x_next - x_dag‖ ≤ C_stab * (‖DF₀ (x_next - x_dag)‖ + ‖P (x_next - x_dag)‖) :=
      hstab (x_next - x_dag)
    _ ≤ C_stab * ((‖DF₀ (x_next - x_n) + F x_n - h_delta‖ + B) +
          (B + Real.sqrt α * ‖x_dag - x₀‖)) := by
      rw [hP_diff]; gcongr
    _ ≤ C_stab * (((B + Real.sqrt α * ‖x_dag - x₀‖) + B) +
          (B + Real.sqrt α * ‖x_dag - x₀‖)) := by gcongr
    _ = C_stab * (3 * B + 2 * Real.sqrt α * ‖x_dag - x₀‖) := by ring
    _ = (3 * C_stab * ‖DF₀‖ * c) * ‖x_n - x_dag‖ +
          (2 * C_stab * Real.sqrt α) * ‖x_dag - x₀‖ +
          (3 * C_stab) * δ := by dsimp [B]; ring

private lemma linear_recurrence_unroll {q : ℝ} (hq : 0 ≤ q) {e β : ℕ → ℝ}
    (hstep : ∀ n : ℕ, e (n + 1) ≤ q * e n + β n) (n : ℕ) :
    e n ≤ q ^ n * e 0 + ∑ j ∈ Finset.range n, q ^ j * β (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := hstep n
    have hmul : q * (q ^ n * e 0 + ∑ j ∈ Finset.range n, q ^ j * β (n - 1 - j)) =
        q ^ (n + 1) * e 0 + ∑ j ∈ Finset.range n, q ^ (j + 1) * β (n - (j + 1)) := by
      rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hidx : n - 1 - j = n - (j + 1) := by omega
      rw [hidx, ← mul_assoc, ← pow_succ']
    have h2 : q * e n + β n ≤
        (q ^ (n + 1) * e 0 + ∑ j ∈ Finset.range n, q ^ (j + 1) * β (n - (j + 1))) + β n := by
      linarith [mul_le_mul_of_nonneg_left ih hq]
    rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, one_mul]
    simp only [Nat.add_sub_cancel]
    linarith [h1, h2]

private lemma tendsto_geom_conv_zero {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    {b : ℕ → ℝ} (hb0 : ∀ n, 0 ≤ b n) (hb_tendsto : Tendsto b atTop (𝓝 0))
    {ι : Type*} {l : Filter ι} {N : ι → ℕ} (hN : Tendsto N l atTop) :
    Tendsto (fun k ↦ ∑ j ∈ Finset.range (N k), q ^ j * b (N k - 1 - j)) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  obtain ⟨B, hB⟩ := (Metric.tendsto_atTop.mp hb_tendsto) ((1 - q) * ε / 4) (by positivity)
  have hB_bound : ∀ n ≥ B, b n ≤ (1 - q) * ε / 4 := by
    intro n hn
    have hdist := hB n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hb0 n)] at hdist
    exact hdist.le
  set M : ℝ := max (1 + ∑ n ∈ Finset.range (B + 1), b n) ((1 - q) * ε / 4)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hall_bound : ∀ n : ℕ, b n ≤ M := by
    intro n
    by_cases hn : n ≤ B
    · have hmem : n ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.single_le_sum (fun m _ ↦ hb0 m) hmem
      exact (by linarith : b n ≤ 1 + ∑ m ∈ Finset.range (B + 1), b m).trans (le_max_left _ _)
    · exact (hB_bound n (by omega)).trans (le_max_right _ _)
  have hq_pow : Tendsto (fun J : ℕ ↦ q ^ J * (M / (1 - q))) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const (M / (1 - q))
  obtain ⟨J, hJ⟩ := (Metric.tendsto_atTop.mp hq_pow) (ε / 4) (by positivity)
  have hJ_bound : q ^ J * (M / (1 - q)) ≤ ε / 4 := by
    have hd := hJ J le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    exact hd.le
  filter_upwards [hN.eventually (eventually_ge_atTop (B + J + 1))] with k hNk
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (pow_nonneg hq0 j) (hb0 _))]
  have hsplit := (Finset.sum_range_add_sum_Ico
    (fun j ↦ q ^ j * b (N k - 1 - j)) (by omega : J ≤ N k)).symm
  rw [hsplit]
  have hhead :
      (∑ j ∈ Finset.range J, q ^ j * b (N k - 1 - j)) ≤ ε / 4 := by
    calc
      (∑ j ∈ Finset.range J, q ^ j * b (N k - 1 - j)) ≤
          ∑ j ∈ Finset.range J, q ^ j * ((1 - q) * ε / 4) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjJ : j < J := Finset.mem_range.mp hj
        exact mul_le_mul_of_nonneg_left (hB_bound _ (by omega)) (pow_nonneg hq0 j)
      _ = (∑ j ∈ Finset.range J, q ^ j) * ((1 - q) * ε / 4) := (Finset.sum_mul _ _ _).symm
      _ ≤ (1 / (1 - q)) * ((1 - q) * ε / 4) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hgeom : (∑ j ∈ Finset.range J, q ^ j) * (1 - q) = 1 - q ^ J := by
          linear_combination -geom_sum_mul q J
        rw [le_div_iff₀ h1q]
        linarith [pow_nonneg hq0 J]
      _ = ε / 4 := by field_simp [h1q.ne']
  have htail :
      (∑ j ∈ Finset.Ico J (N k), q ^ j * b (N k - 1 - j)) ≤ ε / 4 := by
    calc
      (∑ j ∈ Finset.Ico J (N k), q ^ j * b (N k - 1 - j)) ≤
          ∑ j ∈ Finset.Ico J (N k), q ^ j * M := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hall_bound _) (pow_nonneg hq0 j)
      _ = (∑ j ∈ Finset.Ico J (N k), q ^ j) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ (q ^ J / (1 - q)) * M := by
        refine mul_le_mul_of_nonneg_right ?_ hM_pos.le
        have hshift :
            (∑ j ∈ Finset.Ico J (N k), q ^ j) =
              q ^ J * ∑ i ∈ Finset.range (N k - J), q ^ i := by
          rw [Finset.sum_Ico_eq_sub _ (by omega : J ≤ N k), Finset.mul_sum]
          have hsub :
              (∑ i ∈ Finset.range (N k - J), q ^ J * q ^ i) =
                ∑ i ∈ Finset.range (N k - J), q ^ (J + i) := by
            refine Finset.sum_congr rfl fun i _ ↦ (pow_add q J i).symm
          rw [hsub]
          have hrange : Finset.range (N k) = Finset.range J ∪
              (Finset.range (N k - J)).image (fun i ↦ J + i) := by
            ext m
            simp only [Finset.mem_range, Finset.mem_union, Finset.mem_image]
            constructor
            · intro hm
              by_cases hmJ : m < J
              · exact Or.inl hmJ
              · exact Or.inr ⟨m - J, by omega, by omega⟩
            · rintro (hm | ⟨i, hi, rfl⟩) <;> omega
          have hdisj : Disjoint (Finset.range J)
              ((Finset.range (N k - J)).image (fun i ↦ J + i)) := by
            rw [Finset.disjoint_left]
            intro m hm1 hm2
            simp only [Finset.mem_range, Finset.mem_image] at hm1 hm2
            obtain ⟨i, _, rfl⟩ := hm2
            omega
          rw [hrange, Finset.sum_union hdisj,
            Finset.sum_image (fun a _ b _ hab ↦ Nat.add_left_cancel hab), add_sub_cancel_left]
        rw [hshift]
        have hgeom : (∑ i ∈ Finset.range (N k - J), q ^ i) * (1 - q) =
            1 - q ^ (N k - J) := by
          linear_combination -geom_sum_mul q (N k - J)
        have hsum_le : (∑ i ∈ Finset.range (N k - J), q ^ i) ≤ 1 / (1 - q) := by
          rw [le_div_iff₀ h1q]
          linarith [pow_nonneg hq0 (N k - J)]
        calc
          q ^ J * ∑ i ∈ Finset.range (N k - J), q ^ i ≤ q ^ J * (1 / (1 - q)) :=
            mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hq0 J)
          _ = q ^ J / (1 - q) := by ring
      _ = q ^ J * (M / (1 - q)) := by ring
      _ ≤ ε / 4 := hJ_bound
  linarith

/-- **Noiseless Convergence of the Regularized Frozen Newton Method (Theorem 3.2, `δ = 0`)**:
when `δ = 0` (`h^δ = h`), `α_n > 0` with `α_n → 0`, `q = 3 C_stab ‖DF₀‖ c < 1`, and the
iterates remain in `B_ρ(x†) ⊆ U` minimizing `frozenNewtonObjective`, we have
`‖x_n - x†‖ → 0` as `n → ∞` (`BB16.tex`, line 496). -/
theorem frozenNewton_convergence_noiseless
    (F : X → Y) (DF₀ : X →L[ℝ] Y) (r : X → X) (P : X →L[ℝ] Z)
    {U : Set X} {x₀ x_dag : X} {h : Y} {c C_stab ρ : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C_stab)
    (hq1 : 3 * C_stab * ‖DF₀‖ * c < 1)
    (hsol_F : F x_dag = h) (hsol_P : P x_dag = 0)
    (hball_U : Metric.ball x_dag ρ ⊆ U)
    (hri : ∀ x ∈ U, F x - F x₀ = DF₀ (r x))
    (hrid_lip : ∀ x ∈ U, ‖(r x - (x - x₀)) - (r x_dag - (x_dag - x₀))‖ ≤ c * ‖x - x_dag‖)
    (hstab : ∀ z : X, ‖z‖ ≤ C_stab * (‖DF₀ z‖ + ‖P z‖))
    (hx₀_ball : x₀ ∈ Metric.ball x_dag ρ)
    (α : ℕ → ℝ) (hα_pos : ∀ n, 0 < α n) (hα_zero : Tendsto α atTop (𝓝 0))
    (x_seq : ℕ → X)
    (hx_ball : ∀ n, x_seq n ∈ Metric.ball x_dag ρ)
    (hx_min : ∀ n, ∀ x ∈ U,
      frozenNewtonObjective DF₀ (F (x_seq n)) h x₀ (x_seq n) P (α n) (x_seq (n + 1)) ≤
        frozenNewtonObjective DF₀ (F (x_seq n)) h x₀ (x_seq n) P (α n) x) :
    Tendsto (fun n ↦ ‖x_seq n - x_dag‖) atTop (𝓝 0) := by
  have hρ_pos : 0 < ρ := pos_of_mem_ball hx₀_ball
  have hdag_U : x_dag ∈ U := hball_U (Metric.mem_ball_self hρ_pos)
  set q : ℝ := 3 * C_stab * ‖DF₀‖ * c
  have hq0 : 0 ≤ q := by positivity
  set β : ℕ → ℝ := fun n ↦ (2 * C_stab * Real.sqrt (α n)) * ‖x_dag - x₀‖
  have hβ0 : ∀ n, 0 ≤ β n := fun n ↦ by positivity
  have hβ_tendsto : Tendsto β atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (α n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hα_zero
    simpa [β] using ((hsqrt.const_mul (2 * C_stab)).mul_const ‖x_dag - x₀‖)
  have hstep : ∀ n, ‖x_seq (n + 1) - x_dag‖ ≤ q * ‖x_seq n - x_dag‖ + β n := by
    intro n
    have hn_U : x_seq n ∈ U := hball_U (hx_ball n)
    have h1 := frozenNewton_oneStep_error_bound F DF₀ r P (hα_pos n) hC
      hsol_F hsol_P (by simp : ‖h - h‖ ≤ 0) (hri _ hn_U) (hri _ hdag_U) (hrid_lip _ hn_U)
      hstab hdag_U (hx_min n)
    simpa [q, β] using h1
  have hunroll := linear_recurrence_unroll (e := fun n ↦ ‖x_seq n - x_dag‖) hq0 hstep
  have hterm1 : Tendsto (fun n : ℕ ↦ q ^ n * ‖x_seq 0 - x_dag‖) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const ‖x_seq 0 - x_dag‖
  have hterm2 := tendsto_geom_conv_zero hq0 hq1 hβ0 hβ_tendsto tendsto_id
  have hsum_zero : Tendsto (fun n : ℕ ↦
      q ^ n * ‖x_seq 0 - x_dag‖ + ∑ j ∈ Finset.range n, q ^ j * β (n - 1 - j)) atTop (𝓝 0) := by
    simpa using hterm1.add hterm2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
    (fun _ ↦ norm_nonneg _) hunroll

/-- **Noisy Convergence & Ball Preservation of the Regularized Frozen Newton Method
(Theorem 3.2 `thm:convfrozenNewton`, Eq. (28))**:
for `ρ > 0` with `B_ρ(x†) ⊆ U`, `x₀ ∈ B_ρ(x†)`, `q = 3 C_stab ‖DF₀‖ c < 1`, `α_n ≤ α_max` with
`2 C_stab √α_max ≤ (1 - q) / 2` and `α_n → 0`, and any stopping index rule `n_*(δ) → ∞` as
`δ → 0⁺` satisfying Eq. (28) (`δ ∑_{j < n_*(δ)} q^j α_{n_*(δ)-1-j}^{-1/2} → 0`), for all
sufficiently small `δ > 0`:
1. all iterates `x_n^δ` (`n ≤ n_*(δ)`) remain in `B_ρ(x†)`, and
2. `‖x_{n_*(δ)}^δ - x†‖ → 0` as `δ → 0⁺`. -/
theorem frozenNewton_convergence_noisy
    (F : X → Y) (DF₀ : X →L[ℝ] Y) (r : X → X) (P : X →L[ℝ] Z)
    {U : Set X} {x₀ x_dag : X} {h : Y} {c C_stab ρ α_max : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C_stab)
    (hq1 : 3 * C_stab * ‖DF₀‖ * c < 1)
    (hsol_F : F x_dag = h) (hsol_P : P x_dag = 0)
    (hball_U : Metric.ball x_dag ρ ⊆ U)
    (hri : ∀ x ∈ U, F x - F x₀ = DF₀ (r x))
    (hrid_lip : ∀ x ∈ U, ‖(r x - (x - x₀)) - (r x_dag - (x_dag - x₀))‖ ≤ c * ‖x - x_dag‖)
    (hstab : ∀ z : X, ‖z‖ ≤ C_stab * (‖DF₀ z‖ + ‖P z‖))
    (hx₀_ball : x₀ ∈ Metric.ball x_dag ρ)
    (α : ℕ → ℝ) (hα_pos : ∀ n, 0 < α n) (hα_le : ∀ n, α n ≤ α_max)
    (hα_small : 2 * C_stab * Real.sqrt α_max ≤ (1 - 3 * C_stab * ‖DF₀‖ * c) / 2)
    (hα_zero : Tendsto α atTop (𝓝 0))
    (h_delta : ℝ → Y) (hnoise : ∀ δ : ℝ, 0 < δ → ‖h - h_delta δ‖ ≤ δ)
    (x_seq : ℝ → ℕ → X) (hx_init : ∀ δ, x_seq δ 0 = x₀)
    (hx_min : ∀ δ n, ∀ x ∈ U,
      frozenNewtonObjective DF₀ (F (x_seq δ n)) (h_delta δ) x₀ (x_seq δ n) P (α n)
        (x_seq δ (n + 1)) ≤
      frozenNewtonObjective DF₀ (F (x_seq δ n)) (h_delta δ) x₀ (x_seq δ n) P (α n) x)
    (n_star : ℝ → ℕ)
    (hn_star_top : Tendsto n_star (nhdsWithin 0 (Set.Ioi 0)) atTop)
    (hn_star_eq28 : Tendsto (fun δ : ℝ ↦
      δ * ∑ j ∈ Finset.range (n_star δ),
        (3 * C_stab * ‖DF₀‖ * c) ^ j * (α (n_star δ - 1 - j)) ^ (-(1 / 2 : ℝ)))
      (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) :
    (∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), ∀ n ≤ n_star δ, x_seq δ n ∈ Metric.ball x_dag ρ) ∧
    Tendsto (fun δ : ℝ ↦ ‖x_seq δ (n_star δ) - x_dag‖) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hρ_pos : 0 < ρ := pos_of_mem_ball hx₀_ball
  have hdag_U : x_dag ∈ U := hball_U (Metric.mem_ball_self hρ_pos)
  set q : ℝ := 3 * C_stab * ‖DF₀‖ * c
  have hq0 : 0 ≤ q := by positivity
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  have hx₀_dist : ‖x_dag - x₀‖ < ρ := by
    rw [← dist_eq_norm, dist_comm]
    exact Metric.mem_ball.mp hx₀_ball
  have hα_max_nn : 0 ≤ α_max := le_trans (hα_pos 0).le (hα_le 0)
  have hball_ev :
      ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), ∀ n ≤ n_star δ, x_seq δ n ∈ Metric.ball x_dag ρ := by
    have hδ_small : ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
        0 < δ ∧ 3 * C_stab * δ < ((1 - q) / 2) * ρ := by
      refine eventually_and.mpr ⟨self_mem_nhdsWithin, ?_⟩
      have ht : Tendsto (fun δ : ℝ ↦ 3 * C_stab * δ) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
        have hc0 : Continuous (fun δ : ℝ ↦ 3 * C_stab * δ) :=
          continuous_const.mul continuous_id
        simpa using tendsto_nhdsWithin_of_tendsto_nhds (hc0.tendsto 0)
      exact (tendsto_order.mp ht).2 (((1 - q) / 2) * ρ) (by positivity)
    filter_upwards [hδ_small] with δ ⟨hδ0, hδ_bound⟩
    intro n hn
    induction n with
    | zero =>
      rw [hx_init δ]
      exact hx₀_ball
    | succ n ih =>
      have ih' := ih (Nat.le_of_succ_le hn)
      have hn_U : x_seq δ n ∈ U := hball_U ih'
      have hstep := frozenNewton_oneStep_error_bound F DF₀ r P (hα_pos n) hC
        hsol_F hsol_P (hnoise δ hδ0) (hri _ hn_U) (hri _ hdag_U) (hrid_lip _ hn_U) hstab
        hdag_U (hx_min δ n)
      have hα_n : 2 * C_stab * Real.sqrt (α n) ≤ (1 - q) / 2 :=
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hα_le n)) (by positivity)).trans hα_small
      have hn_lt : ‖x_seq δ n - x_dag‖ < ρ := by
        simpa [dist_eq_norm] using Metric.mem_ball.mp ih'
      have hterm_q : q * ‖x_seq δ n - x_dag‖ ≤ q * ρ :=
        mul_le_mul_of_nonneg_left hn_lt.le hq0
      have hterm_α : (2 * C_stab * Real.sqrt (α n)) * ‖x_dag - x₀‖ ≤ ((1 - q) / 2) * ρ := by
        calc
          (2 * C_stab * Real.sqrt (α n)) * ‖x_dag - x₀‖ ≤ ((1 - q) / 2) * ‖x_dag - x₀‖ :=
            mul_le_mul_of_nonneg_right hα_n (norm_nonneg _)
          _ ≤ ((1 - q) / 2) * ρ := mul_le_mul_of_nonneg_left hx₀_dist.le (by positivity)
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
  refine ⟨hball_ev, ?_⟩
  set β_α : ℕ → ℝ := fun n ↦ (2 * C_stab * Real.sqrt (α n)) * ‖x_dag - x₀‖
  have hβ_α0 : ∀ n, 0 ≤ β_α n := fun n ↦ by positivity
  have hβ_α_tendsto : Tendsto β_α atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (α n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp hα_zero
    simpa [β_α] using ((hsqrt.const_mul (2 * C_stab)).mul_const ‖x_dag - x₀‖)
  have hterm1 :
      Tendsto (fun δ : ℝ ↦ q ^ (n_star δ) * ‖x₀ - x_dag‖) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp hn_star_top
    simpa [Function.comp_def] using hp.mul_const ‖x₀ - x_dag‖
  have hterm2 := tendsto_geom_conv_zero hq0 hq1 hβ_α0 hβ_α_tendsto hn_star_top
  have hterm3 :
      Tendsto (fun δ : ℝ ↦ ∑ j ∈ Finset.range (n_star δ), q ^ j * (3 * C_stab * δ))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    have hscaled :
        Tendsto (fun δ : ℝ ↦ (3 * C_stab * Real.sqrt α_max) *
          (δ * ∑ j ∈ Finset.range (n_star δ),
            q ^ j * (α (n_star δ - 1 - j)) ^ (-(1 / 2 : ℝ))))
          (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa using hn_star_eq28.const_mul (3 * C_stab * Real.sqrt α_max)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscaled
      (by
        filter_upwards [self_mem_nhdsWithin] with δ (hδ0 : 0 < δ)
        exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hq0 _) (by positivity)) ?_
    filter_upwards [self_mem_nhdsWithin] with δ (hδ0 : 0 < δ)
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    set k := n_star δ - 1 - j
    have hαk_pos : 0 < α k := hα_pos k
    have hαk_rpow : (α k) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (α k))⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hαk_pos.le]
    have hsqrt_le : Real.sqrt (α k) ≤ Real.sqrt α_max := Real.sqrt_le_sqrt (hα_le k)
    have h1_le : 1 ≤ Real.sqrt α_max * (α k) ^ (-(1 / 2 : ℝ)) := by
      rw [hαk_rpow, ← div_eq_mul_inv, one_le_div (Real.sqrt_pos.mpr hαk_pos)]
      exact hsqrt_le
    have h3c : 0 ≤ 3 * C_stab * δ := by positivity
    calc
      q ^ j * (3 * C_stab * δ) = (q ^ j * (3 * C_stab * δ)) * 1 := (mul_one _).symm
      _ ≤ (q ^ j * (3 * C_stab * δ)) * (Real.sqrt α_max * (α k) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left h1_le (mul_nonneg (pow_nonneg hq0 j) h3c)
      _ = (3 * C_stab * Real.sqrt α_max) * (δ * (q ^ j * (α k) ^ (-(1 / 2 : ℝ)))) := by ring
  have hupper :
      Tendsto (fun δ : ℝ ↦
        q ^ (n_star δ) * ‖x₀ - x_dag‖ +
          (∑ j ∈ Finset.range (n_star δ), q ^ j * β_α (n_star δ - 1 - j)) +
          (∑ j ∈ Finset.range (n_star δ), q ^ j * (3 * C_stab * δ)))
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
    simpa using (hterm1.add hterm2).add hterm3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [self_mem_nhdsWithin, hball_ev] with δ (hδ0 : 0 < δ) hball_δ
  have hstep_δ : ∀ n < n_star δ,
      ‖x_seq δ (n + 1) - x_dag‖ ≤ q * ‖x_seq δ n - x_dag‖ + (β_α n + 3 * C_stab * δ) := by
    intro n hn
    have hn_U : x_seq δ n ∈ U := hball_U (hball_δ n hn.le)
    have h1 := frozenNewton_oneStep_error_bound F DF₀ r P (hα_pos n) hC
      hsol_F hsol_P (hnoise δ hδ0) (hri _ hn_U) (hri _ hdag_U) (hrid_lip _ hn_U) hstab
      hdag_U (hx_min δ n)
    simpa [q, β_α, add_assoc] using h1
  let e_trunc : ℕ → ℝ := fun n ↦ if n ≤ n_star δ then ‖x_seq δ n - x_dag‖ else 0
  have he_step : ∀ n : ℕ, e_trunc (n + 1) ≤ q * e_trunc n + (β_α n + 3 * C_stab * δ) := by
    intro n
    dsimp only [e_trunc]
    split_ifs with h1 h2
    · exact hstep_δ n (by omega)
    · omega
    · positivity
    · positivity
  have hunroll := linear_recurrence_unroll (e := e_trunc) hq0 he_step (n_star δ)
  have he_nstar : e_trunc (n_star δ) = ‖x_seq δ (n_star δ) - x_dag‖ := by
    simp [e_trunc]
  have he_zero : e_trunc 0 = ‖x₀ - x_dag‖ := by
    simp [e_trunc, hx_init δ]
  rw [he_nstar, he_zero] at hunroll
  have hsplit_sum :
      (∑ j ∈ Finset.range (n_star δ), q ^ j * (β_α (n_star δ - 1 - j) + 3 * C_stab * δ)) =
        (∑ j ∈ Finset.range (n_star δ), q ^ j * β_α (n_star δ - 1 - j)) +
        (∑ j ∈ Finset.range (n_star δ), q ^ j * (3 * C_stab * δ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ mul_add _ _ _
  linarith

end FrozenNewtonConvergence

/-! ### 5. Errata Counterexamples for Eq. (28) and Eq. (16) -/

section ErrataCounterexamples

/-- **Errata Counterexample to Literal `n_*(δ) → 0` in Eq. (28) (`BB16.tex`, line 490)**:
if an integer-valued stopping index `n_* : ℝ → ℕ` satisfies `n_*(δ) → 0` as `δ → 0⁺`, then
`n_*(δ) = 0` for all sufficiently small `δ > 0`, so the stopped iterate `x_{n_*(δ)}^δ = x_0`
remains at constant distance `‖x_0 - x†‖ > 0` and cannot converge to `x†` whenever `x_0 ≠ x†`. -/
theorem counterexample_literal_nstar_zero
    {X : Type*} [NormedAddCommGroup X] {x₀ x_dag : X} (hne : x₀ ≠ x_dag)
    (x_seq : ℝ → ℕ → X) (hx_init : ∀ δ, x_seq δ 0 = x₀)
    (n_star : ℝ → ℕ)
    (hn_zero : Tendsto n_star (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) :
    ¬ Tendsto (fun δ : ℝ ↦ ‖x_seq δ (n_star δ) - x_dag‖) (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
  have hev_zero : ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0), n_star δ = 0 :=
    (_root_.tendsto_nhds.mp hn_zero) {0} (isOpen_discrete _) rfl
  have hev_const : ∀ᶠ δ in nhdsWithin 0 (Set.Ioi 0),
      ‖x_seq δ (n_star δ) - x_dag‖ = ‖x₀ - x_dag‖ := by
    filter_upwards [hev_zero] with δ hδ
    rw [hδ, hx_init δ]
  intro hconv
  have hlim := hconv.congr' hev_const
  have h0 : (0 : ℝ) = ‖x₀ - x_dag‖ := tendsto_nhds_unique hlim tendsto_const_nhds
  exact hne (sub_eq_zero.mp (norm_eq_zero.mp h0.symm))

/-- **Errata Counterexample to Unamended Index in Eq. (16) (`BB16.tex`, line 370)**:
in the unamended formula `r_m^{η⃗}(η⃗, p̂) = η_m - η_{0,m} + B_m(p̂₀)⁻¹((B_m(p̂) - B_m(p̂₀))η_m -
∑_{n=1}^M (∂B_m/∂p̂_n)(p̂₀)(p̂_m - p̂_{0,m}) η_{0,m})`, replacing the summation variable
`p̂_n - p̂_{0,n}` by `p̂_m - p̂_{0,m}` violates the differential range invariance identity
`F(η⃗, p̂) - F(η⃗₀, p̂₀) = F'(η⃗₀, p̂₀) r(η⃗, p̂)` at harmonic `m = 2` (`m = 1` in 0-based indexing)
whenever `p̂_1 ≠ p̂_{0,1}` and `p̂_2 = p̂_{0,2}`. -/
theorem counterexample_unamended_eqn16_index :
    ∃ (ω c : ℝ) (hc : 0 < c) (hω : 0 < ω)
      (p₀ p : ℕ → ℂ) (η₀ η : ℕ → ℂ),
      let params : WesterveltParams := ⟨c, 0, ω, 1, hc, le_rfl, hω⟩
      let setup : MultiharmonicCouplingSetup ℂ ℂ ℂ :=
        { mulV := ContinuousLinearMap.mul ℂ ℂ
          conjV := Complex.conjCLE.toContinuousLinearMap
          multOp := ContinuousLinearMap.mul ℂ ℂ
          norm_conjV_le := fun z ↦ by simp }
      let ops : WeakHelmholtzOperators ℂ ℂ ℂ :=
        { opA := ContinuousLinearMap.id ℂ ℂ
          opD := 0
          opM := ContinuousLinearMap.id ℂ ℂ
          obs := fun _ ↦ ContinuousLinearMap.id ℂ ℂ }
      let r_unamended_eta : ℕ → ℂ := fun m ↦
        η m - η₀ m +
          ((helmholtzNonlinearCoupling params setup .truncated p₀ m 1)⁻¹) *
            ((helmholtzNonlinearCoupling params setup .truncated p m -
              helmholtzNonlinearCoupling params setup .truncated p₀ m) (η m) -
             helmholtzNonlinearCouplingDeriv params setup .truncated p₀
               (fun _ ↦ p m - p₀ m) m (η₀ m))
      modelComponent ops params setup .truncated η p 1 -
          modelComponent ops params setup .truncated η₀ p₀ 1 ≠
        modelComponentDeriv ops params setup .truncated η₀ p₀
          r_unamended_eta (fun m ↦ p m - p₀ m) 1 := by
  refine ⟨1, 1, zero_lt_one, zero_lt_one,
    (fun _ ↦ 1), (fun m ↦ if m = 0 then 2 else 1), (fun _ ↦ 1), (fun _ ↦ 1), ?_⟩
  dsimp only
  simp only [modelComponent_def, modelComponentDeriv_def, helmholtzNonlinearCoupling_def,
    helmholtzNonlinearCouplingDeriv_def, tildeB_truncated, dTildeB_truncated,
    tildeBTruncated_def, dTildeBTruncated_def, WeakHelmholtzOperators.diagOp_def,
    Finset.sum_range_one]
  norm_num

end ErrataCounterexamples

end

end Papers.arxiv_2303_09796
