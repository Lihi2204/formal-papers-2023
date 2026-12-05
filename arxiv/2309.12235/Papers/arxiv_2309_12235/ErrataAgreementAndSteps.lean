module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ola Shorinwa and Mac Schwager, "Distributed Conjugate Gradient Method via Conjugate Direction
Tracking", arXiv:2309.12235 (v1), https://arxiv.org/abs/2309.12235. Original paper copyright
(c) 2023 Ola Shorinwa and Mac Schwager, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_12235.Algorithm

import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace.Real

/-!
# Counterexamples for Agreement, Step-Size, and Momentum Discrepancies

Explicit counterexamples on canonical finite-dimensional Euclidean spaces, real matrices, and
connected undirected graphs illustrating three statement discrepancies and omitted parameter
hypotheses in the convergence analysis of `arXiv:2309.12235v1` (`README.md#formalization-notes`
Items 2–4).

## Main declarations

* **Positivity of the printed `a₁` formula and divergence under unguarded step sizes**:
  `appendix_a1_formula_pos`, `homQuadObj`, `not_converges_large_stepsize` — algebraic proof that
  the printed coefficient `a₁` is strictly positive throughout the small-gain parameter regime,
  paired with an explicit two-agent `DC-Grad` trajectory on
  `metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2` with `α = 3` where both the aggregate objective
  and average gradient norm diverge exponentially.
* **Non-vanishing of `s`-consensus violation under local gradient heterogeneity**:
  `hetQuadObj`, `not_tendsto_consensusViolation_s_avgMatrix`,
  `inconsistent_agreement_claims_heterogeneous`, `inconsistent_agreement_claims_metropolis` —
  two-agent `1`-smooth coercive quadratic problem (`f₀(x) = (x - 1)² / 2`, `f₁(x) = (x + 1)² / 2`)
  on the connected link `⊤ : SimpleGraph (Fin 2)` showing that `consensusViolation (st k).s` has
  constant nonzero norm `√2` under `avgMatrix 2` and cannot converge to `0` simultaneously with
  primal consensus and global stationarity under any mixing matrix (including `metropolisWeights`
  with `0 < λ = 1 / 3 < 1`).
* **Stationarity bias under agent-heterogeneous `β_i`**:
  `hetBetaVec`, `heterogeneous_beta_inconsistent_agreement`, `heterogeneous_beta_fixedPoint_bias` —
  for constant parameters `β = (1 / 10, 3 / 10)` satisfying `β_max (1 + r_β) = 3 / 4 < 1`,
  consensus and global stationarity along any `DC-Grad` trajectory force
  `rowMeanVec (st k).s → -10 / 63 ≠ 0`, while DAC-invariant consensus fixed points of `dcGradStep`
  occur at `x = -1 / 8` not `xStar = 0`.

## Source correspondence

* `sections/convergence_analysis.tex`
  (`\label{thm:agreement}`, `arXiv:2309.12235v1`): Theorem 1
  equations (47)–(61) and Theorem 2 equation (86).
* `sections/appendix.tex`:
  lines 181–217 and 312–348.

## Formalization Notes

Documents and witnesses statement discrepancies 2–4 repaired in `SmallGainLyapunov.lean` and
`Convergence.lean`:
1. Theorem `\label{thm:agreement}` includes `lim_{k → ∞} ‖s̃^{(k)}‖₂ = 0`, whereas at a consensus
   stationary point `xStar` with heterogeneous local gradients `∇f_i(xStar) ≠ 0`, `s̃^{(k)}`
   converges to the nonzero local-gradient heterogeneity vector.
2. Theorems `\label{thm:agreement}` and `\label{thm:convergence}` omit explicit upper bounds on
   the step size `α` from their theorem statements, and the printed quadratic coefficient `a₁` in
   Appendix B is positive due to bounding a descent inner product by its positive norm product.
3. Theorems `\label{thm:agreement}` and `\label{thm:convergence}` allow agent-dependent
   non-decaying `β_i`, under which `DC-Grad`'s consensus fixed point weights local gradients by
   `(1 - β_i)⁻¹`.
-/

@[expose] public section

open Filter
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2309_12235

/-! ### 1. Shared Analytic Helpers for Strongly Convex Quadratic Objectives -/

section QuadraticHelpers

/-- Explicit Euclidean gradient of the rank-one-plus-isotropic quadratic objective. -/
theorem hasGradientAt_coupled_quad {n : ℕ} (v b : EuclideanSpace ℝ (Fin n)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2) * ⟪v, y⟫_ℝ ^ 2 + (ε / 2) * ‖y‖ ^ 2 + ⟪b, y⟫_ℝ)
      (⟪v, x⟫_ℝ • v + ε • x + b) x := by
  let g := ⟪v, x⟫_ℝ • v + ε • x + b; have hC : 0 < ‖v‖ ^ 2 + |ε| + 1 := by positivity
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc; rw [Metric.eventually_nhds_iff]
  refine ⟨2 * c / (‖v‖ ^ 2 + |ε| + 1), by positivity, fun h hh ↦ ?_⟩; rw [dist_zero_right] at hh
  have hrem : ((1 / 2) * ⟪v, x + h⟫_ℝ ^ 2 + (ε / 2) * ‖x + h‖ ^ 2 + ⟪b, x + h⟫_ℝ) -
      ((1 / 2) * ⟪v, x⟫_ℝ ^ 2 + (ε / 2) * ‖x‖ ^ 2 + ⟪b, x⟫_ℝ) - ⟪g, h⟫_ℝ =
      (1 / 2) * ⟪v, h⟫_ℝ ^ 2 + (ε / 2) * ‖h‖ ^ 2 := by
    rw [inner_add_right v x h, norm_add_sq_real x h, inner_add_right b x h]
    simp only [g, inner_add_left, inner_smul_left, RCLike.conj_to_real]; ring
  have hv_sq : ⟪v, h⟫_ℝ ^ 2 ≤ ‖v‖ ^ 2 * ‖h‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v h) 2
    rwa [sq_abs, mul_pow] at hsq
  have hnorm_rem :
      ‖(1 / 2) * ⟪v, h⟫_ℝ ^ 2 + (ε / 2) * ‖h‖ ^ 2‖ ≤ ((‖v‖ ^ 2 + |ε| + 1) / 2) * ‖h‖ ^ 2 := by
    rw [Real.norm_eq_abs]
    have habs : |(1 / 2) * ⟪v, h⟫_ℝ ^ 2 + (ε / 2) * ‖h‖ ^ 2| ≤
        (1 / 2) * ⟪v, h⟫_ℝ ^ 2 + (|ε| / 2) * ‖h‖ ^ 2 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ (1 / 2) * ⟪v, h⟫_ℝ ^ 2), abs_mul, abs_div,
        Nat.abs_ofNat, abs_of_nonneg (sq_nonneg ‖h‖)]
    nlinarith [sq_nonneg ‖h‖]
  have hlt : ((‖v‖ ^ 2 + |ε| + 1) / 2) * ‖h‖ ≤ c := by
    have hmul := (mul_lt_mul_of_pos_left hh hC).le; rw [mul_div_cancel₀ _ hC.ne'] at hmul; linarith
  rw [hrem]; exact hnorm_rem.trans (by
    calc ((‖v‖ ^ 2 + |ε| + 1) / 2) * ‖h‖ ^ 2 = (((‖v‖ ^ 2 + |ε| + 1) / 2) * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hlt (norm_nonneg h))

/-- Convexity of the rank-one-plus-isotropic quadratic objective for `0 ≤ ε`. -/
theorem convexOn_coupled_quad {n : ℕ} (v b : EuclideanSpace ℝ (Fin n)) {ε : ℝ}
    (hε : 0 ≤ ε) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2) * ⟪v, y⟫_ℝ ^ 2 + (ε / 2) * ‖y‖ ^ 2 + ⟪b, y⟫_ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a c ha hc hac ↦ ?_⟩; dsimp only [smul_eq_mul]
  rw [inner_add_right, inner_smul_right, inner_smul_right, inner_add_right, inner_smul_right,
    inner_smul_right]
  have hnorm : ‖a • x + c • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + c * ‖y‖ ^ 2 := by
    have hexp : a * ‖x‖ ^ 2 + c * ‖y‖ ^ 2 - ‖a • x + c • y‖ ^ 2 = a * c * ‖x - y‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hc, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
        show a = 1 - c by linarith]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hc) (sq_nonneg ‖x - y‖)]
  have hinner_sq : (a * ⟪v, x⟫_ℝ + c * ⟪v, y⟫_ℝ) ^ 2 ≤ a * ⟪v, x⟫_ℝ ^ 2 + c * ⟪v, y⟫_ℝ ^ 2 := by
    have hexp : a * ⟪v, x⟫_ℝ ^ 2 + c * ⟪v, y⟫_ℝ ^ 2 - (a * ⟪v, x⟫_ℝ + c * ⟪v, y⟫_ℝ) ^ 2 =
        a * c * (⟪v, x⟫_ℝ - ⟪v, y⟫_ℝ) ^ 2 := by rw [show a = 1 - c by linarith]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hc) (sq_nonneg (⟪v, x⟫_ℝ - ⟪v, y⟫_ℝ))]
  linarith [mul_le_mul_of_nonneg_left hnorm (div_nonneg hε zero_le_two)]

/-- `(1 + ε)`-smoothness of the rank-one-plus-isotropic quadratic objective when `‖v‖ ≤ 1`. -/
theorem isLSmooth_coupled_quad {n : ℕ} (v b : EuclideanSpace ℝ (Fin n)) {ε : ℝ}
    (hv : ‖v‖ ≤ 1) (hε : 0 < ε) :
    IsLSmooth (1 + ε) (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2) * ⟪v, y⟫_ℝ ^ 2 + (ε / 2) * ‖y‖ ^ 2 + ⟪b, y⟫_ℝ) := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    (1 / 2) * ⟪v, y⟫_ℝ ^ 2 + (ε / 2) * ‖y‖ ^ 2 + ⟪b, y⟫_ℝ
  have hgrad : ∀ y, gradient φ y = ⟪v, y⟫_ℝ • v + ε • y + b := fun y ↦
    (hasGradientAt_coupled_quad v b ε y).gradient
  refine ⟨by linarith, fun y ↦ (hasGradientAt_coupled_quad v b ε y).differentiableAt, fun x y ↦ ?_⟩
  rw [hgrad x, hgrad y, show (⟪v, x⟫_ℝ • v + ε • x + b) - (⟪v, y⟫_ℝ • v + ε • y + b) =
      ⟪v, x - y⟫_ℝ • v + ε • (x - y) by rw [inner_sub_right, sub_smul, smul_sub]; abel]
  calc ‖⟪v, x - y⟫_ℝ • v + ε • (x - y)‖ ≤ ‖⟪v, x - y⟫_ℝ • v‖ + ‖ε • (x - y)‖ := norm_add_le _ _
    _ = |⟪v, x - y⟫_ℝ| * ‖v‖ + ε * ‖x - y‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hε.le]
    _ ≤ (‖v‖ * ‖x - y‖) * ‖v‖ + ε * ‖x - y‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm v (x - y)) (norm_nonneg v))
        le_rfl
    _ ≤ (1 * ‖x - y‖) * 1 + ε * ‖x - y‖ := by
      have hv2 : ‖v‖ * ‖v‖ ≤ 1 * 1 := mul_self_le_mul_self (norm_nonneg v) hv
      nlinarith [norm_nonneg (x - y)]
    _ = (1 + ε) * ‖x - y‖ := by ring

/-- Coercivity of the rank-one-plus-isotropic quadratic objective for `0 < ε`. -/
theorem isCoercive_coupled_quad {n : ℕ} (v b : EuclideanSpace ℝ (Fin n)) {ε : ℝ}
    (hε : 0 < ε) :
    IsCoercive (fun y : EuclideanSpace ℝ (Fin n) ↦
        (1 / 2) * ⟪v, y⟫_ℝ ^ 2 + (ε / 2) * ‖y‖ ^ 2 + ⟪b, y⟫_ℝ) := by
  rw [isCoercive_iff_forall_exists]; intro M
  refine ⟨(4 * ‖b‖ + Real.sqrt (8 * ε * max M 0)) / ε + 1, fun x hx ↦ ?_⟩
  have hmul : 4 * ‖b‖ + Real.sqrt (8 * ε * max M 0) ≤ ε * ‖x‖ := by
    have h1 : (4 * ‖b‖ + Real.sqrt (8 * ε * max M 0)) / ε ≤ ‖x‖ := by linarith
    rw [div_le_iff₀ hε] at h1; linarith
  have hb_inner : -‖b‖ * ‖x‖ ≤ ⟪b, x⟫_ℝ := by linarith [abs_le.mp (abs_real_inner_le_norm b x)]
  have hquarter : (ε / 4) * ‖x‖ ^ 2 ≤ (ε / 2) * ‖x‖ ^ 2 + ⟪b, x⟫_ℝ := by
    have h4b : 4 * ‖b‖ ≤ ε * ‖x‖ := by linarith [Real.sqrt_nonneg (8 * ε * max M 0)]
    have hbx : 4 * (‖b‖ * ‖x‖) ≤ ε * ‖x‖ ^ 2 := by
      calc 4 * (‖b‖ * ‖x‖) = (4 * ‖b‖) * ‖x‖ := by ring
        _ ≤ (ε * ‖x‖) * ‖x‖ := mul_le_mul_of_nonneg_right h4b (norm_nonneg x)
        _ = ε * ‖x‖ ^ 2 := by ring
    linarith
  have hM_bound : max M 0 ≤ (ε / 4) * ‖x‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _)
      (by linarith [norm_nonneg b] : Real.sqrt (8 * ε * max M 0) ≤ ε * ‖x‖) 2
    rw [Real.sq_sqrt (by positivity), mul_pow] at hsq
    have hdiv : 8 * max M 0 ≤ ε * ‖x‖ ^ 2 :=
      le_of_mul_le_mul_left (by linarith : ε * (8 * max M 0) ≤ ε * (ε * ‖x‖ ^ 2)) hε
    linarith [le_max_right M 0]
  have hv_nonneg : 0 ≤ (1 / 2) * ⟪v, x⟫_ℝ ^ 2 := by positivity
  linarith [le_max_left M 0]

/-- Existence of a global minimizer on `Set.univ` for smooth coercive separable objectives. -/
theorem exists_min_of_isLSmooth_coercive {N n : ℕ} [NeZero N]
    {f : Fin N → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    (hf_smooth : ∀ i, IsLSmooth L (f i)) (hf_coerc : ∀ i, IsCoercive (f i)) :
    ∃ xStar : EuclideanSpace ℝ (Fin n), IsMinOn (globalObj f) Set.univ xStar := by
  have hcont : Continuous (globalObj f) :=
    (isLSmooth_globalObj (hf_smooth ⟨0, NeZero.pos N⟩).1 hf_smooth fun _ ↦ le_rfl).continuous
  rcases (isCoercive_iff_forall_exists (globalObj f)).mp (isCoercive_globalObj hf_coerc)
    (globalObj f 0 + 1) with ⟨R, hR⟩
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0)
  obtain ⟨xStar, -, hxStar_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (max R 0)).exists_isMinOn
      ⟨0, by simp⟩ hcont.continuousOn
  refine ⟨xStar, fun y _ ↦ ?_⟩; change globalObj f xStar ≤ globalObj f y
  by_cases hy : y ∈ B
  · exact hxStar_min hy
  · have hy_norm : R ≤ ‖y‖ := by
      simp only [B, Metric.mem_closedBall, dist_zero_right, not_le] at hy
      exact (le_max_left R 0).trans hy.le
    have hmin0 : globalObj f xStar ≤ globalObj f 0 := hxStar_min (by simp)
    linarith [hR y hy_norm]

/-- Convex combination `(1 - lam) • avgMatrix N + lam • 1` is a compatible mixing matrix. -/
theorem isMixingMatrix_convex_avgMatrix (N : ℕ) [NeZero N] {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    let W : Matrix (Fin N) (Fin N) ℝ :=
      (1 - lam) • avgMatrix N + lam • (1 : Matrix (Fin N) (Fin N) ℝ)
    IsCompatibleMixingMatrix (⊤ : SimpleGraph (Fin N)) W ∧
      IsMixingMatrix W ∧ Matrix.spectralNorm (W - avgMatrix N) ≤ lam := by
  dsimp only; set W : Matrix (Fin N) (Fin N) ℝ := (1 - lam) • avgMatrix N + lam • 1
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hcompat : IsCompatibleMixingMatrix (⊤ : SimpleGraph (Fin N)) W := fun _ _ hji hadj ↦
    absurd (by simp [hji.symm] : (⊤ : SimpleGraph (Fin N)).Adj _ _) hadj
  have havg_one : avgMatrix N *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 := by
    ext i; simp only [Matrix.mulVec, dotProduct, avgMatrix_apply, mul_one, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; exact mul_inv_cancel₀ hN
  have hone_avg : (fun _ ↦ (1 : ℝ)) ᵥ* avgMatrix N = fun _ ↦ 1 := by
    rw [← Matrix.mulVec_transpose, avgMatrix_transpose]; exact havg_one
  have hrow : W *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext i; have h1 := congrFun havg_one i
    simp only [W, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, h1, smul_eq_mul]; ring
  have hcol : (fun _ ↦ 1) ᵥ* W = fun _ ↦ 1 := by
    ext j; have h1 := congrFun hone_avg j
    simp only [W, Matrix.vecMul_add, Matrix.vecMul_smul, Matrix.vecMul_one, Pi.add_apply,
      Pi.smul_apply, h1, smul_eq_mul]; ring
  have hsub : W - avgMatrix N = lam • (1 - avgMatrix N) := by
    ext i j; simp only [W, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
  have hproj_le : Matrix.spectralNorm ((1 : Matrix (Fin N) (Fin N) ℝ) - avgMatrix N) ≤ 1 := by
    refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ ?_
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    set xbar : ℝ := (N : ℝ)⁻¹ * ∑ j : Fin N, x.ofLp j
    have hcoord : ∀ i : Fin N,
        (((1 - avgMatrix N : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin x).ofLp i) =
          x.ofLp i - xbar := fun i ↦ by
      change ((1 - avgMatrix N) *ᵥ x.ofLp) i = x.ofLp i - xbar
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply]
      congr 1; simp [Matrix.mulVec, dotProduct, avgMatrix_apply, xbar, Finset.mul_sum]
    have hexp : ∑ i : Fin N, (x.ofLp i - xbar) ^ 2 =
        (∑ i : Fin N, (x.ofLp i) ^ 2) - (N : ℝ) * xbar ^ 2 := by
      have hsum : ∑ i : Fin N, x.ofLp i = (N : ℝ) * xbar := by simp only [xbar]; field_simp [hN]
      calc ∑ i : Fin N, (x.ofLp i - xbar) ^ 2 =
            ∑ i : Fin N, ((x.ofLp i) ^ 2 - 2 * xbar * x.ofLp i + xbar ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : Fin N, (x.ofLp i) ^ 2) - 2 * xbar * (∑ i : Fin N, x.ofLp i) +
              (N : ℝ) * xbar ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = (∑ i : Fin N, (x.ofLp i) ^ 2) - (N : ℝ) * xbar ^ 2 := by rw [hsum]; ring
    have hle : ∑ i : Fin N,
          ‖(((1 - avgMatrix N : Matrix (Fin N) (Fin N) ℝ).toEuclideanLin x).ofLp i)‖ ^ 2 =
          ∑ i : Fin N, (x.ofLp i - xbar) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i, Real.norm_eq_abs, sq_abs]
    have hx_norm : ∑ i : Fin N, ‖x.ofLp i‖ ^ 2 = ∑ i : Fin N, (x.ofLp i) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hle, hx_norm, hexp]; nlinarith [sq_nonneg xbar, Nat.cast_nonneg (α := ℝ) N]
  have hspec_le : Matrix.spectralNorm (W - avgMatrix N) ≤ lam := by
    rw [hsub, Matrix.spectralNorm_smul, abs_of_nonneg hlam0]
    exact (mul_le_mul_of_nonneg_left hproj_le hlam0).trans_eq (mul_one lam)
  exact ⟨hcompat, ⟨hrow, hcol, hspec_le.trans_lt hlam1⟩, hspec_le⟩

/-- Exact spectral norm `lam` of `(1 - lam) • avgMatrix N + lam • 1 - avgMatrix N`. -/
theorem spectralNorm_convex_avgMatrix_eq {N : ℕ} (hN2 : 2 ≤ N) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) :
    Matrix.spectralNorm
      (((1 - lam) • avgMatrix N + lam • (1 : Matrix (Fin N) (Fin N) ℝ)) - avgMatrix N) = lam := by
  have : NeZero N := ⟨by omega⟩
  refine le_antisymm (isMixingMatrix_convex_avgMatrix N hlam0 hlam1).2.2 ?_
  set W : Matrix (Fin N) (Fin N) ℝ := (1 - lam) • avgMatrix N + lam • 1
  let i₀ : Fin N := ⟨0, by omega⟩; let i₁ : Fin N := ⟨1, by omega⟩
  have hi01 : i₀ ≠ i₁ := fun h ↦ by have hv := congrArg Fin.val h; simp [i₀, i₁] at hv
  let u : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 fun i ↦ if i = i₀ then 1 else if i = i₁ then -1 else 0
  have hsum_u : ∑ j : Fin N, u.ofLp j = 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i₁⟩)]
    have hrest : ∑ j ∈ (Finset.univ.erase i₀).erase i₁, u.ofLp j = 0 :=
      Finset.sum_eq_zero fun j hj ↦ by
        simp [u, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1, (Finset.mem_erase.mp hj).1]
    simp [u, hi01.symm, hrest]
  have hu_pos : 0 < ‖u‖ := by
    rw [norm_pos_iff]; intro h0
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin N) ↦ v i₀) h0; simp [u] at hc
  have hact : (W - avgMatrix N).toEuclideanLin u = lam • u := by
    ext i; change ((W - avgMatrix N) *ᵥ u.ofLp) i = lam * u.ofLp i
    have havg : (avgMatrix N *ᵥ u.ofLp) i = 0 := by
      simp [Matrix.mulVec, dotProduct, avgMatrix_apply, ← Finset.mul_sum, hsum_u]
    simp only [W, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.sub_apply, Pi.add_apply, Pi.smul_apply, havg, smul_eq_mul]; ring
  have hbd := Matrix.norm_toEuclideanLin_le_spectralNorm (W - avgMatrix N) u
  rw [hact, norm_smul, Real.norm_of_nonneg hlam0] at hbd
  exact le_of_mul_le_mul_right hbd hu_pos

/-- The complete graph `⊤ : SimpleGraph (Fin N)` is connected for `NeZero N`. -/
theorem connected_completeGraph {N : ℕ} [NeZero N] :
    (⊤ : SimpleGraph (Fin N)).Connected := ⟨fun i j ↦ by
  by_cases hij : i = j
  · subst hij; exact SimpleGraph.Reachable.refl i
  · exact SimpleGraph.Adj.reachable (by simp [hij])⟩

private lemma hasGradientAt_oneDim_shift (c : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - c) ^ 2 / 2)
      ((x 0 - c) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) x := by
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hinner : ∀ h : EuclideanSpace ℝ (Fin 1), ⟪(x 0 - c) • u, h⟫_ℝ = (x 0 - c) * h 0 := fun h ↦ by
    rw [inner_smul_left, RCLike.conj_to_real, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, u]
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε; rw [Metric.eventually_nhds_iff]; refine ⟨2 * ε, by positivity, fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  have hdiff : ((x + h) 0 - c) ^ 2 / 2 - (x 0 - c) ^ 2 / 2 - ⟪(x 0 - c) • u, h⟫_ℝ =
      (h 0) ^ 2 / 2 := by rw [hinner h, PiLp.add_apply]; ring
  have hnorm_sq : ‖h‖ ^ 2 = (h 0) ^ 2 := by rw [EuclideanSpace.norm_sq_eq]; simp [sq]
  rw [hdiff, Real.norm_of_nonneg (by positivity), ← hnorm_sq]; nlinarith [norm_nonneg h]

private lemma standing_oneDim_shift (c : ℝ) :
    ConvexOn ℝ Set.univ (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - c) ^ 2 / 2) ∧
      IsLSmooth 1 (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - c) ^ 2 / 2) ∧
      IsCoercive (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - c) ^ 2 / 2) := by
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))
  have hu : ‖u‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [EuclideanSpace.norm_sq_eq]; simp [u])
  refine ⟨⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩, ?_, ?_⟩
  · simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply]
    have hdiff : a * ((x 0 - c) ^ 2 / 2) + b * ((y 0 - c) ^ 2 / 2) -
        (a * x 0 + b * y 0 - c) ^ 2 / 2 = a * b * (x 0 - y 0) ^ 2 / 2 := by
      rw [show a = 1 - b by linarith]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x 0 - y 0))]
  · have hgrad : ∀ z, gradient (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y 0 - c) ^ 2 / 2) z =
        (z 0 - c) • u := fun z ↦ (hasGradientAt_oneDim_shift c z).gradient
    refine ⟨zero_lt_one, fun z ↦ (hasGradientAt_oneDim_shift c z).differentiableAt, fun x y ↦ ?_⟩
    have hxy : |x 0 - y 0| = ‖x - y‖ := (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
      (by rw [sq_abs, EuclideanSpace.norm_sq_eq]; simp [sq])
    rw [hgrad x, hgrad y, ← sub_smul, norm_smul, Real.norm_eq_abs, one_mul,
      show (x 0 - c) - (y 0 - c) = x 0 - y 0 by ring, hu, mul_one, hxy]
  · rw [isCoercive_iff_forall_exists]; intro M
    refine ⟨|c| + Real.sqrt (2 * max M 0) + 1, fun x hx ↦ ?_⟩
    have hx0 : ‖x‖ = |x 0| := (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
      (by rw [EuclideanSpace.norm_sq_eq, sq_abs]; simp [sq])
    rw [hx0] at hx
    have hsq : 2 * max M 0 ≤ (x 0 - c) ^ 2 := by
      rw [← sq_abs (x 0 - c)]
      exact (Real.sq_sqrt (by positivity)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _)
          (by linarith [abs_sub_abs_le_abs_sub (x 0) c] : Real.sqrt (2 * max M 0) ≤ |x 0 - c|) 2)
    linarith [le_max_left M 0]

private lemma metropolisWeights_two_eq :
    let W := metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2
    W 0 0 = 2 / 3 ∧ W 0 1 = 1 / 3 ∧ W 1 0 = 1 / 3 ∧ W 1 1 = 2 / 3 ∧
      Matrix.spectralNorm (W - avgMatrix 2) = 1 / 3 := by
  dsimp only; have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hdeg0 : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
  have hdeg1 : (⊤ : SimpleGraph (Fin 2)).degree 1 = 1 := by decide
  have hw01 : metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2 0 1 = 1 / 3 := by
    rw [metropolisWeights_apply_of_ne (⊤ : SimpleGraph (Fin 2)) 2 h01]
    simp only [show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by simp [h01], ↓reduceIte, hdeg0, hdeg1]
    norm_num
  have hw10 : metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2 1 0 = 1 / 3 := by
    rw [metropolisWeights_apply_of_ne (⊤ : SimpleGraph (Fin 2)) 2 h01.symm]
    simp only [show (⊤ : SimpleGraph (Fin 2)).Adj 1 0 by simp [h01.symm], ↓reduceIte, hdeg0, hdeg1]
    norm_num
  have hw00 : metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2 0 0 = 2 / 3 := by
    have hrow := congrFun (metropolisWeights_mulVec_one (⊤ : SimpleGraph (Fin 2)) 2) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_one] at hrow; linarith
  have hw11 : metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2 1 1 = 2 / 3 := by
    have hrow := congrFun (metropolisWeights_mulVec_one (⊤ : SimpleGraph (Fin 2)) 2) 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_one] at hrow; linarith
  have hW_eq : metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2 =
      (1 - (1 / 3 : ℝ)) • avgMatrix 2 + (1 / 3 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j; fin_cases i <;> fin_cases j
    · change metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2 0 0 = _
      rw [hw00]; simp [avgMatrix_apply]; norm_num
    · change metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2 0 1 = _
      rw [hw01]; simp [avgMatrix_apply]; norm_num
    · change metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2 1 0 = _
      rw [hw10]; simp [avgMatrix_apply]; norm_num
    · change metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2 1 1 = _
      rw [hw11]; simp [avgMatrix_apply]; norm_num
  have hspec : Matrix.spectralNorm
      (metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2 - avgMatrix 2) = 1 / 3 := by
    rw [hW_eq]; exact spectralNorm_convex_avgMatrix_eq (by decide) (by norm_num) (by norm_num)
  exact ⟨hw00, hw01, hw10, hw11, hspec⟩

private lemma two_by_one_entry_le_spectralNorm (A : Matrix (Fin 2) (Fin 1) ℝ) (i : Fin 2) :
    |A i 0| ≤ Matrix.spectralNorm A := by
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have he : ‖e‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [EuclideanSpace.norm_sq_eq]; simp [e])
  have hbd := Matrix.norm_toEuclideanLin_le_spectralNorm A e; rw [he, mul_one] at hbd
  have hi : |A i 0| ≤ ‖A.toEuclideanLin e‖ := by
    refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp ?_
    rw [sq_abs, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : ‖(A.toEuclideanLin e).ofLp 0‖ ^ 2 = (A 0 0) ^ 2 := by
      change ‖(A *ᵥ e.ofLp) 0‖ ^ 2 = (A 0 0) ^ 2; simp [Matrix.mulVec, dotProduct, e]
    have h1 : ‖(A.toEuclideanLin e).ofLp 1‖ ^ 2 = (A 1 0) ^ 2 := by
      change ‖(A *ᵥ e.ofLp) 1‖ ^ 2 = (A 1 0) ^ 2; simp [Matrix.mulVec, dotProduct, e]
    rw [h0, h1]; fin_cases i
    · change (A 0 0) ^ 2 ≤ (A 0 0) ^ 2 + (A 1 0) ^ 2; linarith [sq_nonneg (A 1 0)]
    · change (A 1 0) ^ 2 ≤ (A 0 0) ^ 2 + (A 1 0) ^ 2; linarith [sq_nonneg (A 0 0)]
  exact hi.trans hbd

private lemma tendsto_entry_of_tendsto_spectralNorm {u : ℕ → Matrix (Fin 2) (Fin 1) ℝ}
    (h : Tendsto (fun k ↦ Matrix.spectralNorm (u k)) atTop (nhds 0)) (i : Fin 2) :
    Tendsto (fun k ↦ u k i 0) atTop (nhds 0) :=
  squeeze_zero_norm
    (fun k ↦ by rw [Real.norm_eq_abs]; exact two_by_one_entry_le_spectralNorm (u k) i) h

private lemma tendsto_linear_rec_oneDim {y d : ℕ → ℝ} {b L_lim : ℝ}
    (hb : |b| < 1) (hy : ∀ k, y (k + 1) = d k + b * y k)
    (hd : Tendsto d atTop (nhds L_lim)) :
    Tendsto y atTop (nhds (L_lim / (1 - b))) := by
  have h1mb : 1 - b ≠ 0 := fun h0 ↦
    lt_irrefl (1 : ℝ) (by rw [show b = 1 by linarith, abs_one] at hb; exact hb)
  let e : ℕ → ℝ := fun k ↦ |y k - L_lim / (1 - b)|; let ω : ℕ → ℝ := fun k ↦ |d k - L_lim|
  have hrec : ∀ k, e (k + 1) ≤ |b| * e k + ω k := fun k ↦ by
    dsimp only [e, ω]
    have hid : y (k + 1) - L_lim / (1 - b) = (d k - L_lim) + b * (y k - L_lim / (1 - b)) := by
      rw [hy k]; field_simp [h1mb]; ring
    rw [hid]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul, add_comm])
  have hiter : ∀ k, e k ≤ |b| ^ k * e 0 + ∑ j ∈ Finset.range k, |b| ^ (k - 1 - j) * ω j := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hstep := (hrec k).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left ih (abs_nonneg b)) (ω k))
      rw [Finset.sum_range_succ]
      have hmul_sum : |b| * ∑ j ∈ Finset.range k, |b| ^ (k - 1 - j) * ω j =
          ∑ j ∈ Finset.range k, |b| ^ (k - j) * ω j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j < k := Finset.mem_range.mp hj
        rw [show |b| * (|b| ^ (k - 1 - j) * ω j) = |b| ^ (k - 1 - j + 1) * ω j by
          rw [pow_succ]; ring, show k - 1 - j + 1 = k - j by omega]
      have hpow : |b| * (|b| ^ k * e 0) = |b| ^ (k + 1) * e 0 := by rw [pow_succ]; ring
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
      linarith [mul_add |b| (|b| ^ k * e 0) (∑ j ∈ Finset.range k, |b| ^ (k - 1 - j) * ω j)]
  have hω0 : Tendsto ω atTop (nhds 0) := by
    simpa [ω, Real.norm_eq_abs] using (hd.sub_const L_lim).norm
  have he0 : Tendsto e atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε; have hpos : 0 < 1 - |b| := sub_pos.mpr hb
    rcases (Metric.tendsto_atTop.mp hω0) ((1 - |b|) * (ε / 3)) (by positivity) with ⟨K, hK⟩
    have hpow0 : Tendsto (fun m : ℕ ↦ |b| ^ m) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg b) hb
    let M : ℝ := e 0 + ∑ j ∈ Finset.range K, ω j + 1
    have hM : 0 < M := by
      have : 0 ≤ e 0 := abs_nonneg _
      have : 0 ≤ ∑ j ∈ Finset.range K, ω j := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      linarith
    rcases (Metric.tendsto_atTop.mp hpow0) (ε / (3 * M)) (by positivity) with ⟨K₂, hK₂⟩
    refine ⟨K + K₂, fun k hk ↦ ?_⟩; rw [dist_zero_right, Real.norm_of_nonneg (abs_nonneg _)]
    have hsplit : ∑ j ∈ Finset.range k, |b| ^ (k - 1 - j) * ω j =
        ∑ j ∈ Finset.range K, |b| ^ (k - 1 - j) * ω j +
          ∑ j ∈ Finset.Ico K k, |b| ^ (k - 1 - j) * ω j :=
      (Finset.sum_range_add_sum_Ico _ (by omega : K ≤ k)).symm
    have hhead : |b| ^ k * e 0 + ∑ j ∈ Finset.range K, |b| ^ (k - 1 - j) * ω j ≤ |b| ^ K₂ * M := by
      have hsum_early : ∑ j ∈ Finset.range K, |b| ^ (k - 1 - j) * ω j ≤
          |b| ^ K₂ * ∑ j ∈ Finset.range K, ω j := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
        have hjk : j < K := Finset.mem_range.mp hj
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (abs_nonneg b) hb.le (by omega))
          (abs_nonneg _)
      have hb_k : |b| ^ k ≤ |b| ^ K₂ := pow_le_pow_of_le_one (abs_nonneg b) hb.le (by omega)
      calc |b| ^ k * e 0 + ∑ j ∈ Finset.range K, |b| ^ (k - 1 - j) * ω j ≤
            |b| ^ K₂ * e 0 + |b| ^ K₂ * ∑ j ∈ Finset.range K, ω j :=
          add_le_add (mul_le_mul_of_nonneg_right hb_k (abs_nonneg _)) hsum_early
        _ ≤ |b| ^ K₂ * M := by dsimp only [M]; nlinarith [pow_nonneg (abs_nonneg b) K₂]
    have htail : ∑ j ∈ Finset.Ico K k, |b| ^ (k - 1 - j) * ω j ≤ ε / 3 := by
      have hbound_ω : ∀ j ∈ Finset.Ico K k, ω j ≤ (1 - |b|) * (ε / 3) := fun j hj ↦ by
        have hd_lt := hK j (Finset.mem_Ico.mp hj).1
        rw [dist_zero_right, Real.norm_of_nonneg (abs_nonneg _)] at hd_lt; exact hd_lt.le
      have hgeom : ∑ j ∈ Finset.Ico K k, |b| ^ (k - 1 - j) ≤ 1 / (1 - |b|) := by
        have hsub_sum :
            ∑ j ∈ Finset.Ico K k, |b| ^ (k - 1 - j) ≤ ∑ i ∈ Finset.range k, |b| ^ i := by
          rw [← Finset.sum_range_reflect (fun i ↦ |b| ^ i) k]
          exact Finset.sum_le_sum_of_subset_of_nonneg
            (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
            fun _ _ _ ↦ pow_nonneg (abs_nonneg b) _
        refine hsub_sum.trans ?_
        have htel : (1 - |b|) * ∑ i ∈ Finset.range k, |b| ^ i = 1 - |b| ^ k := by
          have h := geom_sum_mul_neg |b| k; linarith
        rw [le_div_iff₀ hpos, mul_comm]; linarith [pow_nonneg (abs_nonneg b) k]
      calc ∑ j ∈ Finset.Ico K k, |b| ^ (k - 1 - j) * ω j ≤
            ∑ j ∈ Finset.Ico K k, |b| ^ (k - 1 - j) * ((1 - |b|) * (ε / 3)) :=
          Finset.sum_le_sum fun j hj ↦
            mul_le_mul_of_nonneg_left (hbound_ω j hj) (pow_nonneg (abs_nonneg b) _)
        _ = (∑ j ∈ Finset.Ico K k, |b| ^ (k - 1 - j)) * ((1 - |b|) * (ε / 3)) :=
          (Finset.sum_mul _ _ _).symm
        _ ≤ (1 / (1 - |b|)) * ((1 - |b|) * (ε / 3)) :=
          mul_le_mul_of_nonneg_right hgeom (by positivity)
        _ = ε / 3 := by field_simp [hpos.ne']
    have hK2_lt : |b| ^ K₂ * M < ε / 3 := by
      have hd_lt := hK₂ K₂ le_rfl
      rw [dist_zero_right, Real.norm_of_nonneg (pow_nonneg (abs_nonneg b) K₂)] at hd_lt
      have hmul := mul_lt_mul_of_pos_right hd_lt hM
      have hcancel : (ε / (3 * M)) * M = ε / 3 := by field_simp [hM.ne']
      linarith
    linarith [hiter k, hsplit]
  rw [Metric.tendsto_atTop] at he0 ⊢; intro ε hε; rcases he0 ε hε with ⟨K, hK⟩
  refine ⟨K, fun k hk ↦ ?_⟩; have hk' := hK k hk
  rw [dist_zero_right, Real.norm_of_nonneg (abs_nonneg _)] at hk'; simpa [Real.dist_eq, e] using hk'

end QuadraticHelpers

/-! ### 2. Counterexample 3a: Positivity of Printed `a₁` Formula -/

section PrintedA1Formula

/-- In the small-gain parameter regime of `appendix.tex` lines 180–217 (`0 < N`, `0 ≤ lam < 1`,
`0 < L`, `0 < α_max`, `0 ≤ r_α`, `0 < β_max`, `0 ≤ r_β`, `β_max * (1 + r_β) < 1`,
`lam + lam ^ 2 * L * α_max * (1 + r_α) < 1`, and `ρ_xz * ρ_zx < 1`), the printed quadratic
coefficient `a₁ = (1 / 2) * (1 + 1 / (√N * β_max) + L) + r_β * μ_sr + L * μ_xr` (`appendix.tex`
line 318) is strictly positive, so the inequality `a₁ < 0` in `appendix.tex` line 337 has no
solutions as printed. -/
theorem appendix_a1_formula_pos {N : ℕ} (hN : 0 < N) {lam L α_max r_α β_max r_β : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hL : 0 < L) (hα : 0 < α_max) (hrα : 0 ≤ r_α)
    (hβ : 0 < β_max) (hrβ : 0 ≤ r_β) (hlam_s : β_max * (1 + r_β) < 1)
    (hlam_z : lam + lam ^ 2 * L * α_max * (1 + r_α) < 1) :
    let lam_s := β_max * (1 + r_β)
    let lam_z := lam + lam ^ 2 * L * α_max * (1 + r_α)
    let ρ_xz := (Real.sqrt 2 / (1 - lam)) * lam * α_max * (1 + r_α)
    let ρ_xr := (Real.sqrt 2 / (1 - lam)) * lam * r_α
    let ρ_zx := (Real.sqrt 2 / (1 - lam_z)) * lam * L * (lam + 1)
    let ρ_zr := (Real.sqrt 2 / (1 - lam_z)) * (lam * L * (lam * r_α + 1) + 2 * lam)
    let μ_sr := (Real.sqrt 2 / (1 - lam_s)) * (2 + r_β)
    let μ_xr := (ρ_xz * ρ_zr + ρ_xr) / (1 - ρ_xz * ρ_zx)
    ρ_xz * ρ_zx < 1 →
      0 < (1 / 2) * (1 + 1 / (Real.sqrt N * β_max) + L) + r_β * μ_sr + L * μ_xr := by
  dsimp only; intro hsg
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam1
  have h1ms : 0 < 1 - β_max * (1 + r_β) := sub_pos.mpr hlam_s
  have h1mz : 0 < 1 - (lam + lam ^ 2 * L * α_max * (1 + r_α)) := sub_pos.mpr hlam_z
  have h1msg : 0 < 1 - ((Real.sqrt 2 / (1 - lam)) * lam * α_max * (1 + r_α)) *
      ((Real.sqrt 2 / (1 - (lam + lam ^ 2 * L * α_max * (1 + r_α)))) * lam * L * (lam + 1)) :=
    sub_pos.mpr hsg
  have hterm1 : 0 < (1 / 2) * (1 + 1 / (Real.sqrt N * β_max) + L) := by positivity
  have hterm2 : 0 ≤ r_β * ((Real.sqrt 2 / (1 - β_max * (1 + r_β))) * (2 + r_β)) := by positivity
  have hterm3 : 0 ≤ L * ((((Real.sqrt 2 / (1 - lam)) * lam * α_max * (1 + r_α)) *
      ((Real.sqrt 2 / (1 - (lam + lam ^ 2 * L * α_max * (1 + r_α)))) *
        (lam * L * (lam * r_α + 1) + 2 * lam)) + (Real.sqrt 2 / (1 - lam)) * lam * r_α) /
      (1 - ((Real.sqrt 2 / (1 - lam)) * lam * α_max * (1 + r_α)) *
        ((Real.sqrt 2 / (1 - (lam + lam ^ 2 * L * α_max * (1 + r_α)))) *
          lam * L * (lam + 1)))) := by positivity
  linarith

end PrintedA1Formula

/-! ### 3. Counterexample 2: Non-Vanishing `s`-Consensus Violation Under Gradient Heterogeneity -/

section NonVanishingSViolation

/-- Two-agent heterogeneous quadratic objectives `f₀(x) = (x₀ - 1)² / 2` and
`f₁(x) = (x₀ + 1)² / 2` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def hetQuadObj : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
  fun i x ↦ if i = 0 then (x 0 - 1) ^ 2 / 2 else (x 0 + 1) ^ 2 / 2

/-- Definitional expansion of `hetQuadObj`. -/
theorem hetQuadObj_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    hetQuadObj i x = if i = 0 then (x 0 - 1) ^ 2 / 2 else (x 0 + 1) ^ 2 / 2 := rfl

@[simp, grind =] theorem hetQuadObj_zero_apply (x : EuclideanSpace ℝ (Fin 1)) :
    hetQuadObj 0 x = (x 0 - 1) ^ 2 / 2 := rfl

@[simp, grind =] theorem hetQuadObj_one_apply (x : EuclideanSpace ℝ (Fin 1)) :
    hetQuadObj 1 x = (x 0 + 1) ^ 2 / 2 := rfl

private lemma hetQuadObj_standing :
    (∀ i, ConvexOn ℝ Set.univ (hetQuadObj i) ∧ IsLSmooth 1 (hetQuadObj i) ∧
      IsCoercive (hetQuadObj i)) ∧
      IsMinOn (globalObj hetQuadObj) Set.univ 0 ∧ globalObj hetQuadObj 0 = 1 / 2 ∧
      (∀ x, gradient (hetQuadObj 0) x = (x 0 - 1) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) ∧
      (∀ x, gradient (hetQuadObj 1) x = (x 0 + 1) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) := by
  have hf1 : hetQuadObj 1 = fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - (-1)) ^ 2 / 2 := by
    ext x; simp [hetQuadObj_def, sub_neg_eq_add]
  refine ⟨?_, ?_, ?_, fun x ↦ (hasGradientAt_oneDim_shift 1 x).gradient, fun x ↦ ?_⟩
  · intro i; fin_cases i
    · exact standing_oneDim_shift 1
    · change ConvexOn ℝ Set.univ (hetQuadObj 1) ∧ IsLSmooth 1 (hetQuadObj 1) ∧
        IsCoercive (hetQuadObj 1)
      rw [hf1]; exact standing_oneDim_shift (-1)
  · intro y _; change globalObj hetQuadObj 0 ≤ globalObj hetQuadObj y
    rw [globalObj_def, globalObj_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [hetQuadObj_zero_apply, hetQuadObj_one_apply, PiLp.zero_apply]
    nlinarith [sq_nonneg (y 0)]
  · rw [globalObj_def, Fin.sum_univ_two]
    simp only [hetQuadObj_zero_apply, hetQuadObj_one_apply, PiLp.zero_apply]; norm_num
  · rw [hf1]; simpa [sub_neg_eq_add] using (hasGradientAt_oneDim_shift (-1) x).gradient

private lemma hetQuadObj_consensus_rec {W : Matrix (Fin 2) (Fin 2) ℝ}
    {α : ℕ → Fin 2 → ℝ} (β : Fin 2 → ℝ) (hβ₀ : |β 0| < 1) (hβ₁ : |β 1| < 1)
    {X₀ : Matrix (Fin 2) (Fin 1) ℝ} :
    let st := dcGradIter hetQuadObj W α (fun _ ↦ β) X₀
    Tendsto (fun k ↦ Matrix.spectralNorm (consensusViolation (st k).x)) atTop (nhds 0) →
      Tendsto (fun k ↦ Matrix.spectralNorm (rowMean (gradMatrix hetQuadObj (st k).x)))
        atTop (nhds 0) →
      Tendsto (fun k ↦ (st k).s 0 0) atTop (nhds (1 / (1 - β 0))) ∧
        Tendsto (fun k ↦ (st k).s 1 0) atTop (nhds (-1 / (1 - β 1))) := by
  dsimp only; set st := dcGradIter hetQuadObj W α (fun _ ↦ β) X₀
  obtain ⟨-, -, -, hg0, hg1⟩ := hetQuadObj_standing; intro hx_cv hg_rm
  have hxbar : Tendsto (fun k ↦ rowMean (st k).x 0 0) atTop (nhds 0) := by
    have hrm_eq :
        ∀ k, rowMean (gradMatrix hetQuadObj (st k).x) 0 0 = rowMean (st k).x 0 0 := fun k ↦ by
      rw [rowMean_apply, rowMean_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      have h0 : gradMatrix hetQuadObj (st k).x 0 0 = (st k).x 0 0 - 1 := by
        change (rowVec (gradMatrix hetQuadObj (st k).x) 0) 0 = (st k).x 0 0 - 1
        rw [rowVec_gradMatrix, hg0]; simp [rowVec_apply]
      have h1 : gradMatrix hetQuadObj (st k).x 1 0 = (st k).x 1 0 + 1 := by
        change (rowVec (gradMatrix hetQuadObj (st k).x) 1) 0 = (st k).x 1 0 + 1
        rw [rowVec_gradMatrix, hg1]; simp [rowVec_apply]
      rw [h0, h1]; ring
    exact (tendsto_entry_of_tendsto_spectralNorm hg_rm 0).congr hrm_eq
  have hx0 : Tendsto (fun k ↦ (st k).x 0 0) atTop (nhds 0) := by
    simpa [consensusViolation_apply] using (tendsto_entry_of_tendsto_spectralNorm hx_cv 0).add hxbar
  have hx1 : Tendsto (fun k ↦ (st k).x 1 0) atTop (nhds 0) := by
    have hxbar1 : Tendsto (fun k ↦ rowMean (st k).x 1 0) atTop (nhds 0) :=
      hxbar.congr fun k ↦ by rw [rowMean_apply, rowMean_apply]
    simpa [consensusViolation_apply] using
      (tendsto_entry_of_tendsto_spectralNorm hx_cv 1).add hxbar1
  have hrec0 : ∀ k, (st (k + 1)).s 0 0 = (1 - (st (k + 1)).x 0 0) + β 0 * (st k).s 0 0 := fun k ↦ by
    have hmat : (st (k + 1)).s =
        -gradMatrix hetQuadObj (st (k + 1)).x + Matrix.diagonal β * (st k).s :=
      dcGradIter_succ_s hetQuadObj W α (fun _ ↦ β) X₀ k
    have h0 : gradMatrix hetQuadObj (st (k + 1)).x 0 0 = (st (k + 1)).x 0 0 - 1 := by
      change (rowVec (gradMatrix hetQuadObj (st (k + 1)).x) 0) 0 = (st (k + 1)).x 0 0 - 1
      rw [rowVec_gradMatrix, hg0]; simp [rowVec_apply]
    rw [hmat]; simp only [Matrix.add_apply, Matrix.neg_apply, h0, Matrix.diagonal_mul]; ring
  have hrec1 :
      ∀ k, (st (k + 1)).s 1 0 = (-1 - (st (k + 1)).x 1 0) + β 1 * (st k).s 1 0 := fun k ↦ by
    have hmat : (st (k + 1)).s =
        -gradMatrix hetQuadObj (st (k + 1)).x + Matrix.diagonal β * (st k).s :=
      dcGradIter_succ_s hetQuadObj W α (fun _ ↦ β) X₀ k
    have h1 : gradMatrix hetQuadObj (st (k + 1)).x 1 0 = (st (k + 1)).x 1 0 + 1 := by
      change (rowVec (gradMatrix hetQuadObj (st (k + 1)).x) 1) 0 = (st (k + 1)).x 1 0 + 1
      rw [rowVec_gradMatrix, hg1]; simp [rowVec_apply]
    rw [hmat]; simp only [Matrix.add_apply, Matrix.neg_apply, h1, Matrix.diagonal_mul]; ring
  refine ⟨tendsto_linear_rec_oneDim (y := fun k ↦ (st k).s 0 0)
      (d := fun k ↦ 1 - (st (k + 1)).x 0 0) hβ₀ hrec0 ?_,
    tendsto_linear_rec_oneDim (y := fun k ↦ (st k).s 1 0)
      (d := fun k ↦ -1 - (st (k + 1)).x 1 0) hβ₁ hrec1 ?_⟩
  · simpa using (hx0.comp (tendsto_add_atTop_nat 1)).const_sub 1
  · simpa using (hx1.comp (tendsto_add_atTop_nat 1)).const_sub (-1)

/-- **Counterexample 2a (Direct closed-form trajectory under `avgMatrix 2`)**: on the connected
two-agent graph `⊤ : SimpleGraph (Fin 2)` with compatible mixing matrix `W = avgMatrix 2`,
`1`-smooth coercive convex objectives `hetQuadObj`, global minimizer `xStar = 0`, any positive
agent-uniform step-size sequence `α k > 0`, `β = 0`, and initial state `X₀ = 0`, all iterates
remain at `(st k).x = 0` and `(st (k + 1)).z = 0`, yet `consensusViolation (st k).s` has constant
spectral and Frobenius norm `√2` for all `k` and does not converge to `0`. -/
theorem not_tendsto_consensusViolation_s_avgMatrix (α₀ : ℕ → ℝ) (hα : ∀ k, 0 < α₀ k) :
    let G := (⊤ : SimpleGraph (Fin 2))
    let W := avgMatrix 2
    let α : ℕ → Fin 2 → ℝ := fun k _ ↦ α₀ k
    let st := dcGradIter hetQuadObj W α (fun _ _ ↦ 0) 0
    G.Connected ∧ IsCompatibleMixingMatrix G W ∧ IsMixingMatrix W ∧ (∀ k i, 0 < α k i) ∧
      (∀ i, ConvexOn ℝ Set.univ (hetQuadObj i) ∧ IsLSmooth 1 (hetQuadObj i) ∧
        IsCoercive (hetQuadObj i)) ∧
      IsMinOn (globalObj hetQuadObj) Set.univ 0 ∧ (∀ k, (st k).x = 0) ∧
      (∀ k, Matrix.spectralNorm (consensusViolation (st k).s) = Real.sqrt 2 ∧
        ‖consensusViolation (st k).s‖ = Real.sqrt 2) ∧
      ¬ Tendsto (fun k ↦ Matrix.spectralNorm (consensusViolation (st k).s)) atTop (nhds 0) ∧
      ¬ Tendsto (fun k ↦ ‖consensusViolation (st k).s‖) atTop (nhds 0) := by
  dsimp only; set G := (⊤ : SimpleGraph (Fin 2)); set W := avgMatrix 2
  let α : ℕ → Fin 2 → ℝ := fun k _ ↦ α₀ k
  set st := dcGradIter hetQuadObj W α (fun _ _ ↦ 0) 0
  obtain ⟨hstand, hmin, -, hg0, hg1⟩ := hetQuadObj_standing
  have hmix_pack := isMixingMatrix_convex_avgMatrix 2 (lam := 0) le_rfl zero_lt_one
  rw [show (1 - (0 : ℝ)) • avgMatrix 2 + (0 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = W by
    simp [W]] at hmix_pack
  let S₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  have hg_zero : gradMatrix hetQuadObj 0 = -S₀ := by
    ext i j; fin_cases j; fin_cases i
    · change (rowVec (gradMatrix hetQuadObj 0) 0) 0 = (-S₀) 0 0
      rw [rowVec_gradMatrix, rowVec_zero, hg0 0]; simp [S₀]
    · change (rowVec (gradMatrix hetQuadObj 0) 1) 0 = (-S₀) 1 0
      rw [rowVec_gradMatrix, rowVec_zero, hg1 0]; simp [S₀]
  have hWS₀ : W * S₀ = 0 := by
    ext i j; fin_cases j; simp [W, S₀, Matrix.mul_apply, avgMatrix_apply, Fin.sum_univ_two]
  have htraj : ∀ k, (st k).x = 0 ∧ (st k).s = S₀ ∧ (k = 0 ∧ (st k).z = S₀ ∨ (st k).z = 0) := by
    intro k; induction k with
    | zero => refine ⟨rfl, ?_, Or.inl ⟨rfl, ?_⟩⟩ <;> simp [st, hg_zero]
    | succ k ih =>
      rcases ih with ⟨hxk, hsk, hzk⟩
      have hx_succ : (st (k + 1)).x = 0 := by
        rw [dcGradIter_succ_x, hxk, zero_add]
        rcases hzk with ⟨rfl, hz0⟩ | hz0
        · rw [hz0, show Matrix.diagonal (α 0) * S₀ = α₀ 0 • S₀ from by
              ext i j; simp [Matrix.diagonal_mul, α], Matrix.mul_smul, hWS₀, smul_zero]
        · rw [hz0, Matrix.mul_zero, Matrix.mul_zero]
      have hs_succ : (st (k + 1)).s = S₀ := by
        rw [dcGradIter_succ_s, hx_succ, hg_zero, Matrix.diagonal_zero, Matrix.zero_mul, add_zero,
          neg_neg]
      have hz_succ : (st (k + 1)).z = 0 := by
        rw [dcGradIter_succ_z, hs_succ, hsk, add_sub_cancel_right]
        rcases hzk with ⟨rfl, hz0⟩ | hz0
        · rw [hz0, hWS₀]
        · rw [hz0, Matrix.mul_zero]
      exact ⟨hx_succ, hs_succ, Or.inr hz_succ⟩
  have hcvS₀ : consensusViolation S₀ = S₀ := by
    rw [consensusViolation_def, rowMean_def, show avgMatrix 2 = W from rfl, hWS₀, sub_zero]
  have hfrob : ‖S₀‖ = Real.sqrt 2 := by
    refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
    rw [Real.sq_sqrt zero_le_two, frobenius_norm_sq_eq_sum_rowVec_sq, Fin.sum_univ_two]
    have hr0 : ‖rowVec S₀ 0‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [rowVec_apply, S₀]
    have hr1 : ‖rowVec S₀ 1‖ ^ 2 = 1 := by rw [EuclideanSpace.norm_sq_eq]; simp [rowVec_apply, S₀]
    linarith
  have hspec : Matrix.spectralNorm S₀ = Real.sqrt 2 := by
    refine le_antisymm ((Matrix.spectralNorm_le_frobenius_norm S₀).trans_eq hfrob) ?_
    let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    have he : ‖e‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
      (by rw [EuclideanSpace.norm_sq_eq]; simp [e])
    have hbd := Matrix.norm_toEuclideanLin_le_spectralNorm S₀ e; rw [he, mul_one] at hbd
    have hSe : ‖S₀.toEuclideanLin e‖ = Real.sqrt 2 := by
      refine (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg 2)).mp ?_
      rw [Real.sq_sqrt zero_le_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      have h0 : ‖(S₀.toEuclideanLin e).ofLp 0‖ ^ 2 = 1 := by
        change ‖(S₀ *ᵥ e.ofLp) 0‖ ^ 2 = 1; simp [Matrix.mulVec, dotProduct, S₀, e]
      have h1 : ‖(S₀.toEuclideanLin e).ofLp 1‖ ^ 2 = 1 := by
        change ‖(S₀ *ᵥ e.ofLp) 1‖ ^ 2 = 1; simp [Matrix.mulVec, dotProduct, S₀, e]
      linarith
    linarith
  have hnorms : ∀ k, Matrix.spectralNorm (consensusViolation (st k).s) = Real.sqrt 2 ∧
      ‖consensusViolation (st k).s‖ = Real.sqrt 2 := fun k ↦ by
    rw [(htraj k).2.1, hcvS₀]; exact ⟨hspec, hfrob⟩
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hnot_spec :
      ¬ Tendsto (fun k ↦ Matrix.spectralNorm (consensusViolation (st k).s)) atTop (nhds 0) := by
    intro h0; have heq : (fun k ↦ Matrix.spectralNorm (consensusViolation (st k).s)) =
        fun _ ↦ Real.sqrt 2 := funext fun k ↦ (hnorms k).1
    rw [heq] at h0; exact hsqrt2_ne (tendsto_nhds_unique tendsto_const_nhds h0)
  have hnot_frob : ¬ Tendsto (fun k ↦ ‖consensusViolation (st k).s‖) atTop (nhds 0) := by
    intro h0; have heq : (fun k ↦ ‖consensusViolation (st k).s‖) = fun _ ↦ Real.sqrt 2 :=
      funext fun k ↦ (hnorms k).2
    rw [heq] at h0; exact hsqrt2_ne (tendsto_nhds_unique tendsto_const_nhds h0)
  exact ⟨connected_completeGraph, hmix_pack.1, hmix_pack.2.1, fun k _ ↦ hα k, hstand, hmin,
    fun k ↦ (htraj k).1, hnorms, hnot_spec, hnot_frob⟩

/-- **Counterexample 2b (Universal incompatibility for every mixing matrix and step size)**: for
`hetQuadObj`, ANY mixing matrix `W`, ANY step-size sequence `α`, ANY uniform constant `b` with
`|b| < 1`, and ANY initial state `X₀`, primal consensus and average-gradient stationarity force
`consensusViolation (st k).s 0 0 → 1 / (1 - b) ≠ 0`, so
`Matrix.spectralNorm (consensusViolation (st k).s)` cannot converge to `0`. -/
theorem inconsistent_agreement_claims_heterogeneous (W : Matrix (Fin 2) (Fin 2) ℝ)
    (α : ℕ → Fin 2 → ℝ) {b : ℝ} (hb : |b| < 1) (X₀ : Matrix (Fin 2) (Fin 1) ℝ) :
    let st := dcGradIter hetQuadObj W α (fun _ _ ↦ b) X₀
    Tendsto (fun k ↦ Matrix.spectralNorm (consensusViolation (st k).x)) atTop (nhds 0) →
      Tendsto (fun k ↦ Matrix.spectralNorm (rowMean (gradMatrix hetQuadObj (st k).x)))
        atTop (nhds 0) →
      ¬ Tendsto (fun k ↦ Matrix.spectralNorm (consensusViolation (st k).s)) atTop (nhds 0) := by
  dsimp only; intro hx_cv hg_rm hs_cv
  obtain ⟨hs0_lim, hs1_lim⟩ :=
    hetQuadObj_consensus_rec (W := W) (α := α) (fun _ ↦ b) hb hb (X₀ := X₀) hx_cv hg_rm
  have hcv_lim :
      Tendsto (fun k ↦ consensusViolation (dcGradIter hetQuadObj W α (fun _ _ ↦ b) X₀ k).s 0 0)
        atTop (nhds (1 / (1 - b))) := by
    have hcomb :
        ∀ k, consensusViolation (dcGradIter hetQuadObj W α (fun _ _ ↦ b) X₀ k).s 0 0 =
          (1 / 2) * ((dcGradIter hetQuadObj W α (fun _ _ ↦ b) X₀ k).s 0 0 -
            (dcGradIter hetQuadObj W α (fun _ _ ↦ b) X₀ k).s 1 0) := fun k ↦ by
      rw [consensusViolation_apply, rowMean_apply, Fin.sum_univ_two]; ring
    simp_rw [hcomb]; have hsub := (hs0_lim.sub hs1_lim).const_mul (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) * (1 / (1 - b) - -1 / (1 - b)) = 1 / (1 - b) by ring] at hsub
  have h1mb_pos : 0 < 1 - b := by linarith [(abs_lt.mp hb).2]
  exact div_ne_zero one_ne_zero h1mb_pos.ne'
    (tendsto_nhds_unique hcv_lim (tendsto_entry_of_tendsto_spectralNorm hs_cv 0))

/-- Concrete specialization of `inconsistent_agreement_claims_heterogeneous` on the Metropolis
mixing matrix `W = metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2`, where `0 < λ = 1 / 3 < 1` holds
strictly alongside every standing assumption of `arXiv:2309.12235v1`. -/
theorem inconsistent_agreement_claims_metropolis :
    let G := (⊤ : SimpleGraph (Fin 2))
    let W := metropolisWeights G 2
    G.Connected ∧ IsCompatibleMixingMatrix G W ∧ IsMixingMatrix W ∧
      0 < Matrix.spectralNorm (W - avgMatrix 2) ∧ Matrix.spectralNorm (W - avgMatrix 2) < 1 ∧
      (∀ i, ConvexOn ℝ Set.univ (hetQuadObj i) ∧ IsLSmooth 1 (hetQuadObj i) ∧
        IsCoercive (hetQuadObj i)) ∧
      IsMinOn (globalObj hetQuadObj) Set.univ 0 ∧
      ∀ (α : ℕ → Fin 2 → ℝ) (X₀ : Matrix (Fin 2) (Fin 1) ℝ),
        let st := dcGradIter hetQuadObj W α (fun _ _ ↦ 0) X₀
        ¬ (Tendsto (fun k ↦ Matrix.spectralNorm (consensusViolation (st k).x)) atTop (nhds 0) ∧
            Tendsto (fun k ↦ Matrix.spectralNorm (rowMean (gradMatrix hetQuadObj (st k).x)))
              atTop (nhds 0) ∧
            Tendsto (fun k ↦ Matrix.spectralNorm (consensusViolation (st k).s))
              atTop (nhds 0)) := by
  dsimp only; set G := (⊤ : SimpleGraph (Fin 2)); set W := metropolisWeights G 2
  have hconn : G.Connected := connected_completeGraph
  have hspec : Matrix.spectralNorm (W - avgMatrix 2) = 1 / 3 := metropolisWeights_two_eq.2.2.2.2
  refine ⟨hconn, isCompatibleMixingMatrix_metropolisWeights G 2,
    isMixingMatrix_metropolisWeights G hconn (by norm_num : (0 : ℝ) < 2), by linarith,
    by linarith, hetQuadObj_standing.1, hetQuadObj_standing.2.1, fun α X₀ ⟨hx, hg, hs⟩ ↦ ?_⟩
  exact inconsistent_agreement_claims_heterogeneous W α (by norm_num : |(0 : ℝ)| < 1) X₀ hx hg hs

end NonVanishingSViolation

/-! ### 4. Counterexample 3b: Exponential Divergence Under Unguarded Step Sizes -/

section LargeStepSizeDivergence

/-- Two-agent homogeneous quadratic objectives `f_i(x) = x₀² / 2` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def homQuadObj : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ x ↦ x 0 ^ 2 / 2

/-- Definitional expansion of `homQuadObj`. -/
theorem homQuadObj_def (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    homQuadObj i x = x 0 ^ 2 / 2 := rfl

@[simp, grind =] theorem homQuadObj_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 1)) :
    homQuadObj i x = x 0 ^ 2 / 2 := rfl

private lemma homQuadObj_standing :
    (∀ i, ConvexOn ℝ Set.univ (homQuadObj i) ∧ IsLSmooth 1 (homQuadObj i) ∧
      IsCoercive (homQuadObj i)) ∧
      IsMinOn (globalObj homQuadObj) Set.univ 0 ∧ globalObj homQuadObj 0 = 0 ∧
      (∀ i x, gradient (homQuadObj i) x =
        x 0 • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))) := by
  have hfn : ∀ i, homQuadObj i = fun x : EuclideanSpace ℝ (Fin 1) ↦ (x 0 - 0) ^ 2 / 2 := fun i ↦ by
    ext x; simp
  refine ⟨fun i ↦ by rw [hfn i]; exact standing_oneDim_shift 0, ?_, ?_, fun i x ↦ ?_⟩
  · intro y _; change globalObj homQuadObj 0 ≤ globalObj homQuadObj y
    rw [globalObj_def, globalObj_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [homQuadObj_apply, PiLp.zero_apply]; nlinarith [sq_nonneg (y 0)]
  · rw [globalObj_def, Fin.sum_univ_two]; simp only [homQuadObj_apply, PiLp.zero_apply]; norm_num
  · rw [hfn i]; simpa using (hasGradientAt_oneDim_shift 0 x).gradient

/-- **Counterexample 3b**: On `N = 2` agents with connected graph `⊤ : SimpleGraph (Fin 2)`,
compatible Metropolis mixing matrix `W = metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2`
(`λ = 1 / 3`), `1`-smooth coercive convex objectives `homQuadObj` (`L = 1`, `xStar = 0`,
`fStar = 0`), `β = 0`, and constant step size `α = 3`, starting from
`X₀ = replicateRowVec 2 (fun _ ↦ 1)` yields `(st k).x = (-2) ^ k • X₀`, so
`aggObj homQuadObj (st k).x = (1 / 2) * 4 ^ k → +∞` and
`‖rowMean (gradMatrix homQuadObj (st k).x)‖ = √2 * 2 ^ k → +∞`. -/
theorem not_converges_large_stepsize :
    let G := (⊤ : SimpleGraph (Fin 2))
    let W := metropolisWeights G 2
    let α : ℕ → Fin 2 → ℝ := fun _ _ ↦ 3
    let β : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
    let X₀ : Matrix (Fin 2) (Fin 1) ℝ := replicateRowVec 2 (WithLp.toLp 2 fun _ ↦ (1 : ℝ))
    let st := dcGradIter homQuadObj W α β X₀
    G.Connected ∧ IsCompatibleMixingMatrix G W ∧ IsMixingMatrix W ∧
      0 < Matrix.spectralNorm (W - avgMatrix 2) ∧ Matrix.spectralNorm (W - avgMatrix 2) < 1 ∧
      (∀ k i, 0 < α k i) ∧
      (∀ i, ConvexOn ℝ Set.univ (homQuadObj i) ∧ IsLSmooth 1 (homQuadObj i) ∧
        IsCoercive (homQuadObj i)) ∧
      IsMinOn (globalObj homQuadObj) Set.univ 0 ∧
      (∀ k, (st k).x = (-2 : ℝ) ^ k • X₀) ∧
      (∀ k, aggObj homQuadObj (st k).x = (1 / 2 : ℝ) * 4 ^ k) ∧
      (∀ k, ‖rowMean (gradMatrix homQuadObj (st k).x)‖ = Real.sqrt 2 * 2 ^ k) ∧
      Tendsto (fun k ↦ aggObj homQuadObj (st k).x) atTop atTop ∧
      Tendsto (fun k ↦ ‖rowMean (gradMatrix homQuadObj (st k).x)‖) atTop atTop ∧
      ¬ Tendsto (fun k ↦ aggObj homQuadObj (st k).x) atTop (nhds (globalObj homQuadObj 0)) ∧
      ¬ Tendsto (fun k ↦ Matrix.spectralNorm (rowMean (gradMatrix homQuadObj (st k).x)))
        atTop (nhds 0) := by
  dsimp only; set G := (⊤ : SimpleGraph (Fin 2)); set W := metropolisWeights G 2
  let α : ℕ → Fin 2 → ℝ := fun _ _ ↦ 3; let β : ℕ → Fin 2 → ℝ := fun _ _ ↦ 0
  let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  let X₀ : Matrix (Fin 2) (Fin 1) ℝ := replicateRowVec 2 u; set st := dcGradIter homQuadObj W α β X₀
  have hconn : G.Connected := connected_completeGraph
  have hmix := isMixingMatrix_metropolisWeights G hconn (by norm_num : (0 : ℝ) < 2)
  have hspec := metropolisWeights_two_eq.2.2.2.2
  obtain ⟨hstand, hmin, hf0, hg⟩ := homQuadObj_standing
  have hgrad_smul : ∀ c : ℝ, gradMatrix homQuadObj (c • X₀) = c • X₀ := fun c ↦ by
    ext i j; fin_cases j; change (rowVec (gradMatrix homQuadObj (c • X₀)) i) 0 = (c • X₀) i 0
    rw [rowVec_gradMatrix, hg i, rowVec_smul, rowVec_replicateRowVec]; simp [X₀, u]
  have hWX₀ : W * X₀ = X₀ := mul_replicateRowVec_of_mulVec_one hmix.1 u
  have htraj : ∀ k, (st k).x = (-2 : ℝ) ^ k • X₀ ∧
      (st k).s = (-((-2 : ℝ) ^ k)) • X₀ ∧ (st k).z = (-((-2 : ℝ) ^ k)) • X₀ := by
    intro k; induction k with
    | zero =>
      refine ⟨by simp [st], ?_, ?_⟩
      · change -gradMatrix homQuadObj X₀ = (-((-2 : ℝ) ^ 0)) • X₀
        have h1 := hgrad_smul 1; rw [one_smul] at h1; rw [h1, pow_zero, neg_smul, one_smul]
      · change -gradMatrix homQuadObj X₀ = (-((-2 : ℝ) ^ 0)) • X₀
        have h1 := hgrad_smul 1; rw [one_smul] at h1; rw [h1, pow_zero, neg_smul, one_smul]
    | succ k ih =>
      rcases ih with ⟨hxk, hsk, hzk⟩
      have hα_diag : Matrix.diagonal (α k) * (st k).z = (3 : ℝ) • (st k).z := by
        ext i j; simp [Matrix.diagonal_mul, α]
      have hx_succ : (st (k + 1)).x = (-2 : ℝ) ^ (k + 1) • X₀ := by
        rw [dcGradIter_succ_x, hxk, hα_diag, hzk, smul_smul, ← add_smul, Matrix.mul_smul, hWX₀,
          pow_succ]; congr 1; ring
      have hs_succ : (st (k + 1)).s = (-((-2 : ℝ) ^ (k + 1))) • X₀ := by
        rw [dcGradIter_succ_s, hx_succ, hgrad_smul, Matrix.diagonal_zero, Matrix.zero_mul,
          add_zero, neg_smul]
      have hz_succ : (st (k + 1)).z = (-((-2 : ℝ) ^ (k + 1))) • X₀ := by
        rw [dcGradIter_succ_z, hzk, hsk, hs_succ,
          show (-((-2 : ℝ) ^ k)) • X₀ + (-((-2 : ℝ) ^ (k + 1))) • X₀ -
            (-((-2 : ℝ) ^ k)) • X₀ = (-((-2 : ℝ) ^ (k + 1))) • X₀ by abel, Matrix.mul_smul, hWX₀]
      exact ⟨hx_succ, hs_succ, hz_succ⟩
  have hagg : ∀ k, aggObj homQuadObj (st k).x = (1 / 2 : ℝ) * 4 ^ k := fun k ↦ by
    rw [(htraj k).1, aggObj_def, Fin.sum_univ_two]
    have hr : ∀ i : Fin 2, rowVec ((-2 : ℝ) ^ k • X₀) i = (-2 : ℝ) ^ k • u := fun i ↦ by
      rw [rowVec_smul, rowVec_replicateRowVec]
    simp only [homQuadObj_apply, hr, PiLp.smul_apply, smul_eq_mul, u]
    have hpow : ((-2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm k 2, pow_mul]; norm_num
    nlinarith [hpow]
  have hu : ‖u‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    (by rw [EuclideanSpace.norm_sq_eq]; simp [u])
  have hX₀_frob : ‖X₀‖ = Real.sqrt 2 := by
    rw [show X₀ = replicateRowVec 2 u from rfl, frobenius_norm_replicateRowVec, hu, mul_one]
    norm_num
  have hX₀_spec : Matrix.spectralNorm X₀ = Real.sqrt 2 := by
    rw [show X₀ = replicateRowVec 2 u from rfl, spectralNorm_replicateRowVec, hu, mul_one]; norm_num
  have hrm_frob :
      ∀ k, ‖rowMean (gradMatrix homQuadObj (st k).x)‖ = Real.sqrt 2 * 2 ^ k := fun k ↦ by
    rw [(htraj k).1, hgrad_smul, rowMean_smul, show X₀ = replicateRowVec 2 u from rfl,
      rowMean_replicateRowVec, norm_smul, Real.norm_eq_abs, abs_pow, abs_neg, abs_two,
      show ‖replicateRowVec 2 u‖ = Real.sqrt 2 from hX₀_frob]; ring
  have hrm_spec :
      ∀ k, Matrix.spectralNorm (rowMean (gradMatrix homQuadObj (st k).x)) = Real.sqrt 2 * 2 ^ k :=
    fun k ↦ by
    rw [(htraj k).1, hgrad_smul, rowMean_smul, show X₀ = replicateRowVec 2 u from rfl,
      rowMean_replicateRowVec, Matrix.spectralNorm_smul, abs_pow, abs_neg,
      abs_two, show Matrix.spectralNorm (replicateRowVec 2 u) = Real.sqrt 2 from hX₀_spec]; ring
  have hpow4 : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) * (4 : ℝ) ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)).const_mul_atTop (by norm_num)
  have hpow2 : Tendsto (fun k : ℕ ↦ Real.sqrt 2 * (2 : ℝ) ^ k) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
      (Real.sqrt_pos.mpr zero_lt_two)
  have hdiv_agg : Tendsto (fun k ↦ aggObj homQuadObj (st k).x) atTop atTop := by
    simpa [hagg] using hpow4
  have hdiv_grad : Tendsto (fun k ↦ ‖rowMean (gradMatrix homQuadObj (st k).x)‖) atTop atTop := by
    simpa [hrm_frob] using hpow2
  have hdiv_spec :
      Tendsto (fun k ↦ Matrix.spectralNorm (rowMean (gradMatrix homQuadObj (st k).x)))
        atTop atTop := by simpa [hrm_spec] using hpow2
  exact ⟨hconn, isCompatibleMixingMatrix_metropolisWeights G 2, hmix, by linarith, by linarith,
    fun _ _ ↦ by norm_num, hstand, hmin, fun k ↦ (htraj k).1, hagg, hrm_frob, hdiv_agg, hdiv_grad,
    not_tendsto_nhds_of_tendsto_atTop hdiv_agg _, not_tendsto_nhds_of_tendsto_atTop hdiv_spec _⟩

end LargeStepSizeDivergence

/-! ### 5. Counterexample 4: Stationarity Bias Under Agent-Heterogeneous `β_i` -/

section HeterogeneousBetaBias

/-- The heterogeneous momentum pair `(β₀, β₁) = (1 / 10, 3 / 10)` on two agents. -/
noncomputable def hetBetaVec : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 / 10 else 3 / 10

/-- Definitional expansion of `hetBetaVec`. -/
theorem hetBetaVec_def (i : Fin 2) :
    hetBetaVec i = if i = 0 then 1 / 10 else 3 / 10 := rfl

@[simp, grind =] theorem hetBetaVec_zero : hetBetaVec 0 = 1 / 10 := rfl

@[simp, grind =] theorem hetBetaVec_one : hetBetaVec 1 = 3 / 10 := rfl

/-- **Counterexample 4a (Mutual inconsistency of consensus and zero average direction under
agent-heterogeneous `β_i`)**: On `hetQuadObj` (`N = 2, n = 1`) with `hetBetaVec = (1 / 10, 3 / 10)`
(which satisfies `β_max * (1 + r_β) = 3 / 4 < 1`), for ANY mixing matrix `W`, ANY step sizes `α`,
and ANY `X₀`, primal consensus and average-gradient stationarity force
`rowMeanVec (st k).s 0 → -10 / 63 ≠ 0`. -/
theorem heterogeneous_beta_inconsistent_agreement (W : Matrix (Fin 2) (Fin 2) ℝ)
    (α : ℕ → Fin 2 → ℝ) (X₀ : Matrix (Fin 2) (Fin 1) ℝ) :
    let β_max : ℝ := 3 / 10
    let r_β : ℝ := β_max / diagMean hetBetaVec
    let st := dcGradIter hetQuadObj W α (fun _ ↦ hetBetaVec) X₀
    (∀ i, 0 < hetBetaVec i ∧ hetBetaVec i ≤ β_max) ∧
      β_max * (1 + r_β) = 3 / 4 ∧ β_max * (1 + r_β) < 1 ∧
      (Tendsto (fun k ↦ Matrix.spectralNorm (consensusViolation (st k).x)) atTop (nhds 0) →
        Tendsto (fun k ↦ Matrix.spectralNorm (rowMean (gradMatrix hetQuadObj (st k).x)))
          atTop (nhds 0) →
        Tendsto (fun k ↦ rowMeanVec (st k).s 0) atTop (nhds (-10 / 63)) ∧
          ¬ Tendsto (fun k ↦ Matrix.spectralNorm (rowMean (st k).s)) atTop (nhds 0)) := by
  dsimp only; set β_max : ℝ := 3 / 10
  have hmean : diagMean hetBetaVec = 1 / 5 := by
    rw [diagMean_def, Fin.sum_univ_two, hetBetaVec_zero, hetBetaVec_one]; norm_num
  have hrβ : β_max / diagMean hetBetaVec = 3 / 2 := by rw [hmean]; norm_num [β_max]
  have hcontr : β_max * (1 + β_max / diagMean hetBetaVec) = 3 / 4 := by rw [hrβ]; norm_num [β_max]
  have hβ_bounds : ∀ i, 0 < hetBetaVec i ∧ hetBetaVec i ≤ β_max := fun i ↦ by
    fin_cases i
    · change 0 < hetBetaVec 0 ∧ hetBetaVec 0 ≤ β_max
      rw [hetBetaVec_zero]; dsimp only [β_max]; constructor <;> norm_num
    · change 0 < hetBetaVec 1 ∧ hetBetaVec 1 ≤ β_max
      rw [hetBetaVec_one]; dsimp only [β_max]; constructor <;> norm_num
  refine ⟨hβ_bounds, hcontr, by linarith, fun hx_cv hg_rm ↦ ?_⟩
  obtain ⟨hs0_lim, hs1_lim⟩ := hetQuadObj_consensus_rec (W := W) (α := α) hetBetaVec
    (by rw [hetBetaVec_zero]; norm_num) (by rw [hetBetaVec_one]; norm_num) (X₀ := X₀) hx_cv hg_rm
  rw [hetBetaVec_zero, show (1 : ℝ) / (1 - 1 / 10) = 10 / 9 by norm_num] at hs0_lim
  rw [hetBetaVec_one, show (-1 : ℝ) / (1 - 3 / 10) = -10 / 7 by norm_num] at hs1_lim
  have hsbar_lim :
      Tendsto (fun k ↦ rowMeanVec (dcGradIter hetQuadObj W α (fun _ ↦ hetBetaVec) X₀ k).s 0)
        atTop (nhds (-10 / 63)) := by
    have heq : ∀ k, rowMeanVec (dcGradIter hetQuadObj W α (fun _ ↦ hetBetaVec) X₀ k).s 0 =
        (1 / 2 : ℝ) * ((dcGradIter hetQuadObj W α (fun _ ↦ hetBetaVec) X₀ k).s 0 0 +
          (dcGradIter hetQuadObj W α (fun _ ↦ hetBetaVec) X₀ k).s 1 0) := fun k ↦ by
      rw [rowMeanVec_apply, Fin.sum_univ_two]; norm_num
    simp_rw [heq]; have hcomb := (hs0_lim.add hs1_lim).const_mul (1 / 2 : ℝ)
    rwa [show (1 / 2 : ℝ) * (10 / 9 + -10 / 7) = -10 / 63 by norm_num] at hcomb
  refine ⟨hsbar_lim, fun hzero ↦ ?_⟩
  have hrm0' :
      Tendsto (fun k ↦ rowMeanVec (dcGradIter hetQuadObj W α (fun _ ↦ hetBetaVec) X₀ k).s 0)
        atTop (nhds 0) := (tendsto_entry_of_tendsto_spectralNorm hzero 0).congr fun k ↦ by
    change rowMean _ 0 0 = _; rw [← rowVec_apply (rowMean _) 0, rowVec_rowMean]
  exact (by norm_num : (-10 / 63 : ℝ) ≠ 0) (tendsto_nhds_unique hsbar_lim hrm0')

/-- **Counterexample 4b (Fixed-point bias under heterogeneous `β_i`)**: On `hetQuadObj` with
`W = metropolisWeights (⊤ : SimpleGraph (Fin 2)) 2` and `hetBetaVec = (1 / 10, 3 / 10)`, any
DAC-invariant consensus fixed point `⟨replicateRowVec 2 x, S, 0⟩` of `dcGradStep` satisfies
`x 0 = -1 / 8 ≠ 0`, and `stBias = ⟨replicateRowVec 2 xBias, SBias, 0⟩` is an exact DAC-invariant
fixed point achieving suboptimal objective `65 / 128 > 1 / 2 = globalObj hetQuadObj 0`. -/
theorem heterogeneous_beta_fixedPoint_bias (α : Fin 2 → ℝ) :
    let G := (⊤ : SimpleGraph (Fin 2))
    let W := metropolisWeights G 2
    let xBias : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-1 / 8 : ℝ)
    let SBias : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (5 / 4 : ℝ) else (-5 / 4 : ℝ)
    let stBias : DCGradState 2 1 := ⟨replicateRowVec 2 xBias, SBias, 0⟩
    G.Connected ∧ IsCompatibleMixingMatrix G W ∧ IsMixingMatrix W ∧
      (∀ i, ConvexOn ℝ Set.univ (hetQuadObj i) ∧ IsLSmooth 1 (hetQuadObj i) ∧
        IsCoercive (hetQuadObj i)) ∧
      IsMinOn (globalObj hetQuadObj) Set.univ 0 ∧
      dcGradStep hetQuadObj W α hetBetaVec stBias = stBias ∧
      rowMean stBias.z = rowMean stBias.s ∧ xBias ≠ 0 ∧
      globalObj hetQuadObj xBias = 65 / 128 ∧ globalObj hetQuadObj 0 = 1 / 2 ∧
      (∀ x : EuclideanSpace ℝ (Fin 1), ∀ S : Matrix (Fin 2) (Fin 1) ℝ,
        let st : DCGradState 2 1 := ⟨replicateRowVec 2 x, S, 0⟩
        dcGradStep hetQuadObj W α hetBetaVec st = st →
          rowMean st.z = rowMean st.s → x 0 = -1 / 8) := by
  dsimp only; set G := (⊤ : SimpleGraph (Fin 2)); set W := metropolisWeights G 2
  let xBias : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 fun _ ↦ (-1 / 8 : ℝ)
  let SBias : Matrix (Fin 2) (Fin 1) ℝ :=
    Matrix.of fun i _ ↦ if i = 0 then (5 / 4 : ℝ) else (-5 / 4 : ℝ)
  let stBias : DCGradState 2 1 := ⟨replicateRowVec 2 xBias, SBias, 0⟩
  have hconn : G.Connected := connected_completeGraph
  have hmix := isMixingMatrix_metropolisWeights G hconn (by norm_num : (0 : ℝ) < 2)
  obtain ⟨hstand, hmin, hf0, hg0, hg1⟩ := hetQuadObj_standing
  have hx_fixed : (dcGradStep hetQuadObj W α hetBetaVec stBias).x = stBias.x := by
    rw [dcGradStep_x]
    change W * (replicateRowVec 2 xBias + Matrix.diagonal α * 0) = replicateRowVec 2 xBias
    rw [Matrix.mul_zero, add_zero, mul_replicateRowVec_of_mulVec_one hmix.1 xBias]
  have hs_fixed : (dcGradStep hetQuadObj W α hetBetaVec stBias).s = stBias.s := by
    rw [dcGradStep_s, hx_fixed]; ext i j; fin_cases j
    have hgi0 : gradMatrix hetQuadObj (replicateRowVec 2 xBias) 0 0 = xBias 0 - 1 := by
      change (rowVec (gradMatrix hetQuadObj (replicateRowVec 2 xBias)) 0) 0 = _
      rw [rowVec_gradMatrix, rowVec_replicateRowVec, hg0]; simp
    have hgi1 : gradMatrix hetQuadObj (replicateRowVec 2 xBias) 1 0 = xBias 0 + 1 := by
      change (rowVec (gradMatrix hetQuadObj (replicateRowVec 2 xBias)) 1) 0 = _
      rw [rowVec_gradMatrix, rowVec_replicateRowVec, hg1]; simp
    fin_cases i
    · change (-gradMatrix hetQuadObj (replicateRowVec 2 xBias) +
          Matrix.diagonal hetBetaVec * SBias) 0 0 = SBias 0 0
      rw [Matrix.add_apply, Matrix.neg_apply, hgi0, Matrix.diagonal_mul, hetBetaVec_zero]
      simp only [xBias, SBias, Matrix.of_apply, ↓reduceIte]; norm_num
    · change (-gradMatrix hetQuadObj (replicateRowVec 2 xBias) +
          Matrix.diagonal hetBetaVec * SBias) 1 0 = SBias 1 0
      rw [Matrix.add_apply, Matrix.neg_apply, hgi1, Matrix.diagonal_mul, hetBetaVec_one]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      simp only [xBias, SBias, Matrix.of_apply, h10, ↓reduceIte]; norm_num
  have hz_fixed : (dcGradStep hetQuadObj W α hetBetaVec stBias).z = stBias.z := by
    rw [dcGradStep_z, hs_fixed]; change W * (0 + SBias - SBias) = 0; simp
  have hrm_eq : rowMean stBias.z = rowMean stBias.s := by
    change rowMean 0 = rowMean SBias; rw [rowMean_zero]; ext i j; fin_cases j
    simp only [Matrix.zero_apply, rowMean_apply, Fin.sum_univ_two, SBias, Matrix.of_apply]; norm_num
  have hne : xBias ≠ 0 := fun h0 ↦ by
    have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h0; simp [xBias] at hc
  have hobj : globalObj hetQuadObj xBias = 65 / 128 := by
    rw [globalObj_def, Fin.sum_univ_two]
    simp only [hetQuadObj_zero_apply, hetQuadObj_one_apply, xBias]; norm_num
  have huniq : ∀ x : EuclideanSpace ℝ (Fin 1), ∀ S : Matrix (Fin 2) (Fin 1) ℝ,
      let st : DCGradState 2 1 := ⟨replicateRowVec 2 x, S, 0⟩
      dcGradStep hetQuadObj W α hetBetaVec st = st →
        rowMean st.z = rowMean st.s → x 0 = -1 / 8 := by
    intro x S st hfp hrm; have hs_eq := congrArg DCGradState.s hfp
    have hx_eq : (dcGradStep hetQuadObj W α hetBetaVec st).x = replicateRowVec 2 x :=
      congrArg DCGradState.x hfp
    rw [dcGradStep_s, hx_eq] at hs_eq
    have h0 : (-gradMatrix hetQuadObj (replicateRowVec 2 x) +
        Matrix.diagonal hetBetaVec * S) 0 0 = S 0 0 := congrFun (congrFun hs_eq 0) 0
    have h1 : (-gradMatrix hetQuadObj (replicateRowVec 2 x) +
        Matrix.diagonal hetBetaVec * S) 1 0 = S 1 0 := congrFun (congrFun hs_eq 1) 0
    have hg_0 : gradMatrix hetQuadObj (replicateRowVec 2 x) 0 0 = x 0 - 1 := by
      change (rowVec (gradMatrix hetQuadObj (replicateRowVec 2 x)) 0) 0 = _
      rw [rowVec_gradMatrix, rowVec_replicateRowVec, hg0]; simp
    have hg_1 : gradMatrix hetQuadObj (replicateRowVec 2 x) 1 0 = x 0 + 1 := by
      change (rowVec (gradMatrix hetQuadObj (replicateRowVec 2 x)) 1) 0 = _
      rw [rowVec_gradMatrix, rowVec_replicateRowVec, hg1]; simp
    simp only [Matrix.add_apply, Matrix.neg_apply, hg_0, hg_1, Matrix.diagonal_mul,
      hetBetaVec_zero, hetBetaVec_one] at h0 h1
    have hrm0 := congrFun (congrFun hrm 0) 0
    change (rowMean (0 : Matrix (Fin 2) (Fin 1) ℝ)) 0 0 = rowMean S 0 0 at hrm0
    rw [rowMean_zero, Matrix.zero_apply, rowMean_apply, Fin.sum_univ_two] at hrm0; linarith
  exact ⟨hconn, isCompatibleMixingMatrix_metropolisWeights G 2, hmix, hstand, hmin,
    DCGradState.ext hx_fixed hs_fixed hz_fixed, hrm_eq, hne, hobj, hf0, huniq⟩

end HeterogeneousBetaBias

end Papers.arxiv_2309_12235
